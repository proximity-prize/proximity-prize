import ProximityPrize.SubmissionBinaryLower.FlexLowZero60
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
theorem initial63 (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (c:I→ℝ):fee (tie P Q M 0) c Finset.univ+(fee (tie P Q M 1) c Finset.univ+fee (tie P Q M 2) c Finset.univ) ≤
   ∑i,c i*(∑j,kernel P Q M i j*c j):=by
 let b:=3+∑i,M i
 have bi (i:I):M i≤b:=le_add_of_nonneg_of_le (Nat.zero_le _)
  (Finset.single_le_sum (f:=M) (fun _ _=>Nat.zero_le _) (Finset.mem_univ _))
 have eq (i:I):c i*(∑j,kernel P Q M i j*c j) =
    ∑n∈Finset.range b,c i*row (tie P Q M n) c i:=by
  rw[←Finset.mul_sum]
  apply congrArg (c i*·)
  have h (j:I):kernel P Q M i j*c j =
    ∑n∈Finset.range b,if tie P Q M n i j then c j else 0:=by
   rw[decompose P Q M i j b (bi i),Finset.sum_mul]
   simp only[ite_mul,one_mul,zero_mul]
  rw[Finset.sum_congr rfl fun j _=>h j,Finset.sum_comm]
  rfl
 rw[Finset.sum_congr rfl fun i _=>eq i,Finset.sum_comm]
 let f:=fun n=>fee (tie P Q M n) c Finset.univ
 have h:(∑n∈({0,1,2}:Finset ℕ),f n) ≤ ∑n∈Finset.range b,f n:=by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  ·intro n hn
   simp only[Finset.mem_insert,Finset.mem_singleton] at hn
   apply Finset.mem_range.mpr
   unfold b
   omega
  ·intro n _ _
   exact nn_fee (tie P Q M n) c (swap P Q M n) (merge P Q M n pq)
    _ (fun _ _ _ _=>Finset.mem_univ _)
 rw[Finset.sum_insert (by decide:0∉({1,2}:Finset ℕ)),Finset.sum_pair (by decide:1≠(2:ℕ))] at h
 exact h
end
section
variable {I:Type} [Fintype I] {P Q:I→ L[X]} {M p:I→ℕ}
def jetFan63 (P Q:I→ L[X]) (p:I→ℕ):Prop:=
 shared53 P Q p ∧ ∃S:Finset L,S.card≤2∧∃l:I→L,(∀i,p i=1→l i∈S) ∧
   ∀i j,p i=1→p j=1→l i=l j→X^3∣P i*Q j-Q i*P j
theorem jetFan63.restrict (sh:jetFan63 P Q p) (r:I→Prop):
 jetFan63 (fun i:Subtype r=>P i) (fun i=>Q i) (fun i=>p i) :=by
 obtain ⟨sh,S,h,l,u,w⟩:=sh
 exact ⟨fun i j=>sh i j,S,h,fun i=>l i,fun i=>u i,fun i j=>w i j⟩
private theorem fanFee63 (r:I→I→Prop) [DecidableRel r] (u:I→ℝ)
  (sy:∀{i j},r i j→ r j i) (tr:∀{i j k},r i j→ r j k→ r i k)
  (p:I→ℕ) (pp:∀i,p i=0∨p i=1)
  (cp:∀i j,p i=1→ r i j→p j=1) (l:I→L)
  (gr:∀i j,p i=1→p j=1→l i=l j→ r i j)
  (a:ℝ) (s:Finset I) (cl:∀i∈s,∀j,r i j→j∈s)
  (S:Finset L) (hit:∀i∈s,p i=1→l i∈S):
  0≤(S.card:ℝ)*a^2+2*a*(∑i∈s,u i*p i)+fee r u s:=by
 induction s using Finset.strongInductionOn generalizing S with
 | _ s ih=>
 by_cases h:∃i∈s,p i=1
 case neg=>
  have e:(∑i∈s,u i*p i)=0:=Finset.sum_eq_zero fun i hi=>by
   rw[(pp i).resolve_right (fun z=>h ⟨i,hi,z⟩),Nat.cast_zero,mul_zero]
  rw[e,mul_zero,add_zero]
  exact add_nonneg (by positivity) (nn_fee r u sy tr s cl)
 obtain ⟨i,hi,ip⟩:=h
 have ii:=gr i i ip ip rfl
 have sub:s.filter (fun j=>¬r i j)⊂s:=
  ⟨Finset.filter_subset _ _,fun f=>(Finset.mem_filter.mp (f hi)).2 ii⟩
 have aux:=ih _ sub (retained r tr sy i s cl) (S.erase (l i)) (by
  intro j hj jp
  obtain ⟨hj,n⟩:=Finset.mem_filter.mp hj
  exact Finset.mem_erase.mpr ⟨fun y=>n (gr i j ip jp y.symm),hit j hj jp⟩)
 have eq:(∑j∈s.filter (r i),u j*p j)=row r u i:=by
  have e:(s.filter (r i))=Finset.univ.filter (r i):=by
   ext j
   simp only[Finset.mem_filter,Finset.mem_univ,true_and]
   exact ⟨And.right,fun v=>⟨cl i hi j v,v⟩⟩
  rw[e,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  split
  ·rename_i v
   simp[cp i j ip v]
  ·rfl
 have card:(S.card:ℝ)=((S.erase (l i)).card:ℝ)+1:=by
  exact_mod_cast (Finset.card_erase_add_one (hit i hi ip)).symm
 rw[detach r u sy tr s cl i hi,←Finset.sum_filter_add_sum_filter_not s (r i),eq,card]
 linarith only[aux,sq_nonneg (a+row r u i)]
theorem cover63 {g:L[X][X]} {d w:ℕ} (t:Trial g d P Q p w)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (pm:∀i,3*p i≤ M i) (sh:jetFan63 P Q p) (η:ℝ) (u:I→ℝ):
  0≤η^2*(2/5)+2*η*(∑i,u i*p i)+∑i,u i*(∑j,kernel P Q M i j*u j):=by
 have eq:∃x:L,∀i,p i=1→(P i).eval 0=x*(Q i).eval 0:=by
  rcases t with h|⟨T,_,_,e⟩
  ·exact ⟨0,fun i hi=>by simp[h] at hi⟩
  exact ⟨T.eval 0,fun i hi=>by by_contra ne;simp[e,ne] at hi⟩
 obtain ⟨x,hx⟩:=eq
 have pp(i:I):p i=0∨p i=1:=by
  rcases t with h|⟨_,_,_,e⟩
  ·exact .inl (h i)
  rw[e];split <;>simp
 have cp(n:ℕ)(i j:I)(ip:p i=1)(s:tie P Q M n i j):p j=1:=by
  rcases t with h|⟨T,_,_,e⟩
  ·simp[h] at ip
  have hi:(P i).eval 0=T.eval 0*(Q i).eval 0:=by by_contra ne;simp[e,ne] at ip
  have nz:(Q i).eval 0≠0:=by
   rcases pq i with o|o
   ·exact right_ne_zero_of_mul (hi ▸ o)
   exact o
  have b:X∣P i*Q j-Q i*P j:=dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) s.2.2
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,hi,
    sub_eq_zero,mul_comm _ ((Q i).eval 0),mul_assoc] at b
  rw[e,if_pos (mul_left_cancel₀ nz b).symm]
 have one(a:ℝ):0≤1*a^2+2*a*(∑i,u i*p i)+fee (tie P Q M 0) u Finset.univ:=by
  have ac:=fanFee63 (tie P Q M 0) u (swap P Q M 0) (merge P Q M 0 pq) p pp (cp 0)
    (fun _=>(0:L)) (by
     intro i j ip jp _
     have:=pm i
     have:=pm j
     refine ⟨by omega,by omega,?_⟩
     rw[zero_add,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,hx i ip,hx j jp]
     ring) a Finset.univ (fun _ _ _ _=>Finset.mem_univ _) {0} (fun _ _ _=>by simp)
  simpa only [Finset.card_singleton,Nat.cast_one] using ac
 obtain ⟨sh,S,sk,l,s,gr⟩:=sh
 have two(a:ℝ):0≤1*a^2+2*a*(∑i,u i*p i)+fee (tie P Q M 1) u Finset.univ:=by
  have ac:=fanFee63 (tie P Q M 1) u (swap P Q M 1) (merge P Q M 1 pq) p pp (cp 1)
    (fun _=>(0:L)) (by
     intro i j ip jp _
     have:=pm i
     have:=pm j
     exact ⟨by omega,by omega,sh i j ip jp⟩) a Finset.univ (fun _ _ _ _=>Finset.mem_univ _) {0} (fun _ _ _=>by simp)
  simpa only [Finset.card_singleton,Nat.cast_one] using ac
 have three(a:ℝ):0≤2*a^2+2*a*(∑i,u i*p i)+fee (tie P Q M 2) u Finset.univ:=by
  have ac:=fanFee63 (tie P Q M 2) u (swap P Q M 2) (merge P Q M 2 pq) p pp (cp 2)
    l (by
     intro i j ip jp eq
     have:=pm i
     have:=pm j
     exact ⟨by omega,by omega,gr i j ip jp eq⟩) a Finset.univ (fun _ _ _ _=>Finset.mem_univ _) S
     (fun i _=>s i)
  linarith only[ac,mul_le_mul_of_nonneg_right (show (S.card:ℝ)≤2 by exact_mod_cast sk) (sq_nonneg a)]
 have v:=initial63 P Q M pq u
 linarith only[v,one (2*η/5),two (2*η/5),three (η/5)]
end
namespace Inputs
variable {I:Type} [Fintype I] {g B:L[X][X]} {d e:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w V c:ℕ}
theorem tangentPos63 [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,3*p i≤ M i) {W:ℝ} (sh:jetFan63 P Q p) (b:Route54 g d P Q p w W) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*(2/5)+((c:ℝ)-6*η)*(W+V/3)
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
  rw[v.exacts m pos h rp mr i]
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
 have cov:=cover63 trial v.pq pm sh η
 rw[eq] at cov ⊢
 refine tangent54 (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv _ _ _ _ _ _ (trial.upper54 (fun i=>by have:=pm i;omega) b v m pos h rp vn ln lu) ?_ le cov
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  rw[ks]
  push_cast
  exact le_of_eq (by ring)
 ·have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  linarith only[eq]
theorem tangentTrio63 [Infinite L] (v:Inputs g B d e P Q a k M)
  (pm:∀i,3*p i≤ M i) {W:ℝ} (sh:jetFan63 P Q p) (b:Route54 g d P Q p w W) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*(2/5)+((c:ℝ)-6*η)*(W+V/3)
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 let r:=fun i=>0< M i
 letI:DecidablePred r:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I) (hi:¬r i):M i=0:=Nat.eq_zero_of_not_pos hi
 have sm (i:I) (hi:¬r i):(a i:ℝ)+V/3=0:=by
  have hc:=v.cap i
  rw[ks,zero i hi] at hc
  simp[show a i=0 by omega,show V=0 by omega]
 have sp (i:I) (hi:¬r i):(p i:ℝ)=0:=by
  have hc:=pm i;rw[zero i hi] at hc
  simp[show p i=0 by omega]
 have sn (i:I) (hi:¬r i):(∑j,kernel P Q M i j)=0:=by
  simp[kernel,zero i hi]
 have se (i:I):(∑j,kernel P Q M i j)=∑j:Subtype r,kernel P Q M i j:=
  trim r _ (fun j hj=>by simp[kernel,zero j hj])
 rw[trim r _ sm,trim r _ sp,trim r _ sn]
 simp only[se]
 exact (v.restrict r).tangentPos63 (fun i=>i.property) (fun i=>pm i) (sh.restrict r) (b.restrict r) (trial.restrict r)
  (fun i=>ks i) (fun h=>⟨(vert h).1,(vert h).2.restrict r⟩) η z le
end Inputs
namespace Repair
variable {I:Type} {h B:L[X][X]} {e:ℕ} {P Q:I→ L[X]} {a p k M:I→ℕ} {w V c u:ℕ}
variable (r:Repair h B e P Q a p w V c u)
include r
theorem tariff63 [Fintype I] [Infinite L] (cap:∀i,3*a i+V+c*p i≤ M i) (pm:∀i,3*p i≤ M i) {W:ℝ} (sh:jetFan63 P Q p) (b:Route54 h 4 P Q p w W)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*(2/5)+((c:ℝ)-6*η)*(W+V/3)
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
 have pay:=v.tangentTrio63 pm sh b r.trial (c:=c) (V:=V) (fun i=>rfl) fr η z le
 have ct:(resultant h (C (X^u)*B) 4 e).rootMultiplicity 0=
   (resultant h B 4 e).rootMultiplicity 0+4*u:=by
  rw[resultant_C_mul_right,←pow_mul,mul_comm (X^(u*4))]
  simpa [mul_comm u 4] using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=u*4) r.rn
 rw[ct] at pay
 push_cast at pay
 exact pay
end Repair
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end

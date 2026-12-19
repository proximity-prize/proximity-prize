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
  (c:I→ℝ):fee (tie P Q M 0) c Finset.univ+fee (tie P Q M 1) c Finset.univ ≤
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

def fan54 (P Q:I→ L[X]) (p:I→ℕ) (k:ℕ):Prop:=
 ∃S:Finset L,S.card≤k∧∃l:I→L,(∀i,p i=1→l i∈S) ∧
   ∀i j,p i=1→p j=1→l i=l j→X^2∣P i*Q j-Q i*P j
theorem shared53.fan (sh:shared53 P Q p):fan54 P Q p 1:=
 ⟨{0},by simp,fun _=>0,fun _ _=>by simp,fun i j u v _=>sh i j u v⟩
theorem fan54.restrict {k:ℕ} (sh:fan54 P Q p k) (r:I→Prop):
 fan54 (fun i:Subtype r=>P i) (fun i=>Q i) (fun i=>p i) k:=by
 obtain ⟨S,h,l,u,w⟩:=sh
 exact ⟨S,h,fun i=>l i,fun i=>u i,fun i j=>w i j⟩
private theorem fanFee54 (r:I→I→Prop) [DecidableRel r] (u:I→ℝ)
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
   rw [(pp i).resolve_right (fun z=>h ⟨i,hi,z⟩),Nat.cast_zero,mul_zero]
  rw [e,mul_zero,add_zero]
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
   simp only [Finset.mem_filter,Finset.mem_univ,true_and]
   exact ⟨And.right,fun v=>⟨cl i hi j v,v⟩⟩
  rw [e,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  split
  ·rename_i v
   simp [cp i j ip v]
  ·rfl
 have card:(S.card:ℝ)=((S.erase (l i)).card:ℝ)+1:=by
  exact_mod_cast (Finset.card_erase_add_one (hit i hi ip)).symm
 rw [detach r u sy tr s cl i hi,←Finset.sum_filter_add_sum_filter_not s (r i),eq,card]
 linarith only [aux,sq_nonneg (a+row r u i)]
theorem cover54 {g:L[X][X]} {d w k:ℕ} (t:Trial g d P Q p w)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (pm:∀i,2*p i≤ M i) (sh:fan54 P Q p k) (nk:k=1∨k=5) (η:ℝ) (u:I→ℝ):
  0≤η^2*((k:ℝ)/(k+1))+2*η*(∑i,u i*p i)+∑i,u i*(∑j,kernel P Q M i j*u j):=by
 have eq:∃x:L,∀i,p i=1→(P i).eval 0=x*(Q i).eval 0:=by
  rcases t with h|⟨T,_,_,e⟩
  ·exact ⟨0,fun i hi=>by simp [h] at hi⟩
  exact ⟨T.eval 0,fun i hi=>by by_contra ne;simp [e,ne] at hi⟩
 obtain ⟨x,hx⟩:=eq
 have pp(i:I):p i=0∨p i=1:=by
  rcases t with h|⟨_,_,_,e⟩
  ·exact .inl (h i)
  rw [e];split <;>simp
 have cp(n:ℕ)(i j:I)(ip:p i=1)(s:tie P Q M n i j):p j=1:=by
  rcases t with h|⟨T,_,_,e⟩
  ·simp [h] at ip
  have hi:(P i).eval 0=T.eval 0*(Q i).eval 0:=by by_contra ne;simp [e,ne] at ip
  have nz:(Q i).eval 0≠0:=by
   rcases pq i with o|o
   ·exact right_ne_zero_of_mul (hi ▸ o)
   exact o
  have b:X∣P i*Q j-Q i*P j:=dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) s.2.2
  rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,hi,
    sub_eq_zero,mul_comm _ ((Q i).eval 0),mul_assoc] at b
  rw [e,if_pos (mul_left_cancel₀ nz b).symm]
 have one(a:ℝ):0≤1*a^2+2*a*(∑i,u i*p i)+fee (tie P Q M 0) u Finset.univ:=by
  have ac:=fanFee54 (tie P Q M 0) u (swap P Q M 0) (merge P Q M 0 pq) p pp (cp 0)
    (fun _=>(0:L)) (by
     intro i j ip jp _
     have:=pm i
     have:=pm j
     refine ⟨by omega,by omega,?_⟩
     rw [zero_add,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,hx i ip,hx j jp]
     ring) a Finset.univ (fun _ _ _ _=>Finset.mem_univ _) {0} (fun _ _ _=>by simp)
  simpa only [Finset.card_singleton,Nat.cast_one] using ac
 obtain ⟨S,sk,l,s,gr⟩:=sh
 have two(a:ℝ):0≤(k:ℝ)*a^2+2*a*(∑i,u i*p i)+fee (tie P Q M 1) u Finset.univ:=by
  have ac:=fanFee54 (tie P Q M 1) u (swap P Q M 1) (merge P Q M 1 pq) p pp (cp 1)
    l (by
     intro i j ip jp eq
     have:=pm i
     have:=pm j
     exact ⟨by omega,by omega,gr i j ip jp eq⟩) a Finset.univ (fun _ _ _ _=>Finset.mem_univ _) S
     (fun i _=>s i)
  linarith only [ac,mul_le_mul_of_nonneg_right (show (S.card:ℝ)≤k by exact_mod_cast sk) (sq_nonneg a)]
 have v:=initial53 P Q M pq u
 rcases nk with h|h<;>subst k<;>norm_num at two ⊢
 ·linarith only [v,one (η/2),two (η/2)]
 ·linarith only [v,one (5*η/6),two (η/6)]
end
section
variable {I:Type} {g B:L[X][X]} {d e w:ℕ} {P Q:I→ L[X]} {a p k M:I→ℕ} {W:ℝ}
def Route54 (g:L[X][X]) (d:ℕ) (P Q:I→ L[X]) (p:I→ℕ) (w:ℕ) (W:ℝ):Prop:=
 (w:ℝ)≤W∨(0≤W∧∀i,p i=1→∃T:L[X],form g d T 1≠0∧((form g d T 1).rootMultiplicity 0:ℝ)≤2*W ∧
  ∀j,p j=1→X^2∣T*Q j-P j)
theorem Route54.restrict (u:Route54 g d P Q p w W) (r:I→Prop):
 Route54 g d (fun i:Subtype r=>P i) (fun i=>Q i) (fun i=>p i) w W:=by
 rcases u with h|⟨nn,q⟩
 ·exact .inl h
 refine .inr ⟨nn,fun i hi=>?_⟩
 obtain ⟨T,h,k,e⟩:=q i hi
 exact ⟨T,h,k,fun j=>e j⟩
theorem Trial.upper54 [Fintype I] [Infinite L] (t:Trial g d P Q p w)
  (pm:∀i,2*p i≤ M i) (b:Route54 g d P Q p w W)
  (v:Inputs g B d e P Q a k M) (m:Measure L) (pos:∀i,0< M i)
  (h:Fac m g d) {R:ℝ} (rp:0< R)
  {u:ℝ} (un:0≤ u) {r:I→ℝ} (rn:∀i,0≤ r i)
  (ru:∀s,(Point.paths m).run (v.tag m pos) r s ≤
    m.val h.z+u+∑j,s.depth (h.points R rp j)):
  ∑i,r i*p i≤ W+u:=by
 rcases b with bw|⟨nn,u'⟩
 ·exact (t.upper v m pos h rp un rn ru).trans (by gcongr)
 by_cases zero:∀i,p i=0
 ·simp [zero,add_nonneg nn un]
 push Not at zero
 obtain ⟨j,nj⟩:=zero
 have pp(i:I):p i=0∨p i=1:=by
  rcases t with a|⟨_,_,_,e⟩
  ·exact .inl (a i)
  rw [e];split <;>simp
 obtain ⟨T,tn,td,eq⟩:=u' j ((pp j).resolve_left nj)
 let s:Point m:=⟨⟨ι T,ι 1,richV.pol m _,richV.pol m _,
   Or.inr (normalized m (by simp))⟩,2,by norm_num⟩
 have ns:form (g.map ι) d s.pt.x s.pt.y≠0:=by
  change form (g.map ι) d (ι T) (ι 1)≠0
  rw [← form_map];exact inj0 tn
 have q:m.val h.z+∑j,s.depth (h.points R rp j)≤2*W:=by
  apply (h.upper _ _ rp ns).trans
  change m.val (form (g.map ι) d (ι T) (ι 1))≤_
  rw [←form_map,m.pol tn];exact td
 have y:2*(∑i,r i*p i)≤(Point.paths m).run (v.tag m pos) r s:=by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_comm (r i),←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (rn i)
  rcases pp i with h0|h1
  ·simpa [h0] using (Point.paths m).nn s (v.tag m pos i)
  have two:(2:ℝ)≤(M i:ℝ):=by exact_mod_cast (show 2≤M i by have:=pm i;omega)
  rw [h1,Nat.cast_one,mul_one]
  apply (Point.spec _ _ _).mpr
  refine ⟨le_rfl,two,?_⟩
  change richV m (ι T*ι (Q i) - ι 1*ι (P i)) 2
  rw [←map_mul,←map_mul,←map_sub,one_mul]
  simpa using atLeast m (eq i h1)
 linarith only [y,ru s,q,un]
end
section
variable {I:Type} [Fintype I] {D:I→ I→ℝ} {p a v:I→ℝ}
theorem tangent54 (v:I→ℝ) (sym:∀i j,D i j=D j i)
  (ve:∀i,potential D v i=a i)
  (c r m η z ρ:ℝ)
  (cap:∑i,v i*p i≤ m)
  (bill:∑i,(3*a i+c*p i)*v i≤r)
  (le:c≤6*η)
  (cov:∀t:I→ℝ,0≤η^2*ρ+2*η*(∑i,t i*p i)+∑i,t i*(∑j,D i j*t j)):
  6*z*∑i,a i+6*z*η*∑i,p i-3*η^2*ρ+(c-6*η)*m≤ r+3*z^2*∑i,∑j,D i j:=by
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
theorem tangentPos54 [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,2*p i≤ M i) {m:ℕ} {W:ℝ} (sh:fan54 P Q p m) (nk:m=1∨m=5) (b:Route54 g d P Q p w W) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((m:ℝ)/(m+1))+((c:ℝ)-6*η)*(W+V/3)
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
 have cov:=cover54 trial v.pq pm sh nk η
 rw [eq] at cov ⊢
 refine tangent54 (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv _ _ _ _ _ _ (trial.upper54 pm b v m pos h rp vn ln lu) ?_ le cov
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  rw [ks]
  push_cast
  exact le_of_eq (by ring)
 ·have eq:=(credit h r v.bd v.rn).2
  rw [Fintype.card_fin] at eq ⊢
  linarith only [eq]
theorem tangent545 [Infinite L] (v:Inputs g B d e P Q a k M)
  (pm:∀i,2*p i≤ M i) {m:ℕ} {W:ℝ} (sh:fan54 P Q p m) (nk:m=1∨m=5) (b:Route54 g d P Q p w W) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((m:ℝ)/(m+1))+((c:ℝ)-6*η)*(W+V/3)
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
 exact (v.restrict r).tangentPos54 (fun i=>i.property) (fun i=>pm i) (sh.restrict r) nk (b.restrict r) (trial.restrict r)
  (fun i=>ks i) (fun h=>⟨(vert h).1,(vert h).2.restrict r⟩) η z le
end Inputs
namespace Repair
variable {I:Type} {h B:L[X][X]} {e:ℕ} {P Q:I→ L[X]} {a p k M:I→ℕ} {w V c u:ℕ}
variable (r:Repair h B e P Q a p w V c u)
include r
theorem tariff54 [Fintype I] [Infinite L] (cap:∀i,3*a i+V+c*p i≤ M i) (pm:∀i,2*p i≤ M i) {m:ℕ} {W:ℝ} (sh:fan54 P Q p m) (nk:m=1∨m=5) (b:Route54 h 4 P Q p w W)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((m:ℝ)/(m+1))+((c:ℝ)-6*η)*(W+V/3)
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
 have pay:=v.tangent545 pm sh nk b r.trial (c:=c) (V:=V) (fun i=>rfl) fr η z le
 have ct:(resultant h (C (X^u)*B) 4 e).rootMultiplicity 0=
   (resultant h B 4 e).rootMultiplicity 0+4*u:=by
  rw [resultant_C_mul_right,←pow_mul,mul_comm (X^(u*4))]
  simpa [mul_comm u 4] using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=u*4) r.rn
 rw [ct] at pay
 push_cast at pay
 exact pay

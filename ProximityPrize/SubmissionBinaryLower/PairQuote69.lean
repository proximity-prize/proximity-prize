import ProximityPrize.SubmissionBinaryLower.FlexOutsideBound63

set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
section
variable {I:Type} [Fintype I] (P Q:I→ L[X]) (M:I→ℕ)
theorem initial69 (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (c:I→ℝ):fee (tie P Q M 0) c Finset.univ+fee (tie P Q M 1) c Finset.univ+fee (tie P Q M 2) c Finset.univ ≤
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
 simp [Finset.sum_insert,add_assoc] at h
 rw [add_assoc]
 exact h
end
section
variable {I:Type} [Fintype I] {P Q:I→ L[X]} {M p:I→ℕ}
private theorem weightedFee69 (r:I→I→Prop) [DecidableRel r] (u:I→ℝ)
  (sy:∀{i j},r i j→ r j i) (tr:∀{i j k},r i j→ r j k→ r i k)
  (p:I→ℕ) (pp:∀i,p i=0∨p i=1)
  (cp:∀i j,p i=1→ r i j→p j=1) (l:I→Bool)
  (const:∀i j,p i=1→ r i j→l i=l j)
  (gr:∀i j,p i=1→p j=1→l i=l j→ r i j)
  (a:Bool→ℝ) (s:Finset I) (cl:∀i∈s,∀j,r i j→j∈s)
  (S:Finset Bool) (hit:∀i∈s,p i=1→l i∈S):
  0≤(∑j∈S,(a j)^2)+2*(∑i∈s,a (l i)*u i*p i)+fee r u s:=by
 induction s using Finset.strongInductionOn generalizing S with
 | _ s ih=>
 by_cases h:∃i∈s,p i=1
 case neg=>
  have e:(∑i∈s,a (l i)*u i*p i)=0:=Finset.sum_eq_zero fun i hi=>by
   rw[(pp i).resolve_right (fun z=>h ⟨i,hi,z⟩),Nat.cast_zero,mul_zero]
  rw[e,mul_zero,add_zero]
  exact add_nonneg (Finset.sum_nonneg fun j _=>sq_nonneg _) (nn_fee r u sy tr s cl)
 obtain ⟨i,hi,ip⟩:=h
 have ii:=gr i i ip ip rfl
 have sub:s.filter (fun j=>¬r i j)⊂s:=
  ⟨Finset.filter_subset _ _,fun f=>(Finset.mem_filter.mp (f hi)).2 ii⟩
 have aux:=ih _ sub (retained r tr sy i s cl) (S.erase (l i)) (by
  intro j hj jp
  obtain ⟨hj,n⟩:=Finset.mem_filter.mp hj
  exact Finset.mem_erase.mpr ⟨fun y=>n (gr i j ip jp y.symm),hit j hj jp⟩)
 have eq:(∑j∈s.filter (r i),a (l j)*u j*p j)=a (l i)*row r u i:=by
  have e:(s.filter (r i))=Finset.univ.filter (r i):=by
   ext j
   simp only[Finset.mem_filter,Finset.mem_univ,true_and]
   exact ⟨And.right,fun v=>⟨cl i hi j v,v⟩⟩
  rw[e,Finset.sum_filter,row,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases v:r i j
  ·simp [v,cp i j ip v,const i j ip v]
  ·simp [v]
 have card:(∑j∈S,(a j)^2)=(∑j∈S.erase (l i),(a j)^2)+(a (l i))^2:=
  (Finset.sum_erase_add _ _ (hit i hi ip)).symm
 rw[detach r u sy tr s cl i hi,←Finset.sum_filter_add_sum_filter_not s (r i),eq,card]
 linarith only[aux,sq_nonneg (a (l i)+row r u i)]
/-- The two slopes have different capacities. The distinguished slope
splits into at most two classes modulo the cube of X. -/
def Fan69 (b:Bool) (P Q:I→ L[X]) (p:I→ℕ) : Prop :=
 ∃ s z:I→Bool, (b=false → ∀i,z i=false) ∧
  (∀ i j,p i=1→p j=1→(s i=s j ↔ X^2∣P i*Q j-Q i*P j)) ∧
  (∀ i j,p i=1→p j=1→s i=true→s j=true→(z i=z j ↔ X^3∣P i*Q j-Q i*P j))
variable {wide:Bool}
theorem cover69 {g:L[X][X]} {d w:ℕ} (t:Trial g d P Q p w)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (pm:∀i,3*p i≤ M i) (sh:Fan69 wide P Q p) (η:ℝ) (u:I→ℝ):
  0≤η^2*(if wide then 5/8 else 3/5)+2*η*(∑i,u i*p i)+∑i,u i*(∑j,kernel P Q M i j*u j):=by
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
 obtain ⟨s,z,fixed,same,split3⟩:=sh
 have step (i j:I) (ip:p i=1) (r:tie P Q M 1 i j):s i=s j:=
    (same i j ip (cp 1 i j ip r)).mpr r.2.2
 let p' (i:I):ℕ:=if s i then p i else 0
 have pp' (i:I):p' i=0∨p' i=1:=by unfold p';split;exact pp i; exact Or.inl rfl
 have hpp(i:I):p' i=1 ↔ s i=true ∧ p i=1:=by unfold p';cases s i<;>simp
 have low (i j:I) (r:tie P Q M 2 i j):tie P Q M 1 i j:=
   ⟨lt_trans (by decide:1<2) r.1,lt_trans (by decide:1<2) r.2.1,dvd_trans (pow_dvd_pow _ (by decide:2≤3)) r.2.2⟩
 have cp' (i j:I)(ip:p' i=1)(r:tie P Q M 2 i j):p' j=1:=by
  obtain ⟨si,pi⟩:=(hpp i).mp ip
  exact (hpp j).mpr ⟨(step i j pi (low i j r)).symm.trans si,cp 2 i j pi r⟩
 let w0 (_:Bool):ℝ:=if wide then 5*η/8 else 3*η/5
 let w1 (d:Bool):ℝ:=if wide then (if d then 2*η/8 else 3*η/8) else if d then η/5 else 2*η/5
 let w2 (_:Bool):ℝ:=if wide then η/8 else η/5
 have c0:=weightedFee69 (tie P Q M 0) u (swap P Q M 0) (merge P Q M 0 pq) p pp (cp 0)
   (fun _=>false) (by intros;rfl) (by
    intro i j ip jp _
    have a:=pm i
    have b:=pm j
    refine ⟨by omega,by omega,?_⟩
    rw[zero_add,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,hx i ip,hx j jp]
    ring) w0 Finset.univ (fun _ _ _ _=>Finset.mem_univ _) {false} (fun _ _ _=>by simp)
 have c1:=weightedFee69 (tie P Q M 1) u (swap P Q M 1) (merge P Q M 1 pq) p pp (cp 1)
   s step (by
    intro i j ip jp eq
    have a:=pm i
    have b:=pm j
    exact ⟨by omega,by omega,(same i j ip jp).mp eq⟩)
   w1 Finset.univ (fun _ _ _ _=>Finset.mem_univ _) {false,true} (fun i _ _=>by cases s i<;>simp)
 have c2:=weightedFee69 (tie P Q M 2) u (swap P Q M 2) (merge P Q M 2 pq) p' pp' cp'
   z (by
    intro i j ip r
    obtain ⟨si,pi⟩:=(hpp i).mp ip
    obtain ⟨sj,pj⟩:=(hpp j).mp (cp' i j ip r)
    exact (split3 i j pi pj si sj).mpr r.2.2) (by
    intro i j ip jp eq
    obtain ⟨si,pi⟩:=(hpp i).mp ip
    obtain ⟨sj,pj⟩:=(hpp j).mp jp
    have a:=pm i
    have b:=pm j
    exact ⟨by omega,by omega,(split3 i j pi pj si sj).mp eq⟩)
   w2 Finset.univ (fun _ _ _ _=>Finset.mem_univ _) (if wide then {false,true} else {false}) (by
    intro i _ _
    cases h:wide
    ·simp[fixed h i]
    cases z i<;>simp)
 have join:(∑i,w0 false*u i*p i)+(∑i,w1 (s i)*u i*p i)+(∑i,w2 (z i)*u i*p' i)=η*(∑i,u i*p i):=by
  rw[←Finset.sum_add_distrib,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold w0 w1 w2 p'
  cases wide <;> cases s i<;>simp<;>ring
 have v:=initial69 P Q M pq u
 dsimp only [w0,w1,w2] at c0 c1 c2 join
 cases wide <;>norm_num at c0 c1 c2 join ⊢ <;>linarith only[v,c0,c1,c2,join]
theorem Fan69.restrict (sh:Fan69 wide P Q p) (r:I→Prop):
 Fan69 wide (fun i:Subtype r=>P i) (fun i=>Q i) (fun i=>p i):=by
 obtain ⟨s,z,fixed,ls,lz⟩:=sh
 exact ⟨fun i=>s i,fun i=>z i,(fun h i=>fixed h i),fun i j=>ls i j,fun i j=>lz i j⟩
end
local notation "ι" => emb L
variable {wide:Bool}
theorem fanMass70 {I:Type} [Fintype I] {D:I→I→ℝ} {p:I→ℕ} {r:I→ℝ} {A:ℝ}
 (dn:∀i j,0≤D i j) (pp:∀i,p i=0∨p i=1) (rn:∀i,0≤r i)
 (hb:∀i,p i=1→potential D r i≤A) (ap:0<A)
 (cov:∀η:ℝ,∀u:I→ℝ,0≤η^2*(5/8)+2*η*(∑i,u i*p i)+∑i,u i*(∑j,D i j*u j)):
 ∑i,r i*p i≤5/8*A:=by
 let w:=fun i=>r i*p i
 have nn (i:I):0≤w i:=mul_nonneg (rn _) (by positivity)
 have sm (i:I):w i≤r i:=by
  rcases pp i with h|h<;>simp[w,h,rn]
 have est:(∑i,w i*(∑j,D i j*w j))≤(∑i,w i)*A:=by
  rw[Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rcases pp i with h|h
  ·simp[w,h]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum
    (fun j _=>mul_le_mul_of_nonneg_left (sm j) (dn i j))).trans (hb i h)) (nn i)
 have id:(∑i,w i*p i)=∑i,w i:=by
  apply Finset.sum_congr rfl
  intro i _
  rcases pp i with h|h<;>simp[w,h]
 have b:=cov (-A) w
 rw[id] at b
 change ∑i,w i≤_
 apply le_of_mul_le_mul_left _ ap
 linarith only[b,est]
namespace Inputs
variable {I:Type} [Fintype I] {g B:L[X][X]} {d e:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w V c:ℕ}
theorem tangentPos69 [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,3*p i≤ M i) (sh:Fan69 wide P Q p) (bd:wide=true → ∀i,p i=1→a i≤3) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*(if wide then 5/8 else 3/5)+((c:ℝ)-6*η)*(if wide then 5/8*(3+(V:ℝ)/3) else (w:ℝ)+V/3)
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
 have cov0:=cover69 trial v.pq pm sh
 have cov:=cov0 η
 have pp (i:I):p i=0∨p i=1:=by
  rcases trial with z|⟨_,_,_,z⟩
  ·exact .inl (z _)
  rw[z];split <;>simp
 have db:∑i,l i*(p i:ℝ)≤(if wide then 5/8*(3+(V:ℝ)/3) else (w:ℝ)+V/3):=by
  cases wide
  ·exact trial.upper v m pos h rp vn ln lu
  rw[eq] at cov0
  apply fanMass70 (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
    (fun _ _=>(Point.paths m).nn _ _) pp ln _ (by positivity) cov0
  intro i hp
  exact (lv i).le.trans (add_le_add_left (by exact_mod_cast bd rfl i hp) _)
 rw[eq] at cov ⊢
 refine tangent54 (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv _ _ _ _ _ _ db ?_ le cov
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  rw[ks]
  push_cast
  exact le_of_eq (by ring)
 ·have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  linarith only[eq]
theorem tangent69 [Infinite L] (v:Inputs g B d e P Q a k M)
  (pm:∀i,3*p i≤ M i) (sh:Fan69 wide P Q p) (bd:wide=true → ∀i,p i=1→a i≤3) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*(if wide then 5/8 else 3/5)+((c:ℝ)-6*η)*(if wide then 5/8*(3+(V:ℝ)/3) else (w:ℝ)+V/3)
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
 exact (v.restrict r).tangentPos69 (fun i=>i.property) (fun i=>pm i) (sh.restrict r) (fun h i=>bd h i) (trial.restrict r)
  (fun i=>ks i) (fun h=>⟨(vert h).1,(vert h).2.restrict r⟩) η z le
theorem tangentFarPos69 [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,3*p i≤ M i) (sh:Fan69 wide P Q p) (bd:wide=true → ∀i,p i=1→a i≤3) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (gd:g.natDegree=d) (pr:g.map (evalRingHom 0)≠0) (low:(g.coeff d).eval 0=0)
  (top:(B.coeff e).eval 0=0) (qu:∀i,(Q i).eval 0≠0)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*(if wide then 5/8 else 3/5)+((c:ℝ)-6*η)*(if wide then 5/8*(3+(V:ℝ)/3) else (w:ℝ)+V/3)
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)-1+(V:ℝ)/3*e+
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
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y)-min 1 (m.val (h.α j).y))
  (add_nonneg h.nn vn) ex (v.saveFar60 m pos h r rp mr top qu)
  (by
   intro up
   by_cases vh:0< V
   ·exact v.chargeExtra m pos (vert vh).2 rp mr (vert vh).1
   have vv:V=0:=Nat.eq_zero_of_not_pos vh
   exact v.chargeVert m pos h rp mr (by simpa [vv] using up))
 have cov0:=cover69 trial v.pq pm sh
 have cov:=cov0 η
 have pp (i:I):p i=0∨p i=1:=by
  rcases trial with z|⟨_,_,_,z⟩
  ·exact .inl (z _)
  rw[z];split <;>simp
 have db:∑i,l i*(p i:ℝ)≤(if wide then 5/8*(3+(V:ℝ)/3) else (w:ℝ)+V/3):=by
  cases wide
  ·exact trial.upper v m pos h rp vn ln lu
  rw[eq] at cov0
  apply fanMass70 (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
    (fun _ _=>(Point.paths m).nn _ _) pp ln _ (by positivity) cov0
  intro i hp
  exact (lv i).le.trans (add_le_add_left (by exact_mod_cast bd rfl i hp) _)
 rw[eq] at cov ⊢
 refine tangent54 (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv _ _ _ _ _ _ db ?_ le cov
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  rw[ks]
  push_cast
  exact le_of_eq (by ring)
 ·have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  rw[Finset.sum_sub_distrib]
  linarith only[eq,topSum60 h gd pr low]
theorem tangentFar69 [Infinite L] (v:Inputs g B d e P Q a k M)
  (pm:∀i,3*p i≤ M i) (sh:Fan69 wide P Q p) (bd:wide=true → ∀i,p i=1→a i≤3) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (gd:g.natDegree=d) (pr:g.map (evalRingHom 0)≠0) (low:(g.coeff d).eval 0=0)
  (top:(B.coeff e).eval 0=0) (qu:∀i,(Q i).eval 0≠0)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*(if wide then 5/8 else 3/5)+((c:ℝ)-6*η)*(if wide then 5/8*(3+(V:ℝ)/3) else (w:ℝ)+V/3)
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)-1+(V:ℝ)/3*e+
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
 exact (v.restrict r).tangentFarPos69 (fun i=>i.property) (fun i=>pm i) (sh.restrict r) (fun h i=>bd h i) (trial.restrict r)
  (fun i=>ks i) (fun h=>⟨(vert h).1,(vert h).2.restrict r⟩) gd pr low top (fun i=>qu i) η z le
end Inputs
section
variable {I:Type} [Fintype I] [Infinite L] {h B:L[X][X]} {P Q:I→ L[X]} {a p:I→ℕ}
/-- The outside-root credit and the unmarked case share the same
three-level energy bound. -/
theorem lowPair69 (r:Repair h B 13 P Q a p 2 0 0 0)
 (sh:Fan69 wide P Q p) (bd:wide=true → ∀i,p i=1→a i≤3) (marked:∀i,p i=1→0<a i) (z:ℝ)
 (reward:ℝ) (paid:reward=0∨reward=1∧h.map (evalRingHom 0)≠0∧(h.coeff 4).eval 0=0∧
   (B.coeff 13).eval 0=0∧∀i,(Q i).eval 0≠0):
 6*z*∑i,(a i:ℝ)+6*z*(2147/1000)*∑i,(p i:ℝ)-
 ((resultant h B 4 13).rootMultiplicity 0:ℝ)-
 3*z^2*∑i,∑j,kernel P Q (capW a p 0 0) i j+reward≤4258/125:=by
 let M:=capW a p 0 0
 have cap (i:I):3*a i+0+0*p i≤M i:=by unfold M capW capV;omega
 have pp (i:I):p i=0∨p i=1:=by
  rcases r.trial with h|⟨_,_,_,e⟩
  ·exact .inl (h i)
  rw[e];split<;>simp
 have pm (i:I):3*p i≤M i:=by
  unfold M capW capV
  rcases pp i with q|q
  ·omega
  have := marked i q
  omega
 have data:Inputs h B 4 13 P Q a a M:=by
  have same:demand a p 0 0=a:=by funext i;simp[demand]
  simpa only [same,pow_zero,map_one,one_mul] using r.inputs cap
 rcases paid with r0|⟨r0,pr,low,top,qu⟩
 ·have v:=data.tangent69 pm sh bd r.trial (c:=0) (V:=0) (fun i=>by simp)
    (by omega) (2147/1000) z (by norm_num)
  cases wide <;>norm_num[M,r0] at v ⊢ <;>linarith only [v]
 ·have v:=data.tangentFar69 pm sh bd r.trial (c:=0) (V:=0) (fun i=>by simp)
    (by omega) r.hdeg pr low top qu (2147/1000) z (by norm_num)
  cases wide <;>norm_num[M,r0] at v ⊢ <;>linarith only [v]
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end

set_option linter.all false
set_option maxHeartbeats 1750000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD FifthJet Sections51 Sections51.Grove B6401KerDOrders B6407Prefix
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f:BiPoly L} {x:L} {a b c:L[X]}
private theorem fanRootAtFive69 {G T:BiPoly L} {j:ℕ} {Q R:L[X]} {v:E}
  (pr:T.map (evalRingHom 0)≠0) (td:T.natDegree≤5)
  (je:G=C (X^j)*T) (jl:j<5) (qn:Q.eval 0≠0)
  (ve:φ Q*v=φ R) (hv:high 5 (V(v) G)):
  R.eval 0/Q.eval 0∈(T.map (evalRingHom 0)).roots.toFinset:=by
 have dv:X^5∣X^j*form T 5 R Q:=by
  apply unpoly
  have eq:φ (X^j*form T 5 R Q)=φ Q^5*V(v) G:=by
   rw[map_mul,frmRat T 5 td (by intro z;apply qn;rw[z,eval_zero]) ve,je,map_mul]
   rw[show V(v) (C (X^j))=φ (X^j) from eval₂_C _ _]
   exact mul_left_comm _ _ _
  rw[eq]
  have a:=((high.basic Q).pow 5).mul hv
  simpa only [zero_mul,mul_zero,zero_add] using a
 have w: X^j*X∣X^j*form T 5 R Q:=by
  rw[←pow_succ];exact (pow_dvd_pow _ jl).trans dv
 have zm:=(mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp w
 rw[X_dvd_iff,coeff_zero_eq_eval_zero,←coe_evalRingHom,form_map,coe_evalRingHom,
    form_eval _ _ _ _ qn (natDegree_map_le.trans td)] at zm
 exact Multiset.mem_toFinset.mpr ((mem_roots pr).mpr ((mul_eq_zero.mp zm).resolve_left (pow_ne_zero _ qn)))
private theorem slopeDifference69 {z₀:L[X]} {w y:E}
 (src:h=C a*X^4+C b*X^2+C c) (yv:y=φ z₀+φ X^2*w) (hw:high 0 w):
 high 4 (V(y) h - φ (h.eval z₀)):=by
 have hw2:high 2 (φ X^2*w):=by simpa only [map_pow,Nat.add_zero] using (high.axis (K:=L) 2).mul hw
 have q4:=((high.basic a).mul (hw2.pow 4)).down (by decide:4≤0+2*4)
 have q2:=((high.basic b).mul (hw2.pow 2)).down (by decide:4≤0+2*2)
 rw [src,yv]
 simp only [map_add,map_mul,map_pow,coe_eval₂RingHom,eval₂_add,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,
  eval_add,eval_mul,eval_pow,eval_C,eval_X]
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
 convert q4.add q2 using 1
 ring

private def secondary69 (G:BiPoly L) (β:L) (H:L[X]):BiPoly L:=
 blow (G.comp (C (C β)+X)) + C (X*H)*X

include N in
private theorem secondHit69 {G:BiPoly L} {β:L} {w y:E}
 (src:h=C a*X^4+C b*X^2+C c)
 (jet:∀v y:E,y=φ (C x)+φ X*v→V(v) G=V(y) f+v*V(y) h)
 (hh:X^3∣h.eval (C x+X*C β))
 (yv:y=φ (C x+X*C β)+φ X^2*w) (hw:high 0 w) (slo:V(y) f=V(y) h*d.d1 y):
 high 5 (V(w) (secondary69 G β (h.eval (C x+X*C β)))):=by
 let z₀:=C x+X*C β
 let v:=φ (C β)+φ X*w
 have hx:high 1 (φ X):=by simpa only [pow_one] using (high.axis (K:=L) 1)
 have he:=slopeDifference69 src yv hw
 have hy:high 3 (V(y) h):=by
  simpa only [sub_add_cancel] using (he.down (by decide:3≤4)).add (hpoly hh)
 have h0:=regular12 N hw
 have py:y=φ (C x)+φ X*v:=by dsimp [v];rw[yv,map_add,map_mul];ring
 have dy:d.d1 y=φ (C β)+φ X^2*d.d1 w:=by
  rw[yv]
  simp only [map_add,map_mul, sq, d.m1,N.map1,hasseDeriv_one,derivative_C,derivative_X,
    map_zero,map_one,mul_zero,zero_mul,one_mul,zero_add,add_zero,mul_one,CharTwo.add_self_eq_zero]
 have B₀:=(high.axis (K:=L) 2).mul h0.1
 rw [map_pow,Nat.add_zero] at B₀
 have A:=high.mul hy B₀
 have B:=high.mul (hx.mul hw) he
 rw [Nat.add_zero,show (1:ℕ)+4=5 from rfl] at B
 rw [show (3:ℕ)+2=5 from rfl] at A
 have val:V(w) (secondary69 G β (h.eval z₀))=V(v) G+φ X*φ (h.eval z₀)*w:=by
  unfold v
  change eval₂ φ w ((G.comp (C (C β)+X)).comp (C X*X)+C (X*h.eval z₀)*X)=_
  simp only[coe_eval₂RingHom,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,eval₂_comp,map_mul]
 change high 5 (V(w) (secondary69 G β (h.eval z₀)))
 rw [val,jet v y py,slo,dy]
 unfold v
 have combine (m n t w z₁ z₂:E):m*(n+t^2*z₁)+(n+t*w)*m+t*z₂*w=m*(t^2*z₁)+t*w*(m-z₂):=by
  have neg (u:E) : -u=u:=neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero _)
  rw [sub_eq_add_neg,neg]
  linear_combination (CharTwo.add_self_eq_zero (m*n))
 rw [combine]
 exact A.add B
private theorem shiftNonzero69 {T:L[X]} {β γ:L} (tn:T≠0) (td:T.natDegree≤3)
 (hr:T.eval β=0) (hs:T.eval γ=0) (ne:γ≠β):
 (T.comp (C β+X)).coeff 1≠0 ∨ (T.comp (C β+X)).coeff 2≠0:=by
 by_contra! bad
 let P:=T.comp (C β+X)
 have d:P.natDegree≤3:=by
  rw[show P=T.comp (C β+X) from rfl,natDegree_comp]
  have e:(C β+X).natDegree≤1:=(natDegree_add_le _ _).trans (by simp)
  exact (Nat.mul_le_mul td e).trans le_rfl
 have p0:P.coeff 0=0:=by simp[P,coeff_zero_eq_eval_zero,eval_comp,hr]
 have mono:P=C (P.coeff 3)*X^3:=by
  ext n
  rw[coeff_C_mul,coeff_X_pow]
  by_cases l:n≤3
  ·interval_cases n<;>simp[p0,show P.coeff 1=0 from bad.1,show P.coeff 2=0 from bad.2]
  rw[coeff_eq_zero_of_natDegree_lt (by omega)]
  simp[show n≠3 by omega,show 3≠n by omega]
 have hs':P.eval (γ-β)=0:=by
  rw[show P=T.comp (C β+X) from rfl,eval_comp,eval_add,eval_C,eval_X,add_sub_cancel,hs]
 have zero:P.coeff 3=0:=by
  rw[mono,eval_mul,eval_C,eval_pow,eval_X] at hs'
  exact (mul_eq_zero.mp hs').resolve_right (pow_ne_zero _ (sub_ne_zero.mpr ne))
 have p:P=0:=by rw[mono,zero,map_zero,zero_mul]
 apply tn
 have t:=congrArg (fun S:L[X]=>S.comp (X-C β)) p
 simpa [P,comp_assoc,add_comp,C_comp,X_comp] using t

private theorem nextOrder69 {G T:BiPoly L} {j:ℕ} {β γ:L} {H:L[X]}
 (ge:G=C (X^j)*T) (jl:j<3) (gd:G.natDegree≤5)
 (tn:T.map (evalRingHom 0)≠0) (td:(T.map (evalRingHom 0)).natDegree≤3)
 (hr:(T.map (evalRingHom 0)).eval β=0) (hs:(T.map (evalRingHom 0)).eval γ=0)
 (ne:γ≠β) (hh:X^3∣H):
 ∃k:ℕ,∃U:BiPoly L,secondary69 G β H=C (X^k)*U∧k<5∧U.natDegree≤5∧
   U.map (evalRingHom 0)≠0∧(U.map (evalRingHom 0)).natDegree≤2:=by
 let R:=T.comp (C (C β)+X)
 let B:=secondary69 G β H
 have r: G.comp (C (C β)+X)=C (X^j)*R:=by rw[ge,mul_comp,C_comp]
 have sh:R.map (evalRingHom 0)=(T.map (evalRingHom 0)).comp (C β+X):=by
  simp only[R,map_comp,Polynomial.map_add,map_C,map_X,coe_evalRingHom,eval_C]
 have lb:(¬X^(j+3)∣B.coeff 1)∨(¬X^(j+3)∣B.coeff 2):=by
  have u:=shiftNonzero69 tn td hr hs ne
  rw[ne_eq,ne_eq,←sh,coeff_map,coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero,←coeff_zero_eq_eval_zero,
    ←X_dvd_iff,←X_dvd_iff] at u
  rcases u with u|u
  ·left
   intro dvd
   change X^(j+3)∣(secondary69 G β H).coeff 1 at dvd
   rw[secondary69,coeff_add,blow_coeff,r,coeff_C_mul,coeff_C_mul,coeff_X,if_pos rfl,mul_one,pow_one] at dvd
   have d:X^(j+2)∣X*H:=by
    rw[pow_succ',mul_dvd_mul_iff_left X_ne_zero]
    exact (pow_dvd_pow _ (show j+1≤3 by omega)).trans hh
   have g:=(dvd_add_left d).mp ((pow_dvd_pow X (show j+2≤j+3 by omega)).trans dvd)
   rw[←mul_assoc,←pow_succ',pow_succ X (j+1),mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at g
   exact u g
  ·right
   intro dvd
   change X^(j+3)∣(secondary69 G β H).coeff 2 at dvd
   rw[secondary69,coeff_add,blow_coeff,r,coeff_C_mul,coeff_C_mul,coeff_X,if_neg (by decide),mul_zero,add_zero,
    ←mul_assoc,←pow_add,Nat.add_comm 2 j,pow_succ X (j+2),mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at dvd
   exact u dvd
 have bn:B≠0:=by intro eq; simp[eq] at lb
 obtain ⟨k,U,fac,un⟩:=primitiveFactor bn
 have kl:k<j+3:=by
  by_contra! e
  have a(n:ℕ):X^(j+3)∣B.coeff n:=by rw[fac,coeff_C_mul];exact dvd_mul_of_dvd_left (pow_dvd_pow _ e) _
  exact lb.elim (fun q=>q (a 1)) (fun q=>q (a 2))
 have bd:B.natDegree≤5:=by
  unfold B secondary69 blow
  apply (natDegree_add_le _ _).trans
  refine max_le ?_ ((natDegree_C_mul_le _ _).trans (by simp))
  change ((G.comp (C (C β)+X)).comp (C X*X)).natDegree≤5
  rw[natDegree_comp,natDegree_comp,natDegree_C_mul X_ne_zero,natDegree_X,mul_one]
  exact (Nat.mul_le_mul gd ((natDegree_add_le _ _).trans (by simp : max (C (C β)).natDegree (X:BiPoly L).natDegree ≤ 1))).trans le_rfl
 rw[fac,natDegree_C_mul (pow_ne_zero _ X_ne_zero)] at bd
 refine ⟨k,U,fac,by omega,bd,un,?_⟩
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro i hi
 rw[coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero,←X_dvd_iff]
 apply (mul_dvd_mul_iff_left (pow_ne_zero k (X_ne_zero (R:=L)))).mp
 rw[←coeff_C_mul,←fac,←pow_succ]
 unfold B secondary69
 rw[coeff_add,blow_coeff,r,coeff_C_mul,coeff_C_mul,coeff_X,if_neg (by omega),mul_zero,add_zero,←mul_assoc,←pow_add]
 exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
private theorem fanTermLow66
  (src:h=C a*X^4+C b*X^2+C c)
  (cc:X^2∣h.eval (C x)) (small:¬(X∣b∧X^3∣h.eval (C x)))
  (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (fd:f.natDegree≤5) (hd:h.natDegree≤4):
  ∃G:BiPoly L,G.natDegree≤5∧(∃k,¬X^3∣G.coeff k) ∧
    (∀i:ℕ,3< i→X^3∣G.coeff i)∧
    G=(f.comp (C (C x)+X)).comp (C X*X)+X*(h.comp (C (C x)+X)).comp (C X*X)∧∀v y:E,y=φ (C x)+φ X*v→V(v) G=V(y) f+v*V(y) h:=by
 let R:=C (C x)+(X:BiPoly L)
 let F:=f.comp R
 let H:=h.comp R
 have hh:H=C a*X^4+C b*X^2+C (h.eval (C x)):=by
  unfold H R
  rw[src,add_comp,add_comp,mul_comp,mul_comp,pow_comp,pow_comp,X_comp,C_comp,C_comp,C_comp,
   show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  simp only[eval_add,eval_C,eval_mul,eval_pow,eval_X,map_add,map_mul,map_pow]
  ring
 have deg(g:BiPoly L):(blow (g.comp R)).natDegree≤g.natDegree:=by
  change ((g.comp R).comp (C X*X)).natDegree≤_
  have small:R.natDegree≤1:=(natDegree_add_le _ _).trans (by simp)
  rw[natDegree_comp,natDegree_C_mul X_ne_zero,natDegree_X,mul_one,natDegree_comp]
  exact (Nat.mul_le_mul_left _ small).trans_eq (mul_one _)
 refine ⟨blow F+X*blow H,(natDegree_add_le _ _).trans (max_le ((deg f).trans fd)
   (natDegree_mul_le.trans ?_)),?_,?_,rfl,?_⟩
 ·rw[natDegree_X];have h':(blow H).natDegree≤4:=(deg h).trans hd
  omega
 ·by_cases bb:X∣b
  ·refine ⟨1,?_⟩
   have hc:H.coeff 0=h.eval (C x):=by rw[hh];simp[coeff_C_mul,coeff_X_pow,coeff_C]
   have hef:F.coeff 1=(H.coeff 0).derivative:=fe
   rw[coeff_add,show (1:ℕ)=0+1 from rfl,coeff_X_mul,blow_coeff,blow_coeff,hef,hc,
    pow_zero,pow_one,one_mul]
   intro z
   apply small
   refine ⟨bb,?_⟩
   rw[X_pow_dvd_iff]
   intro k hk
   have a:=X_pow_dvd_iff.mp z k hk
   interval_cases k
   ·simpa using a
   ·exact X_pow_dvd_iff.mp cc _ (by decide)
   ·simpa [coeff_X_mul,coeff_derivative,CharTwo.add_self_eq_zero] using a
  refine ⟨3,?_⟩
  have hc:H.coeff 2=b:=by rw[hh];simp[coeff_C_mul,coeff_X_pow,coeff_C]
  rw[coeff_add,show (3:ℕ)=2+1 from rfl,coeff_X_mul,blow_coeff,blow_coeff,hc]
  intro z
  have d:=(dvd_add_right (dvd_mul_right _ _)).mp z
  rw[pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at d
  exact bb d
 ·intro i hi
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
  rw[coeff_add,coeff_X_mul,blow_coeff,blow_coeff]
  exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
 intro v y e
 change eval₂ φ v (F.comp (C X*X)+X*H.comp (C X*X))=_
 unfold F H R
 simp only[eval₂_comp,eval₂_mul,eval₂_add,eval₂_C,eval₂_X,←e,coe_eval₂RingHom]
private theorem fanRootLow66 {G T:BiPoly L} {j:ℕ} {Q R:L[X]} {v:E}
  (pr:T.map (evalRingHom 0)≠0) (td:T.natDegree≤5)
  (je:G=C (X^j)*T) (jl:j<3) (qn:Q.eval 0≠0)
  (ve:φ Q*v=φ R) (hv:high 3 (V(v) G)):
  R.eval 0/Q.eval 0∈(T.map (evalRingHom 0)).roots.toFinset:=by
 have dv:X^3∣X^j*form T 5 R Q:=by
  apply unpoly
  have eq:φ (X^j*form T 5 R Q)=φ Q^5*V(v) G:=by
   rw[map_mul,frmRat T 5 td (by intro z;apply qn;rw[z,eval_zero]) ve,je,map_mul]
   rw[show V(v) (C (X^j))=φ (X^j) from eval₂_C _ _]
   exact mul_left_comm _ _ _
  rw[eq]
  have a:=((high.basic Q).pow 5).mul hv
  simpa only [zero_mul,mul_zero,zero_add] using a
 have w: X^j*X∣X^j*form T 5 R Q:=by
  rw[←pow_succ];exact (pow_dvd_pow _ jl).trans dv
 have zm:=(mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp w
 rw[X_dvd_iff,coeff_zero_eq_eval_zero,←coe_evalRingHom,form_map,coe_evalRingHom,
    form_eval _ _ _ _ qn (natDegree_map_le.trans td)] at zm
 exact Multiset.mem_toFinset.mpr ((mem_roots pr).mpr ((mul_eq_zero.mp zm).resolve_left (pow_ne_zero _ qn)))
include N in
private theorem fanHighLow66 {v y:E}
  (src:h=C a*X^4+C b*X^2+C c) (cc:X^2∣h.eval (C x))
  (yv:y=φ (C x)+φ X*v) (hv:high 0 v) (slo:V(y) f=V(y) h*d.d1 y):
  high 3 (V(y) f+v*V(y) h):=by
 have hX:high 1 (φ X):=by simpa only [pow_one] using (high.axis (K:=L) 1)
 have he:high 2 (V(y) h):=by
  have hi:=high.mul hX hv
  rw[Nat.add_zero,←show y-φ (C x)=φ X*v by rw[yv,add_sub_cancel_left]] at hi
  apply high.chartOrder (P:=C x) (k:=1) _ hi
  have hb:OrdinaryOrder (h.comp (C (C x)+X)) 2:=by
   rw[src,add_comp,add_comp,mul_comp,mul_comp,pow_comp,pow_comp,X_comp,C_comp,C_comp,C_comp,
    show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
   intro i j ij
   have jl:j≤1:=by omega
   interval_cases j<;>simp[coeff_C_mul,coeff_X_pow,coeff_C]
   have e:=X_pow_dvd_iff.mp cc i (by omega)
   simpa [src,coeff_zero_eq_eval_zero] using e
   have cp (n:ℕ):((C (C x):BiPoly L)^n).coeff 1=0:=by rw[←map_pow,coeff_C];rfl
   rw[cp,cp];simp
  have r:=blow_divisible _ _ hb
  change C (X:L[X])^2∣(h.comp (C (C x)+X)).comp (C X*X) at r
  rw[comp_assoc,add_comp,C_comp,X_comp,←map_pow] at r
  rw[order,chartApply,pow_one]
  exact r
 have dy:d.d1 y=φ X*d.d1 v+v:=by
  rw[yv,map_add,d.m1,N.map1,N.map1,hasseDeriv_one,derivative_C,derivative_X,map_zero,map_one,one_mul,zero_add]
 rw[slo,dy,mul_add,add_assoc,mul_comm v,CharTwo.add_self_eq_zero,add_zero]
 have der:high 0 (d.d1 v):=(regular12 N hv).1
 have ra:=high.mul he (high.mul hX der)
 norm_num only [Nat.add_zero,show (2:ℕ)+1=3 from rfl] at ra
 exact ra
private theorem degreeDrop66 {L:Type} [Field L] {p:L[X]} (nz:p≠0)
  (deg:p.natDegree≤3) (v:L) (hv:v∈p.roots.toFinset) (dz:p.derivative.eval v=0):
  p.roots.toFinset.card≤2:=by
 have vr:IsRoot p v:=(mem_roots nz).mp (Multiset.mem_toFinset.mp hv)
 obtain ⟨q,hq⟩:=dvd_iff_isRoot.mpr vr
 have qn:q≠0:=by intro e;apply nz;rw[hq,e,mul_zero]
 have qv:q.eval v=0:=by
  rw[hq,derivative_mul,derivative_sub,derivative_X,derivative_C] at dz
  simpa using dz
 have sub:p.roots.toFinset⊆q.roots.toFinset:=by
  intro z zh
  have ze:=((mem_roots nz).mp (Multiset.mem_toFinset.mp zh))
  change p.eval z=0 at ze
  rw[hq,eval_mul,eval_sub,eval_X,eval_C,mul_eq_zero,sub_eq_zero] at ze
  exact Multiset.mem_toFinset.mpr ((mem_roots qn).mpr (ze.elim (fun t=>t.symm ▸ qv) id))
 have qd:q.natDegree≤2:=by
  rw[hq,natDegree_mul (X_sub_C_ne_zero _) qn,natDegree_X_sub_C] at deg
  omega
 exact (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans qd))

private theorem derivativeHigh66 {v y:E}
 (src:h=C a*X^4+C b*X^2+C c) (cc:X^2∣h.eval (C x))
 (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
 (yv:y=φ (C x)+φ X*v) (hv:high 0 v)
 (he:high 3 (V(y) h)):
 high 3 (V(v) (derivative ((f.comp (C (C x)+X)).comp (C X*X)+
    X*(h.comp (C (C x)+X)).comp (C X*X)))):=by
 have hX:high 1 (φ X):=by simpa only [pow_one] using (high.axis (K:=L) 1)
 have hy:h.derivative=0:=by
  rw[src,derivative_add,derivative_add,derivative_mul,derivative_mul,derivative_C,derivative_C,
    derivative_C,show (4:ℕ)=2*2 from rfl,pow_mul]
  have dy(p:BiPoly L):derivative (p^2)=0:=by rw[pow_two,derivative_mul,mul_comm p,CharTwo.add_self_eq_zero]
  simp only[dy,mul_zero,zero_mul,add_zero]
 have fh:high 2 (V(y) f.derivative):=by
  have hi:=high.mul hX hv
  rw[Nat.add_zero,←show y-φ (C x)=φ X*v by rw[yv,add_sub_cancel_left]] at hi
  apply high.chartOrder (P:=C x) (k:=1) _ hi
  have hb:OrdinaryOrder (f.derivative.comp (C (C x)+X)) 2:=by
   have co:(h.comp (C (C x)+X)).coeff 0=h.eval (C x):=by
    rw[coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero]
   have eq:derivative (f.comp (C (C x)+X))=f.derivative.comp (C (C x)+X):=by
    rw[derivative_comp,derivative_add,derivative_C,derivative_X,zero_add,one_mul]
   rw[←eq]
   intro i j ij
   rcases show j=0∨j=1 by omega with rfl|rfl
   ·rw[coeff_derivative,show (0:ℕ)+1=1 by decide,fe,co]
    norm_num
    rw[coeff_derivative]
    rcases show i=0∨i=1 by omega with rfl|rfl
    ·rw[X_pow_dvd_iff.mp cc 1 (by decide),zero_mul]
    ·norm_num;right;rw[← one_add_one_eq_two];exact CharTwo.add_self_eq_zero _
   ·rw[coeff_derivative]
    norm_num;right;rw[← one_add_one_eq_two];exact CharTwo.add_self_eq_zero _
  have r:=blow_divisible _ _ hb
  change C (X:L[X])^2∣(f.derivative.comp (C (C x)+X)).comp (C X*X) at r
  rw[comp_assoc,add_comp,C_comp,X_comp,←map_pow] at r
  rw[order,chartApply,pow_one]
  exact r
 have hs:high 3 (φ X*V(y) f.derivative+V(y) h):=(hX.mul fh).add he
 simpa only [derivative_add,derivative_mul,derivative_comp,derivative_C,derivative_X,hy,
   zero_mul,one_mul,zero_add,add_zero,mul_zero,zero_comp,comp_zero,coe_eval₂RingHom,
   eval₂_add,eval₂_mul,eval₂_C,eval₂_X,eval₂_one,mul_one,eval₂_comp,yv] using hs

private theorem palette69 {F:Type} [DecidableEq F] (S:Finset F) (h:S.card≤2) {β:F} (hb:β∈S):
 ∀u∈S,∀v∈S,(decide (u=β)=decide (v=β) ↔ u=v):=by
 intro u hu v hv
 constructor
 ·intro e
  by_cases b:u=β
  ·subst u
   simpa [eq_comm] using e
  have c:v≠β:=by intro h;subst v;simp[b] at e
  have small:(S.erase β).card≤1:=by have:=Finset.card_erase_add_one hb;omega
  exact (Finset.card_le_one_iff.mp small) (Finset.mem_erase.mpr ⟨b,hu⟩) (Finset.mem_erase.mpr ⟨c,hv⟩)
 ·intro e;rw[e]

private theorem shiftDvd69 {A B R S Q W:L[X]} (u v:L)
 (h:A=C u*Q+X*R) (e:B=C u*W+X*S) (n:ℕ):
 (X^(n+1)∣A*W-Q*B) ↔ X^n∣R*W-Q*S:=by
 rw[h,e,show (C u*Q+X*R)*W-Q*(C u*W+X*S)=X*(R*W-Q*S) by ring,
   pow_succ',mul_dvd_mul_iff_left X_ne_zero]

private theorem fieldEq69 {R S Q W:L[X]} (q:Q.eval 0≠0) (w:W.eval 0≠0):
 R.eval 0/Q.eval 0=S.eval 0/W.eval 0 ↔ X^1∣R*W-Q*S:=by
 rw[div_eq_div_iff q w,pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,
    eval_sub,eval_mul,eval_mul,sub_eq_zero,mul_comm (Q.eval 0)]
private theorem unique70 {L:Type} [Field L] {p:L[X]} (nz:p≠0)
  (deg:p.natDegree≤2) (v:L) (hv:v∈p.roots.toFinset) (dz:p.derivative.eval v=0):
  p.roots.toFinset.card≤1:=by
 have vr:IsRoot p v:=(mem_roots nz).mp (Multiset.mem_toFinset.mp hv)
 obtain ⟨q,hq⟩:=dvd_iff_isRoot.mpr vr
 have qn:q≠0:=by intro e;apply nz;rw[hq,e,mul_zero]
 have qv:q.eval v=0:=by
  rw[hq,derivative_mul,derivative_sub,derivative_X,derivative_C] at dz
  simpa using dz
 have sub:p.roots.toFinset⊆q.roots.toFinset:=by
  intro z zh
  have ze:=((mem_roots nz).mp (Multiset.mem_toFinset.mp zh))
  change p.eval z=0 at ze
  rw[hq,eval_mul,eval_sub,eval_X,eval_C,mul_eq_zero,sub_eq_zero] at ze
  exact Multiset.mem_toFinset.mpr ((mem_roots qn).mpr (ze.elim (fun t=>t.symm ▸ qv) id))
 have qd:q.natDegree≤1:=by
  rw[hq,natDegree_mul (X_sub_C_ne_zero _) qn,natDegree_X_sub_C] at deg
  omega
 exact (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans qd))

private theorem vanishing70 {β:L}
 (src:h=C a*X^4+C b*X^2+C c)
  (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (fe3:(f.comp (C (C x)+X)).coeff 3=((h.comp (C (C x)+X)).coeff 2).derivative)
 (fd:f.natDegree≤5) (hh4:X^4∣h.eval (C x+X*C β)):
 X^5∣(secondary69 ((f.comp (C (C x)+X)).comp (C X*X)+X*(h.comp (C (C x)+X)).comp (C X*X)) β (h.eval (C x+X*C β))).coeff 1:=by
 let R:=C (C x)+(X:BiPoly L)
 let F:=f.comp R
 let H:=h.comp R
 have hh:H=C a*X^4+C b*X^2+C (h.eval (C x)):=by
  unfold H R
  rw[src,add_comp,add_comp,mul_comp,mul_comp,pow_comp,pow_comp,X_comp,C_comp,C_comp,C_comp,
   show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  simp only[eval_add,eval_C,eval_mul,eval_pow,eval_X,map_add,map_mul,map_pow]
  ring

 have fdeg:F.natDegree≤5:=by
  unfold F
  rw[natDegree_comp]
  have small:R.natDegree≤1:=(natDegree_add_le _ _).trans (by simp)
  exact (Nat.mul_le_mul fd small).trans le_rfl
 have hc:H.coeff 0=h.eval (C x):=by rw[hh];simp[coeff_C_mul,coeff_X_pow,coeff_C]
 have hb:H.coeff 2=b:=by rw[hh];simp[coeff_C_mul,coeff_X_pow,coeff_C]
 have f1:F.coeff 1=(H.coeff 0).derivative:=fe
 have f3:F.coeff 3=(H.coeff 2).derivative:=fe3
 rw[hc] at f1
 rw[hb] at f3
 have two:(2:L[X])=0:=by rw[←one_add_one_eq_two];exact CharTwo.add_self_eq_zero _
 have three:(3:L[X])=1:=by rw[show (3:L[X])=2+1 by norm_num,two,zero_add]
 have four:(4:L[X])=0:=by rw[show (4:L[X])=2+2 by norm_num,two,add_zero]
 have five:(5:L[X])=1:=by rw[show (5:L[X])=4+1 by norm_num,four,zero_add]
 have df:F.derivative=C (F.coeff 5)*X^4+C b.derivative*X^2+C (h.eval (C x)).derivative:=by
  apply Polynomial.ext;intro i
  rw[coeff_derivative]
  by_cases e:i≤4
  ·interval_cases i <;>norm_num [coeff_C_mul,coeff_X_pow,coeff_C,f1,f3] <;>simp [two,three,four,five]
  rw[coeff_eq_zero_of_natDegree_lt (by omega)]
  simp[coeff_C_mul,coeff_X_pow,coeff_C,show i≠4 by omega,show i≠2 by omega,show i≠0 by omega,
   show 4≠i by omega,show 2≠i by omega,show 0≠i by omega]
 have dy {A:Type} [CommRing A] [CharP A 2] (p:A[X]):derivative (p^2)=0:=by
  rw[pow_two,derivative_mul,mul_comm p,CharTwo.add_self_eq_zero]
 have dh:H.derivative=0:=by
  rw[hh,derivative_add,derivative_add,derivative_mul,derivative_mul,derivative_C,derivative_C,
    derivative_C,show (4:ℕ)=2*2 from rfl,pow_mul]
  simp only[dy,mul_zero,zero_mul,add_zero]
 have he:H.eval (X*C β)=h.eval (C x+X*C β):=by rw[show H=h.comp (C (C x)+X) from rfl,eval_comp,eval_add,eval_C,eval_X]
 have dvd:X^3∣derivative (H.eval (X*C β)):=by
  rw[he]
  obtain ⟨W,e⟩:=hh4
  rw[e,derivative_mul,show (4:ℕ)=2*2 from rfl,pow_mul,dy,zero_mul,zero_add,←pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide)) _
 have dvd':X^3∣F.derivative.eval (X*C β):=by
  rw[hh] at dvd
  simp only[eval_add,eval_mul,eval_pow,eval_X,eval_C,derivative_add,derivative_mul,
    show (4:ℕ)=2*2 from rfl,pow_mul,dy,mul_zero,add_zero] at dvd
  rw[df]
  simp only[eval_add,eval_mul,eval_pow,eval_X,eval_C,show (4:ℕ)=2*2 from rfl,pow_mul]
  rw[add_assoc] at dvd ⊢
  have hi (v:L[X]):X^3∣v*((X*C β)^2)^2:=by
   rw[←pow_mul,mul_pow]
   exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide)) _) _
  exact dvd_add (hi _) ((dvd_add_right (hi _)).mp dvd)
 let G:=F.comp (C X*X)+X*H.comp (C X*X)
 change X^5∣(secondary69 G β (h.eval (C x+X*C β))).coeff 1
 have dl:(G.comp (C (C β)+X)).coeff 1=G.derivative.eval (C β):=by
  have e:=coeff_derivative (G.comp (C (C β)+X)) 0
  rw[coeff_zero_eq_eval_zero,derivative_comp,derivative_add,derivative_C,derivative_X,zero_add,one_mul,
   eval_comp,eval_add,eval_C,eval_X,add_zero] at e
  simpa using e.symm
 rw[secondary69,coeff_add,blow_coeff,coeff_C_mul,coeff_X,if_pos rfl,mul_one,pow_one,dl]
 have dg:G.derivative.eval (C β)=X*F.derivative.eval (X*C β)+h.eval (C x+X*C β):=by
  simp only[G,derivative_add,derivative_mul,derivative_comp,derivative_C,derivative_X,dh,
    zero_mul,one_mul,zero_add,add_zero,mul_zero,zero_comp,eval_add,eval_mul,eval_comp,eval_C,eval_X,eval_one,mul_one,he]
 rw[dg,mul_add,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 obtain ⟨W,e⟩:=dvd'
 exact ⟨W,by rw[e];ring⟩
include N in
theorem slopePair69 {wide:Bool} {I:Type} {P Q:I→ L[X]} {p:I→ℕ} {y:I→ E}
  (src:h=C a*X^4+C b*X^2+C c) (cc:X^2∣h.eval (C x))
  (small:¬(X∣b∧X^3∣h.eval (C x)))
  (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (fe3:(f.comp (C (C x)+X)).coeff 3=((h.comp (C (C x)+X)).coeff 2).derivative)
  (fd:f.natDegree≤5) (hd:h.natDegree≤4)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
  (tall:∃i,p i=1∧high (if wide then 3 else 4) (V(y i) h)):
  Fan69 wide P Q p:=by
 obtain ⟨G,gd,⟨k,gg⟩,ge⟩:=fanTermLow66 src cc small fe fd hd
 have gn:G≠0:=fun z=>gg (by rw[z,coeff_zero];exact dvd_zero _)
 obtain ⟨j,T,fac,tn⟩:=primitiveFactor gn
 have td:T.natDegree≤5:=by rw[fac,natDegree_C_mul (pow_ne_zero _ X_ne_zero)] at gd;exact gd
 have jl:j<3:=by
  by_contra! bad
  apply gg
  rw[fac,coeff_C_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ bad) _
 have dec (i:I):∃R:L[X],p i=1→(Q i).eval 0≠0∧P i=C x*Q i+X*R:=by
  by_cases ip:p i=1
  case neg=>exact ⟨0,fun u=>False.elim (ip u)⟩
  have e:(P i).eval 0=x*(Q i).eval 0:=by by_contra ne;simp[hit,ne] at ip
  have qn:(Q i).eval 0≠0:=by
   rcases pq i with o|o
   ·exact right_ne_zero_of_mul (e ▸ o)
   exact o
  have dv:X∣P i-C x*Q i:=by rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_C,e,sub_self]
  obtain ⟨R,eq⟩:=dv
  exact ⟨R,fun _=>⟨qn,by rw[←eq];ring⟩⟩
 choose R de using dec
 have deg:(T.map (evalRingHom 0)).natDegree≤3:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw[coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero,←X_dvd_iff]
  apply (mul_dvd_mul_iff_left (pow_ne_zero j (X_ne_zero (R:=L)))).mp
  rw[←coeff_C_mul,←fac,←pow_succ]
  -- All high powers of the slope carry at least three factors of X.
  exact dvd_trans (pow_dvd_pow X (show j+1≤3 by omega)) (ge.1 i hi)
 have root (i:I) (ip:p i=1):
   (R i).eval 0/(Q i).eval 0∈(T.map (evalRingHom 0)).roots.toFinset:=by
  obtain ⟨qn,e⟩:=de i ip
  have n:φ (Q i)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr
    (by intro z;apply qn;rw[z,eval_zero])
  let v:=φ (R i)/φ (Q i)
  have ve:φ (Q i)*v=φ (R i):=mul_div_cancel₀ _ n
  have hv:high 0 v:=divreg qn (by rw[ve];exact high.basic _)
  have yv:y i=φ (C x)+φ X*v:=by
   apply mul_left_cancel₀ n
   rw[ye,e,map_add,map_mul,map_mul,mul_add,←ve]
   ring
  apply fanRootLow66 tn td fac jl qn ve
  rw[ge.2.2 v _ yv]
  exact fanHighLow66 N src cc yv hv (slo i)
 obtain ⟨i,ip,he0⟩:=tall
 have he:high 3 (V(y i) h):=he0.down (by split<;>decide)
 have der:(derivative (T.map (evalRingHom 0))).eval ((R i).eval 0/(Q i).eval 0)=0:=by
  rw[derivative_map]
  by_cases nz:T.derivative.map (evalRingHom 0)=0
  ·rw[nz,eval_zero]
  obtain ⟨qn,e⟩:=de i ip
  have n:φ (Q i)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr
    (by intro z;apply qn;rw[z,eval_zero])
  let v:=φ (R i)/φ (Q i)
  have ve:φ (Q i)*v=φ (R i):=mul_div_cancel₀ _ n
  have hv:high 0 v:=divreg qn (by rw[ve];exact high.basic _)
  have yv:y i=φ (C x)+φ X*v:=by
   apply mul_left_cancel₀ n
   rw[ye,e,map_add,map_mul,map_mul,mul_add,←ve]
   ring
  have jt:T.derivative.natDegree≤5:=(natDegree_derivative_le T).trans (by omega)
  have je:G.derivative=C (X^j)*T.derivative:=by
   rw[fac,derivative_mul,derivative_C,zero_mul,zero_add]
  have hg:high 3 (V(v) G.derivative):=by
   rw[ge.2.1]
   exact derivativeHigh66 src cc fe yv hv he
  exact (mem_roots nz).mp (Multiset.mem_toFinset.mp (fanRootLow66 nz jt je jl qn ve hg))
 let β:=(R i).eval 0/(Q i).eval 0
 let slope (k:I):L:=(R k).eval 0/(Q k).eval 0
 have eqs(k l:I)(kp:p k=1)(lp:p l=1):
   slope k=slope l ↔ X^2∣P k*Q l-Q k*P l:=by
  obtain ⟨kn,ke⟩:=de k kp
  obtain ⟨ln,le⟩:=de l lp
  rw [shiftDvd69 x x ke le 1]
  exact fieldEq69 kn ln
 by_cases first:∀k,p k=1→slope k=β
 ·refine ⟨fun _=>false,fun _=>false,fun _ _=>rfl,?_,?_⟩
  ·intro k l kp lp
   rw[←eqs k l kp lp,first k kp,first l lp]
   simp
  ·intro k l kp lp z;contradiction
 push Not at first
 obtain ⟨j₀,jp,neq⟩:=first
 have size:=(degreeDrop66 tn deg _ (root i ip) der)
 let sh (k:I):Bool:=decide (slope k=β)
 have two (k l:I) (kp:p k=1) (lp:p l=1):
     sh k=sh l ↔ X^2∣P k*Q l-Q k*P l:=
   (palette69 _ size (root i ip) _ (root k kp) _ (root l lp)).trans (eqs k l kp lp)
 have next (k:I):∃S:L[X],p k=1→sh k=true→R k=C β*Q k+X*S:=by
  by_cases hit:p k=1 ∧ sh k=true
  case neg=>exact ⟨0,fun h s=>False.elim (hit ⟨h,s⟩)⟩
  have sk:slope k=β:=of_decide_eq_true hit.2
  have eq:=(div_eq_iff (de k hit.1).1).mp sk
  have dv:X∣R k-C β*Q k:=by
   rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_C,eq,sub_self]
  obtain ⟨S,eq⟩:=dv
  exact ⟨S,fun _ _=>by rw[←eq];ring⟩
 choose S se using next
 let w(k:I):E:=φ (S k)/φ (Q k)
 have vw(k:I)(kp:p k=1)(kk:sh k=true):
    φ (Q k)*w k=φ (S k)∧high 0 (w k)∧y k=φ (C x+X*C β)+φ X^2*w k:=by
  obtain ⟨qn,qe⟩:=de k kp
  have n:φ (Q k)≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr
    (by intro z;apply qn;rw[z,eval_zero])
  have ve:φ (Q k)*w k=φ (S k):=mul_div_cancel₀ _ n
  refine ⟨ve,divreg qn (by rw[ve];exact high.basic _),?_⟩
  apply mul_left_cancel₀ n
  rw[ye,qe,se k kp kk]
  simp only[map_add,map_mul,←ve]
  ring
 have hitβ:sh i=true:=by exact decide_eq_true (show slope i=β from rfl)
 obtain ⟨_,hw,yv⟩:=vw i ip hitβ
 have hh:X^3∣h.eval (C x+X*C β):=by
  have q:=high.sub he ((slopeDifference69 src yv hw).down (by decide:3≤4))
  apply unpoly
  rwa [sub_sub_cancel] at q
 have r₀(k:I)(kp:p k=1):(T.map (evalRingHom 0)).eval (slope k)=0:=
   (mem_roots tn).mp (Multiset.mem_toFinset.mp (root k kp))
 obtain ⟨u,U,uf,ul,ud,un,du⟩:=nextOrder69 fac jl gd tn deg (r₀ i ip) (r₀ j₀ jp) neq hh
 let Zs:=(U.map (evalRingHom 0)).roots.toFinset
 let v₂(k:I):L:=(S k).eval 0/(Q k).eval 0
 have count:Zs.card≤2:=(Multiset.toFinset_card_le _).trans ((card_roots' _).trans du)
 have claim(k:I)(kp:p k=1)(kk:sh k=true):v₂ k∈Zs:=by
  obtain ⟨ve,hw,yv⟩:=vw k kp kk
  exact fanRootAtFive69 un ud uf ul (de k kp).1 ve (secondHit69 N src ge.2.2 hh yv hw (slo k))
 have smallz (w0:wide=false):Zs.card≤1:=by
  have hh4:X^4∣h.eval (C x+X*C β):=by
   have h4:high 4 (V(y i) h):=by simpa [w0] using he0
   have q:=high.sub h4 (slopeDifference69 src yv hw)
   apply unpoly
   rwa [sub_sub_cancel] at q
  have dvd:X^5∣(secondary69 G β (h.eval (C x+X*C β))).coeff 1:=by
   rw[ge.2.1];exact vanishing70 src fe fe3 fd hh4
  have co:(U.map (evalRingHom 0)).coeff 1=0:=by
   rw[coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero,←X_dvd_iff]
   apply (mul_dvd_mul_iff_left (pow_ne_zero u (X_ne_zero (R:=L)))).mp
   rw[←coeff_C_mul,←uf,←pow_succ]
   exact (pow_dvd_pow X ul).trans dvd
  apply unique70 un du (v₂ i) (claim i ip hitβ)
  have e:(U.map (evalRingHom 0)).derivative=0:=by
   ext k
   rw[coeff_zero,coeff_derivative]
   by_cases q:k≤1
   ·interval_cases k<;>norm_num[co]
    right;rw[←one_add_one_eq_two];exact CharTwo.add_self_eq_zero _
   rw[coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
  rw[e,eval_zero]
 refine ⟨sh,fun k=>if wide then decide (v₂ k=v₂ i) else false,fun h _=>by simp[h],two,?_⟩
 intro k l kp lp ks ls
 rw[shiftDvd69 x x (de k kp).2 (de l lp).2 2,shiftDvd69 β β (se k kp ks) (se l lp ls) 1]
 cases w0:wide
 ·simp only [Bool.false_eq_true, if_false, true_iff]
  exact (fieldEq69 (de k kp).1 (de l lp).1).mp (Finset.card_le_one_iff.mp (smallz w0) (claim k kp ks) (claim l lp ls))
 simp only[if_true]
 exact (palette69 _ count (claim i ip hitβ) _ (claim k kp ks) _ (claim l lp ls)).trans
   (fieldEq69 (de k kp).1 (de l lp).1)
include N in
theorem pairQuote69 {I:Type} [Fintype I] [Infinite L] {B:L[X][X]} {P Q:I→ L[X]} {m p:I→ℕ} {y:I→ E}
  (r:Repair h B 13 P Q m p 2 0 0 0)
  (src:h=C a*X^4+C b*X^2+C c) (cc:X^2∣h.eval (C x))
  (small:¬(X∣b∧X^3∣h.eval (C x)))
  (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (fe3:(f.comp (C (C x)+X)).coeff 3=((h.comp (C (C x)+X)).coeff 2).derivative)
  (fd:f.natDegree≤5) (hd:h.natDegree≤4)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
  (tall:∃i,p i=1∧high 3 (V(y i) h))
 (taller:∀i,p i=1→4≤m i→high 4 (V(y i) h))
 (z:ℝ)
 (reward:ℝ) (paid:reward=0∨reward=1∧h.map (evalRingHom 0)≠0∧(h.coeff 4).eval 0=0∧
   (B.coeff 13).eval 0=0∧∀i,(Q i).eval 0≠0):
 6*z*∑i,(m i:ℝ)+6*z*(2147/1000)*∑i,(p i:ℝ)-
 ((resultant h B 4 13).rootMultiplicity 0:ℝ)-
 3*z^2*∑i,∑j,kernel P Q (capW m p 0 0) i j+reward≤4258/125:=by
 have marked (i:I) (ip:p i=1):0<m i:=by
  have hit':(P i).eval 0=x*(Q i).eval 0:=by by_contra ne;simp[hit,ne] at ip
  have qn:(Q i).eval 0≠0:=by
   rcases pq i with t|t
   ·exact right_ne_zero_of_mul (hit' ▸ t)
   exact t
  rw[r.eq]
  apply (rootMultiplicity_pos (r.fn i)).mpr
  change (form h 4 (P i) (Q i)).eval 0=0
  have v:X∣h.eval (C x):=(dvd_pow_self _ (by decide:2≠0)).trans cc
  rw[X_dvd_iff,coeff_zero_eq_eval_zero] at v
  rw[←coe_evalRingHom,form_map,coe_evalRingHom,form_eval _ _ _ _ qn (natDegree_map_le.trans hd),
    hit',mul_div_cancel_right₀ _ qn]
  have eq:(h.map (evalRingHom 0)).eval x=0:=by simpa [src] using v
  rw[eq,mul_zero]
 by_cases bd:∀i,p i=1→m i≤3
 ·exact lowPair69 r (slopePair69 (wide:=true) N src cc small fe fe3 fd hd pq ye slo hit tall) (fun _=>bd) marked z reward paid
 push Not at bd
 obtain ⟨i,ip,lb⟩:=bd
 exact lowPair69 r (slopePair69 (wide:=false) N src cc small fe fe3 fd hd pq ye slo hit ⟨i,ip,taller i ip lb⟩) (by simp) marked z reward paid
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end

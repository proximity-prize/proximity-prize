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
  (c:I→ℝ):fee (tie P Q M 0) c Finset.univ+fee (tie P Q M 1) c Finset.univ+fee (tie P Q M 2) c Finset.univ+fee (tie P Q M 3) c Finset.univ ≤
   ∑i,c i*(∑j,kernel P Q M i j*c j):=by
 let b:=4+∑i,M i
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
 have h:(∑n∈({0,1,2,3}:Finset ℕ),f n) ≤ ∑n∈Finset.range b,f n:=by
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
 simp only [add_assoc]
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
def Fan69 (b deep:Bool) (P Q:I→ L[X]) (p a:I→ℕ) : Prop :=
 ∃ s z:I→Bool, (b=false → ∀i,z i=false) ∧
  (∀ i j,p i=1→p j=1→(s i=s j ↔ X^2∣P i*Q j-Q i*P j)) ∧
  (∀ i j,p i=1→p j=1→s i=true→s j=true→(z i=z j ↔ X^3∣P i*Q j-Q i*P j)) ∧
  (deep=true→∀i j,p i=1→p j=1→s i=true→s j=true→X^4∣P i*Q j-Q i*P j) ∧
  (b=false→deep=false→∀i,p i=1→a i≤(if s i then 4 else 2))
variable {wide deep:Bool}
private theorem kernelFloor71 {p:ℕ} {i j:I} (hd:X^p∣P i*Q j-Q i*P j) (im:p≤M i) (jm:p≤M j):
 (p:ℝ)≤kernel P Q M i j:=by
 unfold kernel
 split
 ·exact_mod_cast le_min im jm
 rename_i hn
 exact_mod_cast le_min (le_min im jm) ((le_rootMultiplicity_iff hn).mpr (by simpa using hd))
private theorem middle71 {a:I→ℕ} (sh:Fan69 false false P Q p a) (pm:∀i,4*p i≤ M i)
 (pp:∀i,p i=0∨p i=1) (l:I→ℝ) (ln:∀i,0≤l i) (V:ℕ)
 (bd:∀i,p i=1→ potential (kernel P Q M) l i ≤(a i:ℝ)+V/3)
 (root:∀i j,p i=1→p j=1→X∣P i*Q j-Q i*P j):
 ∑i,l i*(p i:ℝ)≤8/5+(V:ℝ)/3:=by
 obtain ⟨s,z,fixed,ls,lz,_,bounds⟩:=sh
 let f(i:I):ℝ:=if p i=1 ∧ s i=true then l i else 0
 let g(i:I):ℝ:=if p i=1 ∧ s i=false then l i else 0
 let A:=∑i,f i
 let B:=∑i,g i
 have eq:∑i,l i*(p i:ℝ)=A+B:=by
  unfold A B
  rw[←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _=>by rcases pp i with h|h <;>cases e:s i<;>simp[f,g,h,e])
 have An:0≤A:=Finset.sum_nonneg (fun i _=>by unfold f;split;exact ln i;exact le_rfl)
 have Bn:0≤B:=Finset.sum_nonneg (fun i _=>by unfold g;split;exact ln i;exact le_rfl)
 have v0:0≤(V:ℝ):=by positivity
 have pay(i:I)(ip:p i=1):
   (if s i then 3*A+B else A+2*B)≤(if s i then (4:ℝ) else 2)+(V:ℝ)/3:=by
  apply le_trans _ ((bd i ip).trans (add_le_add_left (by
   have h:=bounds rfl rfl i ip
   cases e:s i <;>simp[e] at h ⊢<;>exact_mod_cast h) _))
  let u:ℝ:=if s i then 3 else 1
  let v:ℝ:=if s i then 1 else 2
  rw[show (if s i then 3*A+B else A+2*B)=u*A+v*B by cases e:s i<;>simp[u,v,e]]
  unfold A B potential
  rw[Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have nn:0≤kernel P Q M i j:=by unfold kernel;split<;>positivity
  rcases pp j with jp|jp
  ·simp only[f,g,jp,zero_ne_one,false_and,if_false,mul_zero,add_zero]
   exact mul_nonneg nn (ln _)
  have im:4≤M i:=by have:=pm i;omega
  have jm:4≤M j:=by have:=pm j;omega
  have lo:(1:ℝ)≤kernel P Q M i j:=by
   exact_mod_cast kernelFloor71 (M:=M) (p:=1) (by simpa using root i j ip jp) (by omega) (by omega)
  cases si:s i <;>cases sj:s j <;>simp only[f,g,u,v,si,sj,jp,↓reduceIte,true_and,Bool.false_eq_true,
    Bool.true_eq_false,ite_true,ite_false,mul_zero,add_zero,zero_add]
  ·apply mul_le_mul_of_nonneg_right _ (ln _)
   exact_mod_cast kernelFloor71 ((ls i j ip jp).mp (si.trans sj.symm)) (by omega) (by omega)
  ·exact mul_le_mul_of_nonneg_right lo (ln _)
  ·exact mul_le_mul_of_nonneg_right lo (ln _)
  apply mul_le_mul_of_nonneg_right _ (ln _)
  exact_mod_cast kernelFloor71 ((lz i j ip jp si sj).mp ((fixed rfl i).trans (fixed rfl j).symm)) (by omega) (by omega)
 have pA:A=0∨3*A+B≤4+(V:ℝ)/3:=by
  by_cases ex:∃i,p i=1 ∧ s i=true
  ·obtain ⟨i,ip,is⟩:=ex
   right;simpa only[is,ite_true] using pay i ip
  exact .inl (Finset.sum_eq_zero (fun i _=>if_neg (fun h=>ex ⟨i,h⟩)))
 have pB:B=0∨A+2*B≤2+(V:ℝ)/3:=by
  by_cases ex:∃i,p i=1 ∧ s i=false
  ·obtain ⟨i,ip,is⟩:=ex
   right;simpa only[is,Bool.false_eq_true,ite_false] using pay i ip
  exact .inl (Finset.sum_eq_zero (fun i _=>if_neg (fun h=>ex ⟨i,h⟩)))
 rw[eq]
 rcases pA with u|u <;>rcases pB with v|v <;>linarith only[u,v,v0,An,Bn]
variable {a:I→ℕ}
theorem cover69 {g:L[X][X]} {d w:ℕ} (t:Trial g d P Q p w)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (pm:∀i,4*p i≤ M i) (sh:Fan69 wide deep P Q p a) (η:ℝ) (u:I→ℝ):
  0≤η^2*(if wide then 5/8 else if deep then 4/7 else 3/5)+2*η*(∑i,u i*p i)+∑i,u i*(∑j,kernel P Q M i j*u j):=by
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
 obtain ⟨s,z,fixed,same,split3,deep4,_⟩:=sh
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
 let w0 (_:Bool):ℝ:=if wide then 5*η/8 else if deep then 4*η/7 else 3*η/5
 let w1 (d:Bool):ℝ:=if wide then (if d then 2*η/8 else 3*η/8) else if deep then (if d then η/7 else 3*η/7) else if d then η/5 else 2*η/5
 let w2 (_:Bool):ℝ:=if wide then η/8 else if deep then η/7 else η/5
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
 let w3 (_:Bool):ℝ:=if wide then 0 else if deep then η/7 else 0
 have c3:0≤(w3 false)^2+2*(∑i,w3 false*u i*p' i)+fee (tie P Q M 3) u Finset.univ:=by
  have nn:=nn_fee (tie P Q M 3) u (swap P Q M 3) (merge P Q M 3 pq) Finset.univ
    (fun _ _ _ _=>Finset.mem_univ _)
  by_cases q:deep=true
  case neg=>simpa [w3,q] using nn
  have low3 (i j:I) (r:tie P Q M 3 i j):tie P Q M 2 i j:=
   ⟨lt_trans (by decide:2<3) r.1,lt_trans (by decide:2<3) r.2.1,dvd_trans (pow_dvd_pow _ (by decide:3≤4)) r.2.2⟩
  have v3:=weightedFee69 (tie P Q M 3) u (swap P Q M 3) (merge P Q M 3 pq) p' pp'
   (fun i j hi r=>cp' i j hi (low3 i j r)) (fun _=>false) (by intros;rfl) (by
    intro i j hi hj _
    obtain ⟨si,pi⟩:=(hpp i).mp hi
    obtain ⟨sj,pj⟩:=(hpp j).mp hj
    have a:=pm i
    have b:=pm j
    exact ⟨by omega,by omega,deep4 q i j pi pj si sj⟩) w3 Finset.univ (fun _ _ _ _=>Finset.mem_univ _) {false} (fun _ _ _=>by simp)
  simpa only [Finset.sum_singleton] using v3
 have join:(∑i,w0 false*u i*p i)+(∑i,w1 (s i)*u i*p i)+(∑i,w2 (z i)*u i*p' i)+(∑i,w3 false*u i*p' i)=η*(∑i,u i*p i):=by
  rw[←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold w0 w1 w2 w3 p'
  cases wide <;>cases deep<;> cases s i<;>simp<;>ring
 have v:=initial69 P Q M pq u
 dsimp only [w0,w1,w2,w3] at c0 c1 c2 c3 join
 cases wide <;>cases deep<;>norm_num at c0 c1 c2 c3 join ⊢ <;>linarith only[v,c0,c1,c2,c3,join]
theorem Fan69.restrict (sh:Fan69 wide deep P Q p a) (r:I→Prop):
 Fan69 wide deep (fun i:Subtype r=>P i) (fun i=>Q i) (fun i=>p i) (fun i=>a i):=by
 obtain ⟨s,z,fixed,ls,lz,deep4,mb⟩:=sh
 exact ⟨fun i=>s i,fun i=>z i,(fun h i=>fixed h i),fun i j=>ls i j,fun i j=>lz i j,fun h i j=>deep4 h i j,fun x y i=>mb x y i⟩
end
local notation "ι" => emb L
variable {wide deep:Bool}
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
  (pm:∀i,4*p i≤ M i) (sh:Fan69 wide deep P Q p a) (bd:wide=true → ∀i,p i=1→a i≤3) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*(if wide then 5/8 else if deep then 4/7 else 3/5)+((c:ℝ)-6*η)*(if wide then 5/8*(3+(V:ℝ)/3) else if deep then (w:ℝ)+V/3 else 8/5+V/3)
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
 have db:∑i,l i*(p i:ℝ)≤(if wide then 5/8*(3+(V:ℝ)/3) else if deep then (w:ℝ)+V/3 else 8/5+V/3):=by
  cases wide
  ·cases deep
   ·apply middle71 sh pm pp l ln V
    ·rw[eq]
     exact fun i _=>(lv i).le
    intro i j ip jp
    rcases trial with h0|⟨T,_,_,e⟩
    ·simp[h0] at ip
    have hi:(P i).eval 0=T.eval 0*(Q i).eval 0:=by by_contra ne;simp[e,ne] at ip
    have hj:(P j).eval 0=T.eval 0*(Q j).eval 0:=by by_contra ne;simp[e,ne] at jp
    rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,hi,hj]
    ring
   exact trial.upper v m pos h rp vn ln lu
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
  (pm:∀i,4*p i≤ M i) (sh:Fan69 wide deep P Q p a) (bd:wide=true → ∀i,p i=1→a i≤3) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*(if wide then 5/8 else if deep then 4/7 else 3/5)+((c:ℝ)-6*η)*(if wide then 5/8*(3+(V:ℝ)/3) else if deep then (w:ℝ)+V/3 else 8/5+V/3)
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
  (pm:∀i,4*p i≤ M i) (sh:Fan69 wide deep P Q p a) (bd:wide=true → ∀i,p i=1→a i≤3) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (gd:g.natDegree=d) (pr:g.map (evalRingHom 0)≠0) (low:(g.coeff d).eval 0=0)
  (top:(B.coeff e).eval 0=0) (qu:∀i,(Q i).eval 0≠0)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*(if wide then 5/8 else if deep then 4/7 else 3/5)+((c:ℝ)-6*η)*(if wide then 5/8*(3+(V:ℝ)/3) else if deep then (w:ℝ)+V/3 else 8/5+V/3)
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
 have db:∑i,l i*(p i:ℝ)≤(if wide then 5/8*(3+(V:ℝ)/3) else if deep then (w:ℝ)+V/3 else 8/5+V/3):=by
  cases wide
  ·cases deep
   ·apply middle71 sh pm pp l ln V
    ·rw[eq]
     exact fun i _=>(lv i).le
    intro i j ip jp
    rcases trial with h0|⟨T,_,_,e⟩
    ·simp[h0] at ip
    have hi:(P i).eval 0=T.eval 0*(Q i).eval 0:=by by_contra ne;simp[e,ne] at ip
    have hj:(P j).eval 0=T.eval 0*(Q j).eval 0:=by by_contra ne;simp[e,ne] at jp
    rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,hi,hj]
    ring
   exact trial.upper v m pos h rp vn ln lu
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
  (pm:∀i,4*p i≤ M i) (sh:Fan69 wide deep P Q p a) (bd:wide=true → ∀i,p i=1→a i≤3) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (gd:g.natDegree=d) (pr:g.map (evalRingHom 0)≠0) (low:(g.coeff d).eval 0=0)
  (top:(B.coeff e).eval 0=0) (qu:∀i,(Q i).eval 0≠0)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*(if wide then 5/8 else if deep then 4/7 else 3/5)+((c:ℝ)-6*η)*(if wide then 5/8*(3+(V:ℝ)/3) else if deep then (w:ℝ)+V/3 else 8/5+V/3)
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
/-- For a single slope and a positive remote reward, save one unit of
    resultant order before applying the one-class cover. -/
theorem sharedFarPos72 [Infinite L] (v:Inputs g B d e P Q a a M)
 (pos:∀i,0<M i) (pm:∀i,2*p i≤M i) (sh:fan54 P Q p 1) (trial:Trial g d P Q p 2)
 (gd:g.natDegree=d) (pr:g.map (evalRingHom 0)≠0) (low:(g.coeff d).eval 0=0)
 (top:(B.coeff e).eval 0=0) (qu:∀i,(Q i).eval 0≠0) (z:ℝ) :
 6*z*∑i,(a i:ℝ)+6*z*(49/25)*∑i,(p i:ℝ)-
 ((resultant g B d e).rootMultiplicity 0:ℝ)-
 3*z^2*∑i,∑j,kernel P Q M i j+1≤1469/50:=by
 obtain ⟨m,_⟩:=measure_zero_exists L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0<R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)≤R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 obtain ⟨l,ln,lv,lu,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(a i:ℝ)) (fun i=>(a i:ℝ))
  (h.points R rp) (m.val h.z)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y)-min 1 (m.val (h.α j).y))
  h.nn (v.exacts m pos h rp mr) (v.saveFar60 m pos h r rp mr top qu)
  (v.chargeVert m pos h rp mr)
 have mass:∑i,l i*p i≤(2:ℝ):=by
  simpa using trial.upper v m pos h rp (u:=0) le_rfl ln (by rw[add_zero];exact lu)
 have cov:=cover54 trial v.pq pm sh (.inl rfl) (49/25)
 rw[eq] at cov ⊢
 refine Global72.sharedBill (fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j)) l (fun i=>(a i:ℝ)) (fun i=>(p i:ℝ)) _ z 1
   (fun _ _=>Point.sym _ _) lv mass ?_ (by norm_num at cov ⊢;exact cov)
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  exact le_of_eq (by ring)
 have eq:=(credit h r v.bd v.rn).2
 rw[Fintype.card_fin] at eq ⊢
 rw[Finset.sum_sub_distrib]
 linarith only[eq,topSum60 h gd pr low]

/-- At the deeper slope the corrected interpolation demand can vary with
    the label, while the projected hit mass is still bounded by two. -/
theorem deepPos72 [Infinite L] {hi:I→ℕ}
 (v:Inputs g B d e P Q a (fun i=>a i+hi i) M)
 (pos:∀i,0<M i) (pm:∀i,4*p i≤M i) (sh:Fan69 false true P Q p a)
 (trial:Trial g d P Q p 2)
 (slope:∀i,(hi i:ℝ)≠p i→(a i:ℝ)≤2∧∀j,2*(p j:ℝ)-hi j≤kernel P Q M i j)
 (z reward:ℝ) (paid:reward≤1) :
 6*z*∑i,(a i:ℝ)+6*z*(49/25)*∑i,(p i:ℝ)-
 ((resultant g B d e).rootMultiplicity 0:ℝ)-
 3*z^2*∑i,∑j,kernel P Q M i j+reward≤1469/50:=by
 obtain ⟨m,_⟩:=measure_zero_exists L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0<R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)≤R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 obtain ⟨l,ln,lv,lu,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+((a i+hi i:ℕ):ℝ)) (fun i=>(a i:ℝ))
  (h.points R rp) (m.val h.z)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  h.nn (v.exacts m pos h rp mr) (v.chargeRoot m pos h r rp mr)
  (v.chargeVert m pos h rp mr)
 have mass:∑i,l i*p i≤(2:ℝ):=by
  simpa using trial.upper v m pos h rp (u:=0) le_rfl ln (by rw[add_zero];exact lu)
 have cov:=cover69 trial v.pq pm sh (49/25)
 rw[eq] at slope cov ⊢
 refine Global72.deepBill (fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j)) l (fun i=>(a i:ℝ)) (fun i=>(p i:ℝ)) (fun i=>(hi i:ℝ)) _ z reward
   (fun _ _=>Point.sym _ _) lv ln mass slope ?_ paid cov
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  push_cast
  exact le_of_eq (by ring)
 have eq:=(credit h r v.bd v.rn).2
 rw[Fintype.card_fin] at eq ⊢
 linarith only[eq]

/-- Preserve the cost at all labels after the positive-cap calculation. -/
theorem restore72 [Infinite L] (v:Inputs g B d e P Q a k M) (pm:∀i,2*p i≤M i)
 (z reward:ℝ)
 (pay:∀r:I→Prop,∀[DecidablePred r],(∀i:Subtype r,0<M i)→
  6*z*∑i:Subtype r,(a i:ℝ)+6*z*(49/25)*∑i:Subtype r,(p i:ℝ)-
   ((resultant g B d e).rootMultiplicity 0:ℝ)-
   3*z^2*∑i:Subtype r,∑j:Subtype r,kernel P Q M i j+reward≤1469/50) :
 6*z*∑i,(a i:ℝ)+6*z*(49/25)*∑i,(p i:ℝ)-
 ((resultant g B d e).rootMultiplicity 0:ℝ)-
 3*z^2*∑i,∑j,kernel P Q M i j+reward≤1469/50:=by
 let r:=fun i=>0<M i
 letI:DecidablePred r:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I) (hi:¬r i):M i=0:=Nat.eq_zero_of_not_pos hi
 have sm (i:I) (hi:¬r i):(a i:ℝ)=0:=by
  have hc:=v.cap i
  rw[zero i hi] at hc
  simp[show a i=0 by omega]
 have sp (i:I) (hi:¬r i):(p i:ℝ)=0:=by
  have hc:=pm i;rw[zero i hi] at hc
  simp[show p i=0 by omega]
 have sn (i:I) (hi:¬r i):(∑j,kernel P Q M i j)=0:=by
  simp[kernel,zero i hi]
 have se (i:I):(∑j,kernel P Q M i j)=∑j:Subtype r,kernel P Q M i j:=
  trim r _ (fun j hj=>by simp[kernel,zero j hj])
 rw[trim r _ sm,trim r _ sp,trim r _ sn]
 simp only[se]
 exact pay r (fun i=>i.property)
end Inputs
section
variable {I:Type} [Fintype I] [Infinite L] {h B:L[X][X]} {P Q:I→ L[X]} {a p:I→ℕ}
/-- If all hits share their first slope, pay at cover one half. -/
theorem sharedPair72 (r:Repair h B 13 P Q a p 2 0 0 0)
 (sh:shared53 P Q p) (z reward:ℝ)
 (paid:reward=0∨reward=1∧h.map (evalRingHom 0)≠0∧(h.coeff 4).eval 0=0∧
   (B.coeff 13).eval 0=0∧∀i,(Q i).eval 0≠0):
 6*z*∑i,(a i:ℝ)+6*z*(49/25)*∑i,(p i:ℝ)-
 ((resultant h B 4 13).rootMultiplicity 0:ℝ)-
 3*z^2*∑i,∑j,kernel P Q (capW a p 0 0) i j+reward≤1469/50:=by
 let M:=capW a p 0 0
 have cap (i:I):3*a i+0+0*p i≤M i:=by unfold M capW capV;omega
 have pm (i:I):2*p i≤M i:=by unfold M capW capV;omega
 have data:Inputs h B 4 13 P Q a a M:=by
  have same:demand a p 0 0=a:=by funext i;simp[demand]
  simpa only [same,pow_zero,map_one,one_mul] using r.inputs cap
 rcases paid with rfl|⟨rfl,pr,low,top,qu⟩
 ·have v:=data.tangent545 pm sh.fan (.inl rfl) (W:=2) (.inl (by norm_num)) r.trial
   (c:=0) (V:=0) (fun i=>by simp) (by omega) (49/25) z (by norm_num)
  norm_num [M] at v ⊢
  linarith only[v]
 refine data.restore72 pm z 1 ?_
 intro t _ pos
 exact (data.restrict t).sharedFarPos72 pos (fun i=>pm i) (sh.fan.restrict t) (r.trial.restrict t)
    r.hdeg pr low top (fun i=>qu i) z
/-- The outside-root credit and the unmarked case share the same
energy bound with a fourth layer at the deep slope. -/
theorem lowPair69 (r:Repair h B 13 P Q a p 2 0 0 0)
 (sh:Fan69 wide false P Q p a) (bd:wide=true → ∀i,p i=1→a i≤3) (marked:∀i,p i=1→0<a i) (z:ℝ)
 (reward:ℝ) (paid:reward=0∨reward=1∧h.map (evalRingHom 0)≠0∧(h.coeff 4).eval 0=0∧
   (B.coeff 13).eval 0=0∧∀i,(Q i).eval 0≠0):
 6*z*∑i,(a i:ℝ)+6*z*(49/25)*∑i,(p i:ℝ)-
 ((resultant h B 4 13).rootMultiplicity 0:ℝ)-
 3*z^2*∑i,∑j,kernel P Q (capW a p 0 0) i j+reward≤1469/50:=by
 let M:=capW a p 0 0
 have cap (i:I):3*a i+0+0*p i≤M i:=by unfold M capW capV;omega
 have pp (i:I):p i=0∨p i=1:=by
  rcases r.trial with h|⟨_,_,_,e⟩
  ·exact .inl (h i)
  rw[e];split<;>simp
 have pm (i:I):4*p i≤M i:=by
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
    (by omega) (49/25) z (by norm_num)
  cases wide <;>norm_num[M,r0] at v ⊢ <;>linarith only [v]
 ·have v:=data.tangentFar69 pm sh bd r.trial (c:=0) (V:=0) (fun i=>by simp)
    (by omega) r.hdeg pr low top qu (49/25) z (by norm_num)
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
private theorem highCong71 {u v:E} {k:ℕ} (hu:high k u) (eq:v=u):high k v:=eq.symm ▸ hu
private theorem strip71 {k t:ℕ} {u v:E} (hu:high k u) (nu:¬high (k+1) u)
 (m:high (k*2+t) (u^2*v)):high t v:=by
 obtain ⟨p,q,nq,eq⟩:=hu
 have pn:p.eval 0≠0:=by
  intro hz
  rw[←coeff_zero_eq_eval_zero,←X_dvd_iff] at hz
  obtain ⟨r,er⟩:=hz
  exact nu ⟨r,q,nq,by rw[pow_succ,mul_assoc,←er,eq]⟩
 have k0:=((high.basic q).pow 2).mul m
 rw[zero_mul,zero_add,←mul_assoc,←mul_pow,eq,map_mul,mul_pow,←map_pow,←pow_mul,mul_assoc] at k0
 apply high.cancel (b:=p^2) (by rw[eval_pow];exact pow_ne_zero _ pn)
 rw[map_pow]
 obtain ⟨A,B,nb,hb⟩:=k0
 have nx:φ (X^(k*2))≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr (pow_ne_zero _ X_ne_zero)
 refine ⟨A,B,nb,mul_left_cancel₀ nx ?_⟩
 rw[mul_left_comm, hb, pow_add,mul_assoc,map_mul]
private theorem cross71 {u v:E} {P Q R S:L[X]} {k:ℕ}
 (p:φ Q*u=φ P) (r:φ S*v=φ R) (q:Q.eval 0≠0) (s:S.eval 0≠0):
 high k (u-v) ↔ X^k∣P*S-Q*R:=by
 have eq:φ (Q*S)*(u-v)=φ (P*S-Q*R):=by
  rw[map_sub,map_mul,map_mul,map_mul,←p,←r]
  ring
 constructor
 ·intro a
  apply unpoly
  rw[←eq]
  exact ((high.basic (Q*S)).mul a).down (by omega)
 intro b
 apply high.cancel (b:=Q*S) (by rw[eval_mul];exact mul_ne_zero q s)
 rw[eq]
 exact hpoly b
private theorem lift71 (A B C D t:E) (hh:high 4 (A*t^4+B*t^2+C))
 (ha:high 0 A) (hd:high 0 D) (ht:high 1 t):
 high 4 (C+B*t^2+D*t^4):=by
 have u:=high.mul ha (high.pow ht 4)
 have v:=high.mul hd (high.pow ht 4)
 refine highCong71 ((hh.sub u).add v) ?_
 ring
private theorem third71 {k:ℕ} (a b c A B C D F G t u v y z:E) (kp:1≤k) (uv:v=t+u)
 (vh:high 1 v) (uh:high k u) (nv:¬high (k+1) u)
 (ah:high 0 a) (dh:high 0 D) (fh:high 0 F) (gh:high 0 G) (zh:high 0 z)
 (ded:high (k*2+1) ((a*t^4+b*t^2+c)*(z-y)))
 (term:high (k*2+1) (u*(B+D*t^2+G*t^4)))
 (s1:A+B*t+C*t^2+D*t^3+F*t^4+G*t^5=(a*t^4+b*t^2+c)*y)
 (s2:A+B*v+C*v^2+D*v^3+F*v^4+G*v^5=(a*v^4+b*v^2+c)*z):
 high 1 (C-b*z):=by
 have v0:=high.down vh (by decide:0≤1)
 have gv:=high.mul gh v0
 have az:=high.mul ah zh
 have sub:=high.sub (high.add fh gv) az
 have uu:=high.pow uh 2
 have uu0:=high.mul uu sub
 have q:=high.down uu0 (j:=1) (by omega)
 have dv:=high.mul dh vh
 have tail:=high.add dv q
 have ut:=high.mul uu tail
 have E2:=high.sub (high.sub ded term) ut
 refine strip71 uh nv ?_
 refine highCong71 E2 ?_
 have h2:v^2=t^2+u^2:=by rw[uv,add_pow_char _ _ 2]
 have h4:v^4=t^4+u^4:=by rw[uv,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2]
 have h3:v^3=(t^2+u^2)*(t+u):=by rw[←h2,←uv,pow_succ]
 have h5:v^5=(t^4+u^4)*(t+u):=by rw[←h4,←uv,pow_succ]
 rw[h2,h4,h3,h5,uv] at s2
 rw[uv]
 linear_combination s2-s1
include N in
private theorem slopeCost71 {y z:E} {k:ℕ} (kp:1≤k) (ku:k≤3)
 (src:h=C a*X^4+C b*X^2+C c)
 (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
 (fe3:(f.comp (C (C x)+X)).coeff 3=((h.comp (C (C x)+X)).coeff 2).derivative)
 (fd:f.natDegree≤5)
 (hy:high 1 (y-φ (C x))) (hz:high 1 (z-φ (C x)))
 (hh:high 5 (V(y) h)) (sy:V(y) f=V(y) h*d.d1 y) (sz:V(z) f=V(z) h*d.d1 z)
 (hd:high k (z-y)) (neq:¬high (k+1) (z-y)):
 high 1 (φ ((f.comp (C (C x)+X)).coeff 2)-φ b*d.d1 z):=by
 let R:BiPoly L:=C (C x)+X
 let H:=h.comp R
 let F:=f.comp R
 let t:=y-φ (C x)
 let v:=z-φ (C x)
 let u:=z-y
 let B:=h.eval (C x)
 have h0:H=C a*X^4+C b*X^2+C B:=by
  unfold H R B
  rw[src,add_comp,add_comp,mul_comp,mul_comp,pow_comp,pow_comp,X_comp,C_comp,C_comp,C_comp,
    show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  simp only[eval_add,eval_C,eval_mul,eval_pow,eval_X,map_add,map_mul,map_pow]
  ring
 have val (w:E):V(w-φ (C x)) H=V(w) h:=by
  unfold H R
  simp only[coe_eval₂RingHom,eval₂_comp,eval₂_add,eval₂_C,eval₂_X,add_sub_cancel]
 have hv:V(y) h=φ a*t^4+φ b*t^2+φ B:=by
  rw[←val,h0];simp only [map_add,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X,t]
 have hZ:V(z) h=φ a*v^4+φ b*v^2+φ B:=by
  rw[←val,h0];simp only [map_add,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X,v]
 have f1:F.coeff 1=B.derivative:=by change F.coeff 1=(H.coeff 0).derivative at fe;rw[h0] at fe;simpa [coeff_C_mul,coeff_X_pow,coeff_C] using fe
 have f3:F.coeff 3=b.derivative:=by change F.coeff 3=(H.coeff 2).derivative at fe3;rw[h0] at fe3;simpa [coeff_C_mul,coeff_X_pow,coeff_C] using fe3
 have fh:F.natDegree≤5:=by
  unfold F;rw[natDegree_comp]
  exact (Nat.mul_le_mul fd (show R.natDegree≤1 from (natDegree_add_le _ _).trans (by simp))).trans le_rfl
 have evalf (w:E) (t':E) (eq:t'=w-φ (C x)):
   V(w) f=φ (F.coeff 0)+φ (F.coeff 1)*t'+φ (F.coeff 2)*t'^2+φ (F.coeff 3)*t'^3+
     φ (F.coeff 4)*t'^4+φ (F.coeff 5)*t'^5:=by
  have e:V(t') F=V(w) f:=by
   unfold F R
   simp only[eq,coe_eval₂RingHom,eval₂_comp,eval₂_add,eval₂_C,eval₂_X,add_sub_cancel]
  rw[←e,coe_eval₂RingHom,Polynomial.eval₂_eq_sum_range' _ (show F.natDegree<6 by omega)]
  simp[Finset.sum_range_succ]
 have der:high 4 (φ (F.coeff 1)+φ (F.coeff 3)*t^2+φ (F.coeff 5)*t^4):=by
  have m:=high.diff1 N hh
  rw[hv,map_add,map_add,d.m1,d.m1,show (4:ℕ)=2*2 from rfl,pow_mul,d.sq1,d.sq1,mul_zero,mul_zero,
    zero_add,zero_add,N.map1,N.map1,N.map1,hasseDeriv_one,←pow_mul] at m
  rw[f1,f3]
  exact lift71 (φ (derivative a)) (φ (derivative b)) (φ (derivative B)) (φ (F.coeff 5)) t
   m (high.basic _) (high.basic _) hy
 have zr:high 0 (d.d1 z):=by
  apply high.reg1 N
  simpa only [sub_add_cancel] using (hz.down (by decide:0≤1)).add (high.basic (C x))
 have ded:high (k*2+1) (V(y) h * (d.d1 z-d.d1 y)):=by
  rw[←map_sub]
  exact (hh.mul (high.diff1 N hd)).down (by omega)
 have term:high (k*2+1) (u*(φ (F.coeff 1)+φ (F.coeff 3)*t^2+φ (F.coeff 5)*t^4)):=by
  exact (hd.mul der).down (by omega)
 rw[evalf z v rfl,hZ] at sz
 rw[evalf y t rfl,hv] at sy
 rw[hv] at ded
 exact third71 (φ a) (φ b) (φ B) (φ (F.coeff 0)) (φ (F.coeff 1)) (φ (F.coeff 2))
   (φ (F.coeff 3)) (φ (F.coeff 4)) (φ (F.coeff 5)) t u v (d.d1 y) (d.d1 z)
   kp (by unfold v t u;ring) hz hd neq (high.basic _) (high.basic _) (high.basic _) (high.basic _) zr ded term sy sz

private theorem difference71 {y z:E} (src:h=C a*X^4+C b*X^2+C c):
 V(z) h-V(y) h=φ a*(z-y)^4+φ b*(z-y)^2:=by
 rw[src]
 simp only[map_add,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X]
 rw[sub_eq_add_neg z,CharTwo.neg_eq,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
 rw[sub_eq_add_neg,CharTwo.neg_eq]
 linear_combination (CharTwo.add_self_eq_zero (φ c))
private theorem nonzero71 {y:E} (src:h=C a*X^4+C b*X^2+C c)
 (small:¬(X∣b∧X^3∣h.eval (C x)))
 (hy:high 1 (y-φ (C x))) (hh:high 3 (V(y) h)):b.eval 0≠0:=by
 intro eq
 have bb:X∣b:=by rw[X_dvd_iff,coeff_zero_eq_eval_zero,eq]
 apply small
 refine ⟨bb,?_⟩
 apply unpoly
 have hb:=hpoly (show X^1∣b by simpa only [pow_one] using bb)
 have lift:high 3 (V(y) h-V(φ (C x)) h):=by
  rw[difference71 src]
  have ht:=high.mul (high.basic a) (high.pow hy 4)
  have bt:=high.mul hb (high.pow hy 2)
  exact high.add (ht.down (by decide:3≤0+1*4)) bt
 have cc:=high.sub hh lift
 rw[sub_sub_cancel,coe_eval₂RingHom,eval₂_at_apply] at cc
 exact cc
private theorem splitLow71 {y z:E} (src:h=C a*X^4+C b*X^2+C c)
 (bn:b.eval 0≠0) (hy:high 3 (V(y) h)) (hz:high 3 (V(z) h))
 (low:high 1 (z-y)):high 2 (z-y):=by
 by_contra neq
 have m:=high.sub hz hy
 rw[difference71 src] at m
 have ht:=high.mul (high.basic a) (high.pow low 4)
 have c:=high.sub m (ht.down (by decide:3≤0+1*4))
 rw[add_sub_cancel_left,mul_comm] at c
 have k:=strip71 low neq (t:=1) c
 have t:=unpoly k
 rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero] at t
 exact bn t
include N in
private theorem bump71 {y:E} (hy:high 1 y) (dy:high 1 (d.d1 y)):high 2 y:=by
 obtain ⟨u,hu,eq⟩:=hy.split
 rw[pow_one] at eq
 rw[eq,d.m1,N.map1,hasseDeriv_one,derivative_X,map_one,one_mul] at dy
 have A:=high.mul (high.axis (K:=L) 1) (high.reg1 N hu)
 rw[pow_one,Nat.add_zero] at A
 have B:=high.sub dy A
 rw[add_sub_cancel_left] at B
 have V:=high.mul (high.axis (K:=L) 1) B
 rw[pow_one,←eq] at V
 exact V

include N in
theorem slopePair69 {wide large:Bool} {I:Type} {P Q:I→ L[X]} {p:I→ℕ} {y:I→ E}
  (src:h=C a*X^4+C b*X^2+C c) (cc:X^2∣h.eval (C x))
  (small:¬(X∣b∧X^3∣h.eval (C x)))
  (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (fe3:(f.comp (C (C x)+X)).coeff 3=((h.comp (C (C x)+X)).coeff 2).derivative)
  (fd:f.natDegree≤5) (hd:h.natDegree≤4)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
  {m:I→ℕ} (lo:large=true→wide=false)
  (actual:∀k,p k=1→∀n:ℕ,n≤m k→high n (V(y k) h))
  (cap:wide=false→large=false→∀k,p k=1→m k≤4)
  (tall:∃i,p i=1∧high (if wide then 3 else 4) (V(y i) h)∧(large=true→5≤m i)):
  shared53 P Q p ∨ (Fan69 wide large P Q p m ∧
  (large=true→∃sh:I→Bool,∃k:I,p k=1∧sh k=true∧5≤m k∧
   (∀i j,p i=1→p j=1→(sh i=sh j ↔ X^2∣P i*Q j-Q i*P j))∧
   (∀i j,p i=1→p j=1→sh i=true→sh j=true→X^4∣P i*Q j-Q i*P j)∧
   (∀i j,p i=1→p j=1→3≤m i→3≤m j→X^2∣P i*Q j-Q i*P j))):=by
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
 obtain ⟨i,ip,he0,tall5⟩:=tall
 have topH (b:large=true):high 5 (V(y i) h):=actual i ip 5 (tall5 b)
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
 ·left
  intro k l kp lp
  exact (eqs k l kp lp).mp ((first k kp).trans (first l lp).symm)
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
 let cl (k:I):Bool:=if wide then decide (v₂ k=v₂ i) else false
 have fixed (h:wide=false)(k:I):cl k=false:=by simp[cl,h]
 have third:∀k l,p k=1→p l=1→sh k=true→sh l=true→(cl k=cl l↔X^3∣P k*Q l-Q k*P l):=by
  intro k l kp lp ks ls
  unfold cl
  rw[shiftDvd69 x x (de k kp).2 (de l lp).2 2,shiftDvd69 β β (se k kp ks) (se l lp ls) 1]
  cases w0:wide
  ·simp only [Bool.false_eq_true, if_false, true_iff]
   exact (fieldEq69 (de k kp).1 (de l lp).1).mp (Finset.card_le_one_iff.mp (smallz w0) (claim k kp ks) (claim l lp ls))
  simp only[if_true]
  exact (palette69 _ count (claim i ip hitβ) _ (claim k kp ks) _ (claim l lp ls)).trans
    (fieldEq69 (de k kp).1 (de l lp).1)
 have hx (k:I)(kp:p k=1):high 1 (y k-φ (C x)):=by
  apply high.cancel (de k kp).1
  rw[mul_sub,ye,(de k kp).2,map_add,map_mul,map_mul,mul_comm _ (φ (C x)),add_sub_cancel_left]
  have b:=high.mul (high.axis (K:=L) 1) (high.basic (R k))
  rwa[pow_one,Nat.add_zero] at b
 have bn:=nonzero71 src small (hx i ip) he
 have cross (k l:I)(kp:p k=1)(lp:p l=1)(n:ℕ):high n (y k-y l) ↔ X^n∣P k*Q l-Q k*P l:=
  cross71 (ye k) (ye l) (de k kp).1 (de l lp).1
 have fourth : large=true→∀k l,p k=1→p l=1→sh k=true→sh l=true→X^4∣P k*Q l-Q k*P l:=by
  intro large k l kp lp ks ls
  have hfalse:=lo large
  have sel (k:I)(kp:p k=1)(kk:sh k=true):high 4 (y k-y i):=by
   have kl:=cross k i kp ip 3
   have hk:=kl.mpr ((third k i kp ip kk hitβ).mp ((fixed hfalse k).trans (fixed hfalse i).symm))
   by_contra nk
   have q:=slopeCost71 N (by decide:1≤3) le_rfl src fe fe3 fd (hx i ip) (hx k kp) (topH large) (slo i) (slo k) hk nk
   have lj:high 1 (y j₀-y i):=by
    simpa only [sub_sub_sub_cancel_right] using high.sub (hx j₀ jp) (hx i ip)
   have nj:¬high 2 (y j₀-y i):=fun hv=>neq ((eqs _ _ jp ip).mpr ((cross j₀ i jp ip 2).mp hv))
   have r:=slopeCost71 N (by decide:1≤1) (by decide:1≤3) src fe fe3 fd (hx i ip) (hx j₀ jp) (topH large) (slo i) (slo j₀) lj nj
   have diff:high 1 (φ b*(d.d1 (y j₀-y k))):=by
    refine highCong71 (high.sub q r) ?_
    rw[map_sub];ring
   have l:high 1 (y j₀-y k):=by
    simpa only [sub_sub_sub_cancel_right] using high.sub (hx j₀ jp) (hx k kp)
   have w:=bump71 N l (high.cancel bn diff)
   apply nj
   simpa only [sub_add_sub_cancel] using high.add w (hk.down (by decide:2≤3))
  exact (cross k l kp lp 4).mp (by
   simpa only [sub_sub_sub_cancel_right] using high.sub (sel k kp ks) (sel l lp ls))
 right
 refine ⟨⟨sh,cl,fixed,two,third,fourth,?_⟩,?_⟩
 ·intro w0 low k kp
  by_cases si:sh k=true
  ·rw[if_pos si]
   exact cap w0 low k kp
  rw[if_neg si]
  by_contra! hi
  have h3:=actual k kp 3 hi
  have lo:high 1 (y k-y i):=by simpa only [sub_sub_sub_cancel_right] using high.sub (hx k kp) (hx i ip)
  exact si (((two k i kp ip).mpr ((cross k i kp ip 2).mp (splitLow71 src bn he h3 lo))).trans hitβ)
 intro big
 refine ⟨sh,i,ip,hitβ,tall5 big,two,fourth big,?_⟩
 intro k l kp lp hk hl
 apply (cross k l kp lp 2).mp
 apply splitLow71 src bn (actual l lp 3 hl) (actual k kp 3 hk)
 simpa only [sub_sub_sub_cancel_right] using high.sub (hx k kp) (hx l lp)

include N in
/-- In the order-five branch retain the actual high class. The correction
    of the recovery polynomial pays one extra order for every hit in it. -/
theorem deepData72 {I:Type} [Fintype I] [Infinite L] {B:L[X][X]} {P Q:I→ L[X]} {m p:I→ℕ} {y:I→ E}
  (r:Repair h B 13 P Q m p 2 0 0 0) {R:L[X]}
  (ye:∀i,φ (Q i)*y i=φ (P i))
  (recov:∀i,V(y i) B=φ R*(V(y i) h^3*d.d2 (y i)))
  (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
  (actual:∀i,p i=1→∀n:ℕ,n≤m i→high n (V(y i) h))
  (sh:I→Bool)
  (deep:∀i j,p i=1→p j=1→sh i=true→sh j=true→X^4∣P i*Q j-Q i*P j)
  : Inputs h B 4 13 P Q m (fun i=>m i+(if sh i then p i else 0)) (capW m p 0 0):=by
 let hi:I→ℕ:=fun i=>if sh i then p i else 0
 have pp (i:I):p i=0∨p i=1:=by rw[hit];split <;>simp
 have hp (i:I) (u:p i=1):(P i).eval 0=x*(Q i).eval 0:=by
  by_contra ne
  simp [hit,ne] at u
 have qu (i:I) (u:p i=1):(Q i).eval 0≠0:=by
  rcases r.pq i with t|t
  ·exact right_ne_zero_of_mul (hp i u ▸ t)
  exact t
 have active (i:I) (u:hi i=1):p i=1∧sh i=true:=by
  cases s:sh i <;>simp[hi,s] at u ⊢
  exact u
 have binary (i:I):hi i=0∨hi i=1:=by
  unfold hi
  split
  ·exact pp i
  simp
 have share (i j:I) (ip:hi i=1) (jp:hi j=1):high 4 (y i-y j):=by
  obtain ⟨pi,si⟩:=active i ip
  obtain ⟨pj,sj⟩:=active j jp
  exact (cross71 (k:=4) (ye i) (ye j) (qu i pi) (qu j pj)).mpr (deep i j pi pj si sj)
 have corr : ∀ i, ∃ B' : L[X][X], B'.natDegree ≤ 13 ∧ h ∣ B'-B ∧ B'.coeff 13 = B.coeff 13 ∧
   ∀ j, (P i*Q j-Q i*P j).eval 0 = 0 →
     X^(2*m j+(m j+hi j)) ∣ Global72.form B' 13 (P j) (Q j) := by
  apply Global72.deepCorrection φ d.d2 (high (K:=L)) h B R P Q m p hi y r.hdeg.le r.bdeg
  ·exact r.raw
  ·exact recov
  ·exact fun i u=>actual i u _ le_rfl
  ·intro i u
   exact high.reg2 N (finiteHit (r.pq i) (hp i u) (ye i)).1
  ·exact fun i u=>(active i u).1
  ·exact binary
  ·exact share
  ·intro i G n deg hv
   exact formPay (B:=G) (k:=n) (e:=13) (r.qn i) (ye i) deg hv
  ·exact high.basic
  ·exact fun u v=>high.add u v
  ·exact fun u v=>high.mul u v
  ·exact fun u e=>high.down u e
  ·exact fun hv=>high.diff2 (i:=4) N hv
  ·exact fun hv=>approxTag 1 hv
  ·exact fun _ _ h=>r.same h
 constructor
 ·exact r.hdeg.le
 ·intro h0
  have:=r.hdeg
  simp[h0] at this
 ·exact r.bdeg
 ·exact r.rn
 ·exact r.prim.imp_right (fun k=>k.2)
 ·exact r.qn
 ·exact r.pq
 ·exact r.fn
 ·exact r.eq
 ·intro i
  unfold capW capV
  split <;>omega
 intro i
 obtain ⟨B',deg,dv,top,pay⟩:=corr i
 exact ⟨B',deg,dv,fun _=>top,pay⟩

include N in
theorem deepPair72 {I:Type} [Fintype I] [Infinite L] {B:L[X][X]} {P Q:I→ L[X]} {m p:I→ℕ} {y:I→ E}
  (r:Repair h B 13 P Q m p 2 0 0 0) {R:L[X]}
  (ye:∀i,φ (Q i)*y i=φ (P i))
  (recov:∀i,V(y i) B=φ R*(V(y i) h^3*d.d2 (y i)))
  (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
  (marked:∀i,p i=1→0<m i) (actual:∀i,p i=1→∀n:ℕ,n≤m i→high n (V(y i) h))
  (fan:Fan69 false true P Q p m)
  (sh:I→Bool) (k:I) (kp:p k=1) (ks:sh k=true) (ka:5≤m k)
  (classes:∀i j,p i=1→p j=1→(sh i=sh j ↔ X^2∣P i*Q j-Q i*P j))
  (deep:∀i j,p i=1→p j=1→sh i=true→sh j=true→X^4∣P i*Q j-Q i*P j)
  (split:∀i j,p i=1→p j=1→3≤m i→3≤m j→X^2∣P i*Q j-Q i*P j)
  (z reward:ℝ) (paid:reward≤1):
 6*z*∑i,(m i:ℝ)+6*z*(49/25)*∑i,(p i:ℝ)-
 ((resultant h B 4 13).rootMultiplicity 0:ℝ)-
 3*z^2*∑i,∑j,kernel P Q (capW m p 0 0) i j+reward≤1469/50:=by
 let hi:I→ℕ:=fun i=>if sh i then p i else 0
 let M:=capW m p 0 0
 have pp (i:I):p i=0∨p i=1:=by rw[hit];split <;>simp
 have hp (i:I) (u:p i=1):(P i).eval 0=x*(Q i).eval 0:=by
  by_contra ne
  simp [hit,ne] at u
 have meet (i j:I) (ip:p i=1) (jp:p j=1):X∣P i*Q j-Q i*P j:=by
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_mul,hp i ip,hp j jp]
  ring
 have slope:∀i,(hi i:ℝ)≠p i→(m i:ℝ)≤2∧∀j,2*(p j:ℝ)-hi j≤kernel P Q M i j:=
  Global72.deepSlope P Q m p sh pp meet classes split k kp ks ka
 have pm (i:I):4*p i≤M i:=by
  unfold M capW capV
  rcases pp i with h0|h1
  ·omega
  have:=marked i h1
  omega
 have data:Inputs h B 4 13 P Q m (fun i=>m i+hi i) M:=deepData72 N r ye recov hit actual sh deep
 refine data.restore72 (p:=p) (fun i=>by have:=pm i;omega) z reward ?_
 intro t _ pos
 exact (data.restrict t).deepPos72 (I:=Subtype t) (p:=fun i=>p i) (hi:=fun i=>hi i) pos (fun i=>pm i)
   (fan.restrict t) (r.trial.restrict t) (fun i h=>⟨(slope i h).1,fun j=>(slope i h).2 j⟩)
   z reward paid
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
  {R:L[X]} (recov:∀i,V(y i) B=φ R*(V(y i) h^3*d.d2 (y i)))
  (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
  (tall:∃i,p i=1∧high 3 (V(y i) h))
 (taller:∀i,p i=1→∀n:ℕ,n≤m i→high n (V(y i) h))
 (z:ℝ)
 (reward:ℝ) (paid:reward=0∨reward=1∧h.map (evalRingHom 0)≠0∧(h.coeff 4).eval 0=0∧
   (B.coeff 13).eval 0=0∧∀i,(Q i).eval 0≠0):
 6*z*∑i,(m i:ℝ)+6*z*(49/25)*∑i,(p i:ℝ)-
 ((resultant h B 4 13).rootMultiplicity 0:ℝ)-
 3*z^2*∑i,∑j,kernel P Q (capW m p 0 0) i j+reward≤1469/50:=by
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
 ·obtain ⟨i,ip,ih⟩:=tall
  have both:=slopePair69 (wide:=true) (large:=false) N src cc small fe fe3 fd hd pq ye slo hit
   (by simp) taller (by simp) ⟨i,ip,ih,by simp⟩
  rcases both with one|⟨sh,_⟩
  ·exact sharedPair72 r one z reward paid
  exact lowPair69 r sh (fun _=>bd) marked z reward paid
 push Not at bd
 obtain ⟨i,ip,lb⟩:=bd
 by_cases q:∀j,p j=1→m j≤4
 ·have both:=slopePair69 (wide:=false) (large:=false) N src cc small fe fe3 fd hd pq ye slo hit
   (by simp) taller (fun _ _=>q) ⟨i,ip,taller i ip 4 lb,by simp⟩
  rcases both with one|⟨sh,_⟩
  ·exact sharedPair72 r one z reward paid
  exact lowPair69 r sh (by simp) marked z reward paid
 push Not at q
 obtain ⟨j,jp,jh⟩:=q
 have both:=slopePair69 (wide:=false) (large:=true) N src cc small fe fe3 fd hd pq ye slo hit
  (by simp) taller (by simp) ⟨j,jp,taller j jp 4 (by omega),fun _=>jh⟩
 rcases both with one|⟨fan,highs⟩
 ·exact sharedPair72 r one z reward paid
 obtain ⟨sh,k,kp,ks,ka,two,four,split⟩:=highs rfl
 exact deepPair72 N r ye recov hit marked taller fan sh k kp ks ka two four split z reward
  (by rcases paid with rfl|⟨rfl,_⟩ <;>norm_num)
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end

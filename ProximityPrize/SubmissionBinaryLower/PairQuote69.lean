import ProximityPrize.SubmissionBinaryLower.FlexOutsideBound63
set_option Elab.async false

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
variable {I:Type} [Fintype I] {P Q:I→ L[X]} {M p:I→ℕ}

/-- On one of two slopes, large contact forces agreement to within one order of contact. -/
def Fan72 (one:Bool) (P Q:I→ L[X]) (p a:I→ℕ) : Prop :=
 if one then shared53 P Q p else
 ∃s:I→Bool,
   (∀i j,p i=1→p j=1→s i=s j→X^2∣P i*Q j-Q i*P j) ∧
   (∀i,p i=1→s i=false→a i≤2) ∧
   (∀i j,p i=1→p j=1→s i=true→s j=true→X^(a i-1)∣P i*Q j-Q i*P j)
variable {one:Bool} {a:I→ℕ}
theorem Fan72.restrict (sh:Fan72 one P Q p a) (r:I→Prop):
 Fan72 one (fun i:Subtype r=>P i) (fun i=>Q i) (fun i=>p i) (fun i=>a i):=by
 cases one
 ·obtain ⟨s,e,h,g⟩:=sh
  exact ⟨fun i=>s i,fun i j=>e i j,fun i=>h i,fun i j=>g i j⟩
 exact fun i j=>sh i j
theorem cover72 {g:L[X][X]} {d w:ℕ} (t:Trial g d P Q p w)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (pm:∀i,4*p i≤ M i) (sh:Fan72 one P Q p a) (η:ℝ) (u:I→ℝ):
  0≤η^2*(if one then 1/2 else 2/3)+2*η*(∑i,u i*p i)+∑i,u i*(∑j,kernel P Q M i j*u j):=by
 have pm' (i:I):2*p i≤M i:=by have:=pm i;omega
 cases one
 ·obtain ⟨s,ls,_,_⟩:=sh
  have fan:fan54 P Q p 2:=by
   refine ⟨{0,1},by simp,fun i=>if s i then 1 else 0,?_,?_⟩
   ·intro i _;cases s i<;>simp
   intro i j ip jp eq
   apply ls i j ip jp
   cases e:s i <;>cases e':s j <;>simp[e,e'] at eq ⊢
  simpa [show (2:ℝ)+1=3 by norm_num,show (1:ℝ)+1=2 by norm_num] using cover54 t pq pm' fan (.inr (.inr (.inr rfl))) η u
 simpa [show (2:ℝ)+1=3 by norm_num,show (1:ℝ)+1=2 by norm_num] using cover54 t pq pm' (shared53.fan sh) (.inl rfl) η u
private theorem kernelFloor71 {p:ℕ} {i j:I} (hd:X^p∣P i*Q j-Q i*P j) (im:p≤M i) (jm:p≤M j):
 (p:ℝ)≤kernel P Q M i j:=by
 unfold kernel
 split
 ·exact_mod_cast le_min im jm
 rename_i hn
 exact_mod_cast le_min (le_min im jm) ((le_rootMultiplicity_iff hn).mpr (by simpa using hd))

private theorem twoMass72 (sh:Fan72 false P Q p a) (pm:∀i,4*p i≤M i) (am:∀i,a i≤M i)
 (pp:∀i,p i=0∨p i=1) (l:I→ℝ) (ln:∀i,0≤l i) (V:ℕ)
 (bd:∀i,p i=1→ potential (kernel P Q M) l i ≤(a i:ℝ)+V/3)
 (root:∀i j,p i=1→p j=1→X∣P i*Q j-Q i*P j):
 ∑i,l i*(p i:ℝ)≤5/3+(V:ℝ)/3:=by
 obtain ⟨s,ls,small,deep⟩:=sh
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

 have pay(i:I)(ip:p i=1)(K:ℕ)
   (tie:∀j,p j=1→s i=true→s j=true→(K:ℝ)≤kernel P Q M i j):
   (if s i then (K:ℝ)*A+B else A+2*B)≤(a i:ℝ)+(V:ℝ)/3:=by
  apply le_trans _ (bd i ip)
  let u:ℝ:=if s i then (K:ℝ) else 1
  let v:ℝ:=if s i then 1 else 2
  rw[show (if s i then (K:ℝ)*A+B else A+2*B)=u*A+v*B by cases e:s i<;>simp[u,v,e]]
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
   exact_mod_cast kernelFloor71 (ls i j ip jp (si.trans sj.symm)) (by omega) (by omega)
  ·exact mul_le_mul_of_nonneg_right lo (ln _)
  ·exact mul_le_mul_of_nonneg_right lo (ln _)
  exact mul_le_mul_of_nonneg_right (tie j jp si sj) (ln _)
 have pA:A≤1∨2*A+B≤3+(V:ℝ)/3:=by
  by_cases ex:∃i,p i=1 ∧ s i=true
  ·let U:=Finset.univ.filter (fun i=>p i=1 ∧ s i=true)
   have un:U.Nonempty:=by obtain ⟨i,h⟩:=ex; exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
   obtain ⟨i,iu,mi⟩:=Finset.exists_min_image U a un
   obtain ⟨ip,si⟩:=(Finset.mem_filter.mp iu).2
   let K:=max 2 (a i-1)
   have high (j:I)(jp:p j=1)(is:s i=true)(js:s j=true):(K:ℝ)≤kernel P Q M i j:=by
    have lm:=mi j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,jp,js⟩)
    have im:=pm i
    have jm:=pm j
    apply kernelFloor71
    ·unfold K
     rcases max_choice 2 (a i-1) with e|e<;>rw[e]
     ·exact ls i j ip jp (is.trans js.symm)
     exact deep i j ip jp is js
    ·unfold K;have:=am i;omega
    unfold K;have:=am j;omega
   have q:=pay i ip K high
   rw[if_pos si] at q
   have k2:(2:ℝ)≤K:=by exact_mod_cast le_max_left 2 (a i-1)
   have ka:(a i:ℝ)≤K+1:=by exact_mod_cast (show a i≤K+1 by unfold K;omega)
   by_cases h:A≤1
   ·exact .inl h
   right
   have t:=mul_nonneg (sub_nonneg.mpr k2) (sub_nonneg.mpr (not_le.mp h).le)
   linarith only [t,q,ka]
  have hz:A=0:=Finset.sum_eq_zero (fun i _=>if_neg (fun h=>ex ⟨i,h⟩))
  left;linarith only[hz]
 have pB:B=0∨A+2*B≤2+(V:ℝ)/3:=by
  by_cases ex:∃i,p i=1 ∧ s i=false
  ·obtain ⟨i,ip,is⟩:=ex
   have q:=pay i ip 0 (by intro j _ t;rw[is] at t;contradiction)
   rw[if_neg (by simp[is])] at q
   have hi:(a i:ℝ)≤2:=by exact_mod_cast small i ip is
   right;linarith only[hi,q]
  exact .inl (Finset.sum_eq_zero (fun i _=>if_neg (fun h=>ex ⟨i,h⟩)))
 rw[eq]
 rcases pA with u|u <;>rcases pB with v|v <;>linarith only[u,v,v0,An,Bn]
end
local notation "ι" => emb L
variable {one:Bool}
namespace Inputs
variable {I:Type} [Fintype I] {g B:L[X][X]} {d e:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w V c:ℕ}
theorem tangentPos69 [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,4*p i≤ M i) (sh:Fan72 one P Q p a) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*(if one then 1/2 else 2/3)+((c:ℝ)-6*η)*(if one then (w:ℝ)+V/3 else 5/3+V/3)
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
 have cov0:=cover72 trial v.pq pm sh
 have cov:=cov0 η
 have pp (i:I):p i=0∨p i=1:=by
  rcases trial with z|⟨_,_,_,z⟩
  ·exact .inl (z _)
  rw[z];split <;>simp
 have db:∑i,l i*(p i:ℝ)≤(if one then (w:ℝ)+V/3 else 5/3+V/3):=by
  cases one
  ·refine twoMass72 sh pm ?_ pp l ln V ?_ ?_
   ·intro i;have h:=v.cap i;rw[ks] at h;omega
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
  (pm:∀i,4*p i≤ M i) (sh:Fan72 one P Q p a) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*(if one then 1/2 else 2/3)+((c:ℝ)-6*η)*(if one then (w:ℝ)+V/3 else 5/3+V/3)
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
 exact (v.restrict r).tangentPos69 (fun i=>i.property) (fun i=>pm i) (sh.restrict r) (trial.restrict r)
  (fun i=>ks i) (fun h=>⟨(vert h).1,(vert h).2.restrict r⟩) η z le
theorem tangentFarPos69 [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,4*p i≤ M i) (sh:Fan72 one P Q p a) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (gd:g.natDegree=d) (pr:g.map (evalRingHom 0)≠0) (low:(g.coeff d).eval 0=0)
  (top:(B.coeff e).eval 0=0) (qu:∀i,(Q i).eval 0≠0)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*(if one then 1/2 else 2/3)+((c:ℝ)-6*η)*(if one then (w:ℝ)+V/3 else 5/3+V/3)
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
 have cov0:=cover72 trial v.pq pm sh
 have cov:=cov0 η
 have pp (i:I):p i=0∨p i=1:=by
  rcases trial with z|⟨_,_,_,z⟩
  ·exact .inl (z _)
  rw[z];split <;>simp
 have db:∑i,l i*(p i:ℝ)≤(if one then (w:ℝ)+V/3 else 5/3+V/3):=by
  cases one
  ·refine twoMass72 sh pm ?_ pp l ln V ?_ ?_
   ·intro i;have h:=v.cap i;rw[ks] at h;omega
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
  (pm:∀i,4*p i≤ M i) (sh:Fan72 one P Q p a) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:0< V→ B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (gd:g.natDegree=d) (pr:g.map (evalRingHom 0)≠0) (low:(g.coeff d).eval 0=0)
  (top:(B.coeff e).eval 0=0) (qu:∀i,(Q i).eval 0≠0)
  (η z:ℝ) (le:(c:ℝ)≤6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*(if one then 1/2 else 2/3)+((c:ℝ)-6*η)*(if one then (w:ℝ)+V/3 else 5/3+V/3)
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
 exact (v.restrict r).tangentFarPos69 (fun i=>i.property) (fun i=>pm i) (sh.restrict r) (trial.restrict r)
  (fun i=>ks i) (fun h=>⟨(vert h).1,(vert h).2.restrict r⟩) gd pr low top (fun i=>qu i) η z le
end Inputs
section
variable {I:Type} [Fintype I] [Infinite L] {h B:L[X][X]} {P Q:I→ L[X]} {a p:I→ℕ}
/-- The outside-root credit and the unmarked case share the same
energy bound with a separate estimate on each of the two slopes. -/
theorem lowPair69 (r:Repair h B 13 P Q a p 2 0 0 0)
 (sh:Fan72 one P Q p a) (marked:∀i,p i=1→0<a i) (z:ℝ)
 (reward:ℝ) (paid:reward=0∨reward=1∧h.map (evalRingHom 0)≠0∧(h.coeff 4).eval 0=0∧
   (B.coeff 13).eval 0=0∧∀i,(Q i).eval 0≠0):
 6*z*∑i,(a i:ℝ)+6*z*(493/250)*∑i,(p i:ℝ)-
 ((resultant h B 4 13).rootMultiplicity 0:ℝ)-
 3*z^2*∑i,∑j,kernel P Q (capW a p 0 0) i j+reward≤59/2:=by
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
 ·have v:=data.tangent69 pm sh r.trial (c:=0) (V:=0) (fun i=>by simp)
    (by omega) (493/250) z (by norm_num)
  cases one<;>norm_num[M,r0] at v ⊢ <;>linarith only [v]
 ·have v:=data.tangentFar69 pm sh r.trial (c:=0) (V:=0) (fun i=>by simp)
    (by omega) r.hdeg pr low top qu (493/250) z (by norm_num)
  cases one<;>norm_num[M,r0] at v ⊢ <;>linarith only [v]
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
private theorem slopeCost71 {y z:E} {k:ℕ} (kp:1≤k) {m₀:ℕ} (ku:k+2≤m₀)
 (src:h=C a*X^4+C b*X^2+C c)
 (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
 (fe3:(f.comp (C (C x)+X)).coeff 3=((h.comp (C (C x)+X)).coeff 2).derivative)
 (fe5:(f.comp (C (C x)+X)).coeff 5=((h.comp (C (C x)+X)).coeff 4).derivative)
 (fd:f.natDegree≤5)
 (hy:high 1 (y-φ (C x))) (hz:high 1 (z-φ (C x)))
 (hh:high m₀ (V(y) h)) (sy:V(y) f=V(y) h*d.d1 y) (sz:V(z) f=V(z) h*d.d1 z)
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
 have der:high (m₀-1) (φ (F.coeff 1)+φ (F.coeff 3)*t^2+φ (F.coeff 5)*t^4):=by
  have m:=high.diff1 N hh
  rw[hv,map_add,map_add,d.m1,d.m1,show (4:ℕ)=2*2 from rfl,pow_mul,d.sq1,d.sq1,mul_zero,mul_zero,
    zero_add,zero_add,N.map1,N.map1,N.map1,hasseDeriv_one,←pow_mul] at m
  have f5:F.coeff 5=a.derivative:=by
   change F.coeff 5=(H.coeff 4).derivative at fe5
   rw[h0] at fe5
   simpa [coeff_C_mul,coeff_X_pow,coeff_C] using fe5
  rw[f1,f3,f5]
  refine highCong71 m ?_
  ring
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
theorem slopePair69 {I:Type} {P Q:I→ L[X]} {p:I→ℕ} {y:I→ E}
  (src:h=C a*X^4+C b*X^2+C c) (cc:X^2∣h.eval (C x))
  (small:¬(X∣b∧X^3∣h.eval (C x)))
  (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (fe3:(f.comp (C (C x)+X)).coeff 3=((h.comp (C (C x)+X)).coeff 2).derivative)
  (fe5:(f.comp (C (C x)+X)).coeff 5=((h.comp (C (C x)+X)).coeff 4).derivative)
  (fd:f.natDegree≤5) (hd:h.natDegree≤4)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
  {m:I→ℕ}
  (actual:∀k,p k=1→∀n:ℕ,n≤m k→high n (V(y k) h))
  (tall:∃i,p i=1∧high 3 (V(y i) h)):
  ∃one:Bool,Fan72 one P Q p m:=by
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
 obtain ⟨i,ip,he⟩:=tall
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
 ·refine ⟨true,?_⟩
  change shared53 P Q p
  intro k l kp lp
  exact (eqs k l kp lp).mp ((first k kp).trans (first l lp).symm)
 push Not at first
 obtain ⟨j₀,jp,neq⟩:=first
 have size:=(degreeDrop66 tn deg _ (root i ip) der)
 let sh (k:I):Bool:=decide (slope k=β)
 have two (k l:I) (kp:p k=1) (lp:p l=1):
     sh k=sh l ↔ X^2∣P k*Q l-Q k*P l:=
   (palette69 _ size (root i ip) _ (root k kp) _ (root l lp)).trans (eqs k l kp lp)
 have hx (k:I)(kp:p k=1):high 1 (y k-φ (C x)):=by
  apply high.cancel (de k kp).1
  rw[mul_sub,ye,(de k kp).2,map_add,map_mul,map_mul,mul_comm _ (φ (C x)),add_sub_cancel_left]
  have b:=high.mul (high.axis (K:=L) 1) (high.basic (R k))
  rwa[pow_one,Nat.add_zero] at b
 have bn:=nonzero71 src small (hx i ip) he
 have cross (k l:I)(kp:p k=1)(lp:p l=1)(n:ℕ):high n (y k-y l) ↔ X^n∣P k*Q l-Q k*P l:=
  cross71 (ye k) (ye l) (de k kp).1 (de l lp).1

 have hitβ:sh i=true:=decide_eq_true (by rfl)
 have other:sh j₀=false:=decide_eq_false neq
 refine ⟨false,sh,fun k l kp lp=>(two k l kp lp).mp,?_,?_⟩
 ·intro k kp kf
  have si:sh k≠true:=by simp[kf]
  by_contra! hi
  have h3:=actual k kp 3 hi
  have lo:high 1 (y k-y i):=by simpa only [sub_sub_sub_cancel_right] using high.sub (hx k kp) (hx i ip)
  exact si (((two k i kp ip).mpr ((cross k i kp ip 2).mp (splitLow71 src bn he h3 lo))).trans hitβ)

 intro k l kp lp ks ls
 have nj:¬high 2 (y j₀-y k):=by
  intro hj
  have q:=(two j₀ k jp kp).mpr ((cross j₀ k jp kp 2).mp hj)
  simp[other,ks] at q
 have lj:high 1 (y j₀-y k):=by
  simpa only [sub_sub_sub_cancel_right] using high.sub (hx j₀ jp) (hx k kp)
 have rise(n:ℕ) (le:n≤m k-1):high n (y l-y k):=by
  induction n with
  | zero=>
   have b:high 2 (y l-y k):=(cross l k lp kp 2).mpr ((two l k lp kp).mp (ls.trans ks.symm))
   exact b.down (by decide)
  | succ n ih=>
   by_cases ne:n+1≤2
   ·exact ((cross l k lp kp 2).mpr ((two l k lp kp).mp (ls.trans ks.symm))).down ne
   have hk:=ih (by omega)
   by_contra nk
   have hh:=actual k kp (m k) le_rfl
   have q:=slopeCost71 N (by omega:1≤n) (by omega:n+2≤m k) src fe fe3 fe5 fd (hx k kp) (hx l lp) hh (slo k) (slo l) hk nk
   have u:=slopeCost71 N (by decide:1≤1) (by omega:1+2≤m k) src fe fe3 fe5 fd (hx k kp) (hx j₀ jp) hh (slo k) (slo j₀) lj nj
   have diff:high 1 (φ b*(d.d1 (y j₀-y l))):=by
    refine highCong71 (high.sub q u) ?_
    rw[map_sub];ring
   have ll:high 1 (y j₀-y l):=by
    simpa only [sub_sub_sub_cancel_right] using high.sub (hx j₀ jp) (hx l lp)
   have w:=bump71 N ll (high.cancel bn diff)
   apply nj
   simpa only [sub_add_sub_cancel] using high.add w (hk.down (by omega:2≤n))
 have g:=(cross l k lp kp (m k-1)).mp (rise _ le_rfl)
 rw[show P k*Q l-Q k*P l=-(P l*Q k-Q l*P k) by ring]
 exact dvd_neg.mpr g
include N in
theorem pairQuote69 {I:Type} [Fintype I] [Infinite L] {B:L[X][X]} {P Q:I→ L[X]} {m p:I→ℕ} {y:I→ E}
  (r:Repair h B 13 P Q m p 2 0 0 0)
  (src:h=C a*X^4+C b*X^2+C c) (cc:X^2∣h.eval (C x))
  (small:¬(X∣b∧X^3∣h.eval (C x)))
  (fe:(f.comp (C (C x)+X)).coeff 1=((h.comp (C (C x)+X)).coeff 0).derivative)
  (fe3:(f.comp (C (C x)+X)).coeff 3=((h.comp (C (C x)+X)).coeff 2).derivative)
  (fe5:(f.comp (C (C x)+X)).coeff 5=((h.comp (C (C x)+X)).coeff 4).derivative)
  (fd:f.natDegree≤5) (hd:h.natDegree≤4)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (ye:∀i,φ (Q i)*y i=φ (P i))
  (slo:∀i,V(y i) f=V(y i) h*d.d1 (y i))
  (hit:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
  (tall:∃i,p i=1∧high 3 (V(y i) h))
 (taller:∀i,p i=1→∀n:ℕ,n≤m i→high n (V(y i) h))
 (z:ℝ)
 (reward:ℝ) (paid:reward=0∨reward=1∧h.map (evalRingHom 0)≠0∧(h.coeff 4).eval 0=0∧
   (B.coeff 13).eval 0=0∧∀i,(Q i).eval 0≠0):
 6*z*∑i,(m i:ℝ)+6*z*(493/250)*∑i,(p i:ℝ)-
 ((resultant h B 4 13).rootMultiplicity 0:ℝ)-
 3*z^2*∑i,∑j,kernel P Q (capW m p 0 0) i j+reward≤59/2:=by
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
 obtain ⟨one,sh⟩:=slopePair69 N src cc small fe fe3 fe5 fd hd pq ye slo hit taller tall
 exact lowPair69 r sh marked z reward paid
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end

import ProximityPrize.SubmissionBinaryLower.FlexLowZero60
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucH.Push
open Polynomial ucD.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
variable {m:Measure L} {g B:L[X][X]} {d e:ℕ}
section
theorem M6W (m:Measure L) {p:L[X]} (low:p.eval 0=0):
  Aeo m (ι p) 1:=by
  have a:X^1∣p:=by simpa using dvd_iff_isRoot.mpr (show p.IsRoot 0 from low)
  simpa only [Nat.cast_one] using DnU m a
theorem JsK [Infinite L] (h:Fac m g d) (gd:g.natDegree=d)
  (pr:g.map (evalRingHom 0)≠0) (low:(g.coeff d).eval 0=0):
  1<=∑i,min 1 (m.val (h.α i).y):=by
  have gn:g≠0:=by intro e;rw[e,Polynomial.map_zero] at pr;contradiction
  have cn:g.coeff d≠0:=by rw[<-gd];exact leadingCoeff_ne_zero.mpr gn
  have k:=M6W m low |>.val (Clk cn)
  have n:=Clk cn
  have eq:=h.anyValue 1 0
  simp only[Ier,coeff_map,one_mul,zero_mul,sub_zero] at eq
  rw[eq] at n k
  have pn:=right_ne_zero_of_mul n
  have yn:=Finset.prod_ne_zero_iff.mp pn
  rw[m.prod h.nz pn,h.FH6 gd.le pr,zero_add,Aeo.prod_val _ _ yn] at k
  by_cases Qm:∃i,1<=m.val (h.α i).y
  .obtain ⟨i,hi⟩:=Qm
   have b (j:Fin d) (_:j∈Finset.univ):0<=min 1 (m.val (h.α j).y):=
    le_min zero_le_one ((h.α j).oky.val (yn j (Finset.mem_univ _)))
   exact (le_min le_rfl hi).trans (Finset.single_le_sum b (Finset.mem_univ _))
  push Not at Qm
  simpa only [fun i=>min_eq_right (Qm i).le] using k
theorem S2t (u:BkD m) (low:(B.coeff e).eval 0=0) (tp:0<=m.val u.y)
  (ne:form (B.map ι) e u.x u.y≠0):
  min 1 (m.val u.y)<=m.val (form (B.map ι) e u.x u.y):=by
  refine Aeo.val ?_ ne
  unfold form
  refine Aeo.sum _ fun i hi=>?_
  rw[coeff_map]
  have x0:Aeo m (u.x^i) 0:=by simpa using u.okx.pow i
  by_cases j:i=e
  .subst i
   rw[Nat.sub_self,pow_zero,mul_one]
   exact ((M6W m low).mul x0).mono (by simp)
  have h:=Finset.mem_range.mp hi
  have yt:Aeo m (u.y^(e-i)) (min 1 (m.val u.y)):=by
   have w:(1:ℝ)<=((e-i:ℕ):ℝ):=by exact_mod_cast (show 1<=e-i by omega)
   exact ((show Aeo m u.y (m.val u.y) from .inr le_rfl).pow (e-i)).mono
    ((min_le_right _ _).trans (le_mul_of_one_le_left tp w))
  exact ((Aeo.OJ m _).dot x0).dot yt
theorem Ms3 (a b:AOX m) (pos:0<m.val a.pt.y)
  (hz:b.pt.y≠0/\m.val b.pt.y=0):¬0<a.depth b:=by
   intro h
   let r:AOX m:=⟨X4 m,1,one_pos⟩
   have ra:0<r.depth a:=by
    rw[AOX.Wu]
    simp only[r,X4,BkD.det,one_mul,zero_mul,sub_zero]
    exact .inr pos
   have rb:0<r.depth b:=(lt_min ra h).trans_le ((AOX.AaP m).tree r a b)
   rw[AOX.Wu] at rb
   simp only[r,X4,BkD.det,one_mul,zero_mul,sub_zero] at rb
   exact (lt_irrefl 0) ((rb.resolve_left hz.1).trans_le hz.2.le)
namespace AqX
variable {I:Type} {P Q:I->L[X]} {a k M:I->ℕ}
theorem JrX [Infinite L] (v:AqX g B d e P Q a k M) (m:Measure L) (pos:∀i,0<M i)
  (h:Fac m g d) (r:UO h) {R:ℝ} (rp:0<R) (mr:∀i,(M i:ℝ)<=R)
  (low:(B.coeff e).eval 0=0) (qu:∀i,(Q i).eval 0≠0) (j:Fin d):
  (AOX.AaP m).UZ (v.tag m pos) (fun i=>2*(a i:ℝ)+k i) (h.points R rp j)
   (m.val (form (B.map ι) e (h.α j).x (h.α j).y)-min 1 (m.val (h.α j).y)) (Fin e):=by
  by_cases p:0<m.val (h.α j).y
  case neg=>
   obtain ⟨b,β,bn,ask,X7⟩:=v.DPE m pos h r rp mr j
   exact ⟨b,β,bn,ask,X7.trans (by linarith only[min_le_right (1:ℝ) (m.val (h.α j).y),le_of_not_gt p])⟩
  let s:AOX m:=⟨AAq m 0,1,one_pos⟩
  have sp:s.pt.y≠0/\m.val s.pt.y=0:=⟨one_ne_zero,Aeo.one m⟩
  have so:¬0<(h.points R rp j).depth s:=Ms3 _ _ p sp
  have nz:(AOX.AaP m).d (h.points R rp j) s=0:=le_antisymm (le_of_not_gt so) ((AOX.AaP m).nn _ _)
  refine ⟨0,fun _=>s,le_rfl,fun i e=>(Ms3 (h.points R rp j) (v.tag m pos i) p
     (normalized m (qu i)) e).elim,?_⟩
  simp only[nz,Finset.sum_const_zero,add_zero,sub_nonneg]
  exact S2t _ low p.le ((AFp h r v.bd v.rn).1 j)
end AqX
end
namespace AqX
variable {I:Type} [Fintype I] {g B:L[X][X]} {d e:ℕ} {P Q:I->L[X]}
  {a p k M:I->ℕ} {w V c:ℕ}
theorem S2B [Infinite L] (v:AqX g B d e P Q a k M) (pos:∀i,0<M i)
  (pm:∀i,2*p i<=M i) (sh:ByJ P Q p 3) (AUK:ABt g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (A6x:0<V->B.map (evalRingHom 0)≠0/\BkL g B d e P Q a k)
  (gd:g.natDegree=d) (pr:g.map (evalRingHom 0)≠0) (low:(g.coeff d).eval 0=0)
  (top:(B.coeff e).eval 0=0) (qu:∀i,(Q i).eval 0≠0)
  (η z:ℝ) (le:(c:ℝ)<=6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((3:ℝ)/(3+1))+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  ≤((resultant g B d e).rootMultiplicity 0:ℝ)-1+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain ⟨m,_⟩:=uqR L
 obtain ⟨h,r⟩:=C6U m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0<R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)<=R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M=
   fun i j=>(AOX.AaP m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have ex (i:I):(a i:ℝ)+V/3=m.val h.z+V/3+
   ∑j,(AOX.AaP m).d (v.tag m pos i) (h.points R rp j):=by
  rw[v.exacts m pos h rp mr i]
  change _=_+∑j,(v.tag m pos i).depth (h.points R rp j)
  ring
 have vn:0<=(V:ℝ)/3:=by positivity
 obtain ⟨l,ln,lv,lu,lc⟩:=(AOX.AaP m).DD0 (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ)+V/3)
  (h.points R rp) (m.val h.z+V/3)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y)-min 1 (m.val (h.α j).y))
  (add_nonneg h.nn vn) ex (v.JrX m pos h r rp mr top qu)
  (by
   intro up
   by_cases vh:0<V
   .exact v.EGT m pos (A6x vh).2 rp mr (A6x vh).1
   have vv:V=0:=Nat.eq_zero_of_not_pos vh
   exact v.DPF m pos h rp mr (by simpa [vv] using up))
 have cov:=ux5 AUK v.pq pm sh (.inr (.inr (.inl rfl))) η
 norm_num only [Nat.cast_ofNat] at cov
 rw[eq] at cov ⊢
 refine u1G (D:=fun i j=>(AOX.AaP m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>AOX.sym _ _) lv _ _ _ _ _ _ (AUK.upper v m pos h rp vn ln lu) ?_ le (by norm_num;exact cov)
 apply le_trans _ (lc.trans _)
 .apply Finset.sum_le_sum
  intro i _
  rw[ks]
  push_cast
  exact le_of_eq (by ring)
 .have eq:=(AFp h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  rw[Finset.sum_sub_distrib]
  linarith only[eq,JsK h gd pr low]
theorem S19 [Infinite L] (v:AqX g B d e P Q a k M)
  (pm:∀i,2*p i<=M i) (sh:ByJ P Q p 3) (AUK:ABt g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (A6x:0<V->B.map (evalRingHom 0)≠0/\BkL g B d e P Q a k)
  (gd:g.natDegree=d) (pr:g.map (evalRingHom 0)≠0) (low:(g.coeff d).eval 0=0)
  (top:(B.coeff e).eval 0=0) (qu:∀i,(Q i).eval 0≠0)
  (η z:ℝ) (le:(c:ℝ)<=6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((3:ℝ)/(3+1))+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  ≤((resultant g B d e).rootMultiplicity 0:ℝ)-1+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 let r:=fun i=>0<M i
 letI:DecidablePred r:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I) (hi:¬r i):M i=0:=Nat.eq_zero_of_not_pos hi
 have sm (i:I) (hi:¬r i):(a i:ℝ)+V/3=0:=by
  have hc:=v.Kw i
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
 exact (v.restrict r).S2B (fun i=>i.property) (fun i=>pm i) (sh.restrict r) (AUK.restrict r)
  (fun i=>ks i) (fun h=>⟨(A6x h).1,(A6x h).2.restrict r⟩) gd pr low top (fun i=>qu i) η z le
theorem S2E [Infinite L] (v:AqX g B d e P Q a k M) (pos:∀i,0<M i)
  (pm:∀i,2*p i<=M i) (sh:ByJ P Q p 2) (AUK:ABt g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (A6x:0<V->B.map (evalRingHom 0)≠0/\BkL g B d e P Q a k)
  (gd:g.natDegree=d) (pr:g.map (evalRingHom 0)≠0) (low:(g.coeff d).eval 0=0)
  (top:(B.coeff e).eval 0=0) (qu:∀i,(Q i).eval 0≠0)
  (η z:ℝ) (le:(c:ℝ)<=6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((2:ℝ)/(2+1))+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  ≤((resultant g B d e).rootMultiplicity 0:ℝ)-1+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain ⟨m,_⟩:=uqR L
 obtain ⟨h,r⟩:=C6U m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0<R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)<=R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M=
   fun i j=>(AOX.AaP m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have ex (i:I):(a i:ℝ)+V/3=m.val h.z+V/3+
   ∑j,(AOX.AaP m).d (v.tag m pos i) (h.points R rp j):=by
  rw[v.exacts m pos h rp mr i]
  change _=_+∑j,(v.tag m pos i).depth (h.points R rp j)
  ring
 have vn:0<=(V:ℝ)/3:=by positivity
 obtain ⟨l,ln,lv,lu,lc⟩:=(AOX.AaP m).DD0 (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ)+V/3)
  (h.points R rp) (m.val h.z+V/3)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y)-min 1 (m.val (h.α j).y))
  (add_nonneg h.nn vn) ex (v.JrX m pos h r rp mr top qu)
  (by
   intro up
   by_cases vh:0<V
   .exact v.EGT m pos (A6x vh).2 rp mr (A6x vh).1
   have vv:V=0:=Nat.eq_zero_of_not_pos vh
   exact v.DPF m pos h rp mr (by simpa [vv] using up))
 have cov:=ux5 AUK v.pq pm sh (.inr (.inr (.inr rfl))) η
 norm_num only [Nat.cast_ofNat] at cov
 rw[eq] at cov ⊢
 refine u1G (D:=fun i j=>(AOX.AaP m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>AOX.sym _ _) lv _ _ _ _ _ _ (AUK.upper v m pos h rp vn ln lu) ?_ le (by norm_num;exact cov)
 apply le_trans _ (lc.trans _)
 .apply Finset.sum_le_sum
  intro i _
  rw[ks]
  push_cast
  exact le_of_eq (by ring)
 .have eq:=(AFp h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  rw[Finset.sum_sub_distrib]
  linarith only[eq,JsK h gd pr low]
theorem S2D [Infinite L] (v:AqX g B d e P Q a k M)
  (pm:∀i,2*p i<=M i) (sh:ByJ P Q p 2) (AUK:ABt g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (A6x:0<V->B.map (evalRingHom 0)≠0/\BkL g B d e P Q a k)
  (gd:g.natDegree=d) (pr:g.map (evalRingHom 0)≠0) (low:(g.coeff d).eval 0=0)
  (top:(B.coeff e).eval 0=0) (qu:∀i,(Q i).eval 0≠0)
  (η z:ℝ) (le:(c:ℝ)<=6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((2:ℝ)/(2+1))+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  ≤((resultant g B d e).rootMultiplicity 0:ℝ)-1+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 let r:=fun i=>0<M i
 letI:DecidablePred r:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I) (hi:¬r i):M i=0:=Nat.eq_zero_of_not_pos hi
 have sm (i:I) (hi:¬r i):(a i:ℝ)+V/3=0:=by
  have hc:=v.Kw i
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
 exact (v.restrict r).S2E (fun i=>i.property) (fun i=>pm i) (sh.restrict r) (AUK.restrict r)
  (fun i=>ks i) (fun h=>⟨(A6x h).1,(A6x h).2.restrict r⟩) gd pr low top (fun i=>qu i) η z le
end AqX
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end

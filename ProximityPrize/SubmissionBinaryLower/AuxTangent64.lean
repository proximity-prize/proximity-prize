import ProximityPrize.SubmissionBinaryLower.FlexLowZero60
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Gy.Push
open Polynomial Ew.afk
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
variable {m:Measure L}{g B:L[X][X]}{d e:ℕ}
section
lemma hTT(m:Measure L){p:L[X]}(b:p.eval 0=0):
 af2 m (ι p) 1:=by
 have a:X^1∣p:=by simpa using dvd_iff_isRoot.mpr (show p.IsRoot 0 from b)
 simpa only[Nat.cast_one] using bzW m a
lemma fwy[Infinite L](h:Fac m g d)(o:g.natDegree=d)
  (q:g.map (evalRingHom 0)≠0)(c:(g.coeff d).eval 0=0):
  1<=∑i,min 1 (m.val (h.α i).y):=by
  have s:g≠0:=by intro e;rw[e,Polynomial.map_zero] at q;contradiction
  have f:g.coeff d≠0:=by rw[<-o];exact leadingCoeff_ne_zero.mpr s
  have k:=hTT m c |>.val (a0H f)
  have n:=a0H f
  have l:=h.fSv 1 0
  simp only[esi,coeff_map,one_mul,zero_mul,sub_zero] at l
  rw[l] at n k
  have p:=right_ne_zero_of_mul n
  have r:=Finset.prod_ne_zero_iff.mp p
  rw[m.prod h.nz p,h.ceL o.le q,zero_add,af2.prod_val _ _ r] at k
  by_cases a:∃i,1<=m.val (h.α i).y
  ·obtain⟨i,hi⟩:=a
   have b (j:Fin d)(_:j∈Finset.univ):0<=min 1 (m.val (h.α j).y):=
    le_min zero_le_one ((h.α j).oky.val (r j (Finset.mem_univ _)))
   exact(le_min le_rfl hi).trans (Finset.single_le_sum b (Finset.mem_univ _))
  push Not at a
  simpa only[fun i=>min_eq_right (a i).le] using k
lemma mMe(u:aAk m)(a:(B.coeff e).eval 0=0)(f:0<=m.val u.y)
  (d:form (B.map ι) e u.x u.y≠0):
  min 1 (m.val u.y)<=m.val (form (B.map ι) e u.x u.y):=by
  refine af2.val ?_ d
  unfold form
  refine af2.sum _ fun i c=>?_
  rw[coeff_map]
  have b:af2 m (u.x^i) 0:=by simpa using u.okx.pow i
  by_cases j:i=e
  ·subst i
   rw[Nat.sub_self,pow_zero,mul_one]
   exact((hTT m a).mul b).mono (by simp)
  have h:=Finset.mem_range.mp c
  have g:af2 m (u.y^(e-i)) (min 1 (m.val u.y)):=by
   have w:(1:ℝ)<=((e-i:ℕ):ℝ):=by exact_mod_cast (show 1<=e-i by omega)
   exact((show af2 m u.y (m.val u.y) from .inr le_rfl).pow (e-i)).mono
    ((min_le_right _ _).trans (le_mul_of_one_le_left f w))
  exact((af2.Bk m _).dot b).dot g
lemma hD2(a b:aaY m)(c:0<m.val a.pt.y)
 (e:b.pt.y≠0/\m.val b.pt.y=0):¬0<a.depth b:=by
  intro h
  let r:aaY m:=⟨HZ m,1,one_pos⟩
  have f:0<r.depth a:=by
   rw[aaY.KI]
   simp only[r,HZ,aAk.det,one_mul,zero_mul,sub_zero]
   exact .inr c
  have d:0<r.depth b:=(lt_min f h).trans_le ((aaY.aeH m).tree r a b)
  rw[aaY.KI] at d
  simp only[r,HZ,aAk.det,one_mul,zero_mul,sub_zero] at d
  exact(lt_irrefl 0) ((d.resolve_left e.1).trans_le e.2.le)
namespace aiO
variable {I:Type}{P Q:I->L[X]}{a k M:I->ℕ}
lemma fvz[Infinite L](v:aiO g B d e P Q a k M)(m:Measure L)(c:∀i,0< M i)
  (h:Fac m g d)(r:sV h){R:ℝ}(f:0< R)(n:∀i,(M i:ℝ)<=R)
  (l:(B.coeff e).eval 0=0)(q:∀i,(Q i).eval 0≠0)(j:Fin d):
  (aaY.aeH m).hit (v.tag m c) (fun i=>2*(a i:ℝ)+k i) (h.points R f j)
   (m.val (form (B.map ι) e (h.α j).x (h.α j).y)-min 1 (m.val (h.α j).y)) (Fin e):=by
  by_cases p:0<m.val (h.α j).y
  case neg=>
   obtain⟨b,β,bn,ask,MS⟩:=v.bhI m c h r f n j
   exact⟨b,β,bn,ask,MS.trans (by linarith only[min_le_right (1:ℝ) (m.val (h.α j).y),le_of_not_gt p])⟩
  let s:aaY m:=⟨seed m 0,1,one_pos⟩
  have u:s.pt.y≠0/\m.val s.pt.y=0:=⟨one_ne_zero,af2.one m⟩
  have t:¬0<(h.points R f j).depth s:=hD2 _ _ p u
  have o:(aaY.aeH m).d (h.points R f j) s=0:=le_antisymm (le_of_not_gt t) ((aaY.aeH m).nn _ _)
  refine⟨0,fun _=>s,le_rfl,fun i e=>(hD2 (h.points R f j) (v.tag m c i) p
     (normalized m (q i)) e).elim,?_⟩
  simp only[o,Finset.sum_const_zero,add_zero,sub_nonneg]
  exact mMe _ l p.le ((OT h r v.bd v.rn).1 j)
end aiO
end
namespace aiO
variable {I:Type} [Fintype I]{g B:L[X][X]}{d e:ℕ}{P Q:I->L[X]}
 {a p k M:I->ℕ}{w V c:ℕ}
lemma mK6[Infinite L](v:aiO g B d e P Q a k M)(b:∀i,0< M i)
  (N:∀i,2*p i<=M i)(sh:aHz P Q p 3)(n:KO g d P Q p w)
  (J:∀i,k i=a i+V+c*p i)
  (q:0< V->B.map (evalRingHom 0)≠0/\aEi g B d e P Q a k)
  (gd:g.natDegree=d)(O:g.map (evalRingHom 0)≠0)(A:(g.coeff d).eval 0=0)
  (top:(B.coeff e).eval 0=0)(S:∀i,(Q i).eval 0≠0)
  (η z:ℝ)(K:(c:ℝ)<=6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((3:ℝ)/(3+1))+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  <= ((resultant g B d e).rootMultiplicity 0:ℝ)-1+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain⟨m,_⟩:=uqR L
 obtain⟨h,r⟩:=a89 m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have o:0< R:=by unfold R;positivity
 have u (i:I):(M i:ℝ)<=R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have t:kernel P Q M=
   fun i j=>(aaY.aeH m).d (v.tag m b i) (v.tag m b j):=by
  ext i j;exact(v.depth m b i j).symm
 have H (i:I):(a i:ℝ)+V/3=m.val h.z+V/3 +
   ∑j,(aaY.aeH m).d (v.tag m b i) (h.points R o j):=by
  rw[v.exacts m b h o u i]
  change _=_ + ∑j,(v.tag m b i).depth (h.points R o j)
  ring
 have G:0<=(V:ℝ)/3:=by positivity
 obtain⟨l,ln,lv,lu,lc⟩:=(aaY.aeH m).bcC (F:=Fin e)
  (v.tag m b) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ)+V/3)
  (h.points R o) (m.val h.z+V/3)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y)-min 1 (m.val (h.α j).y))
  (add_nonneg h.nn G) H (v.fvz m b h r o u top S)
  (by
   intro T
   by_cases C:0< V
   ·exact v.bOi m b (q C).2 o u (q C).1
   have U:V=0:=Nat.eq_zero_of_not_pos C
   exact v.bcF m b h o u (by simpa [U] using T))
 have s:=ux5 n v.pq N sh (.inr (.inr (.inl rfl))) η
 norm_num only[Nat.cast_ofNat] at s
 rw[t] at s ⊢
 refine u1G (D:=fun i j=>(aaY.aeH m).d (v.tag m b i) (v.tag m b j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>aaY.sym _ _) lv _ _ _ _ _ _ (n.upper v m b h o G ln lu) ?_ K (by norm_num;exact s)
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  rw[J]
  push_cast
  exact le_of_eq (by ring)
 ·have t:=(OT h r v.bd v.rn).2
  rw[Fintype.card_fin] at t ⊢
  rw[Finset.sum_sub_distrib]
  linarith only[t,fwy h gd O A]
lemma mK4[Infinite L](v:aiO g B d e P Q a k M)
  (o:∀i,2*p i<=M i)(sh:aHz P Q p 3)(f:KO g d P Q p w)
  (n:∀i,k i=a i+V+c*p i)
  (b:0< V->B.map (evalRingHom 0)≠0/\aEi g B d e P Q a k)
  (q:g.natDegree=d)(u:g.map (evalRingHom 0)≠0)(m:(g.coeff d).eval 0=0)
  (top:(B.coeff e).eval 0=0)(x:∀i,(Q i).eval 0≠0)
  (η z:ℝ)(t:(c:ℝ)<=6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((3:ℝ)/(3+1))+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  <= ((resultant g B d e).rootMultiplicity 0:ℝ)-1+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 let r:=fun i=>0< M i
 letI:DecidablePred r:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I)(hi:¬r i):M i=0:=Nat.eq_zero_of_not_pos hi
 have A (i:I)(hi:¬r i):(a i:ℝ)+V/3=0:=by
  have l:=v.cap i
  rw[n,zero i hi] at l
  simp[show a i=0 by omega,show V=0 by omega]
 have D (i:I)(hi:¬r i):(p i:ℝ)=0:=by
  have l:=o i;rw[zero i hi] at l
  simp[show p i=0 by omega]
 have C (i:I)(hi:¬r i):(∑j,kernel P Q M i j)=0:=by
  simp[kernel,zero i hi]
 have y (i:I):(∑j,kernel P Q M i j)=∑j:Subtype r,kernel P Q M i j:=
  trim r _ (fun j s=>by simp[kernel,zero j s])
 rw[trim r _ A,trim r _ D,trim r _ C]
 simp only[y]
 exact(v.restrict r).mK6 (fun i=>i.property) (fun i=>o i) (sh.restrict r) (f.restrict r)
  (fun i=>n i) (fun h=>⟨(b h).1,(b h).2.restrict r⟩) q u m top (fun i=>x i) η z t
lemma mK9[Infinite L](v:aiO g B d e P Q a k M)(b:∀i,0< M i)
  (N:∀i,2*p i<=M i)(sh:aHz P Q p 2)(n:KO g d P Q p w)
  (J:∀i,k i=a i+V+c*p i)
  (q:0< V->B.map (evalRingHom 0)≠0/\aEi g B d e P Q a k)
  (gd:g.natDegree=d)(O:g.map (evalRingHom 0)≠0)(A:(g.coeff d).eval 0=0)
  (top:(B.coeff e).eval 0=0)(S:∀i,(Q i).eval 0≠0)
  (η z:ℝ)(K:(c:ℝ)<=6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((2:ℝ)/(2+1))+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  <= ((resultant g B d e).rootMultiplicity 0:ℝ)-1+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain⟨m,_⟩:=uqR L
 obtain⟨h,r⟩:=a89 m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have o:0< R:=by unfold R;positivity
 have u (i:I):(M i:ℝ)<=R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have t:kernel P Q M=
   fun i j=>(aaY.aeH m).d (v.tag m b i) (v.tag m b j):=by
  ext i j;exact(v.depth m b i j).symm
 have H (i:I):(a i:ℝ)+V/3=m.val h.z+V/3 +
   ∑j,(aaY.aeH m).d (v.tag m b i) (h.points R o j):=by
  rw[v.exacts m b h o u i]
  change _=_ + ∑j,(v.tag m b i).depth (h.points R o j)
  ring
 have G:0<=(V:ℝ)/3:=by positivity
 obtain⟨l,ln,lv,lu,lc⟩:=(aaY.aeH m).bcC (F:=Fin e)
  (v.tag m b) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ)+V/3)
  (h.points R o) (m.val h.z+V/3)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y)-min 1 (m.val (h.α j).y))
  (add_nonneg h.nn G) H (v.fvz m b h r o u top S)
  (by
   intro T
   by_cases C:0< V
   ·exact v.bOi m b (q C).2 o u (q C).1
   have U:V=0:=Nat.eq_zero_of_not_pos C
   exact v.bcF m b h o u (by simpa [U] using T))
 have s:=ux5 n v.pq N sh (.inr (.inr (.inr rfl))) η
 norm_num only[Nat.cast_ofNat] at s
 rw[t] at s ⊢
 refine u1G (D:=fun i j=>(aaY.aeH m).d (v.tag m b i) (v.tag m b j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>aaY.sym _ _) lv _ _ _ _ _ _ (n.upper v m b h o G ln lu) ?_ K (by norm_num;exact s)
 apply le_trans _ (lc.trans _)
 ·apply Finset.sum_le_sum
  intro i _
  rw[J]
  push_cast
  exact le_of_eq (by ring)
 ·have t:=(OT h r v.bd v.rn).2
  rw[Fintype.card_fin] at t ⊢
  rw[Finset.sum_sub_distrib]
  linarith only[t,fwy h gd O A]
lemma mK8[Infinite L](v:aiO g B d e P Q a k M)
  (o:∀i,2*p i<=M i)(sh:aHz P Q p 2)(f:KO g d P Q p w)
  (n:∀i,k i=a i+V+c*p i)
  (b:0< V->B.map (evalRingHom 0)≠0/\aEi g B d e P Q a k)
  (q:g.natDegree=d)(u:g.map (evalRingHom 0)≠0)(m:(g.coeff d).eval 0=0)
  (top:(B.coeff e).eval 0=0)(x:∀i,(Q i).eval 0≠0)
  (η z:ℝ)(t:(c:ℝ)<=6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((2:ℝ)/(2+1))+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  <= ((resultant g B d e).rootMultiplicity 0:ℝ)-1+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 let r:=fun i=>0< M i
 letI:DecidablePred r:=fun i=>Nat.decLt 0 (M i)
 have zero (i:I)(hi:¬r i):M i=0:=Nat.eq_zero_of_not_pos hi
 have A (i:I)(hi:¬r i):(a i:ℝ)+V/3=0:=by
  have l:=v.cap i
  rw[n,zero i hi] at l
  simp[show a i=0 by omega,show V=0 by omega]
 have D (i:I)(hi:¬r i):(p i:ℝ)=0:=by
  have l:=o i;rw[zero i hi] at l
  simp[show p i=0 by omega]
 have C (i:I)(hi:¬r i):(∑j,kernel P Q M i j)=0:=by
  simp[kernel,zero i hi]
 have y (i:I):(∑j,kernel P Q M i j)=∑j:Subtype r,kernel P Q M i j:=
  trim r _ (fun j s=>by simp[kernel,zero j s])
 rw[trim r _ A,trim r _ D,trim r _ C]
 simp only[y]
 exact(v.restrict r).mK9 (fun i=>i.property) (fun i=>o i) (sh.restrict r) (f.restrict r)
  (fun i=>n i) (fun h=>⟨(b h).1,(b h).2.restrict r⟩) q u m top (fun i=>x i) η z t

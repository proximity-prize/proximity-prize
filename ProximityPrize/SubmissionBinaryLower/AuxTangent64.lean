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
lemma uBPP (m:Measure L) {p:L[X]}(b:p.eval 0=0):
  richV m (ι p) 1:=by
  have a:X^1∣p:=by simpa using dvd_iff_isRoot.mpr (show p.IsRoot 0 from b)
  simpa only [Nat.cast_one] using atLeast m a
lemma uAmw [Infinite L](h:Fac m g d)(f:g.natDegree=d)(o:g.map (evalRingHom 0)≠0)(p:(g.coeff d).eval 0=0):
  1<=∑i,min 1 (m.val (h.α i).y):=by
  have q:g≠0:=by intro e;rw[e,Polynomial.map_zero] at o;contradiction
  have a:g.coeff d≠0:=by rw[<-f];exact leadingCoeff_ne_zero.mpr q
  have k:=uBPP m p |>.val (inj0 a)
  have n:=inj0 a;have c:=h.anyValue 1 0;simp only[form_far,coeff_map,one_mul,zero_mul,sub_zero] at c;rw[c] at n k;have l:=right_ne_zero_of_mul n;have yn:=Finset.prod_ne_zero_iff.mp l;rw[m.prod h.nz l,h.noCost f.le o,zero_add,richV.prod_val _ _ yn] at k
  by_cases big:∃i,1<=m.val (h.α i).y
  .obtain ⟨i,hi⟩:=big
   have b (j:Fin d) (_:j∈Finset.univ):0<=min 1 (m.val (h.α j).y):=
    le_min zero_le_one ((h.α j).oky.val (yn j (Finset.mem_univ _)))
   exact (le_min le_rfl hi).trans (Finset.single_le_sum b (Finset.mem_univ _))
  push Not at big
  simpa only [fun i=>min_eq_right (big i).le] using k
lemma uDjH (u:Pair m)(a:(B.coeff e).eval 0=0)(c:0<=m.val u.y)(b:form (B.map ι) e u.x u.y≠0):
  min 1 (m.val u.y)<=m.val (form (B.map ι) e u.x u.y):=by
  refine richV.val ?_ b;unfold form;refine richV.sum _ fun i hi=>?_
  rw[coeff_map];have x0:richV m (u.x^i) 0:=by simpa using u.okx.pow i
  by_cases j:i=e
  .subst i
   rw[Nat.sub_self,pow_zero,mul_one];exact ((uBPP m a).mul x0).mono (by simp)
  have h:=Finset.mem_range.mp hi
  have d:richV m (u.y^(e-i)) (min 1 (m.val u.y)):=by
   have w:(1:ℝ)<=((e-i:ℕ):ℝ):=by exact_mod_cast (show 1<=e-i by omega)
   exact ((show richV m u.y (m.val u.y) from .inr le_rfl).pow (e-i)).mono
    ((min_le_right _ _).trans (le_mul_of_one_le_left c w))
  exact ((richV.pol m _).dot x0).dot d
lemma uAo9 (a b:Point m)(e:0<m.val a.pt.y)(d:b.pt.y≠0/\m.val b.pt.y=0):¬0<a.depth b:=by
   intro h;let r:Point m:=⟨far m,1,one_pos⟩
   have f:0<r.depth a:=by
    rw[Point.near];simp only[r,far,Pair.det,one_mul,zero_mul,sub_zero];exact .inr e
   have c:0<r.depth b:=(lt_min f h).trans_le ((Point.paths m).tree r a b);rw[Point.near] at c;simp only[r,far,Pair.det,one_mul,zero_mul,sub_zero] at c;exact (lt_irrefl 0) ((c.resolve_left d.1).trans_le d.2.le)
namespace Inputs
variable {I:Type} {P Q:I-> L[X]} {a k M:I->ℕ}
lemma uAlW [Infinite L](v:Inputs g B d e P Q a k M)(m:Measure L)(f:∀i,0< M i)(h:Fac m g d)(r:Covers h) {R:ℝ}(c:0< R)(n:∀i,(M i:ℝ)<= R)(l:(B.coeff e).eval 0=0)(q:∀i,(Q i).eval 0≠0)(j:Fin d):
  (Point.paths m).hit (v.tag m f) (fun i=>2*(a i:ℝ)+k i) (h.points R c j)
   (m.val (form (B.map ι) e (h.α j).x (h.α j).y)-min 1 (m.val (h.α j).y)) (Fin e):=by
  by_cases p:0<m.val (h.α j).y
  case neg=>
   obtain ⟨b,β,bn,ask,price⟩:=v.chargeRoot m f h r c n j;exact ⟨b,β,bn,ask,price.trans (by linarith only[min_le_right (1:ℝ) (m.val (h.α j).y),le_of_not_gt p])⟩
  let s:Point m:=⟨seed m 0,1,one_pos⟩;have sp:s.pt.y≠0/\m.val s.pt.y=0:=⟨one_ne_zero,richV.one m⟩;have t:¬0<(h.points R c j).depth s:=uAo9 _ _ p sp;have o:(Point.paths m).d (h.points R c j) s=0:=le_antisymm (le_of_not_gt t) ((Point.paths m).nn _ _)
  refine ⟨0,fun _=>s,le_rfl,fun i e=>(uAo9 (h.points R c j) (v.tag m f i) p
     (normalized m (q i)) e).elim,?_⟩
  simp only[o,Finset.sum_const_zero,add_zero,sub_nonneg];exact uDjH _ l p.le ((credit h r v.bd v.rn).1 j)
end Inputs
end
namespace Inputs
variable {I:Type} [Fintype I] {g B:L[X][X]} {d e:ℕ} {P Q:I-> L[X]}
  {a p k M:I->ℕ} {w V c:ℕ}
lemma uDhu [Infinite L](v:Inputs g B d e P Q a k M)(b:∀i,0< M i)(pm:∀i,2*p i<= M i)(sh:fan54 P Q p 3)(aa:Trial g d P Q p w)(ks:∀i,k i=a i+V+c*p i)(ab:0< V-> B.map (evalRingHom 0)≠0/\Seal g B d e P Q a k)(gd:g.natDegree=d)(pr:g.map (evalRingHom 0)≠0)(ac:(g.coeff d).eval 0=0)(top:(B.coeff e).eval 0=0)(qu:∀i,(Q i).eval 0≠0)(η z:ℝ)(le:(c:ℝ)<=6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((3:ℝ)/(3+1))+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)-1+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain ⟨m,_⟩:=uqR L;obtain ⟨h,r⟩:=fac_pad m v.gn v.gd;let R:ℝ:=1+∑i,(M i:ℝ);have n:0< R:=by unfold R;positivity
 have q (i:I):(M i:ℝ)<= R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have o:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m b i) (v.tag m b j):=by
  ext i j;exact (v.depth m b i j).symm
 have ex (i:I):(a i:ℝ)+V/3=m.val h.z+V/3 +
   ∑j,(Point.paths m).d (v.tag m b i) (h.points R n j):=by
  rw[v.exacts m b h n q i];change _=_ + ∑j,(v.tag m b i).depth (h.points R n j);ring
 have vn:0<=(V:ℝ)/3:=by positivity
 obtain ⟨l,ln,lv,lu,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m b) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ)+V/3)
  (h.points R n) (m.val h.z+V/3)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y)-min 1 (m.val (h.α j).y))
  (add_nonneg h.nn vn) ex (v.uAlW m b h r n q top qu)
  (by
   intro up
   by_cases t:0< V
   .exact v.chargeExtra m b (ab t).2 n q (ab t).1
   have vv:V=0:=Nat.eq_zero_of_not_pos t;exact v.chargeVert m b h n q (by simpa [vv] using up))
 have s:=ux5 aa v.pq pm sh (.inr (.inr (.inl rfl))) η;norm_num only [Nat.cast_ofNat] at s;rw[o] at s ⊢
 refine u1G (D:=fun i j=>(Point.paths m).d (v.tag m b i) (v.tag m b j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv _ _ _ _ _ _ (aa.upper v m b h n vn ln lu) ?_ le (by norm_num;exact s)
 apply le_trans _ (lc.trans _)
 .apply Finset.sum_le_sum
  intro i _;rw[ks]
  push_cast
  exact le_of_eq (by ring)
 .have o:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at o ⊢;rw[Finset.sum_sub_distrib];linarith only[o,uAmw h gd pr ac]
lemma uDhs [Infinite L](v:Inputs g B d e P Q a k M)(n:∀i,2*p i<= M i)(sh:fan54 P Q p 3)(o:Trial g d P Q p w)(m:∀i,k i=a i+V+c*p i)(l:0< V-> B.map (evalRingHom 0)≠0/\Seal g B d e P Q a k)(s:g.natDegree=d)(x:g.map (evalRingHom 0)≠0)(q:(g.coeff d).eval 0=0)(top:(B.coeff e).eval 0=0)(y:∀i,(Q i).eval 0≠0)(η z:ℝ)(t:(c:ℝ)<=6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((3:ℝ)/(3+1))+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)-1+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 let r:=fun i=>0< M i
 letI:DecidablePred r:=fun i=>Nat.decLt 0 (M i)
 have b (i:I) (hi:¬r i):M i=0:=Nat.eq_zero_of_not_pos hi
 have sm (i:I) (hi:¬r i):(a i:ℝ)+V/3=0:=by
  have f:=v.cap i;rw[m,b i hi] at f;simp[show a i=0 by omega,show V=0 by omega]
 have sp (i:I) (hi:¬r i):(p i:ℝ)=0:=by
  have f:=n i;rw[b i hi] at f
  simp[show p i=0 by omega]
 have sn (i:I) (hi:¬r i):(∑j,kernel P Q M i j)=0:=by
  simp[kernel,b i hi]
 have se (i:I):(∑j,kernel P Q M i j)=∑j:Subtype r,kernel P Q M i j:=
  trim r _ (fun j hj=>by simp[kernel,b j hj])
 rw[trim r _ sm,trim r _ sp,trim r _ sn];simp only[se]
 exact (v.restrict r).uDhu (fun i=>i.property) (fun i=>n i) (sh.restrict r) (o.restrict r)
  (fun i=>m i) (fun h=>⟨(l h).1,(l h).2.restrict r⟩) s x q top (fun i=>y i) η z t
lemma uDhx [Infinite L](v:Inputs g B d e P Q a k M)(b:∀i,0< M i)(pm:∀i,2*p i<= M i)(sh:fan54 P Q p 2)(aa:Trial g d P Q p w)(ks:∀i,k i=a i+V+c*p i)(ab:0< V-> B.map (evalRingHom 0)≠0/\Seal g B d e P Q a k)(gd:g.natDegree=d)(pr:g.map (evalRingHom 0)≠0)(ac:(g.coeff d).eval 0=0)(top:(B.coeff e).eval 0=0)(qu:∀i,(Q i).eval 0≠0)(η z:ℝ)(le:(c:ℝ)<=6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((2:ℝ)/(2+1))+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)-1+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 obtain ⟨m,_⟩:=uqR L;obtain ⟨h,r⟩:=fac_pad m v.gn v.gd;let R:ℝ:=1+∑i,(M i:ℝ);have n:0< R:=by unfold R;positivity
 have q (i:I):(M i:ℝ)<= R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have o:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m b i) (v.tag m b j):=by
  ext i j;exact (v.depth m b i j).symm
 have ex (i:I):(a i:ℝ)+V/3=m.val h.z+V/3 +
   ∑j,(Point.paths m).d (v.tag m b i) (h.points R n j):=by
  rw[v.exacts m b h n q i];change _=_ + ∑j,(v.tag m b i).depth (h.points R n j);ring
 have vn:0<=(V:ℝ)/3:=by positivity
 obtain ⟨l,ln,lv,lu,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m b) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ)+V/3)
  (h.points R n) (m.val h.z+V/3)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y)-min 1 (m.val (h.α j).y))
  (add_nonneg h.nn vn) ex (v.uAlW m b h r n q top qu)
  (by
   intro up
   by_cases t:0< V
   .exact v.chargeExtra m b (ab t).2 n q (ab t).1
   have vv:V=0:=Nat.eq_zero_of_not_pos t;exact v.chargeVert m b h n q (by simpa [vv] using up))
 have s:=ux5 aa v.pq pm sh (.inr (.inr (.inr rfl))) η;norm_num only [Nat.cast_ofNat] at s;rw[o] at s ⊢
 refine u1G (D:=fun i j=>(Point.paths m).d (v.tag m b i) (v.tag m b j))
  (a:=fun i=>(a i:ℝ)+V/3) (p:=fun i=>(p i:ℝ)) l
  (fun _ _=>Point.sym _ _) lv _ _ _ _ _ _ (aa.upper v m b h n vn ln lu) ?_ le (by norm_num;exact s)
 apply le_trans _ (lc.trans _)
 .apply Finset.sum_le_sum
  intro i _;rw[ks]
  push_cast
  exact le_of_eq (by ring)
 .have o:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at o ⊢;rw[Finset.sum_sub_distrib];linarith only[o,uAmw h gd pr ac]
lemma uDhw [Infinite L](v:Inputs g B d e P Q a k M)(n:∀i,2*p i<= M i)(sh:fan54 P Q p 2)(o:Trial g d P Q p w)(m:∀i,k i=a i+V+c*p i)(l:0< V-> B.map (evalRingHom 0)≠0/\Seal g B d e P Q a k)(s:g.natDegree=d)(x:g.map (evalRingHom 0)≠0)(q:(g.coeff d).eval 0=0)(top:(B.coeff e).eval 0=0)(y:∀i,(Q i).eval 0≠0)(η z:ℝ)(t:(c:ℝ)<=6*η):
  6*z*∑i,((a i:ℝ)+V/3)+6*z*η*∑i,(p i:ℝ)-3*η^2*((2:ℝ)/(2+1))+((c:ℝ)-6*η)*((w:ℝ)+V/3)
  ≤ ((resultant g B d e).rootMultiplicity 0:ℝ)-1+(V:ℝ)/3*e+
   3*z^2*∑i,∑j,kernel P Q M i j:=by
 let r:=fun i=>0< M i
 letI:DecidablePred r:=fun i=>Nat.decLt 0 (M i)
 have b (i:I) (hi:¬r i):M i=0:=Nat.eq_zero_of_not_pos hi
 have sm (i:I) (hi:¬r i):(a i:ℝ)+V/3=0:=by
  have f:=v.cap i;rw[m,b i hi] at f;simp[show a i=0 by omega,show V=0 by omega]
 have sp (i:I) (hi:¬r i):(p i:ℝ)=0:=by
  have f:=n i;rw[b i hi] at f
  simp[show p i=0 by omega]
 have sn (i:I) (hi:¬r i):(∑j,kernel P Q M i j)=0:=by
  simp[kernel,b i hi]
 have se (i:I):(∑j,kernel P Q M i j)=∑j:Subtype r,kernel P Q M i j:=
  trim r _ (fun j hj=>by simp[kernel,b j hj])
 rw[trim r _ sm,trim r _ sp,trim r _ sn];simp only[se]
 exact (v.restrict r).uDhx (fun i=>i.property) (fun i=>n i) (sh.restrict r) (o.restrict r)
  (fun i=>m i) (fun h=>⟨(l h).1,(l h).2.restrict r⟩) s x q top (fun i=>y i) η z t
end Inputs
end ProximityPrize.SubmissionBinaryLower.ucH.Push
end
end

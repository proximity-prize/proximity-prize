import ProximityPrize.SubmissionBinaryLower.JGrid53
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
local notation "oL" => (by positivity)
set_option Elab.async false
set_option linter.all false
section UnitJLinear53
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 4500
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F]{S:Source F}{P D:ℕ}{h l p:F[X]}
private lemma wA{m:ℕ}(b:h≠0)(v:Fin (m+1)->F[X])
  (cap:∀i,(v i).natDegree<h.natDegree)(z:(∑ i,h^i.val*v i)=0):∀i,v i=0:=by
 intro i
 by_contra f
 have n:(Finset.univ.filter (fun j=>v j≠0)).Nonempty:=
  ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f⟩⟩
 obtain⟨j,hj,mx⟩:=Finset.exists_max_image _ (fun t=>t.val) n
 have c:=(Finset.mem_filter.mp hj).2
 have a:=natDegree_mul (pow_ne_zero j.val b) c
 rw[natDegree_pow] at a
 have e:=congrArg (fun q:F[X]=>q.coeff (h^j.val*v j).natDegree) z
 rw[finsetSum_coeff,coeff_zero,Finset.sum_eq_single j] at e
 ·exact(leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ b) c)) (by
   rwa [coeff_natDegree] at e)
 ·intro k _ g
  by_cases d:v k=0
  ·rw[d,mul_zero,coeff_zero]
  have p:=mx k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩)
  have l:k.val+1<=j.val:=by have o:k.val≠j.val:=fun t=>g (Fin.ext t);omega
  have t:=Nat.mul_le_mul_right h.natDegree l
  rw[add_mul,one_mul] at t
  apply coeff_eq_zero_of_natDegree_lt
  apply natDegree_mul_le.trans_lt
  rw[natDegree_pow,a]
  have:=cap k
  omega
 ·simp
private def wf(h u v:F[X])(m k:ℕ)(i:Fin (m+1)×Bool×Fin (k+1)):F[X]:=
 h^i.1.val*pick u v i.2.1*Polynomial.X^i.2.2.val
private lemma wZ{u v:F[X]}(m k:ℕ)(e:h≠0)(n:u≠0)
  (l:IsCoprime u v)(c:v.natDegree<=u.natDegree)
  (b:k<u.natDegree)(du:u.natDegree+k<h.natDegree)
  (w:Fin (m+1)×Bool×Fin (k+1)->F)(f:w≠0):
  (∑ i,C (w i)*wf h u v m k i)≠0:=by
 let r (i:Fin (m+1))(j:Bool):=row (fun t=>w (i,j,t))
 let q (i:Fin (m+1)):=∑ j,pick u v j*r i j
 have a (i):(q i).natDegree<h.natDegree:=by
  apply lt_of_le_of_lt _ du
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact natDegree_mul_le.trans (Nat.add_le_add
   (by unfold pick;split;exact le_rfl;exact c) (arF _))
 have d:(∑ i,C (w i)*wf h u v m k i)=∑ i,h^i.val*q i:=by
  rw[Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  unfold q
  rw[Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold r row
  rw[Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  unfold wf
  ring
 rw[d]
 intro z
 have g:=wA e q a z
 apply f
 funext ⟨i,j,t⟩
 exact row_zero _ (pair_zero n l (r i) ((arF _).trans_lt b) (g i) j) t
private lemma w0{u v:F[X]}(m k:ℕ)(d:h≠0)(o:u≠0)
  (n:IsCoprime u v)(c:k<h.natDegree)(e:m*h.natDegree+k<u.natDegree)
  (w:Fin (m+1)×Bool×Fin (k+1)->F)(f:w≠0):
  (∑ i,C (w i)*wf h u v m k i)≠0:=by
 let r (i:Fin (m+1))(j:Bool):=row (fun t=>w (i,j,t))
 let q (j:Bool):=∑ i:Fin (m+1),h^i.val*r i j
 have a (j:Bool):(q j).natDegree<u.natDegree:=by
  apply lt_of_le_of_lt _ e
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le.trans
  rw[natDegree_pow]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ oT) (arF _)
 have b:(∑ i,C (w i)*wf h u v m k i)=∑ j,pick u v j*q j:=by
  unfold q
  simp only[Finset.mul_sum]
  rw[Finset.sum_comm,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw[Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  unfold r row
  rw[Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  unfold wf
  ring
 rw[b]
 intro z
 have g:=pair_zero o n q (a _) z
 apply f
 funext ⟨i,j,t⟩
 have l:=wA d (fun i=>r i j) (fun i=>(arF _).trans_lt c) (g j)
 exact row_zero _ (l i) t
lemma Frame.u1E(f:Frame S P D h l p)(n:h.natDegree=D)(m c k r M:ℕ)
  (t:max S.e.natDegree p.natDegree<=c)
  (d:(k<S.U.natDegree/\S.U.natDegree+k<D)\/(k<D/\m*D+k<S.U.natDegree))
  (s:0<r)(N:r<=P)(high:m*D+S.U.natDegree+k<(M+1)*r)
  (j:(m*c+k+1)*r<(m+1)*(2*(k+1))):Pb S M:=by
 have A:h≠0:=by intro z;rw[z,natDegree_zero] at n;rcases d with a|a<;>omega
 have G:GQ S 1 0 c (1:F[X]):=by
  refine⟨OX S.e,(aev S.e).trans ((le_max_left _ _).trans t),?_⟩
  intro R _ _ σ x y nil o I J
  rw[map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
 have H:GQ S 1 0 c h:=by
  refine⟨OX S.e*C h-OX p,?_,?_⟩
  ·apply(natDegree_sub_le _ _).trans
   apply le_trans _ t
   apply max_le_max _ (aev p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (aev S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil o I J
  rw[f.ej,eval₂_add,eval₂_mul] at o
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,ajZ,ats]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination o
 obtain⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have v:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let R:=wf h S.U (S.e^S.ℓ) m k
 have Q (z):GQ S m S.ℓ (m*c+k) (R z):=by
  have a:GQ S m 0 (m*c) (h^z.1.val):=by
   have q:=(G.pow (m-z.1.val)).mul (H.pow z.1.val)
   rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <-add_mul,Nat.sub_add_cancel (show z.1.val<=m by omega)] at q
   exact q
  have b:GQ S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pv
  simpa [R,wf] using ((a.mul b).shift z.2.2.val).raise
   (show m*c+0+z.2.2.val<=m*c+k by omega)
 have top (z):(R z).natDegree<=m*D+S.U.natDegree+k:=by
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  ·apply natDegree_mul_le.trans
   refine Nat.add_le_add ?_ (by unfold pick;split;exact le_rfl;exact v)
   rw[natDegree_pow,n]
   exact Nat.mul_le_mul_right D oT
  rw[natDegree_X_pow];omega
 have O:(m*c+k+1)*r<Fintype.card (Fin (m+1)×Bool×Fin (k+1)):=by
  simpa only[Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using j
 obtain⟨g,gn,dg,w⟩:=atq S R m S.ℓ (m*c+k) r _ Q top
  (by
    rcases d with ⟨u,B⟩|⟨u,B⟩
    ·exact wZ m k A f.un f.redU v u (by rwa [n])
    exact w0 m k A f.un f.redU (by rwa [n]) (by rwa [n])) (by rwa [f.len]) O
 exact⟨r,s,g,gn,dg.trans_lt high,w⟩
lemma Frame.u8T(f:Frame S P D h l p)(o:h.natDegree=D)(m c k r M:ℕ)
  (j:max S.e.natDegree p.natDegree<=c)
  (n:k<S.U.natDegree)(du:S.U.natDegree+k<D)
  (g:0<r)(d:r<=P)(b:m*D+S.U.natDegree+k<(M+1)*r)
  (a:(m*c+k+1)*r<(m+1)*(2*(k+1))):Pb S M:=by
 exact f.u1E o m c k r M j (.inl ⟨n,du⟩) g d b a
end
end ProximityPrize.SubmissionBinaryLower.DE
end
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 5100
namespace ProximityPrize.SubmissionBinaryLower.DE
open Fq
open Polynomial hiding leval
open scoped Classical BigOperators
noncomputable section
namespace uk4
variable {F R:Type} [Field F] [CommRing R] [Algebra F R]
def Red(F:Type) [Field F]{R:Type} [CommRing R] [Algebra F R](x y:R)(k m:ℕ)(z:R):Prop:=
 ∀ M:Submodule F R,(∀i:ℕ,i<k->x^i∈M)->(∀j:ℕ,j<m->y^j∈M)->z∈M
def xy(x y:R)(k m:ℕ)(i:Fin k×Fin m):=x^i.1.val*y^i.2.val
lemma itq{k m:ℕ}(x y:R)(g:0<k)(mp:0<m)
  (l:Red F x y k m (x^k))(o:Red F x y k m (y^m))
  (d:∀M:Submodule F R,(∀i:ℕ,x^i∈M)→⊤<=M)
  (p:k*m=Module.finrank F R):LinearIndependent F (xy x y k m):=by
 let V:=Submodule.span F (Set.range (xy x y k m))
 have c (n:ℕ)(i j:ℕ)(eq:i*m+j*k=n):x^i*y^j∈V:=by
  induction n using Nat.strong_induction_on generalizing i j with
  | ind n ih=>
   by_cases u:k<=i
   ·obtain⟨i,rfl⟩:=Nat.exists_eq_add_of_le u
    have h:=l (V.comap (LinearMap.mulRight F (x^i*y^j)))
    rw[pow_add,mul_assoc]
    apply h
    ·intro a e
     change x^a*(x^i*y^j)∈V
     rw[<-mul_assoc,<-pow_add]
     apply ih _ _ _ _ rfl
     rw[add_mul] at eq ⊢
     have:=Nat.mul_lt_mul_of_pos_right e mp
     omega
    ·intro b f
     change y^b*(x^i*y^j)∈V
     rw[mul_left_comm,<-pow_add]
     apply ih _ _ _ _ rfl
     rw[add_mul,mul_comm k m] at eq
     rw[add_mul]
     have:=Nat.mul_lt_mul_of_pos_right f g
     omega
   by_cases v:m<=j
   ·obtain⟨j,rfl⟩:=Nat.exists_eq_add_of_le v
    have h:=o (V.comap (LinearMap.mulRight F (x^i*y^j)))
    rw[pow_add,mul_left_comm]
    apply h
    ·intro a e
     change x^a*(x^i*y^j)∈V
     rw[<-mul_assoc,<-pow_add]
     apply ih _ _ _ _ rfl
     rw[add_mul,mul_comm m k] at eq
     rw[add_mul]
     have:=Nat.mul_lt_mul_of_pos_right e mp
     omega
    ·intro b f
     change y^b*(x^i*y^j)∈V
     rw[mul_left_comm,<-pow_add]
     apply ih _ _ _ _ rfl
     rw[add_mul] at eq ⊢
     have:=Nat.mul_lt_mul_of_pos_right f g
     omega
   exact Submodule.subset_span ⟨(⟨i,by omega⟩,⟨j,by omega⟩),rfl⟩
 apply linearIndependent_of_top_le_span_of_card_eq_finrank
 ·apply d
  intro i
  simpa using c _ i 0 rfl
 ·simpa using p
def mix:List BF64->List BF64->List BF64
 | [],_=>[]
 | c::cs,hs=>plus (scale c hs) (mix cs (sq hs))
def clean(a b:ℕ):ℕ->List BF64->Bool
 | _,[]=>true
 | i,c::cs=>(decide (i<a\/b<=i\/c=0)) && clean a b (i+1) cs
section
variable [CharP R 2](η:BF64 →+* F)
lemma dDn(η:BF64 →+* R)(x:R)(a b:List BF64):
  leval η (mix a b) x=leval η a (leval η b x):=by
 induction a generalizing b with
 | nil=>rfl
 | cons c a ih=>rw[mix,afO,amJ,ih,lsq,leval]
lemma fRf{a t:ℕ}(M:Submodule F R)(x:R)(g:∀i:ℕ,i<2^a->x^i∈M)
  (b:∀i:ℕ,t<=i->x^(2^i)∈M)(d:List BF64)(i:ℕ)(h:clean a t i d):
  leval ((algebraMap F R).comp η) d (x^(2^i))∈M:=by
 induction d generalizing i with
 | nil=>exact M.zero_mem
 | cons c d ih=>
  simp only[clean,Bool.and_eq_true,decide_eq_true_eq] at h
  rw[leval,<-pow_mul,<-pow_succ]
  refine M.add_mem ?_ (ih _ h.2)
  rcases h.1 with f|e|rfl
  ·simpa only[Algebra.smul_def,RingHom.comp_apply] using M.smul_mem (η c)
    (g _ (Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) f))
  ·simpa only[Algebra.smul_def,RingHom.comp_apply] using M.smul_mem (η c) (b _ e)
  ·rw[map_zero,zero_mul];exact M.zero_mem
lemma iBF{b:ℕ}(M:Submodule F R)(y:R)(d:∀i:ℕ,i<2^b->y^i∈M)
  (a:List BF64)(i:ℕ)(h:i+a.length<=b):
  leval ((algebraMap F R).comp η) a (y^(2^i))∈M:=by
 induction a generalizing i with
 | nil=>exact M.zero_mem
 | cons c a ih=>
  rw[List.length_cons] at h
  rw[leval,<-pow_mul,<-pow_succ]
  refine M.add_mem ?_ (ih _ oT)
  simpa only[Algebra.smul_def,RingHom.comp_apply] using M.smul_mem (η c)
   (d _ (Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (show i<b by omega)))
structure aSI (a b:ℕ)(hs:List BF64) where
 cs:List BF64
 ds:List BF64
 cl:cs.length<=b
 dl:ds.length<=b
 cu:clean a (a+b) 0 (plus (shift a [1]) (mix cs hs))
 du:clean a (a+b) 0 (plus (shift b hs) (mix ds hs))
lemma powers{a b:ℕ}{h:List BF64}(c:aSI a b h)
  (x:R)(α:F)(k:x^(2^(a+b))=algebraMap F R α):
  let y:=leval ((algebraMap F R).comp η) h x
  Red F x y (2^a) (2^b) (x^(2^a))/\Red F x y (2^a) (2^b) (y^(2^b)):=by
 intro y
 have d (M:Submodule F R)(e:∀i:ℕ,i<2^a->x^i∈M)(g:∀j:ℕ,j<2^b->y^j∈M)
   (q cs:List BF64)(cl:cs.length<=b)(cc:clean a (a+b) 0 (plus q (mix cs h))):
   leval ((algebraMap F R).comp η) q x∈M:=by
  have f (i:ℕ)(hi:a+b<=i):x^(2^i)∈M:=by
   obtain⟨v,rfl⟩:=Nat.exists_eq_add_of_le hi
   rw[pow_add,pow_mul,k,<-map_pow]
   simpa only[Algebra.smul_def,pow_zero,mul_one] using
    M.smul_mem (α^(2^v)) (e 0 oL)
  have v:=fRf η M x e f _ 0 cc
  have u:=iBF η M y g cs 0 (by simpa using cl)
  simp only[pow_zero,pow_one,afO,dDn] at v u
  simpa only[y,add_sub_cancel_right] using M.sub_mem v u
 constructor
 ·intro M e g
  have w:=d M e g _ _ c.cl c.cu
  simpa [avk,leval] using w
 ·intro M e g
  have w:=d M e g _ _ c.dl c.du
  simpa only[avk,y] using w
end
lemma basis[CharP F 2](η:BF64 →+* F){a b:ℕ}{e:List BF64}
  (d:aSI a b e)(α:F):
  let q:F[X]:=(Polynomial.X-C α)^(2^(a+b))
  LinearIndependent F (xy (AdjoinRoot.root q) (AdjoinRoot.mk q (linear η e)) (2^a) (2^b)):=by
 intro q
 have c:q.natDegree=2^(a+b):=by unfold q;rw[natDegree_pow,natDegree_X_sub_C,mul_one]
 have j:q.degree≠0:=fun z=>by
  have v:q.natDegree=0:=by rw[natDegree,z];rfl
  rw[c] at v
  exact(by positivity:0<(2:ℕ)^(a+b)).ne' v
 haveI:CharP (AdjoinRoot q) 2:=charP_of_injective_ringHom (AdjoinRoot.coe_injective j) 2
 have l:(AdjoinRoot.root q)^(2^(a+b))=algebraMap F (AdjoinRoot q) (α^(2^(a+b))):=by
  have u:=AdjoinRoot.mk_self (f:=q)
  change AdjoinRoot.mk q ((Polynomial.X-C α)^(2^(a+b)))=0 at u
  rw[map_pow,map_sub,AdjoinRoot.mk_X,AdjoinRoot.mk_C,sub_pow_char_pow,sub_eq_zero] at u
  rw[map_pow];exact u
 have h:AdjoinRoot.mk q (linear η e)=leval ((algebraMap F (AdjoinRoot q)).comp η) e (AdjoinRoot.root q):=by
  rw[<-AdjoinRoot.aeval_eq,aeval_def,u0T]
 rw[h]
 have s:=powers η d _ _ l
 apply itq _ _ oL oL s.1 s.2
 ·intro M g u _
  obtain⟨p,rfl⟩:=AdjoinRoot.mk_surjective u
  rw[as_sum_range_C_mul_X_pow p,map_sum]
  apply M.sum_mem
  intro i _
  rw[map_mul,AdjoinRoot.mk_C,map_pow,AdjoinRoot.mk_X]
  simpa only[Algebra.smul_def,AdjoinRoot.algebraMap_eq] using M.smul_mem (p.coeff i) (g i)
 ·have k:q≠0:=by intro z;rw[z,natDegree_zero] at c;exact(by positivity:0<(2:ℕ)^(a+b)).ne c
  rw[(AdjoinRoot.powerBasis k).finrank,AdjoinRoot.powerBasis_dim,c,pow_add]
lemma independent[CharP F 2](η:BF64 →+* F){a b:ℕ}{d:List BF64}
  (f:aSI a b d){e:F[X]}(o:0<e.natDegree)
  (c:Fin (2^a)×Fin (2^b)->F)
  (l:e^(2^(a+b)) ∣ ∑ i,C (c i)*xy Polynomial.X (linear η d) (2^a) (2^b) i):
  ∀i,c i=0:=by
 let L:=AlgebraicClosure F
 let σ:=algebraMap F L
 have k:(e.map σ).degree≠0:=by
  intro z
  have h:(e.map σ).natDegree=0:=by rw[natDegree,z];rfl
  rw[natDegree_map] at h
  omega
 obtain⟨α,ar⟩:=IsAlgClosed.exists_root (e.map σ) k
 let q:L[X]:=(Polynomial.X-C α)^(2^(a+b))
 let φ:F[X]→+*L[X]:=mapRingHom σ
 let ψ:L[X]→+*AdjoinRoot q:=AdjoinRoot.mk q
 have j:q∣φ (∑ i,C (c i)*xy Polynomial.X (linear η d) (2^a) (2^b) i):=by
  refine dvd_trans ?_ (map_dvd φ l)
  rw[map_pow]
  exact pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr ar) _
 have z:=AdjoinRoot.mk_eq_zero.mpr j
 have n:φ (linear η d)=linear (σ.comp η) d:=by
  unfold linear
  rw[bsz]
  have g:φ.comp (C.comp η)=C.comp (σ.comp η):=by
   ext t
   simp[φ]
  rw[g]
  simp[φ]
 have m:∑ i,σ (c i) • xy (AdjoinRoot.root q) (ψ (linear (σ.comp η) d)) (2^a) (2^b) i=0:=by
  rw[map_sum,map_sum] at z
  refine Eq.trans (Finset.sum_congr rfl ?_) z
  intro i _
  unfold xy
  simp only[Algebra.smul_def,map_mul,map_pow,n]
  simp[φ,ψ,AdjoinRoot.algebraMap_eq]
 intro i
 exact σ.injective ((Fintype.linearIndependent_iff.mp (basis (σ.comp η) f α)
  (fun i=>σ (c i)) m i).trans (map_zero σ).symm)
end uk4
open uk4
variable {F:Type} [Field F] [CharP F 2]{S:Source F}{D:ℕ}{l p:F[X]}
lemma Frame.uv6(η:BF64 →+* F){a b:ℕ}{A:List BF64}
  (q:aSI a b A)
  (f:Frame S (2^(a+b)) D (linear η A) l p)
  (hd:(linear η A).natDegree=D)(ep:0<S.e.natDegree)(m k c n r M:ℕ)
  (em:2^b=m+1)(V:2^a=k+1)(O:max S.e.natDegree p.natDegree<=c)
  (N:0<r)(wa:r<=2^(a+b))(high:k+m*D+n*S.U.natDegree<(M+1)*r)
  (o:(m*c+k+1)*r<(n+1)*((k+1)*(m+1))):Pb S M:=by
 let h:=linear η A
 have Q:GQ S 1 0 c (1:F[X]):=by
  refine⟨OX S.e,(aev S.e).trans ((le_max_left _ _).trans O),?_⟩
  intro R _ _ σ x y nil H hU he
  rw[map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
 have T:GQ S 1 0 c h:=by
  refine⟨OX S.e*C h-OX p,?_,?_⟩
  ·apply(natDegree_sub_le _ _).trans
   apply le_trans _ O
   apply max_le_max _ (aev p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (aev S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil H hU he
  rw[f.ej,eval₂_add,eval₂_mul] at H
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,ajZ,ats]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  unfold h;rw[f.high R σ x y]
  linear_combination H
 obtain⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have P:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let I:=Fin (2^a)×Fin (2^b)
 let v:=S.e^S.ℓ
 let R (z:Fin (n+1)×I):=xy Polynomial.X h (2^a) (2^b) z.2*S.U^z.1.val*v^(n-z.1.val)
 have pk (z:Fin (n+1)×I):GQ S m (n*S.ℓ) (m*c+k) (R z):=by
  have B:z.2.1.val<=k:=by have:=z.2.1.isLt;omega
  have G:z.2.2.val<=m:=by have:=z.2.2.isLt;omega
  have p1:GQ S m 0 (m*c) (h^z.2.2.val):=by
   have u:=(Q.pow (m-z.2.2.val)).mul (T.pow z.2.2.val)
   rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    <-add_mul,Nat.sub_add_cancel G] at u
   exact u
  have p2:GQ S m 0 (m*c+k) (xy Polynomial.X h (2^a) (2^b) z.2):=by
   rw[xy,mul_comm (Polynomial.X^z.2.1.val)]
   exact(p1.shift z.2.1.val).raise (Nat.add_le_add_left B _)
  have u:=(p2.mul (pu.pow z.1.val)).mul (pv.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1)×I):(R z).natDegree<=k+m*D+n*S.U.natDegree:=by
  have B:z.2.1.val<=k:=by have:=z.2.1.isLt;omega
  have G:z.2.2.val<=m:=by have:=z.2.2.isLt;omega
  apply natDegree_mul_le.trans
  apply(Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc]
  refine Nat.add_le_add ?_ ?_
  ·apply natDegree_mul_le.trans
   rw[natDegree_X_pow,natDegree_pow,show h.natDegree=D from hd]
   exact Nat.add_le_add B (Nat.mul_le_mul_right D G)
  ·rw[natDegree_pow,natDegree_pow]
   apply le_trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ P))
   rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have J (w:Fin (n+1)×I->F)(ne:w≠0):(∑ z,C (w z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (w (j,i))*xy Polynomial.X h (2^a) (2^b) i
  have t (j:Fin (n+1))(e:v∣W j):∀i,w (j,i)=0:=by
   unfold v at e
   rw[f.len] at e
   exact independent η q ep (fun i=>w (j,i)) e
  have s (j)(d:v∣W j):W j=0:=by
   unfold W
   simp only[t j d,map_zero,zero_mul,Finset.sum_const_zero]
  intro zero
  have u:(∑j:Fin (n+1),W j*S.U^j.val*v^(n-j.val))=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  have z:=b2b (pow_ne_zero S.ℓ f.en) f.redU.symm n W s u
  apply ne
  funext ⟨j,i⟩
  exact t j (by rw[z];exact dvd_zero _) i
 have nc:(m*c+k+1)*r<Fintype.card (Fin (n+1)×I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,V,em] using o
 obtain⟨g,gn,dg,w⟩:=atq S R m (n*S.ℓ) (m*c+k) r _ pk top J (by rwa [f.len]) nc
 exact⟨r,N,g,gn,dg.trans_lt high,w⟩
namespace uk4
set_option maxHeartbeats 4600000
private def wo:aSI 7 1 FY:=
 ⟨[iU 2562227299748795566],
  [iU 7162794615518869917],by decide,by decide,by decide+kernel,by decide+kernel⟩
lemma fm5(η:BF64 →+* F)
  (f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
  (a:0<S.e.natDegree)(c:S.U.natDegree<=9344):
  Pb S ((8319+164*S.U.natDegree)/256):=by
 have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have b:(linear η FY).natDegree=8192:=Kt η FY 13 unA.1 unA.2
 exact Frame.uv6 η wo f b a 1 127 36 164 256 _
  oQ oQ oT oQ oQ oT oQ
lemma lg0(η:BF64 →+* F)
  (f:Frame S 256 8192 (linear η FY) (linear η Ih) p)
  (a:0<S.e.natDegree)(c:S.U.natDegree<=10880):
  Pb S ((8319+1*S.U.natDegree)/3):=by
 have t:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have b:(linear η FY).natDegree=8192:=Kt η FY 13 unA.1 unA.2
 exact Frame.uv6 η wo f b a 1 127 42 1 3 _
  oQ oQ oT oQ oQ oT oQ
private def wk:aSI 6 3 Os:=
 ⟨[iU 16521101737638755413,iU 2422357957737611825,iU 2990545450162614354],
  [iU 522772852359635064,iU 14325103950853898170,iU 11365852732186767204],by decide,by decide,by decide+kernel,by decide+kernel⟩
lemma cMZ(η:BF64 →+* F)
  (f:Frame S 512 4096 (linear η Os) (linear η Qm) p)
  (a:0<S.e.natDegree)(c:S.U.natDegree<=6400):
  Pb S ((28735+148*S.U.natDegree)/512):=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have b:(linear η Os).natDegree=4096:=Kt η Os 12 aUk.1 aUk.2
 exact Frame.uv6 η wk f b a 7 63 12 148 512 _
  oQ oQ oT oQ oQ oT oQ
lemma fRt(η:BF64 →+* F)
  (f:Frame S 512 4096 (linear η Os) (linear η Qm) p)
  (a:0<S.e.natDegree)(c:S.U.natDegree<=4608):
  Pb S ((28735+127*S.U.natDegree)/512):=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have b:(linear η Os).natDegree=4096:=Kt η Os 12 aUk.1 aUk.2
 exact Frame.uv6 η wk f b a 7 63 9 127 512 _
  oQ oQ oT oQ oQ oT oQ
lemma iIJ(η:BF64 →+* F)
  (f:Frame S 512 4096 (linear η Os) (linear η Qm) p)
  (a:0<S.e.natDegree)(c:S.U.natDegree<=5120):
  Pb S ((28735+134*S.U.natDegree)/512):=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have b:(linear η Os).natDegree=4096:=Kt η Os 12 aUk.1 aUk.2
 exact Frame.uv6 η wk f b a 7 63 10 134 512 _
  oQ oQ oT oQ oQ oT oQ
lemma iIK(η:BF64 →+* F)
  (f:Frame S 512 4096 (linear η Os) (linear η Qm) p)
  (a:0<S.e.natDegree)(c:S.U.natDegree<=5632):
  Pb S ((28735+141*S.U.natDegree)/512):=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have b:(linear η Os).natDegree=4096:=Kt η Os 12 aUk.1 aUk.2
 exact Frame.uv6 η wk f b a 7 63 11 141 512 _
  oQ oQ oT oQ oQ oT oQ
private def wp:aSI 6 4 aeK:=
 ⟨[iU 8542211722908621158,iU 10187867019154914841,iU 11861957741012952159,iU 14513158262217778723],
  [iU 13311555161612622764,iU 11907540216788691547,iU 4127530190234881313,iU 1947129985300564261],by decide,by decide,by decide+kernel,by decide+kernel⟩
lemma hEM(η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η aeK) (linear η aeN) p)
  (a:0<S.e.natDegree)(c:S.U.natDegree<=2560):
  Pb S ((30783+94*S.U.natDegree)/1024):=by
 have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*p.natDegree):=f.top
 have b:(linear η aeK).natDegree=2048:=Kt η aeK 11 b9Y.1 b9Y.2
 exact Frame.uv6 η wp f b a 15 63 2 94 1024 _
  oQ oQ oT oQ oQ oT oQ
lemma fm6(η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η aeK) (linear η aeN) p)
  (a:0<S.e.natDegree)(c:S.U.natDegree<=5120):
  Pb S ((30783+139*S.U.natDegree)/1024):=by
 have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*p.natDegree):=f.top
 have b:(linear η aeK).natDegree=2048:=Kt η aeK 11 b9Y.1 b9Y.2
 exact Frame.uv6 η wp f b a 15 63 5 139 1024 _
  oQ oQ oT oQ oQ oT oQ
private def wL:aSI 6 5 aoc:=
 ⟨[iU 3348391879536572598,iU 3678514060265569777,iU 15922918161983411569,iU 6456572746628595978,iU 6557172239744273133],
  [iU 9645992113161801127,iU 17795464645159555065,iU 11914166502144694313,iU 3464093762842752825,iU 11082509646057139594],by decide,by decide,by decide+kernel,by decide+kernel⟩
lemma fw5(η:BF64 →+* F)
  (f:Frame S 2048 1024 (linear η aoc) (linear η apf) p)
  (a:0<S.e.natDegree)(c:S.U.natDegree<=4096):
  Pb S ((31807+126*S.U.natDegree)/2048):=by
 have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*p.natDegree):=f.top
 have b:(linear η aoc).natDegree=1024:=Kt η aoc 10 ejc.1 ejc.2
 exact Frame.uv6 η wL f b a 31 63 2 126 2048 _
  oQ oQ oT oQ oQ oT oQ
end uk4
end
end ProximityPrize.SubmissionBinaryLower.DE
end
set_option maxHeartbeats 6500000
set_option maxRecDepth 6100
namespace ProximityPrize.SubmissionBinaryLower.DE
open Fq
open Polynomial
open scoped Classical BigOperators
noncomputable section
namespace utN
variable {F:Type} [Field F] [CharP F 2]{S:Source F}{D:ℕ}{p:F[X]}
section
variable (η:BF64 →+* F)
private def wd(a:F):List BF64->F
 | []=>0
 | b::bs=>η b+a*wd a bs
private def wb(a:F)(P:F[X]):List (List BF64)->F
 | []=>0
 | v::vs=>acv η 0 v P+a*wb a P vs
private lemma wH(a:F)(p q:F[X])(W:List (List BF64)):
  wb η a (p+q) W=wb η a p W+wb η a q W:=by
 induction W with
 | nil=>simp[wb]
 | cons v vs ih=>rw[wb,wb,wb,ih,awk];ring
private lemma wD(a c:F)(p:F[X])(W:List (List BF64)):
  wb η a (C c*p) W=c*wb η a p W:=by
 induction W with
 | nil=>simp[wb]
 | cons v vs ih=>rw[wb,wb,ih,auM];ring
private lemma wG(a:F)(W:List (List BF64)):wb η a 0 W=0:=by
 induction W with
 | nil=>rfl
 | cons v vs ih=>rw[wb,ih,aJP,mul_zero,add_zero]
private lemma wB(a:F)(xs:List BF64)(n:ℕ):
  wd η a (List.replicate n 0 ++ xs)=a^n*wd η a xs:=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[List.replicate_succ,List.cons_append,wd,ih,map_zero,zero_add,
   pow_succ',mul_assoc]
private lemma wi(a:F)(n:ℕ):wd η a (List.replicate n 0)=0:=by
 simpa [wd] using wB η a [] n
private lemma wK(a:F)(xs:List BF64)(n:ℕ):
  wd η a (xs ++ List.replicate n 0)=wd η a xs:=by
 induction xs with
 | nil=>exact wi η a n
 | cons c cs ih=>rw[List.cons_append,wd,wd,ih]
private lemma wC(n:ℕ)(v:List BF64)(i:ℕ):
  acv η n v (Polynomial.X^(2^(n+i)))=η (Gg v i):=by
 induction v generalizing n i with
 | nil=>simp[acv,Gg]
 | cons c cs ih=>
  rw[acv]
  cases i with
  | zero=>
   have h:acv η (n+1) cs (Polynomial.X^(2^(n+0)))=0:=by
    rw[<-aJP η (n+1) cs]
    apply aLq
    intro j d b
    have a:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (show n+0<j by omega)
    rw[coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (by rw[natDegree_X_pow];exact a)
   rw[h]
   simp[coeff_X_pow,Gg]
  | succ i=>
   have a:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (show n<n+i.succ by omega)
   have z:(Polynomial.X^(2^(n+i.succ)):F[X]).coeff (2^n)=0:=by
    simp[coeff_X_pow,a.ne,a.ne']
   rw[z,show n+i.succ=n+1+i by omega,ih,mul_zero,zero_add]
   simp[Gg]
private lemma wF(q:F[X])(b:q.natDegree<=1)(v:List BF64)(i:ℕ):
  acv η 0 v (q^(2^i))=η (Gg v i)*q.coeff 1^(2^i):=by
 have e:q=C (q.coeff 1)*Polynomial.X+C (q.coeff 0):=by
  ext n
  rcases n with _|(_|n)
  ·simp
  ·simp
  simp[coeff_eq_zero_of_natDegree_lt (show q.natDegree<n+2 by omega)]
 have a:q^(2^i)=C (q.coeff 1^(2^i))*Polynomial.X^(2^i)+C (q.coeff 0^(2^i)):=by
  calc
   _=(C (q.coeff 1)*Polynomial.X+C (q.coeff 0))^(2^i):=congrArg (·^(2^i)) e
   _=_:=by rw[add_pow_char_pow _ _ 2,mul_pow,map_pow,map_pow]
 have z:acv η 0 v (C (q.coeff 0^(2^i)))=0:=by
  rw[<-aJP η 0 v]
  apply aLq
  intro j _ _
  rw[coeff_zero]
  exact coeff_eq_zero_of_natDegree_lt (by rw[natDegree_C];positivity)
 have m:=wC η 0 v i
 rw[zero_add] at m
 rw[a,awk,z,add_zero,auM,m,mul_comm]
private lemma wE(q:F[X])(v:List BF64)(d:v.length<=10)(i:ℕ):
  acv η 0 v ((q^1024)^(2^i))=0:=by
 rw[<-aJP η 0 v]
 apply aLq
 intro j f c
 have b:(q^1024)^(2^i)=(q^(2^i))^(2^10):=by
  rw[<-pow_mul,<-pow_mul,Nat.mul_comm 1024];rfl
 rw[b,coeff_zero]
 by_contra a
 obtain⟨r,hr,_⟩:=uiL _ _ _ a
 have g:2^j<1024:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (show j<10 by omega)
 have e:0<2^j:=by positivity
 omega
private def we(xs:List BF64)(W:List (List BF64)):=W.map (fun w=>dot 0 w xs)
private def wh(i:ℕ)(W:List (List BF64)):=W.map (fun w=>Gg w i)
private lemma wJ(xs:List BF64)(q:F[X])(a:q.natDegree<=1)(W:List (List BF64))
  (i:ℕ):
  wb η (q.coeff 1) ((linear η xs+q)^(2^i)) W=
   wd η (q.coeff 1) (we (shift i xs) W)+
   q.coeff 1^(2^i)*wd η (q.coeff 1) (wh i W):=by
 induction W with
 | nil=>simp[wb,we,wh,wd]
 | cons v vs ih=>
  rw[wb,ih]
  rw[add_pow_char_pow _ _ 2,awk,wF η q a,ujc,ui0]
  simp only[we,wh,List.map_cons,wd]
  ring
private lemma wV(xs:List BF64)(q:F[X])(W:List (List BF64))
  (b:∀ v∈W,v.length<=10)(i:ℕ):
  wb η (q.coeff 1) ((linear η xs+q^1024)^(2^i)) W=
   wd η (q.coeff 1) (we (shift i xs) W):=by
 induction W with
 | nil=>rfl
 | cons v vs ih=>
  rw[wb,ih (fun w a=>b w (List.mem_cons_of_mem _ a))]
  rw[add_pow_char_pow _ _ 2,awk,wE η q v (b v (by simp)),ujc,ui0]
  simp only[we,List.map_cons,wd,add_zero]
private def wc:List (List BF64):=[
 [iU 7852310324287767303,iU 12043033739808493414,iU 13898959391313960207,iU 18416358893595638146,iU 11544011874792588364,iU 59019743937208713,iU 11669158112206699635,iU 17170850781187490610,iU 4260039850308597650,iU 2273440932794921194],
 [iU 12809802532536753683,iU 14200256694516101475,iU 12088813723617929954,iU 4395430522454156795,iU 13144750429006808333,iU 11087918111507534743,iU 6603981690816543452,iU 1230053824257328319,iU 14928671519750605493,iU 5998509531781232682],
 [iU 4174512203876641287,iU 2670241986482520211,iU 6394558868806601607,iU 5575644476514954382,iU 10230169768148598160,iU 16996264567126723909,iU 17133322641791615967,iU 5540711440036504784,iU 1245652119952361108,iU 9736378755208436663],
 [iU 7489309848904844024,iU 3568539310928925015,iU 10199204269786050096,iU 15462115881211422915,iU 13231666417223406852,iU 6825554199908322997,iU 5805624741696412743,iU 3789006315779369784,iU 2167907597364648053,iU 1729804171660132006],
 [iU 6948114270587743150,iU 15619533187678934267,iU 11965680917278920265,iU 5830479357383235582,iU 14258112750154676643,iU 10854856566238149735,iU 9885777110315339224,iU 16439565343570166589,iU 9812857238987017063,iU 18432687384143184206],
 [iU 8213219846566774027,iU 7733771167249986985,iU 17695286616235290315,iU 8182275281656945113,iU 14953231026539125904,iU 9254880741371652214,iU 9967896582630509462,iU 386579827148633768,iU 11363925866896967330,iU 10185847359731333579],
 [iU 10097962291555285129,iU 10621880356652581322,iU 2555641293379026806,iU 17600562697615441844,iU 14625770927326893172,iU 16461358727259719834,iU 12404273569416560748,iU 15041881266711751145,iU 48311890091932344,iU 1562147481139871528],
 [iU 17385961396133968254,iU 15190743184684187467,iU 11108818593965609896,0,iU 1383735384963366171,iU 3924305084943599314,iU 18158711411843953613,iU 11907094243259122696,iU 1079284009326482043,iU 15346994102084241805],
 [iU 6532027512494136786,iU 1516108659375710074,iU 487029059734666724,0,iU 1414781947753114213,iU 14336053744402514235,iU 17788572264766919276,iU 3361365554603524443,iU 14172997017752974288,iU 1933721844246596899],
 [iU 11194692672116782605,iU 9893105727812834799,iU 13553353376837607540,0,iU 1138704473370592881,iU 3066589391388227753,iU 17664432802596700599,iU 7389143686894835129,iU 17672276509961842893,iU 3421018778438319926],
 [iU 2310456222143986840,iU 10387152523753965565,iU 12697070341335273298,0,iU 4634381481075176855,iU 12952655649265962378,iU 715927362394855389,iU 8508209003587301166,iU 118197690338894010,iU 8933247140300179549],
 [iU 9803582698581779103,iU 16770007419684964699,0,0,iU 18318851733260060389,iU 7637948630968474987,iU 3439600518675167799,iU 11984076132348228416,iU 4937381632821835895,iU 9451754375678500205],
 [iU 8076712459857552035,iU 7442446022851430830,0,0,iU 17862513330509848944,iU 13282317699397725198,iU 4052661889097744557,iU 13621287641152619231,iU 4074597817227694349,iU 4408209947236770578],
 [iU 15000416682222935482,0,0,0,iU 15438734335470696139,iU 17490560110432210440,iU 25495502292095396,iU 3396494044571773600,iU 14702741013577514740,iU 2067830609603275891],
 [0,0,0,0,iU 4309576613974974766,iU 3754466516474568368,iU 6416773050869248817,iU 4023863500749034682,iU 16739288079887470568,iU 15169304151678704309]]
private lemma w1:∀ v∈wc,v.length<=10:=by decide+kernel
private def wq:List BF64:=[iU 15106501456131604877,iU 16495366075478174036,iU 6968005807143142718,iU 6599959795977431681,iU 6318006798845402184,iU 9920348466408400594,iU 12386826283731707369,iU 2627256842609167987,iU 16505615542411941983,iU 2605943247650469149]
private lemma w5:shift 0 aeN=wq:=by decide+kernel
private lemma wM:we wq wc=List.replicate 15 0:=by decide+kernel
private def wr:List BF64:=[0,iU 9158326827523393227,iU 6482736654892209697,iU 15876300802673912100,iU 13381561737605908189,iU 16992344487832168176,iU 9497451841950448962,iU 13830569347276752923,iU 2927571725181025902,iU 6465835359994121592,iU 3017810787958839846]
private lemma w6:shift 1 aeN=wr:=by decide+kernel
private lemma wN:we wr wc=List.replicate 15 0:=by decide+kernel
private def ws:List BF64:=[0,0,iU 13853645106257191410,iU 17908870440224204909,iU 2969542794763813517,iU 11875116620339056907,iU 789391445589156737,iU 15286385353061923909,iU 13060815038639359912,iU 7752938063327597967,iU 16851890254278694235,iU 7964994287021530980]
private lemma w7:shift 2 aeN=ws:=by decide+kernel
private lemma wO:we ws wc=List.replicate 15 0:=by decide+kernel
private def wt:List BF64:=[0,0,0,iU 8090118790907838002,iU 4959244458758202839,iU 8853641157121574737,iU 12242529151800618435,iU 1728827783438920413,iU 4512669367666593824,iU 13240499667915595434,iU 14980625566574664329,iU 6907510793186970840,iU 11195828344439769511]
private lemma w8:shift 3 aeN=wt:=by decide+kernel
private lemma wP:we wt wc=List.replicate 15 0:=by decide+kernel
private def wu:List BF64:=[0,0,0,0,iU 15421980679815327348,iU 11593156244546491913,iU 15127147055285575873,iU 13514467798652784003,iU 6616145302695307258,iU 7303409578921105435,iU 16394756586811552425,iU 8574937998528191147,iU 12399655958283915419,iU 11089811789098746696]
private lemma w9:shift 4 aeN=wu:=by decide+kernel
private lemma wQ:we wu wc=1::List.replicate 14 0:=by decide+kernel
private def wv:List BF64:=[iU 1462363865569063631,iU 13441323501902239633,iU 2322049297448366215,iU 7356811269969866638,iU 495541006127658561,iU 7549703835726118081,iU 7048459002220392391,iU 17888673349677367955,iU 7210186885956321138,iU 6279147176467313812,iU 18061388202325500989,iU 1]
private lemma ua:shift 0 aeK=wv:=by decide+kernel
private lemma wR:we wv wc ++ List.replicate (2^0) 0=
 List.replicate (2^0) 0 ++ wh 0 wc:=by decide+kernel
private def ww:List BF64:=[0,iU 1996493105157908309,iU 17414174628332667191,iU 3175425424908977877,iU 15607252919758498888,iU 1556635814323292854,iU 14975067897373785197,iU 14708047315811519506,iU 42203700401925416,iU 11358436996113392820,iU 17277542053276244951,iU 1584895018686421264,iU 1]
private lemma ub:shift 1 aeK=ww:=by decide+kernel
private lemma wS:we ww wc ++ List.replicate (2^1) 0=
 List.replicate (2^1) 0 ++ wh 1 wc:=by decide+kernel
private def wx:List BF64:=[0,0,iU 6408802207450598605,iU 1394355242559128147,iU 3108625154537852106,iU 4073375863315135197,iU 6610380169721169096,iU 7445710693482303179,iU 7143937695300394226,iU 4990726079222186732,iU 11060270376076309754,iU 1950452029663107071,iU 840203972272512263,iU 1]
private lemma uc:shift 2 aeK=wx:=by decide+kernel
private lemma wT:we wx wc ++ List.replicate (2^2) 0=
 List.replicate (2^2) 0 ++ wh 2 wc:=by decide+kernel
private def wy:List BF64:=[0,0,0,iU 12520946048692256141,iU 6499741950313146293,iU 3163616784797158899,iU 8108592117424070881,iU 16764069514853605424,iU 15602645750351760181,iU 10193398186043413672,iU 11578650651619446560,iU 11082109901165224450,iU 644677884509234062,iU 4824954489184847634,iU 1]
private lemma ud:shift 3 aeK=wy:=by decide+kernel
private lemma wU:we wy wc ++ List.replicate (2^3) 0=
 List.replicate (2^3) 0 ++ wh 3 wc:=by decide+kernel
end
section
variable (η:BF64 →+* F)
private lemma wj(q:F[X])(i:ℕ)(a:i<=4):
  wb η (q.coeff 1) ((linear η aeN+q^1024)^(2^i)) wc=
   if i=4 then 1 else 0:=by
 rw[wV η aeN q wc w1]
 interval_cases i
 ·rw[w5,wM,wi];rfl
 ·rw[w6,wN,wi];rfl
 ·rw[w7,wO,wi];rfl
 ·rw[w8,wP,wi];rfl
 ·rw[w9,wQ,wd,wi,mul_zero,add_zero,map_one];rfl
private lemma wl(q:F[X])(a:q.natDegree<=1)(i:ℕ)(b:i<=3):
  wb η (q.coeff 1) ((linear η aeK+q)^(2^i)) wc=0:=by
 have h:we (shift i aeK) wc ++ List.replicate (2^i) 0=
   List.replicate (2^i) 0 ++ wh i wc:=by
  interval_cases i
  ·rw[ua];exact wR
  ·rw[ub];exact wS
  ·rw[uc];exact wT
  ·rw[ud];exact wU
 have e:=congrArg (wd η (q.coeff 1)) h
 rw[wK,wB] at e
 rw[wJ η aeK q a,e,CharTwo.add_self_eq_zero]
private def wg(u v:F[X])(a b c d e f g h i:F):=
 C a*u^(2^0)+C b*u^(2^1)+C c*u^(2^2)+C d*u^(2^3)+C e*u^(2^4)+
  C f*v^(2^0)+C g*v^(2^1)+C h*v^(2^2)+C i*v^(2^3)
private lemma wI{u v:F[X]}(du:u.natDegree<=1024)(m:v.natDegree=2048)
  (a b c d f g h i:F)(o:wg u v a b c d 0 f g h i=0):i=0:=by
 have l (j:ℕ)(le:j<=3):(u^(2^j)).coeff 16384=0:=by
  apply coeff_eq_zero_of_natDegree_lt
  rw[natDegree_pow]
  interval_cases j<;>omega
 have n (j:ℕ)(le:j<=2):(v^(2^j)).coeff 16384=0:=by
  apply coeff_eq_zero_of_natDegree_lt
  rw[natDegree_pow,m]
  interval_cases j<;>decide
 have q:v≠0:=by intro z;rw[z,natDegree_zero] at m;omega
 have k:(v^(2^3)).coeff 16384≠0:=by
  rw[show 16384=(v^(2^3)).natDegree by rw[natDegree_pow,m];decide]
  exact leadingCoeff_ne_zero.mpr (pow_ne_zero _ q)
 have e:=congrArg (fun p:F[X]=>p.coeff 16384) o
 simp only[wg,coeff_add,coeff_C_mul,coeff_zero,l 0 oQ,l 1 oQ,
  l 2 oQ,l 3 oQ,n 0 oQ,n 1 oQ,n 2 oQ,
  mul_zero,zero_mul,zero_add] at e
 exact(mul_eq_zero.mp e).resolve_right k
private lemma independent(q:F[X])(l:q.natDegree<=1)
  (du:(linear η aeN+q^1024).natDegree<=1024)
  (o:(linear η aeK+q).natDegree=2048)
  (w:Fin 5 ⊕ Fin 4->F)(r:w≠0):
  (∑ i,C (w i)*orbit 4 3 (linear η aeN+q^1024) (linear η aeK+q) i)≠0:=by
 let u:=linear η aeN+q^1024
 let v:=linear η aeK+q
 have j (a b c d e f g h i:F)(k:wg u v a b c d e f g h i=0):
   e=0/\i=0/\wg u v 0 (a^2) (b^2) (c^2) (d^2) 0 (f^2) (g^2) (h^2)=0:=by
  have z:=congrArg (fun p:F[X]=>wb η (q.coeff 1) p wc) k
  have s:e=0:=by
   simp only[wg,wH,wD,wG,u,v,
    wj η q 0 oQ,wj η q 1 oQ,wj η q 2 oQ,
    wj η q 3 oQ,wj η q 4 oQ,wl η q l 0 oQ,
    wl η q l 1 oQ,wl η q l 2 oQ,wl η q l 3 oQ] at z
   simpa using z
  subst e
  have t:=wI du o a b c d f g h i k
  subst i
  refine⟨rfl,rfl,?_⟩
  have n:=congrArg (fun p:F[X]=>p^2) k
  simp only[wg,map_zero,zero_mul,zero_add,add_zero,add_pow_char _ _ 2,mul_pow,
   <-map_pow,<-pow_mul,zero_pow (by decide:(2:ℕ)≠0)] at n ⊢
  exact n
 intro k
 have m:wg u v (w (.inl 0)) (w (.inl 1)) (w (.inl 2)) (w (.inl 3)) (w (.inl 4))
   (w (.inr 0)) (w (.inr 1)) (w (.inr 2)) (w (.inr 3))=0:=by
  simpa [wg,u,v,Fintype.sum_sum_type,Fin.sum_univ_succ,orbit,add_assoc] using k
 obtain⟨a4,b3,r1⟩:=j _ _ _ _ _ _ _ _ _ m
 obtain⟨a3,b2,r2⟩:=j _ _ _ _ _ _ _ _ _ r1
 obtain⟨a2,b1,r3⟩:=j _ _ _ _ _ _ _ _ _ r2
 obtain⟨a1,b0,r4⟩:=j _ _ _ _ _ _ _ _ _ r3
 obtain⟨a0,_,_⟩:=j _ _ _ _ _ _ _ _ _ r4
 simp only[sq_eq_zero_iff] at a0 a1 a2 a3 b0 b1 b2
 apply r
 funext i
 rcases i with i|i
 ·fin_cases i<;>first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4
 fin_cases i<;>first | exact b0 | exact b1 | exact b2 | exact b3
lemma miv(f:Frame S 1024 2048 (linear η aeK) (linear η aeN) p)
  (b:S.e.natDegree=0)(a:p.natDegree<=1):Pb S 64:=by
 obtain⟨q,dq,dv,du,zv,zu⟩:=normalize f b
 let u:=linear η aeN+q^1024
 let v:=linear η aeK+q
 have c:u.natDegree<=1024:=by
  have h:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*p.natDegree):=f.top
  unfold u;omega
 have d:v.natDegree=2048:=by rw[show v.natDegree=S.J.natDegree from dv,f.jd,b,zero_add]
 apply cQh S (orbit 4 3 u v) 6 8
 ·rintro(i|i)
  ·exact((ueW η aeN).add ((u1C (dq.trans (a.trans oQ))).ad4 10)).ad4 _
  ·exact((ueW η aeK).add (u1C (dq.trans (a.trans oQ)))).ad4 _
 ·rintro(i|i)
  ·change (u^(2^i.val)).natDegree<=_
   rw[natDegree_pow]
   exact(Nat.mul_le_mul (Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show i.val<=4 by omega)) c).trans oQ
  change (v^(2^i.val)).natDegree<=_
  rw[natDegree_pow,d]
  exact(Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show i.val<=3 by omega))).trans oQ
 ·rintro(i|i) R _ _ σ x y nil hJ hU he
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) u=0 from zu R σ x y nil hJ hU he,
    zero_pow oL]
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) v=0 from zv R σ x y nil hJ hU he,
    zero_pow oL]
 ·exact independent η q (dq.trans a) c d
 ·simp
end
end utN
end
end ProximityPrize.SubmissionBinaryLower.DE
end UnitJLinear53
section UnitJointLayer64
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K}{P D:ℕ}{h l p:K[X]}
private lemma w2(f:Frame S P D h l p)(m:S.U.Separable)
    {M k:ℕ}(w:Witness S M)(n:M+k<S.U.natDegree)
    {b:K[X]}(db:b.natDegree<=k)(j:S.U∣S.J*b):b=0:=by
 by_contra t
 obtain⟨r,rp,q,qn,dq,vq⟩:=w
 let R:=(S.U.map jK).roots.toFinset
 have card:R.card=S.U.natDegree:=by
  unfold R
  rw[Multiset.toFinset_card_of_nodup (nodup_roots m.map),
    <-(IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map]
 have A:S.U.map jK≠0:=map_ne_zero f.un
 have g:S.U.map jK∣S.J.map jK*b.map jK:=by
  obtain⟨a,ha⟩:=j
  exact⟨a.map jK,by rw[<-Polynomial.map_mul,ha,Polynomial.map_mul]⟩
 have u:q*(b.map jK)^r≠0:=mul_ne_zero qn (pow_ne_zero _ (map_ne_zero t))
 have z (x:L)(hx:x∈R):r<=rootMultiplicity x (q*(b.map jK)^r):=by
  have o:(S.U.map jK).eval x=0:=(mem_roots A).mp (Multiset.mem_toFinset.mp hx)
  have d:(S.J.map jK).eval x*(b.map jK).eval x=0:=by
   obtain⟨c,ce⟩:=g
   rw[<-eval_mul,ce,eval_mul,o,zero_mul]
  apply(le_rootMultiplicity_iff u).mpr
  rcases mul_eq_zero.mp d with v|y
  ·exact dvd_mul_of_dvd_left ((le_rootMultiplicity_iff qn).mp (vq x v o)) _
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr y) _) _
 have e:∑ _x∈R,r<=(q*(b.map jK)^r).natDegree:=
  (Finset.sum_le_sum z).trans (sum_rootMultiplicity_le_natDegree _)
 rw[Finset.sum_const,smul_eq_mul,card] at e
 have s:=(natDegree_mul_le (p:=q) (q:=(b.map jK)^r))
 rw[natDegree_pow,natDegree_map] at s
 have B:(M+1+k)*r<=S.U.natDegree*r:=Nat.mul_le_mul_right r oT
 rw[add_mul (M+1),mul_comm k r] at B
 have:=Nat.mul_le_mul_left r db
 omega
private lemma wW(f:Frame S P D h l p)
    {B k c:ℕ}(m:∀ b:K[X],b.natDegree<=k->S.U∣S.J*b->b=0)
    (n:max S.e.natDegree p.natDegree<=c)(g:c+k<=B)
    (u:¬Witness S B){a b:K[X]}(q:a.natDegree<=k)(db:b.natDegree<=k)
    (j:S.U∣a+h*b):a=0/\b=0:=by
 have o:S.e*a-p*b=S.e*(a+h*b)-S.J*b:=by rw[f.ej];ring
 have d:S.e*a-p*b=0:=by
  by_contra t
  apply u
  apply f.witness
  refine⟨1,by decide,_,t,?_,?_⟩
  ·rw[Nat.mul_one]
   exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
     (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans n) q).trans g))
     (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans n) db).trans g))))
  intro R _ _ σ x y nil r s _
  rw[pow_one] at nil
  rw[nil,add_zero,o]
  obtain⟨z,hz⟩:=j
  rw[hz]
  change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_
  rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,r,s,zero_mul,zero_mul,mul_zero,sub_zero]
 have zero:b=0:=by
  apply m b db
  rw[<-sub_eq_zero.mp (o.symm.trans d)]
  exact dvd_mul_of_dvd_right j _
 rw[zero,mul_zero,sub_zero] at d
 exact⟨(mul_eq_zero.mp d).resolve_left f.en,zero⟩
lemma Frame.lY9(f:Frame S P D h l p)
    (hd:h.natDegree=D)(c k n r B:ℕ)
    (q:∀ b:K[X],b.natDegree<=k->S.U∣S.J*b->b=0)
    (A:max S.e.natDegree p.natDegree<=c)
    (m:c+k<=B)(N:0<r)(wa:r<=P)
    (high:D+k+n*S.U.natDegree<(B+1)*r)
    (o:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 by_contra O
 have F:GQ S 1 0 c (1:K[X]):=by
  refine⟨OX S.e,(aev S.e).trans ((le_max_left _ _).trans A),?_⟩
  intro R _ _ σ x y nil G hU he
  rw[map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
 have e1:GQ S 1 0 c h:=by
  refine⟨OX S.e*C h-OX p,?_,?_⟩
  ·apply(natDegree_sub_le _ _).trans
   apply le_trans _ A
   apply max_le_max _ (aev p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (aev S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil G hU he
  rw[f.ej,eval₂_add,eval₂_mul] at G
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,ajZ,ats]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination G
 obtain⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have V:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool×Fin (k+1)
 let H (i:I):K[X]:=pick 1 h i.1*Polynomial.X^i.2.val
 let R (z:Fin (n+1)×I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1)×I):GQ S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:GQ S 1 0 c (pick 1 h z.2.1):=by unfold pick;split;exact F;exact e1
  have p1:GQ S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:=(p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1)×I):(R z).natDegree<=D+k+n*S.U.natDegree:=by
  have Q:(pick (1:K[X]) h z.2.1).natDegree<=D:=by unfold pick;split;simp;exact hd.le
  have T:(H z.2).natDegree<=D+k:=natDegree_mul_le.trans
    (Nat.add_le_add Q (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply(Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add T ((Nat.add_le_add (Nat.mul_le_mul_left _ V) le_rfl).trans ?_)
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have M (u:Fin (n+1)×I->K)(ne:u≠0):(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  have t (j:Fin (n+1))(div:S.U∣W j):∀i,u (j,i)=0:=by
   let w (i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
   have eq:W j=w true+h*w false:=by
    change (∑i:Bool×Fin (k+1),C (u (j,i))*H i)=_
    rw[Fintype.sum_prod_type,Fintype.sum_bool]
    simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,w,row,Finset.mul_sum]
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro i _
    ring
   rw[eq] at div
   obtain⟨a,b⟩:=wW f q A m O (arF _) (arF _) div
   rintro⟨i,z⟩
   cases i
   ·exact row_zero _ b z
   exact row_zero _ a z
  have s (j)(d:S.U∣W j):W j=0:=by
   unfold W
   simp only[t j d,map_zero,zero_mul,Finset.sum_const_zero]
  intro zero
  have u0:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  have z:=uk4.b2b f.un f.redU n W s u0
  apply ne
  funext ⟨j,i⟩
  exact t j (by rw[z];exact dvd_zero _) i
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1)×I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using o
 obtain⟨g,gn,dg,hg⟩:=atq S R 1 (n*S.ℓ) (c+k) r _ pk top M (by rwa[f.len]) nc
 exact O (f.witness ⟨r,N,g,gn,dg.trans_lt high,hg⟩)
lemma Frame.ujm(f:Frame S P D h l p)(s:S.U.Separable)
  (v:h.natDegree=D){M:ℕ}(w:Witness S M)(c k n r B:ℕ)
  (t:max S.e.natDegree p.natDegree<=c)(j:M+k<S.U.natDegree)
  (a:c+k<=B)(q:0<r)(o:r<=P)
  (g:D+k+n*S.U.natDegree<(B+1)*r)
  (d:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 apply f.lY9 v c k n r B ?_ t a q o g d
 intro b u m
 exact w2 f s w j u m
end
end ProximityPrize.SubmissionBinaryLower.DE
end UnitJointLayer64
section UnitJointEight63
section
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.Fq
open Polynomial ubl
local notation (priority:=high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
section
def anF:List BF64:=[iU 15106501456131604877,iU 16495366075478174036,iU 6968005807143142718,iU 6599959795977431681,iU 6318006798845402184]
def aFZ:List BF64:=[iU 3219054769039023589,iU 4905658328622405976,iU 9790303672268925674,iU 12512217216284816199,iU 15564115458513917550,iU 5643626200668935894,iU 6110534178118138347,iU 10515810289841643478,iU 10001370111586582592,iU 1593829422508294271,iU 2696852234598519808,iU 14228878798558894558,iU 4988504664836800160,iU 3972869077522383867,iU 17193511660694567723,iU 16744342703823544001,iU 1]
private lemma w3:aou=plus anF (shift 5 aFZ):=by decide+kernel
lemma eC8:jF=linear emb anF+(linear emb aFZ)^(2^5):=by
 have t:=bzq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[by2,w3,afO,avk,upX] at t
 simpa only[linear,eval₂_C_X] using t.symm
end
end ProximityPrize.SubmissionBinaryLower.Fq
end
end
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.DE
open Fq Polynomial ubl lY Fl ubQ jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] jF
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
end ProximityPrize.SubmissionBinaryLower.DE
end
section
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.Fq
open Polynomial ubl
local notation (priority:=high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
section
def ueg:List BF64:=[iU 15106501456131604877,iU 16495366075478174036,iU 6968005807143142718,iU 6599959795977431681,iU 6318006798845402184,iU 9920348466408400594]
def ujv:List BF64:=[iU 18433010755362860723,iU 8556972696170984457,iU 11821946058436123297,iU 9987272087023918810,iU 17238781532404800204,iU 17990884516848347489,iU 8837484785089110965,iU 10809624825448730369,iU 1068195326101411974,iU 4451690038215092448,iU 9456366901015734698,iU 18254965420506210029,iU 14757212915094548533,iU 6239528568338144328,iU 11631134180490856360,iU 1]
private lemma w4:aou=plus ueg (shift 6 ujv):=by decide+kernel
lemma b9U:jF=linear emb ueg+(linear emb ujv)^(2^6):=by
 have t:=bzq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[by2,w4,afO,avk,upX] at t
 simpa only[linear,eval₂_C_X] using t.symm
end
end ProximityPrize.SubmissionBinaryLower.Fq
end
end
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.DE
open Fq Polynomial ubl lY Fl ubQ jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] jF
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
lemma lZi(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(l:J≠0)(h:e≠0)
  (j:A.tA B=J^(2^4))(g:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (b:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  31000<=(U.natDegree:ℤ)\/192*Sw (A.tA B) U b<=2097152+67*(U.natDegree:ℤ):=by
 intro U
 obtain⟨S,a,f,dy,dz,bound⟩:=am9 A B 4 J e l h j g num b ueg ujv 32768
  oQ (Kt emb ueg 5 oQ (by decide+kernel)) b9U
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U b<=(M:ℤ) at bound
 have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*a.natDegree):=f.top
 by_cases m:31000<=S.U.natDegree
 ·left;omega
 right
 have k:(linear emb ujv).natDegree=32768:=Kt emb ujv 15 oQ (by decide+kernel)
 let c:=S.U.natDegree/64
 let M:=(32768+S.U.natDegree+3*c)/3
 have d:=f.u8T k 1 c (3*c) 3 M
  (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
  oQ oQ (by unfold M;omega) oT
 have v:=bound _ (f.witness d)
 unfold M c at v
 omega
end ProximityPrize.SubmissionBinaryLower.DE
end
end UnitJointEight63
section UnitLevels67
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.DE.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def Block(p:F[X]):Prop:=∃a:F[X],p=a^64
namespace Block
variable {u v:F[X]}
lemma deg(h:Block u):u.natDegree%64=0:=by
 obtain⟨a,rfl⟩:=h
 rw[natDegree_pow]
 omega
lemma add(h:Block u)(g:Block v):Block (u+v):=by
 obtain⟨a,rfl⟩:=h
 obtain⟨b,rfl⟩:=g
 exact⟨a+b,(add_pow_char_pow a b 2 6).symm⟩
lemma mul(h:Block u)(g:Block v):Block (u*v):=by
 obtain⟨a,rfl⟩:=h
 obtain⟨b,rfl⟩:=g
 exact⟨a*b,(mul_pow a b 64).symm⟩
lemma sc[PerfectRing F 2](h:Block u)(t:F):Block (C t*u):=by
 apply Block.mul _ h
 let z:=((frobeniusEquiv F 2).symm^[6]) t
 have a:z^64=t:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 t 6
 exact⟨C z,by rw[<-map_pow,a]⟩
end Block
structure Shape (l y:F[X]) where
 t:F[X]
 z:F[X]
 β:F
 γ:F
 δ:F
 q:F[X]
 dl:l.natDegree=32
 dy:y.natDegree=32
 dt:t.natDegree=16
 dz:z.natDegree=8
 dq:Block q
 qd:q.natDegree<=64
 low:l^2=t+C β*l+q
 high:y=C γ*l+C δ*t+z
lemma aJ9{p q:F[X]}(c:p.natDegree≠q.natDegree):
 (p+q).natDegree=max p.natDegree q.natDegree:=by
 rcases lt_or_gt_of_ne c with b|a
 ·rw[natDegree_add_eq_right_of_natDegree_lt b,max_eq_right b.le]
 rw[natDegree_add_eq_left_of_natDegree_lt a,max_eq_left a.le]
variable {l y:F[X]}(s:Shape l y)
lemma u4i{a b c:F[X]}(v:Block a)(w:Block b)(x:Block c):
 let n:=a*s.t+b*l+c
 (a≠0->a.natDegree+16<=n.natDegree)/\(b≠0->b.natDegree+32<=n.natDegree) /\
 c.natDegree<=n.natDegree /\
 (n.natDegree%64=0\/n.natDegree%64=16\/n.natDegree%64=32):=by
 have dt:=s.dt
 have dl:=s.dl
 have y:=v.deg
 have A:=w.deg
 have u:=x.deg
 have p:s.t≠0:=by intro m;rw[m,natDegree_zero] at dt;omega
 have o:l≠0:=by intro m;rw[m,natDegree_zero] at dl;omega
 have k:(a*s.t+b*l).natDegree=max (a*s.t).natDegree (b*l).natDegree:=by
  by_cases q:a=0
  ·simp[q]
  by_cases r:b=0
  ·simp[r]
  apply aJ9
  rw[natDegree_mul q p,natDegree_mul r o]
  omega
 have f:a=0/\(a*s.t).natDegree=0\/a≠0/\(a*s.t).natDegree=a.natDegree+16:=by
  by_cases z:a=0
  ·exact Or.inl ⟨z,by simp[z]⟩
  exact Or.inr ⟨z,by rw[natDegree_mul z p,dt]⟩
 have j:b=0/\(b*l).natDegree=0\/b≠0/\(b*l).natDegree=b.natDegree+32:=by
  by_cases z:b=0
  ·exact Or.inl ⟨z,by simp[z]⟩
  exact Or.inr ⟨z,by rw[natDegree_mul z o,dl]⟩
 dsimp only
 by_cases zero:a=0/\b=0
 ·simp[zero.1,zero.2,u]
 have d:(a*s.t+b*l+c).natDegree=max (a*s.t+b*l).natDegree c.natDegree:=by
  apply aJ9
  rcases f with e|e<;>obtain g|g:=j
  ·exact(zero ⟨e.1,g.1⟩).elim
  all_goals omega
 rw[d,k]
 rcases f with e|e<;>obtain g|g:=j
 all_goals
  refine⟨?_,?_,by omega,?_⟩
  ·intro h;first| exact(h e.1).elim | omega
  ·intro h;first| exact(h g.1).elim | omega
  ·omega
def uok(s:Shape l y)(r:F[X]):Prop:=
 ∃a b c:F[X],Block a/\Block b/\Block c/\r=a*s.t+b*l+c
lemma uok.plus{s:Shape l y}{r v:F[X]}
 (h:uok s r)(g:uok s v):uok s (r+v):=by
 obtain⟨a,b,c,ha,hb,hc,rfl⟩:=h
 obtain⟨d,e,f,hd,he,hf,rfl⟩:=g
 exact⟨a+d,b+e,c+f,ha.add hd,hb.add he,hc.add hf,by ring⟩
lemma uok.Tj{s:Shape l y}{r:F[X]}(h:uok s r):
 r.natDegree%64=0\/r.natDegree%64=16\/r.natDegree%64=32:=by
 obtain⟨a,b,c,ha,hb,hc,rfl⟩:=h
 exact(u4i s ha hb hc).2.2.2
variable [PerfectRing F 2]
lemma hEy{a:F[X]}(h:Block a):uok s (a*l^2):=by
 exact⟨a,C s.β*a,a*s.q,h,h.sc _,h.mul s.dq,by rw[s.low];ring⟩
lemma u5Y(a b c:F[X]):
 let w:=a^64*l^2+b^64*l+c^64
 uok s w/\64*a.natDegree<=w.natDegree /\
 64*b.natDegree<=w.natDegree/\64*c.natDegree<=w.natDegree+64 /\
 (w=0->a=0/\b=0/\c=0):=by
 intro w
 let B:=C s.β*a^64+b^64
 let G:=a^64*s.q+c^64
 have e:Block (a^64):=⟨a,rfl⟩
 have n:Block B:=(e.sc _).add ⟨b,rfl⟩
 have o:Block G:=(e.mul s.dq).add ⟨c,rfl⟩
 have d:w=a^64*s.t+B*l+G:=by unfold w B G;rw[s.low];ring
 obtain⟨ab,bb,gb,_⟩:=u4i s e n o
 rw[<-d] at ab bb gb
 have k:(a^64).natDegree<=w.natDegree:=by
  by_cases z:a^64=0
  ·simp[z]
  exact le_trans (Nat.le_add_right _ _) (ab z)
 have r:B.natDegree<=w.natDegree:=by
  by_cases z:B=0
  ·simp[z]
  exact le_trans (Nat.le_add_right _ _) (bb z)
 have g:b^64=B-C s.β*a^64:=by unfold B;ring
 have j:c^64=G-a^64*s.q:=by unfold G;ring
 refine⟨⟨_,_,_,e,n,o,d⟩,by rwa[natDegree_pow] at k,?_,?_,?_⟩
 ·rw[<-natDegree_pow,g]
  exact(natDegree_sub_le _ _).trans (max_le r ((natDegree_C_mul_le _ _).trans k))
 ·rw[<-natDegree_pow,j]
  exact(natDegree_sub_le _ _).trans (max_le (gb.trans (Nat.le_add_right _ _))
   (natDegree_mul_le.trans (Nat.add_le_add k s.qd)))
 intro m
 have f:a^64=0:=by by_contra h;have:=ab h;rw[m,natDegree_zero] at this;omega
 have p:B=0:=by by_contra h;have:=bb h;rw[m,natDegree_zero] at this;omega
 rw[f,p,zero_mul,zero_mul,zero_add,zero_add] at d
 rw[p,f,mul_zero,sub_zero] at g
 rw[<-d,m,f,zero_mul,sub_zero] at j
 exact⟨eq_zero_of_pow_eq_zero f,eq_zero_of_pow_eq_zero g,eq_zero_of_pow_eq_zero j⟩
end
end ProximityPrize.SubmissionBinaryLower.DE.A67
end UnitLevels67
section UnitRoot67
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.DE.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private lemma wm(p q:F[X]):
 hasseDeriv 2 (p*q)=p*hasseDeriv 2 q+derivative p*derivative q+hasseDeriv 2 p*q:=by
 rw[hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp[Finset.sum_range_succ]
private lemma wn(p:F[X]):derivative (p^2)=0:=by
 rw[pow_two,derivative_mul,mul_comm (derivative p) p,CharTwo.add_self_eq_zero]
private lemma wz(p:F[X]):hasseDeriv 2 (p^2)=(derivative p)^2:=by
 rw[pow_two,wm,pow_two,mul_comm (hasseDeriv 2 p) p,add_right_comm,
  CharTwo.add_self_eq_zero,zero_add]
lemma u0E(a:F[X]):derivative (a^64)=0:=by
 rw[show (64:ℕ)=32*2 by decide,pow_mul,wn]
private lemma wX(a:F[X]):hasseDeriv 2 (a^64)=0:=by
 rw[show (64:ℕ)=(16*2)*2 by decide,pow_mul,wz,pow_mul,wn]
 simp
private lemma wY{x:F}{u:F[X]}(a:(Polynomial.X-C x)^3∣u):
 u.eval x=0/\(derivative u).eval x=0/\(hasseDeriv 2 u).eval x=0:=by
 obtain⟨p,rfl⟩:=a
 rw[pow_succ,wm,wm,derivative_mul,derivative_mul,wn]
 simp[eval_add,eval_mul]
lemma b1T{a b c l:F[X]}{x:F}(f:(derivative l).eval x≠0)
 (g:(Polynomial.X-C x)^3∣a^64*l^2+b^64*l+c^64):
 a.eval x=0/\b.eval x=0/\c.eval x=0:=by
 obtain⟨u,v,w⟩:=wY g
 simp only[map_add,derivative_mul,u0E,wn,zero_mul,mul_zero,zero_add,
   add_zero,eval_mul,eval_pow] at v
 have d:b.eval x=0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp v).resolve_right f)
 simp only[map_add,wm,u0E,wX,wz,zero_mul,mul_zero,
   zero_add,add_zero,eval_add,eval_mul,eval_pow,d,zero_pow (by decide:(64:ℕ)≠0)] at w
 have e:a.eval x=0:=eq_zero_of_pow_eq_zero
   ((mul_eq_zero.mp w).resolve_right (pow_ne_zero _ f))
 simp only[eval_add,eval_mul,eval_pow,d,e,zero_pow (by decide:(64:ℕ)≠0),
    zero_mul,zero_add] at u
 exact⟨e,d,eq_zero_of_pow_eq_zero u⟩

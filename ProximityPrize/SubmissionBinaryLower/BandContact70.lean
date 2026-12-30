import ProximityPrize.SubmissionBinaryLower.GroupOfRegularSystem
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
lemma normal_cap {m s k r b a:ℕ}(x y:K[X])(e:r<=1)(i:LocalBasisIdx m s)(c:ugP m s x y (k,r,b,a) i≠0) :
  localWeight i.1<=2*b+r+k:=by
  by_contra! bad
  refine c ?_;unfold ugP;refine Finset.sum_eq_zero fun u _=>Finset.sum_eq_zero fun v hv=>?_
  have d:v<=b:=Nat.le_of_lt_succ (Finset.mem_range.mp hv)
  have z (q j:ℕ) (h:q+j<=r+k) : ufB m s q j u v i=0:=by
    by_contra hh
    have:=uAlA m s q j u v i hh;omega
  split_ifs with h
  .rw[z 0 k (by omega)]
   simp
  .rw[z 0 k (by omega),z 0 (k+1) (by omega),z 1 k (by omega)]
   simp
lemma uDAG {m s w WF:ℕ}(l:0<w)(x y:K[X])(f:KerDIdx w WF 1->K[X])(bound:∀i,f i≠0 -> uck.grade i.1<=5)(v:ℕ×ℕ×ℕ×ℕ)(i:LocalBasisIdx m s)(d:uhA x y f v i≠0) :
    localWeight i.1<=5+localWeight v:=by
  obtain ⟨q,j,a,b⟩:=v;simp only[localWeight]
  by_contra! bad
  refine d ?_;unfold uhA;refine Finset.sum_eq_zero fun e _=>?_
  rcases e with ⟨⟨k,r,c,t⟩,he⟩
  by_cases zero:f ⟨(k,r,c,t),he⟩=0
  .simp [zero]
  have g:=bound _ zero;simp only[uck.grade] at g;have o:=((uew w WF 1 l k r c t).mp he).1;apply mul_eq_zero_of_right;refine Finset.sum_eq_zero fun u _=>Finset.sum_eq_zero fun v hv=>?_
  have n:v<=c:=Nat.le_of_lt_succ (Finset.mem_range.mp hv)
  have z (q' j':ℕ) (h:q'+j'<=r+k+j+q) :
      ufB m s q' j' (u+a) (v+b) i=0:=by
    by_contra hh
    have h0:=uAlA m s q' j' (u+a) (v+b) i hh;unfold localWeight at h0;omega
  split_ifs with h
  .rw[z q (k+j) (by omega)]
   simp
  .rw[z q (k+j) (by omega),z q (k+1+j) (by omega),z (q+1) (k+j) (by omega)]
   simp
end
end ProximityPrize.SubmissionBinaryLower.uia
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Fibre K):=AddMonoidAlgebra.commRing
lemma uAi9 {m s r J T:ℕ}(u:LocalBasisIdx m s -> K[X])(cap:∀ i,u i≠0 -> i.1.2.1<=r /\ localWeight i.1<=J /\ (u i).natDegree<=T) :
    Series (multiplier u) r J T:=by
  intro t;unfold multiplier;rw [finsetSum_coeff];apply (in_box _ _ _ _).mp;intro a b l ho;rw [c3_sum];apply Finset.sum_eq_zero;intro i _
  by_cases h:u i=0
  . simp only[h,locC,map_zero,zero_mul,coeff_zero,uAaB]
  obtain ⟨hj,hw,ht⟩:=cap i h;unfold localWeight at hw;apply (in_box _ _ _ _).mpr _ a b l ho;unfold udE
  have c:=(ukd.const (u i)).mul
    ((((ordinate.pow i.1.1).mul (linearSlope.pow i.1.2.1)).mul
     (spatial.pow i.1.2.2.1)).mul (uA0J.pow i.1.2.2.2))
  exact (c t).mono (by simp;omega) (by simp;omega) (by simp;omega)
lemma transfer {s r J T m:ℕ} {g p:LP}(j:Series g s J T)(d:Series p r J T)(h:twOrdGE (g-p) m)(i:ℕ)(n:i+J<m) : Bounds (g.coeff i) (r+2*i) J T:=by
  suffices e:g.coeff i=p.coeff i by rw[e];exact d i
  ext b a l
  by_cases f:b<=J
  . have c:=h i b (by omega)
    unfold twCoeff at c;rw [coeff_sub,coeff_sub,sub_eq_zero] at c;rw [c]
  . have z {Q:Fibre K} {k:ℕ} (hq:Bounds Q k J T) : c3 Q a b l = 0:=by
      by_contra hn
      exact f (by simpa using hq.ordinate a b l hn)
    exact (z (j i)).trans (z (d i)).symm
end
end ProximityPrize.SubmissionBinaryLower.uia
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
private lemma uAAD {d:Type*} [CommRing d](P:Polynomial d[X])(a b:ℕ):
  ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=> simp only[map_add,coeff_add,hp,hq]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add u v hu hv=> simp only[map_add,coeff_add,hu,hv]
  | monomial i c=>
   rw[Polynomial.Bivariate.swap_monomial_monomial];simp only[coeff_monomial,Finsupp.single_apply]
   by_cases a=i<;>by_cases b=j<;>simp[*,eq_comm]
lemma slope_iff (p:Fibre K)(k:ℕ) :
    WtLE 1 0 0 k p ↔ (Bivariate.swap p).natDegree<=k:=by
  constructor
  . intro h
    apply natDegree_le_iff_coeff_eq_zero.mpr;intro i hi;ext b l;rw[uAAD,coeff_zero,coeff_zero]
    by_contra hn
    have c:i<=k:=by simpa using h i b l hn
    omega
  . intro h i b l hn
    have a : (Bivariate.swap p).coeff i≠0:=by
      intro he;apply hn;unfold c3;rw[<-uAAD p i b,he,coeff_zero,coeff_zero]
    simpa using (le_natDegree_of_ne_zero a).trans h
lemma uBW1 {f g:Fibre K} {k:ℕ}(d:f≠0)(h:WtLE 1 0 0 k (f*g)) : WtLE 1 0 0 k g:=by
  rw [slope_iff,map_mul] at h;rw [slope_iff]
  by_cases c:g=0
  . simp [c]
  have a (p:Fibre K) (hp:p≠0) : Bivariate.swap p≠0:=by
    intro he;apply hp;apply Polynomial.ext;intro b;rw [coeff_zero];apply Polynomial.ext;intro i;rw [<-uAAD p i b,he,coeff_zero,coeff_zero,coeff_zero]
  rw [natDegree_mul (a _ d) (a _ c)] at h;omega
lemma uDa9 {f v:LP} {k:ℕ}(g:f.coeff 0≠0)(e:∀j,WtLE 1 0 0 (2*(j+1)) (f.coeff (j+1)))(i:ℕ)(d:∀j,j <= i -> WtLE 1 0 0 (k+2*j) ((f*v).coeff j)) :
    WtLE 1 0 0 (k+2*i) (v.coeff i):=by
  classical
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    apply uBW1 g;have H:=d i le_rfl
    rw [coeff_mul,<-Finset.add_sum_erase _ _ (show (0,i)∈Finset.antidiagonal i from
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.zero_add i))] at H
    intro a b l hn
    by_contra h
    apply hn;have c:=not_not.mp (mt (H a b l) h);rw[c3_add,c3_sum] at c;rw [Finset.sum_eq_zero,add_zero] at c
    . exact c
    . rintro ⟨j,t⟩ hj
      obtain ⟨ne,mem⟩:=Finset.mem_erase.mp hj;have eq:j+t=i:=Finset.HasAntidiagonal.mem_antidiagonal.mp mem
      cases j with
      | zero=>simp [<-eq] at ne
      | succ j =>
        have r:=((e j).mul (ih t (by omega) (fun u hu=>d u (by omega)))).mono
          (show 2*(j+1)+(k+2*t)<=k+2*i by omega)
        exact not_not.mp (mt (r a b l) h)
end
end ProximityPrize.SubmissionBinaryLower.uia
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
def depth (e:ℕ×ℕ×ℕ×ℕ):ℕ:=e.1+e.2.2.1+e.2.2.2
def chosen (m r J:ℕ)(e:ℕ×ℕ×ℕ×ℕ):Prop :=
  (depth e < m \/ r < e.2.1) /\ localWeight e <= J
lemma uBUp {m s M r J:ℕ}(hr:1<=r)(c:LocalBasisIdx m s->K[X])(o:∀ i,c i≠0 -> chosen M r J i.1)(w:twOrdGE (multiplier c) M)(hs:∀ i,i<=J -> WtLE 1 0 0 (r+2*i) ((multiplier c).coeff i)) :
    ∀ e,c e=0:=by
 let A:=Polynomial K
 classical
 by_contra hnot
 push Not at hnot
 let q:=Finset.univ.filter fun e:LocalBasisIdx m s=> c e≠0
 have v:q.Nonempty:=by
  rcases hnot with ⟨e,he⟩;exact ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
 let f (e:LocalBasisIdx m s):ℕ:=e.1.1+e.1.2.2.1+e.1.2.2.2;obtain ⟨e0,he0_mem,he0_min⟩:=Finset.exists_min_image q f v;have g:c e0≠0:=(Finset.mem_filter.mp he0_mem).2;let p0:=e0.1.2.2.1+e0.1.2.2.2;let b:=e0.1.1
 have d:(twCoeff (multiplier c) p0 b).coeff (e0.1.2.1+2*e0.1.2.2.2)=0:=by
  by_cases p:p0+b<M
  . rw[w _ _ p,coeff_zero]
  obtain ⟨hj,hw⟩:r<e0.1.2.1 /\ localWeight e0.1<=J:=
   ⟨(o e0 g).1.resolve_left (by unfold depth;dsimp[p0,b] at p;omega),(o e0 g).2⟩
  have ha:e0.1.2.1<2\/e0.1.2.2.1=0:=((ujg m s _ _ _ _).mp e0.2).2.2;unfold localWeight at hw;have z:p0<=J:=by dsimp[p0];omega
  apply Polynomial.ext;intro l;rw[coeff_zero]
  by_contra hn
  have y:=hs p0 z (e0.1.2.1+2*e0.1.2.2.2) b l hn;dsimp[p0] at y;omega
 unfold multiplier at d
 have k: ∀ (a:A) (H:LocalPoly A),
   twCoeff (locC a*H) p0 b=C a*twCoeff H p0 b:=by
  intro a H;unfold locC twCoeff;simp[coeff_C_mul]
 unfold twCoeff at d;rw[udi,udi,udi] at d
 have t:(∑ e:LocalBasisIdx m s,(((locC (c e)*udE e.1).coeff p0).coeff b).coeff
   (e0.1.2.1+2*e0.1.2.2.2))=c e0:=by
  rw[Finset.sum_eq_single e0]
  .have h:=k (c e0) (udE e0.1)
   change (twCoeff (locC (c e0)*udE e0.1) p0 b).coeff _=c e0
   have j:=uAP4 (A:=A) e0.1.1 e0.1.2.1 e0.1.2.2.1 e0.1.2.2.2 p0 b
    (by dsimp[p0,b];omega)
   rw[h,show udE (A:=A) e0.1=udE (e0.1.1,e0.1.2.1,e0.1.2.2.1,e0.1.2.2.2) from rfl,j];simp[p0,b,coeff_C_mul,coeff_X_pow]
  .intro e _ hne
   by_cases n:c e=0
   .simp[n,locC]
   .have x:f e0<=f e:=he0_min e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩)
    change (twCoeff (locC (c e)*udE e.1) p0 b).coeff _=0
    have j:=uAP4 (A:=A) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 p0 b
     (by dsimp[p0,b,f] at x ⊢;omega)
    rw[k,show udE (A:=A) e.1=udE (e.1.1,e.1.2.1,e.1.2.2.1,e.1.2.2.2) from rfl,j];split_ifs with hpq
    .rw[coeff_C_mul,coeff_X_pow]
     split_ifs with hR
     .exfalso;exact hne (uA31 hpq.1.symm hpq.2.symm hR.symm)
     .ring
    .simp
  .intro h;exact absurd (Finset.mem_univ _) h
 rw[t] at d;exact g d
end
end ProximityPrize.SubmissionBinaryLower.uia
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
noncomputable local instance:CommRing (LocalPoly (Polynomial K)):=AddMonoidAlgebra.commRing
def normal {w W WF d m s k:ℕ}(x:K)(y:K[X])(f:KerDIdx w WF d->K[X])(g:KerDIdx w W s->K[X])(v:LocalBasisIdx (m-k) (s-d)->K[X])(i:LocalBasisIdx m s) : K[X] :=
  (∑ e,g e*ugP m s (C x) y e.1 i) -
  (∑ j,v j*uhA (C x) y f j.1 i)
private lemma combine {m s:ℕ}(a b:LP)(c d:LocalBasisIdx m s->K[X])(e:twOrdGE (a-multiplier c) m)(h:twOrdGE (b-multiplier d) m) :
    twOrdGE ((a-b)-multiplier (fun i=>c i-d i)) m:=by
  have he:multiplier (fun i=>c i-d i)=multiplier c-multiplier d:=by
    unfold multiplier;refine Eq.trans ?_ (Finset.sum_sub_distrib (s:=Finset.univ) (f:=fun i=>locC (c i)*udE i.1) (g:=fun i=>locC (d i)*udE i.1))
    apply Finset.sum_congr rfl;intro i _;unfold locC;rw [map_sub,map_sub,map_sub,sub_mul]
  rw [he,sub_sub_sub_comm (α:=LocalPoly (Polynomial K))];exact uxQ e h
lemma uCbp [CharP K 2] {wY W W_F d m s k:ℕ}(r:0<wY)(q:d<=s)(x:K)(y:K[X])(f:KerDIdx wY W_F d->K[X])(g:KerDIdx wY W s->K[X])(v:LocalBasisIdx (m-k) (s-d)->K[X]):
  twOrdGE ((localized x y g - localized x y f * multiplier v) -
    multiplier (normal (m:=m) (k:=k) x y f g v)) m:=by
 classical
 have h1:twOrdGE ((∑ e:KerDIdx wY W s,locC (g e)*udF (C x) y e.1) -
   ∑ idx:LocalBasisIdx m s,locC (∑ e:KerDIdx wY W s,g e*ugP m s (C x) y e.1 idx) *
    udE idx.1) m:=by
  have h:(∑ e:KerDIdx wY W s,locC (g e)*udF (C x) y e.1) -
    ∑ idx:LocalBasisIdx m s,locC (∑ e:KerDIdx wY W s,g e*ugP m s (C x) y e.1 idx) *
     udE idx.1 =
    ∑ e:KerDIdx wY W s,locC (g e) *
     (udF (C x) y e.1 -
      ∑ idx:LocalBasisIdx m s,locC (ugP m s (C x) y e.1 idx)*udE idx.1):=by
   simp_rw[locC,map_sum,Finset.sum_mul]
   rw[Finset.sum_comm,<- Finset.sum_sub_distrib (G:=LocalPoly (Polynomial K))]
   apply Finset.sum_congr rfl;intro e _
   have i: ∀ a b c:LocalPoly (Polynomial K),a*(b-c)=a*b-a*c:=fun a b c=>
    eq_sub_of_add_eq (G:=LocalPoly (Polynomial K)) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly (Polynomial K))])
   rw[i];congr 1
   refine (Finset.sum_congr rfl fun idx _=> ?_).trans (Finset.mul_sum _ _ _).symm
   simp only[map_mul,mul_assoc]
  rw[h];apply upx;intro e _
  have l:=(uew wY W s (by omega) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  simpa using ulc (unY _)
   (u1I m s (C x) y e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 l.1 l.2.1)
 have h2:twOrdGE ((∑ e1:KerDIdx wY W_F d,locC (f e1)*udF (C x) y e1.1) *
   (∑ b:LocalBasisIdx (m-k) (s-d),locC (v b)*udE b.1) -
   ∑ idx:LocalBasisIdx m s,locC (∑ b:LocalBasisIdx (m-k) (s-d),
    v b*uhA (C x) y f b.1 idx)*udE idx.1) m:=by
  have h:(∑ e1:KerDIdx wY W_F d,locC (f e1)*udF (C x) y e1.1) *
    (∑ b:LocalBasisIdx (m-k) (s-d),locC (v b)*udE b.1) -
    ∑ idx:LocalBasisIdx m s,locC (∑ b:LocalBasisIdx (m-k) (s-d),
     v b*uhA (C x) y f b.1 idx)*udE idx.1 =
    ∑ b:LocalBasisIdx (m-k) (s-d),locC (v b) *
     ((∑ e1:KerDIdx wY W_F d,locC (f e1)*udF (C x) y e1.1)*udE b.1 -
      ∑ idx:LocalBasisIdx m s,locC (uhA (C x) y f b.1 idx)*udE idx.1):=by
   have n:(∑ e1:KerDIdx wY W_F d,locC (f e1)*udF (C x) y e1.1) *
     (∑ b:LocalBasisIdx (m-k) (s-d),locC (v b)*udE b.1) =
     ∑ b:LocalBasisIdx (m-k) (s-d),
      (∑ e1:KerDIdx wY W_F d,locC (f e1)*udF (C x) y e1.1) *
      (locC (v b)*udE b.1):=Finset.mul_sum _ _ _
   have o:(∑ idx:LocalBasisIdx m s,locC (∑ b:LocalBasisIdx (m-k) (s-d),
      v b*uhA (C x) y f b.1 idx)*udE idx.1) =
     ∑ b:LocalBasisIdx (m-k) (s-d),∑ idx:LocalBasisIdx m s,
      locC (v b*uhA (C x) y f b.1 idx)*udE idx.1:=by
    trans ∑ idx:LocalBasisIdx m s,∑ b:LocalBasisIdx (m-k) (s-d),
      locC (v b*uhA (C x) y f b.1 idx)*udE idx.1
    .apply Finset.sum_congr rfl;intro idx _;unfold locC;simp only[map_sum,Finset.sum_mul]
    .exact Finset.sum_comm
   rw[n,o,<- Finset.sum_sub_distrib (G:=LocalPoly (Polynomial K))]
   apply Finset.sum_congr rfl;intro b _
   have i: ∀ a b' c:LocalPoly (Polynomial K),a*(b' - c)=a*b' - a*c:=fun a b' c=>
    eq_sub_of_add_eq (G:=LocalPoly (Polynomial K)) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly (Polynomial K))])
   rw[i]
   refine congrArg₂ (· - ·) (by rw[<- mul_assoc,mul_comm _ (locC (v b)),mul_assoc]) ?_
   refine (Finset.sum_congr rfl fun idx _=> ?_).trans (Finset.mul_sum _ _ _).symm
   unfold locC;simp only[map_mul,mul_assoc]
  rw[h];apply upx;intro b _
  have p:=((ujg (m-k) (s-d) _ _ _ _).mp b.2).1
  simpa using ulc (unY _)
   (uACZ (by omega) q (C x) y f b.1 p)
 exact combine _ _ (fun idx=>∑ e,g e*ugP m s (C x) y e.1 idx)
   (fun idx=>∑ j,v j*uhA (C x) y f j.1 idx) h1 h2
lemma uBAF {m s M:ℕ}(u:LocalBasisIdx m s->K[X])(cap:∀i,u i≠0 -> M<=depth i.1) : twOrdGE (multiplier u) M:=by
  apply upx;intro i _
  by_cases c:u i=0
  . simp only[c,locC,map_zero,zero_mul]
    intro a b h;simp[twCoeff]
  have d:=cap i c;rcases i with ⟨⟨q,j,a,b⟩,hi⟩;change M<=q+a+b at d
  have e:twOrdGE (udE (A:=K[X]) (q,j,a,b)) M:=by
    intro p q' hp;rw [uAP4 _ _ _ _ _ _ (by omega),if_neg (by omega)]
  exact u1J (by omega) (ulc (unY _) e)
lemma uCbo {w W WF m s k J:ℕ}(l:0<w)(r:5<=J)(x:K)(y:K[X])(f:KerDIdx w WF 1->K[X])(g:KerDIdx w W s->K[X])(v:LocalBasisIdx (m-k) (s-1)->K[X])(o:∀e,f e≠0 -> uck.grade e.1<=5)(p:∀e,g e≠0 -> uck.grade e.1<=J)(q:∀i,v i≠0 -> localWeight i.1<=J-5)(i:LocalBasisIdx m s)(n:normal (k:=k) x y f g v i≠0) :
    localWeight i.1<=J:=by
  by_contra bad
  refine n ?_;apply sub_eq_zero.mpr;refine Eq.trans (Finset.sum_eq_zero (fun e _=>?_)) (Finset.sum_eq_zero (fun j _=>?_)).symm
  . rcases e with ⟨⟨a,b,c,d⟩,he⟩
    by_cases z:g ⟨(a,b,c,d),he⟩=0
    . rw[z,zero_mul]
    apply mul_eq_zero_of_right
    by_contra hh
    have t:=((uew w W s l a b c d).mp he).1;exact bad ((normal_cap _ _ (show b<=1 by omega) i hh).trans (p _ z))
  . by_cases z:v j=0
    . rw [z,zero_mul]
    apply mul_eq_zero_of_right
    by_contra hh
    have h:=uDAG l _ _ f o j.1 i hh;have h2:=q _ z;omega
end
end ProximityPrize.SubmissionBinaryLower.uia
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
open ucK
lemma uBUo [CharP K 2] {w W WF m s k J M r q H T:ℕ}(a:0<w)(hs:1<=s)(hJ:5<=J)(ht:H<=T)(hM:M<=m)(x:K)(y:K[X])(c:y.natDegree<=q)(f:KerDIdx w WF 1->K[X])(g:KerDIdx w W s->K[X])(v:LocalBasisIdx (m-k) (s-1)->K[X])(d:∀e,f e≠0 -> uck.grade e.1<=5)(l:∀e,g e≠0 -> uck.grade e.1<=J)(o:∀i,v i≠0 -> localWeight i.1<=J-5)(t:mixed q (∑ e,cC (f e)*ucS e.1)<=H)(z:∀e,Fits (g e) (q*uck.grade e.1) T)(hv:∀i,Fits (v i) (q*localWeight i.1) (T-H))(aa:∀i:LocalBasisIdx m s,chosen M r J i.1 -> ∀n,n+q*localWeight i.1<=T ->
      (normal (k:=k) x y f g v i).coeff n=0) :
    twOrdGE (localized x y g - localized x y f * multiplier v) M /\
      ∀i,i+J<m -> Bounds ((localized x y g - localized x y f * multiplier v).coeff i)
        (r+2*i) J T:=by
  let u:=normal (k:=k) (m:=m) x y f g v
  have cut (i:LocalBasisIdx m s) (hn:u i≠0) :
      M<=depth i.1 /\ i.1.2.1<=r /\ localWeight i.1<=J /\ (u i).natDegree<=T:=by
    have af:=uCbo a hJ x y f g v d l o i hn
    have b:(u i).natDegree + q*localWeight i.1<=T :=
      uBCH a x y c ht f g v t z hv i hn
    have ab:¬chosen M r J i.1:=by
      intro hh;have hz:(u i).coeff (u i).natDegree=0:=aa i hh _ b;rw [coeff_natDegree] at hz;exact leadingCoeff_ne_zero.mpr hn hz
    unfold chosen at ab;exact ⟨by omega,by omega,af,by omega⟩
  have p:=uCbp (k:=k) (m:=m) a hs x y f g v;constructor
  . have h1:=u1J hM p
    have h2:=uBAF (M:=M) u (fun i h=>(cut i h).1)
    have h:=uwI h1 h2;unfold u at h;rwa [sub_add_cancel] at h
  intro i b;have hu:=uAi9 (r:=r) (J:=J) (T:=T) u (fun j h=>(cut j h).2)
  have ad:Series (localized x y g) s J T:=by
    apply ukd.sum x y q c a
    . intro j hn
      have h:=z j hn;exact (Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.le_add_right _ _)) _).trans h
    . intro j hn
      exact (Nat.le_add_right _ _).trans (l j hn)
  have ac:Series (localized x y f) 1 5 H:=by
    apply ukd.sum x y q c a
    . intro j hn
      have h:=uASr a f t j hn;exact (Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.le_add_right _ _)) _).trans h
    . intro j hn
      exact (Nat.le_add_right _ _).trans (d j hn)
  have ae:Series (multiplier v) (s-1) (J-5) (T-H):=by
    apply uAi9;intro j hn;have le:j.1.1+j.1.2.1<=s-1:=((ujg _ _ _ _ _ _).mp j.2).1;have h:=hv j hn;exact ⟨by omega,o j hn,by omega⟩
  refine transfer (s:=s) ?_ hu p i b;intro j;rw[coeff_sub];exact (ad j).sub ((ac.mul ae j).mono (by omega) (by omega) (by omega))
end
end ProximityPrize.SubmissionBinaryLower.uia

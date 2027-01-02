import ProximityPrize.SubmissionBinaryLower.GroupOfRegularSystem
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by omega)
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd Sc LA ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
lemma iz8{m s k r b a:ℕ}(x y:K[X])(l:r<=1)
  (i:IL m s)
  (c:ugP m s x y (k,r,b,a) i≠0):
  akE i.1<=2*b+r+k:=by
  by_contra! d
  refine c ?_
  unfold ugP
  refine Finset.sum_eq_zero fun u _=>Finset.sum_eq_zero fun v f=> ?_
  have g:v<=b:=Nat.le_of_lt_succ (Finset.mem_range.mp f)
  have z (q j:ℕ)(h:q+j<=r+k):ufB m s q j u v i=0:=by
    by_contra e
    have:=fvm m s q j u v i e
    omega
  split_ifs with h
  ·rw[z 0 k oQ]
   simp
  ·rw[z 0 k oQ,z 0 (k+1) oQ,z 1 k oQ]
   simp
lemma mgC{m s w WF:ℕ}(C:0<w)(x y:K[X])
    (f:KerDIdx w WF 1->K[X])(bound:∀i,f i≠0->uck.grade i.1<=5)
    (v:ℕ×ℕ×ℕ×ℕ)(i:IL m s)(d:uhA x y f v i≠0):
    akE i.1<=5+akE v:=by
  obtain⟨q,j,a,b⟩:=v
  simp only[akE]
  by_contra! l
  refine d ?_
  unfold uhA
  refine Finset.sum_eq_zero fun e _=> ?_
  rcases e with ⟨⟨k,r,c,t⟩,g⟩
  by_cases zero:f ⟨(k,r,c,t),g⟩=0
  ·simp[zero]
  have n:=bound _ zero
  simp only[uck.grade] at n
  have D:=((uew w WF 1 C k r c t).mp g).1
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun u _=>Finset.sum_eq_zero fun v A=> ?_
  have B:v<=c:=Nat.le_of_lt_succ (Finset.mem_range.mp A)
  have z (q' j':ℕ)(h:q'+j'<=r+k+j+q):
      ufB m s q' j' (u+a) (v+b) i=0:=by
    by_contra p
    have o:=fvm m s q' j' (u+a) (v+b) i p
    unfold akE at o
    omega
  split_ifs with h
  ·rw[z q (k+j) oQ]
   simp
  ·rw[z q (k+j) oQ,z q (k+1+j) oQ,z (q+1) (k+j) oQ]
   simp
end
end uia
namespace uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd Sc LA ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Nu K):=AddMonoidAlgebra.commRing
lemma ftO{m s r J T:ℕ}(u:IL m s->K[X])
    (cap:∀ i,u i≠0->i.1.2.1<=r/\akE i.1<=J/\(u i).natDegree<=T):
    auG (akf u) r J T:=by
  intro t
  unfold akf
  rw[finsetSum_coeff]
  apply(awo _ _ _ _).mp
  intro a b l d
  rw[cxj]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h:u i=0
  ·simp only[h,locC,map_zero,zero_mul,coeff_zero,fnn]
  obtain⟨hj,hw,ht⟩:=cap i h
  unfold akE at hw
  apply(awo _ _ _ _).mpr _ a b l d
  unfold SI
  have c:=(ukd.const (u i)).mul
    ((((aOD.pow i.1.1).mul (dw7.pow i.1.2.1)).mul
     (aBS.pow i.1.2.2.1)).mul (hyN.pow i.1.2.2.2))
  exact(c t).mono (by simp;omega) (by simp;omega) (by simp;omega)
lemma transfer{s r J T m:ℕ}{g p:LP}(j:auG g s J T)(d:auG p r J T)
    (h:twOrdGE (g-p) m)(i:ℕ)(o:i+J<m):Pl (g.coeff i) (r+2*i) J T:=by
  suffices e:g.coeff i=p.coeff i by rw[e];exact d i
  ext b a l
  by_cases f:b<=J
  · have c:=h i b oQ
    unfold acO at c
    rw[coeff_sub,coeff_sub,sub_eq_zero] at c
    rw[c]
  · have z {Q:Nu K}{k:ℕ}(hq:Pl Q k J T):c3 Q a b l=0:=by
      by_contra n
      exact f (by simpa using hq.aOD a b l n)
    exact(z (j i)).trans (z (d i)).symm
end
end uia
namespace uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd Sc LA ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
private lemma wa{d:Type*} [CommRing d](P:Polynomial d[X])(a b:ℕ):
  ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a:=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=>simp only[map_add,coeff_add,hp,hq]
 | monomial j p=>
  induction p using Polynomial.induction_on' with
  | add u v hu hv=>simp only[map_add,coeff_add,hu,hv]
  | monomial i c=>
   rw[Polynomial.Bivariate.swap_monomial_monomial]
   simp only[coeff_monomial,Finsupp.single_apply]
   by_cases a=i<;>by_cases b=j<;>simp[*,eq_comm]
lemma fRd(p:Nu K)(k:ℕ):
    ah1 1 0 0 k p↔(Bivariate.swap p).natDegree<=k:=by
  constructor
  · intro h
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i f
    ext b l
    rw[wa,coeff_zero,coeff_zero]
    by_contra a
    have e:i<=k:=by simpa using h i b l a
    omega
  · intro h i b l a
    have d:(Bivariate.swap p).coeff i≠0:=by
      intro c
      apply a
      unfold c3
      rw[<-wa p i b,c,coeff_zero,coeff_zero]
    simpa using (le_natDegree_of_ne_zero d).trans h
lemma ljs{f g:Nu K}{k:ℕ}(e:f≠0)
  (h:ah1 1 0 0 k (f*g)):ah1 1 0 0 k g:=by
 rw[fRd,map_mul] at h
 rw[fRd]
 by_cases c:g=0
 ·simp[c]
 have a (p:Nu K)(hp:p≠0):Bivariate.swap p≠0:=by
  intro d
  apply hp
  apply Polynomial.ext
  intro b
  rw[coeff_zero]
  apply Polynomial.ext
  intro i
  rw[<-wa p i b,d,coeff_zero,coeff_zero,coeff_zero]
 rw[natDegree_mul (a _ e) (a _ c)] at h
 omega
lemma mE7{f v:LP}{k:ℕ}(m:f.coeff 0≠0)
    (d:∀j,ah1 1 0 0 (2*(j+1)) (f.coeff (j+1)))
    (i:ℕ)(e:∀j,j<=i->ah1 1 0 0 (k+2*j) ((f*v).coeff j)):
    ah1 1 0 0 (k+2*i) (v.coeff i):=by
  classical
  induction i using Nat.strong_induction_on with
  | ind i ih=>
    apply ljs m
    have H:=e i le_rfl
    rw[coeff_mul,<-Finset.add_sum_erase _ _ (show (0,i)∈Finset.antidiagonal i from
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.zero_add i))] at H
    intro a b l n
    by_contra h
    apply n
    have c:=not_not.mp (mt (H a b l) h)
    rw[bQr,cxj] at c
    rw[Finset.sum_eq_zero,add_zero] at c
    ·exact c
    · rintro⟨j,t⟩ hj
      obtain⟨ne,mem⟩:=Finset.mem_erase.mp hj
      have g:j+t=i:=Finset.HasAntidiagonal.mem_antidiagonal.mp mem
      cases j with
      | zero=>simp[<-g] at ne
      | succ j=>
        have r:=((d j).mul (ih t oQ (fun u o=>e u oQ))).mono
          (show 2*(j+1)+(k+2*t)<=k+2*i by omega)
        exact not_not.mp (mt (r a b l) h)
end
end uia
namespace uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd Sc LA ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
def depth(e:ℕ×ℕ×ℕ×ℕ):ℕ:=e.1+e.2.2.1+e.2.2.2
def aW8(m r J:ℕ)(e:ℕ×ℕ×ℕ×ℕ):Prop:=
 (depth e < m\/r < e.2.1)/\akE e<=J
lemma liz{m s M r J:ℕ}(P:1<=r)
    (c:IL m s->K[X])
    (y:∀ i,c i≠0->aW8 M r J i.1)
    (v:twOrdGE (akf c) M)
    (N:∀ i,i<=J->ah1 1 0 0 (r+2*i) ((akf c).coeff i)):
    ∀ e,c e=0:=by
 let A:=Polynomial K
 classical
 by_contra q
 push Not at q
 let B:=Finset.univ.filter fun e:IL m s=>c e≠0
 have o:B.Nonempty:=by
  rcases q with ⟨e,E⟩;exact⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,E⟩⟩
 let f (e:IL m s):ℕ:=e.1.1+e.1.2.2.1+e.1.2.2.2
 obtain⟨e0,he0_mem,he0_min⟩:=Finset.exists_min_image B f o
 have b:c e0≠0:=(Finset.mem_filter.mp he0_mem).2
 let d:=e0.1.2.2.1+e0.1.2.2.2
 let g:=e0.1.1
 have j:(acO (akf c) d g).coeff (e0.1.2.1+2*e0.1.2.2.2)=0:=by
  by_cases z:d+g<M
  ·rw[v _ _ z,coeff_zero]
  obtain⟨hj,hw⟩:r<e0.1.2.1/\akE e0.1<=J:=
   ⟨(y e0 b).1.resolve_left (by unfold depth;dsimp[d,g] at z;omega),(y e0 b).2⟩
  have O:e0.1.2.1<2\/e0.1.2.2.1=0:=((ujg m s _ _ _ _).mp e0.2).2.2
  unfold akE at hw
  have L:d<=J:=by dsimp[d];omega
  apply Polynomial.ext
  intro l
  rw[coeff_zero]
  by_contra I
  have G:=N d L (e0.1.2.1+2*e0.1.2.2.2) g l I
  dsimp[d] at G
  omega
 unfold akf at j
 have p: ∀ (a:A)(H:LocalPoly A),
   acO (locC a*H) d g=C a*acO H d g:=by
  intro a H;unfold locC acO;simp[coeff_C_mul]
 unfold acO at j
 rw[udi,udi,udi] at j
 have n:(∑ e:IL m s,(((locC (c e)*SI e.1).coeff d).coeff g).coeff
   (e0.1.2.1+2*e0.1.2.2.2))=c e0:=by
  rw[Finset.sum_eq_single e0]
  ·have h:=p (c e0) (SI e0.1)
   change (acO (locC (c e0)*SI e0.1) d g).coeff _=c e0
   have k:=dqP (A:=A) e0.1.1 e0.1.2.1 e0.1.2.2.1 e0.1.2.2.2 d g
    (by dsimp[d,g];omega)
   rw[h,show SI (A:=A) e0.1=SI (e0.1.1,e0.1.2.1,e0.1.2.2.1,e0.1.2.2.2) from rfl,k]
   simp[d,g,coeff_C_mul,coeff_X_pow]
  ·intro e _ x
   by_cases t:c e=0
   ·simp[t,locC]
   ·have w:f e0<=f e:=he0_min e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩)
    change (acO (locC (c e)*SI e.1) d g).coeff _=0
    have k:=dqP (A:=A) e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 d g
     (by dsimp[d,g,f] at w ⊢;omega)
    rw[p,show SI (A:=A) e.1=SI (e.1.1,e.1.2.1,e.1.2.2.1,e.1.2.2.2) from rfl,k]
    split_ifs with u
    ·rw[coeff_C_mul,coeff_X_pow]
     split_ifs with D
     ·exfalso;exact x (hzz u.1.symm u.2.symm D.symm)
     ·ring
    ·simp
  ·intro h;exact absurd (Finset.mem_univ _) h
 rw[n] at j
 exact b j
end
end uia
namespace uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd Sc LA ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
noncomputable local instance:CommRing (LocalPoly (Polynomial K)):=AddMonoidAlgebra.commRing
def normal{w W WF d m s k:ℕ}(x:K)(y:K[X])
  (f:KerDIdx w WF d->K[X])(g:KerDIdx w W s->K[X])
  (v:IL (m-k) (s-d)->K[X])(i:IL m s):K[X]:=
 (∑ e,g e*ugP m s (C x) y e.1 i) -
 (∑ j,v j*uhA (C x) y f j.1 i)
private lemma wb{m s:ℕ}(a b:LP)(c d:IL m s->K[X])
  (e:twOrdGE (a-akf c) m)(h:twOrdGE (b-akf d) m):
  twOrdGE ((a-b)-akf (fun i=>c i-d i)) m:=by
 have j:akf (fun i=>c i-d i)=akf c-akf d:=by
  unfold akf
  refine Eq.trans ?_ (Finset.sum_sub_distrib (s:=Finset.univ) (f:=fun i=>locC (c i)*SI i.1) (g:=fun i=>locC (d i)*SI i.1))
  apply Finset.sum_congr rfl
  intro i _
  unfold locC
  rw[map_sub,map_sub,map_sub,sub_mul]
 rw[j,sub_sub_sub_comm (α:=LocalPoly (Polynomial K))]
 exact uxQ e h
lemma l6W[CharP K 2]{wY W W_F d m s k:ℕ}
  (A:0<wY)(z:d<=s)(x:K)(y:K[X])
  (f:KerDIdx wY W_F d->K[X])(g:KerDIdx wY W s->K[X])
  (v:IL (m-k) (s-d)->K[X]):
  twOrdGE ((localized x y g-localized x y f*akf v) -
    akf (normal (m:=m) (k:=k) x y f g v)) m:=by
 classical
 have t:twOrdGE ((∑ e:KerDIdx wY W s,locC (g e)*udF (C x) y e.1) -
   ∑ h:IL m s,locC (∑ e:KerDIdx wY W s,g e*ugP m s (C x) y e.1 h) *
    SI h.1) m:=by
  have l:(∑ e:KerDIdx wY W s,locC (g e)*udF (C x) y e.1) -
    ∑ h:IL m s,locC (∑ e:KerDIdx wY W s,g e*ugP m s (C x) y e.1 h) *
     SI h.1=
    ∑ e:KerDIdx wY W s,locC (g e) *
     (udF (C x) y e.1 -
      ∑ h:IL m s,locC (ugP m s (C x) y e.1 h)*SI h.1):=by
   simp_rw[locC,map_sum,Finset.sum_mul]
   rw[Finset.sum_comm,<- Finset.sum_sub_distrib (G:=LocalPoly (Polynomial K))]
   apply Finset.sum_congr rfl;intro e _
   have o: ∀ a b c:LocalPoly (Polynomial K),a*(b-c)=a*b-a*c:=fun a b c=>
    eq_sub_of_add_eq (G:=LocalPoly (Polynomial K)) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly (Polynomial K))])
   rw[o];congr 1
   refine(Finset.sum_congr rfl fun h _=> ?_).trans (Finset.mul_sum _ _ _).symm
   simp only[map_mul,mul_assoc]
  rw[l];apply upx;intro e _
  have n:=(uew wY W s oQ e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  simpa using ulc (unY _)
   (u1I m s (C x) y e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 n.1 n.2.1)
 have u:twOrdGE ((∑ e1:KerDIdx wY W_F d,locC (f e1)*udF (C x) y e1.1) *
   (∑ b:IL (m-k) (s-d),locC (v b)*SI b.1) -
   ∑ h:IL m s,locC (∑ b:IL (m-k) (s-d),
    v b*uhA (C x) y f b.1 h)*SI h.1) m:=by
  have l:(∑ e1:KerDIdx wY W_F d,locC (f e1)*udF (C x) y e1.1) *
    (∑ b:IL (m-k) (s-d),locC (v b)*SI b.1) -
    ∑ h:IL m s,locC (∑ b:IL (m-k) (s-d),
     v b*uhA (C x) y f b.1 h)*SI h.1=
    ∑ b:IL (m-k) (s-d),locC (v b) *
     ((∑ e1:KerDIdx wY W_F d,locC (f e1)*udF (C x) y e1.1)*SI b.1 -
      ∑ h:IL m s,locC (uhA (C x) y f b.1 h)*SI h.1):=by
   have q:(∑ e1:KerDIdx wY W_F d,locC (f e1)*udF (C x) y e1.1) *
     (∑ b:IL (m-k) (s-d),locC (v b)*SI b.1)=
     ∑ b:IL (m-k) (s-d),
      (∑ e1:KerDIdx wY W_F d,locC (f e1)*udF (C x) y e1.1) *
      (locC (v b)*SI b.1):=Finset.mul_sum _ _ _
   have r:(∑ h:IL m s,locC (∑ b:IL (m-k) (s-d),
      v b*uhA (C x) y f b.1 h)*SI h.1)=
     ∑ b:IL (m-k) (s-d), ∑ h:IL m s,
      locC (v b*uhA (C x) y f b.1 h)*SI h.1:=by
    trans∑h:IL m s, ∑ b:IL (m-k) (s-d),
      locC (v b*uhA (C x) y f b.1 h)*SI h.1
    ·apply Finset.sum_congr rfl;intro h _;unfold locC;simp only[map_sum,Finset.sum_mul]
    ·exact Finset.sum_comm
   rw[q,r,<- Finset.sum_sub_distrib (G:=LocalPoly (Polynomial K))]
   apply Finset.sum_congr rfl;intro b _
   have o: ∀ a p c:LocalPoly (Polynomial K),a*(p-c)=a*p-a*c:=fun a p c=>
    eq_sub_of_add_eq (G:=LocalPoly (Polynomial K)) (by rw[<- mul_add,sub_add_cancel (G:=LocalPoly (Polynomial K))])
   rw[o]
   refine congrArg₂ (· - ·) (by rw[<- mul_assoc,mul_comm _ (locC (v b)),mul_assoc]) ?_
   refine(Finset.sum_congr rfl fun h _=> ?_).trans (Finset.mul_sum _ _ _).symm
   unfold locC;simp only[map_mul,mul_assoc]
  rw[l];apply upx;intro b _
  have w:=((ujg (m-k) (s-d) _ _ _ _).mp b.2).1
  simpa using ulc (unY _)
   (cMv oQ z (C x) y f b.1 w)
 exact wb _ _ (fun h=> ∑ e,g e*ugP m s (C x) y e.1 h)
   (fun h=> ∑ j,v j*uhA (C x) y f j.1 h) t u
lemma hN3{m s M:ℕ}(u:IL m s->K[X])
    (cap:∀i,u i≠0->M<=depth i.1):twOrdGE (akf u) M:=by
  apply upx
  intro i _
  by_cases c:u i=0
  · simp only[c,locC,map_zero,zero_mul]
    intro a b h
    simp[acO]
  have d:=cap i c
  rcases i with ⟨⟨q,j,a,b⟩,f⟩
  change M<=q+a+b at d
  have e:twOrdGE (SI (A:=K[X]) (q,j,a,b)) M:=by
    intro p k g
    rw[dqP _ _ _ _ _ _ oQ,if_neg oQ]
  exact u1J oQ (ulc (unY _) e)
lemma l6V{w W WF m s k J:ℕ}
    (q:0<w)(B:5<=J)(x:K)(y:K[X])
    (f:KerDIdx w WF 1->K[X])(g:KerDIdx w W s->K[X])
    (v:IL (m-k) (s-1)->K[X])
    (r:∀e,f e≠0->uck.grade e.1<=5)
    (t:∀e,g e≠0->uck.grade e.1<=J)
    (u:∀i,v i≠0->akE i.1<=J-5)
    (i:IL m s)(o:normal (k:=k) x y f g v i≠0):
    akE i.1<=J:=by
  by_contra l
  refine o ?_
  apply sub_eq_zero.mpr
  refine Eq.trans (Finset.sum_eq_zero (fun e _=> ?_)) (Finset.sum_eq_zero (fun j _=> ?_)).symm
  · rcases e with ⟨⟨a,b,c,d⟩,p⟩
    by_cases z:g ⟨(a,b,c,d),p⟩=0
    ·rw[z,zero_mul]
    apply mul_eq_zero_of_right
    by_contra n
    have C:=((uew w W s q a b c d).mp p).1
    exact l ((iz8 _ _ (show b<=1 by omega) i n).trans (t _ z))
  · by_cases z:v j=0
    ·rw[z,zero_mul]
    apply mul_eq_zero_of_right
    by_contra n
    have h:=mgC q _ _ f r j.1 i n
    have A:=u _ z
    omega
end
end uia
namespace uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd Sc LA ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
open ucK
lemma liy[CharP K 2]{w W WF m s k J M r q H T:ℕ}
    (c:0<w)(F:1<=s)(S:5<=J)(ht:H<=T)(U:M<=m)
    (x:K)(y:K[X])(B:y.natDegree<=q)
    (f:KerDIdx w WF 1->K[X])(g:KerDIdx w W s->K[X])
    (v:IL (m-k) (s-1)->K[X])
    (C:∀e,f e≠0->uck.grade e.1<=5)
    (D:∀e,g e≠0->uck.grade e.1<=J)
    (E:∀i,v i≠0->akE i.1<=J-5)
    (I:mixed q (∑ e,cC (f e)*ucS e.1)<=H)
    (L:∀e,SL (g e) (q*uck.grade e.1) T)
    (N:∀i,SL (v i) (q*akE i.1) (T-H))
    (b:∀i:IL m s,aW8 M r J i.1 -> ∀n,n+q*akE i.1<=T ->
      (normal (k:=k) x y f g v i).coeff n=0):
    twOrdGE (localized x y g-localized x y f*akf v) M /\
      ∀i,i+J<m->Pl ((localized x y g-localized x y f*akf v).coeff i)
        (r+2*i) J T:=by
  let u:=normal (k:=k) (m:=m) x y f g v
  have d (i:IL m s)(a:u i≠0):
      M<=depth i.1/\i.1.2.1<=r/\akE i.1<=J/\(u i).natDegree<=T:=by
    have A:=l6V c S x y f g v C D E i a
    have t:(u i).natDegree+q*akE i.1<=T:=
      hO0 c x y B ht f g v I L N i a
    have l:¬aW8 M r J i.1:=by
      intro V
      have O:(u i).coeff (u i).natDegree=0:=b i V _ t
      rw[coeff_natDegree] at O
      exact leadingCoeff_ne_zero.mpr a O
    unfold aW8 at l
    exact⟨by omega,by omega,A,by omega⟩
  have G:=l6W (k:=k) (m:=m) c F x y f g v
  constructor
  · have P:=u1J U G
    have Q:=hN3 (M:=M) u (fun i h=>(d i h).1)
    have h:=uwI P Q
    unfold u at h
    rwa [sub_add_cancel] at h
  intro i t
  have hu:=ftO (r:=r) (J:=J) (T:=T) u (fun j h=>(d j h).2)
  have p:auG (localized x y g) s J T:=by
    apply ukd.sum x y q B c
    · intro j a
      have h:=L j a
      exact(Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.le_add_right _ _)) _).trans h
    · intro j a
      exact(Nat.le_add_right _ _).trans (D j a)
  have o:auG (localized x y f) 1 5 H:=by
    apply ukd.sum x y q B c
    · intro j a
      have h:=drR c f I j a
      exact(Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.le_add_right _ _)) _).trans h
    · intro j a
      exact(Nat.le_add_right _ _).trans (C j a)
  have z:auG (akf v) (s-1) (J-5) (T-H):=by
    apply ftO
    intro j a
    have le:j.1.1+j.1.2.1<=s-1:=((ujg _ _ _ _ _ _).mp j.2).1
    have h:=N j a
    exact⟨by omega,E j a,by omega⟩
  refine transfer (s:=s) ?_ hu G i t
  intro j
  rw[coeff_sub]
  exact(p j).sub ((o.mul z j).mono oQ oQ oQ)

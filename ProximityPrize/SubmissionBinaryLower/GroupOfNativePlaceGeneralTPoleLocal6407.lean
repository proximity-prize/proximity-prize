import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceGeneralPolarMassLocal6407
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by omega)
set_option Elab.async false
set_option linter.all false
section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
set_option maxHeartbeats 2800000
set_option maxRecDepth 5800
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
lemma eeV(x:F){q v p M J:E}
  (f:q≠0)(g:v≠0)(k:M≠0)(b:M*J=q*v+p)
  (a:p=0\/ord x q+ord x v< ord x p):
  J≠0/\ord x J=ord x q+ord x v-ord x M:=by
 have d:=mul_ne_zero f g
 have c:q*v+p≠0/\ord x (q*v+p)=ord x q+ord x v:=by
  by_cases z:p=0
  ·rw[z,add_zero,sC x f g]
   exact⟨d,rfl⟩
  have h:=a.resolve_left z
  rw[<-sC x f g] at h
  obtain⟨n,o⟩:=uiJ x d z h
  exact⟨n,o.trans (sC x f g)⟩
 have j:J≠0:=fun e=>c.1 (by rw[<-b,e,mul_zero])
 have o:=c.2
 rw[<-b,sC x k j] at o
 exact⟨j,by omega⟩
lemma hK9(x:F){q v r M U:E}
  (f:q≠0)(b:M≠0)(d:U≠0)(e:ord x M=1)
  (k:0<=ord x q)(j:r=0\/2<=ord x r)(c:v=0\/1<=ord x v)
  (a:M^2*U=r+q*v^2):0<=ord x U:=by
 have g:q*v^2=0\/2<=ord x (q*v^2):=by
  by_cases z:v=0
  ·exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
  rw[sC x f (pow_ne_zero _ z),tI x z]
  exact Or.inr (by have h:=c.resolve_left z;omega)
 have h:=uhn x (a ▸ mul_ne_zero (pow_ne_zero _ b) d) j g
 rw[min_self,<-a,sC x (pow_ne_zero _ b) d,tI x b,e] at h
 omega
lemma hLa(x:F){q v r M U:E}
  (g:q≠0)(e:v≠0)(c:M≠0)(d:U≠0)(f:ord x M=1)
  (k:r=0\/2<=ord x r)(b:M^2*U=r+q*v^2):
  min 0 (ord x q+2*ord x v-2)<=ord x U:=by
 have j:q*v^2=0\/ord x q+2*ord x v<=ord x (q*v^2):=by
  rw[sC x g (pow_ne_zero _ e),tI x e]
  exact Or.inr oQ
 have h:=uhn x (b ▸ mul_ne_zero (pow_ne_zero _ c) d) k j
 rw[<-b,sC x (pow_ne_zero _ c) d,tI x c,f] at h
 rcases le_total (2:ℤ) (ord x q+2*ord x v) with a|a
 ·rw[min_eq_left a] at h
  rw[min_eq_left oQ]
  omega
 ·rw[min_eq_right a] at h
  rw[min_eq_right oQ]
  omega
lemma lSN(x:F){p q r v M J k U:E}
  (t:q≠0)(o:M≠0)(w:U≠0)
  (d:M*J=q*v+p)(l:M^2*U=r+q*v^2)
  (e:ℤ)(G:0<=e)(s:ord x M=e)
  (p0:0<=ord x p)(B:0<=ord x q)(C:0<=ord x r)
  (y:max 0 (-ord x v)-2*e<=ord x k):
  -4*e<=ord x k+max 0 (-ord x J)+ord x U:=by
 let m:=max 0 (-ord x v)
 let θ:=ord x q
 have H:0<=m:=le_max_left _ _
 have c:ord x q=θ:=rfl
 have b:=eeW x t o w l (le_max_right _ _) (Or.inr C)
 rw[s] at b
 change min 0 (θ-2*m)-2*e<=ord x U at b
 change m-2*e<=ord x k at y
 have u:0<=max 0 (-ord x J):=le_max_left _ _
 by_cases a:θ< m
 ·have f:0< m:=lt_of_le_of_lt B a
  have n:ord x v= -m:=by
   unfold m at f ⊢
   have A:ord x v<0:=by
    by_contra! h
    rw[max_eq_left oQ] at f
    omega
   rw[max_eq_right oQ,neg_neg]
  have D:v≠0:=fun z=>by rw[z,uli] at n;omega
  have j:=(eeV x t D o d (Or.inr (by rw[c,n];omega))).2
  rw[s,c,n] at j
  rw[max_eq_right oQ] at u ⊢
  rw[min_eq_right oQ] at b
  omega
 ·rcases le_total (0:ℤ) (θ-2*m) with g|g
  ·rw[min_eq_left g] at b
   omega
  ·rw[min_eq_right g] at b
   omega
lemma lSO(x:F){p q r v M J k U:E}
  (t:q≠0)(n:M≠0)(u:U≠0)
  (d:M*J=q*v+p)(f:M^2*U=r+q*v^2)
  (s:ord x M=1)
  (p0:0<=ord x p)(A:0<=ord x q)(B:0<=ord x r)
  (w:max 0 (-ord x v)-2<=ord x k)
  (o:ord x J<0):
  -3<=ord x k+(-ord x J)+ord x U:=by
 let m:=max 0 (-ord x v)
 let θ:=ord x q
 have D:0<=m:=le_max_left _ _
 have c:ord x q=θ:=rfl
 have b:=eeW x t n u f (le_max_right _ _) (Or.inr B)
 rw[s] at b
 change min 0 (θ-2*m)-2<=ord x U at b
 change m-2<=ord x k at w
 by_cases a:θ< m
 ·have e:0< m:=lt_of_le_of_lt A a
  have l:ord x v= -m:=by
   unfold m at e ⊢
   have y:ord x v<0:=by
    by_contra! h
    rw[max_eq_left oQ] at e
    omega
   rw[max_eq_right oQ,neg_neg]
  have C:v≠0:=fun z=>by rw[z,uli] at l;omega
  have j:=(eeV x t C n d (Or.inr (by rw[c,l];omega))).2
  rw[s,c,l] at j
  rw[min_eq_right oQ] at b
  omega
 ·rcases le_total (0:ℤ) (θ-2*m) with g|g
  ·rw[min_eq_left g] at b
   omega
  ·rw[min_eq_right g] at b
   omega
lemma lSM(x:F){p q r V M J k U:E}
  (m:q≠0)(g:M≠0)(o:U≠0)
  (d:M*J=q*V+p)(a:M^2*U=r+q*V^2)(f:ord x M=1)
  (t:0<=ord x q)(s:r=0\/2<=ord x r)(y:0<=ord x k)
  (c:V≠0->ord x V<=0->(p=0\/3<=2*ord x p+ord x V)/\1-ord x V<=ord x k):
  0<=ord x k+max 0 (-ord x J)+ord x U:=by
 have v:0<=max 0 (-ord x J):=le_max_left _ _
 by_cases b:V=0\/1<=ord x V
 ·have w:=hK9 x m g o f t s b a
  omega
 have n:V≠0:=fun z=>b (Or.inl z)
 have u:ord x V<=0:=by by_contra! h;exact b (Or.inr oQ)
 obtain⟨pp,kk⟩:=c n u
 have l:=hLa x m n g o f s a
 by_cases h:ord x q+ord x V<=0
 ·have j:=(eeV x m n g d (pp.imp_right oQ)).2
  rw[f] at j
  rw[max_eq_right oQ]
  rw[min_eq_right oQ] at l
  omega
 ·rcases le_total (0:ℤ) (ord x q+2*ord x V-2) with e|e
  ·rw[min_eq_left e] at l
   omega
  ·rw[min_eq_right e] at l
   omega
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
set_option maxHeartbeats 3300000
set_option maxRecDepth 6300
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
private lemma wa(x:F){u v w:E}{s:ℤ}(d:u+v+w≠0)
  (a:u=0\/s<=ord x u)(b:v=0\/s<=ord x v)(c:w=0\/s<=ord x w):
  s<=ord x (u+v+w):=by
 by_cases e:u+v=0
 ·rw[e,zero_add] at d ⊢
  exact c.resolve_left d
 have h:=uhn x e a b
 rw[min_self] at h
 simpa only[min_self] using uhn x d (Or.inr h) c
lemma u4a(x:F){a H M R T:E}
  (q:a≠0)(j:M≠0)(e:T≠0)
  (p:rationalDerivative M≠0)(f:ord x (rationalDerivative M)=0)
  (c:H/a=M^3*R^4+M^4*T^4):
  H≠0/\ord x H-ord x a<=3*ord x M+4*ord x T+1:=by
 let W:=(R/T)^4+M
 have n:rationalDerivative W=rationalDerivative M:=by
  unfold W
  rw[ufR,u5L,zero_add]
 have g:rationalDerivative W≠0:=n.symm ▸ p
 have l:W≠0:=fun z=>g (by rw[z,umm])
 have k:ord x W<=1:=by
  by_contra! h
  have b:=usS x l g 2 oQ
  rw[n,f] at b
  omega
 have d:H/a=M^3*T^4*W:=by
  rw[c]
  unfold W
  rw[div_pow,mul_add,mul_assoc (M^3),mul_comm (T^4),div_mul_cancel₀ _ (pow_ne_zero _ e)]
  ring
 have m:H≠0:=fun z=>(mul_ne_zero (mul_ne_zero (pow_ne_zero _ j) (pow_ne_zero _ e)) l)
  (by rw[<-d,z,zero_div])
 have o:=congrArg (ord x) d
 rw[Xq x m q,sC x (mul_ne_zero (pow_ne_zero _ j) (pow_ne_zero _ e)) l,
  sC x (pow_ne_zero _ j) (pow_ne_zero _ e),tI x j,tI x e] at o
 exact⟨m,by omega⟩
private lemma wb(x:F){a b c v H:E}
  (k:a≠0)(g:H≠0)(d:H=a*v^4+b*v^2+c)
  (o:0<=ord x b)(p:0<=ord x c):
  let m:=max 0 (-ord x v)
  min (ord x a-4*m) (-2*m)<=ord x H:=by
 let m:=max 0 (-ord x v)
 let s:=min (ord x a-4*m) (-2*m)
 have q:0<=m:=le_max_left _ _
 have e:-ord x v<=m:=le_max_right _ _
 have j:a*v^4=0\/s<=ord x (a*v^4):=by
  by_cases z:v=0
  ·exact Or.inl (by rw[z,zero_pow (by decide:(4:ℕ)≠0),mul_zero])
  rw[sC x k (pow_ne_zero _ z),tI x z]
  have h:s<=ord x a-4*m:=min_le_left _ _
  exact Or.inr oQ
 have l:b*v^2=0\/s<=ord x (b*v^2):=by
  by_cases z:v=0
  ·exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
  by_cases f:b=0
  ·exact Or.inl (by rw[f,zero_mul])
  rw[sC x f (pow_ne_zero _ z),tI x z]
  have h:s<=-2*m:=min_le_right _ _
  exact Or.inr oQ
 have n:c=0\/s<=ord x c:=by
  have h:s<=-2*m:=min_le_right _ _
  exact Or.inr oQ
 change s<=ord x H
 rw[d]
 exact wa x (d ▸ g) j l n
lemma lSJ(x:F){a b c v H M R T k:E}
  (o:a≠0)(r:M≠0)(s:T≠0)(q:rationalDerivative M≠0)
  (n:ord x (rationalDerivative M)=0)
  (d:H/a=M^3*R^4+M^4*T^4)(f:H=a*v^4+b*v^2+c)
  (y:0<=ord x a)(t:0<=ord x b)(u:0<=ord x c)
  (e:ℤ)(g:e=0\/e=1)(w:ord x M=e)
  (l:max 0 (-ord x v)-2*e<=ord x k):
  2*max 0 (-ord x T)<=2*ord x k+ord x a+6*e:=by
 let m:=max 0 (-ord x v)
 have z:0<=m:=le_max_left _ _
 change m-2*e<=ord x k at l
 obtain⟨Hn,cap⟩:=u4a x o r s q n d
 rw[w] at cap
 have h:=wb x o Hn f t u
 change min (ord x a-4*m) (-2*m)<=ord x H at h
 by_cases p:ord x T<0
 ·rw[max_eq_right oQ]
  obtain j|j:=le_total (ord x a-4*m) (-2*m)
  ·rw[min_eq_left j] at h
   rcases g with rfl|rfl<;>omega
  ·rw[min_eq_right j] at h
   rcases g with rfl|rfl<;>omega
 ·rw[max_eq_left oQ,mul_zero]
  rcases g with rfl|rfl<;>omega
lemma lSG(x:F){a b c V H M R T k:E}
  (m:a≠0)(q:M≠0)(r:T≠0)(p:rationalDerivative M≠0)
  (l:ord x (rationalDerivative M)=0)
  (g:H/a=M^3*R^4+M^4*T^4)(d:H=a*V^4+b*V^2+c)
  (G:0<=ord x a)(u:1<=ord x b)(n:c=0\/3<=ord x c)
  (C:ord x M=1)(J:0<=ord x k)
  (B:V≠0->ord x V<=0->1-ord x V<=ord x k):
  2*max 0 (-ord x T)<=2*ord x k+ord x a:=by
 obtain⟨Hn,cap⟩:=u4a x m q r p l g
 rw[C] at cap
 have A:0<=ord x c:=by
  obtain z|z:=n
  ·rw[z,uli]
  ·omega
 by_cases O:ord x T<0
 ·rw[max_eq_right oQ]
  by_cases e:V=0\/1<=ord x V
  ·have t:a*V^4=0\/3<=ord x (a*V^4):=by
    by_cases z:V=0
    ·exact Or.inl (by rw[z,zero_pow (by decide:(4:ℕ)≠0),mul_zero])
    rw[sC x m (pow_ne_zero _ z),tI x z]
    exact Or.inr (by have v:=e.resolve_left z;omega)
   have y:b≠0:=fun z=>by rw[z,uli] at u;omega
   have w:b*V^2=0\/3<=ord x (b*V^2):=by
    by_cases z:V=0
    ·exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
    rw[sC x y (pow_ne_zero _ z),tI x z]
    exact Or.inr (by have v:=e.resolve_left z;omega)
   have o:=wa x (d ▸ Hn) t w n
   rw[<-d] at o
   omega
  ·have s:V≠0:=fun z=>e (Or.inl z)
   have D:ord x V<=0:=by by_contra! h;exact e (Or.inr oQ)
   have f:=wb x m Hn d oQ A
   dsimp only at f
   rw[max_eq_right oQ] at f
   have N:=B s D
   obtain j|j:=le_total (ord x a-4*(-ord x V)) (-2*(-ord x V))
   ·rw[min_eq_left j] at f
    omega
   ·rw[min_eq_right j] at f
    omega
 ·rw[max_eq_left oQ,mul_zero]
  omega
lemma lSL(x:F){a b c p q r v H M J k U R T:E}
  (z:a≠0)(G:q≠0)(s:M≠0)(u:T≠0)(w:U≠0)
  (t:rationalDerivative M≠0)(n:ord x (rationalDerivative M)=0)
  (f:H/a=M^3*R^4+M^4*T^4)(g:H=a*v^4+b*v^2+c)
  (l:M*J=q*v+p)(m:M^2*U=r+q*v^2)
  (y:0<=ord x a)(A:0<=ord x b)(B:0<=ord x c)
  (p0:0<=ord x p)(D:0<=ord x q)(N:0<=ord x r)
  (e:ℤ)(j:e=0\/e=1)(o:ord x M=e)
  (d:max 0 (-ord x v)-2*ord x M<=ord x k):
  -4*e<=ord x k+max 0 (-ord x J)+ord x U /\
  2*max 0 (-ord x T)<=2*ord x k+ord x a+6*e:=by
 rw[o] at d
 have C:0<=e:=by rcases j with h|h<;>omega
 exact⟨lSN x G s w l m e C o p0 D N d,
  lSJ x z s u t n f g y A B e j o d⟩
lemma lSK(x:F){a b c v H M R T k:E}
  (o:a≠0)(r:M≠0)(s:T≠0)(q:rationalDerivative M≠0)
  (n:ord x (rationalDerivative M)=0)
  (d:H/a=M^3*R^4+M^4*T^4)(f:H=a*v^4+b*v^2+c)
  (y:0<=ord x a)(t:0<=ord x b)(u:0<=ord x c)
  (e:ℤ)(g:e=0\/e=1)(w:ord x M=e)
  (l:max 0 (-ord x v)-2*e<=ord x k)
  (z:ord x a/2-2*e<=ord x k):
  max 0 (-ord x T)<=ord x k+3*e:=by
 let m:=max 0 (-ord x v)
 have A:0<=m:=le_max_left _ _
 change m-2*e<=ord x k at l
 obtain⟨Hn,cap⟩:=u4a x o r s q n d
 rw[w] at cap
 have h:=wb x o Hn f t u
 change min (ord x a-4*m) (-2*m)<=ord x H at h
 by_cases p:ord x T<0
 ·rw[max_eq_right oQ]
  obtain j|j:=le_total (ord x a-4*m) (-2*m)
  ·rw[min_eq_left j] at h
   rcases g with rfl|rfl<;>omega
  ·rw[min_eq_right j] at h
   rcases g with rfl|rfl<;>omega
 ·rw[max_eq_left oQ]
  rcases g with rfl|rfl<;>omega
lemma lSH(x:F){a b c V H M R T k:E}
  (m:a≠0)(q:M≠0)(r:T≠0)(p:rationalDerivative M≠0)
  (l:ord x (rationalDerivative M)=0)
  (g:H/a=M^3*R^4+M^4*T^4)(d:H=a*V^4+b*V^2+c)
  (G:0<=ord x a)(u:1<=ord x b)(n:c=0\/3<=ord x c)
  (C:ord x M=1)(J:0<=ord x k)
  (B:V≠0->ord x V<=0->1-ord x V<=ord x k)
  (N:(ord x a+1)/2<=ord x k):
  max 0 (-ord x T)<=ord x k:=by
 obtain⟨Hn,cap⟩:=u4a x m q r p l g
 rw[C] at cap
 have A:0<=ord x c:=by
  obtain z|z:=n
  ·rw[z,uli]
  ·omega
 by_cases P:ord x T<0
 ·rw[max_eq_right oQ]
  by_cases e:V=0\/1<=ord x V
  ·have t:a*V^4=0\/3<=ord x (a*V^4):=by
    by_cases z:V=0
    ·exact Or.inl (by rw[z,zero_pow (by decide:(4:ℕ)≠0),mul_zero])
    rw[sC x m (pow_ne_zero _ z),tI x z]
    exact Or.inr (by have v:=e.resolve_left z;omega)
   have y:b≠0:=fun z=>by rw[z,uli] at u;omega
   have w:b*V^2=0\/3<=ord x (b*V^2):=by
    by_cases z:V=0
    ·exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
    rw[sC x y (pow_ne_zero _ z),tI x z]
    exact Or.inr (by have v:=e.resolve_left z;omega)
   have o:=wa x (d ▸ Hn) t w n
   rw[<-d] at o
   omega
  ·have s:V≠0:=fun z=>e (Or.inl z)
   have D:ord x V<=0:=by by_contra! h;exact e (Or.inr oQ)
   have f:=wb x m Hn d oQ A
   dsimp only at f
   rw[max_eq_right oQ] at f
   have O:=B s D
   obtain j|j:=le_total (ord x a-4*(-ord x V)) (-2*(-ord x V))
   ·rw[min_eq_left j] at f
    omega
   ·rw[min_eq_right j] at f
    omega
 ·rw[max_eq_left oQ]
  omega
lemma lSI(x:F){a b c V H M R T k:E}
  (q:a≠0)(y:M≠0)(A:T≠0)(w:rationalDerivative M≠0)
  (n:ord x (rationalDerivative M)=0)
  (f:H/a=M^3*R^4+M^4*T^4)(d:H=a*V^4+b*V^2+c)
  (N:1<=ord x a)(B:3<=ord x b)(u:c=0\/5<=ord x c)
  (G:ord x M=1)(P:4<=ord x k)
  (D:V≠0->ord x V<=0->5-ord x V<=ord x k)
  (Q:(ord x a+3)/2+2<=ord x k):
  max 0 (-ord x T)<=ord x k-4:=by
 obtain⟨Hn,cap⟩:=u4a x q y A w n f
 rw[G] at cap
 have t:b≠0:=fun z=>by rw[z,uli] at B;omega
 by_cases U:ord x T<0
 ·rw[max_eq_right oQ]
  by_cases e:V=0\/1<=ord x V
  ·have p:a*V^4=0\/5<=ord x (a*V^4):=by
    by_cases z:V=0
    ·exact Or.inl (by rw[z,zero_pow (by decide:(4:ℕ)≠0),mul_zero])
    rw[sC x q (pow_ne_zero _ z),tI x z]
    exact Or.inr (by have v:=e.resolve_left z;omega)
   have r:b*V^2=0\/5<=ord x (b*V^2):=by
    by_cases z:V=0
    ·exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
    rw[sC x t (pow_ne_zero _ z),tI x z]
    exact Or.inr (by have v:=e.resolve_left z;omega)
   have o:=wa x (d ▸ Hn) p r u
   rw[<-d] at o
   omega
  ·have l:V≠0:=fun z=>e (Or.inl z)
   have J:ord x V<=0:=by by_contra! h;exact e (Or.inr oQ)
   let s:=min (ord x a+4*ord x V) (3+2*ord x V)
   have p:a*V^4=0\/s<=ord x (a*V^4):=by
    rw[sC x q (pow_ne_zero _ l),tI x l]
    have j:s<=ord x a+4*ord x V:=min_le_left _ _
    exact Or.inr oQ
   have r:b*V^2=0\/s<=ord x (b*V^2):=by
    rw[sC x t (pow_ne_zero _ l),tI x l]
    have j:s<=3+2*ord x V:=min_le_right _ _
    exact Or.inr oQ
   have C:c=0\/s<=ord x c:=
    u.imp_right (fun O=>by
     have j:s<=3+2*ord x V:=min_le_right _ _
     omega)
   have m:s<=ord x H:=by
    rw[d]
    exact wa x (d ▸ Hn) p r C
   have S:=D l J
   obtain g|g:=le_total (ord x a+4*ord x V) (3+2*ord x V)
   ·have j:s=ord x a+4*ord x V:=min_eq_left g
    rw[j] at m
    omega
   ·have j:s=3+2*ord x V:=min_eq_right g
    rw[j] at m
    omega
 ·rw[max_eq_left oQ]
  omega
end ProximityPrize.SubmissionBinaryLower.ubQ
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Hv Fl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 4200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] jF
noncomputable def ukS {D:kA}(S:pX D)(p q:K[X]):E:=
 (ji q*Ec S+ji p)/ji jF
noncomputable def l42 {D:kA}(S:pX D)(p q:K[X]):ℕ:=
 (ratModel (ext (ukS S p q))).denom.natDegree
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private lemma Mn:ji jF≠0:=nz _ (fun z=>by
 have h:=UZ
 rw[z,natDegree_zero] at h
 omega)
lemma l5W{D:kA}(S:pX D)
  (p q r:K[X])(bn:D.gj 1≠0)(T:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (w:q^2=(D.gj 2*D.gj 1).derivative)(A:r^2=(D.gj 1*D.gj 0).derivative)
  (cap:∀ i,D.k i<=3)(x:L):
  2*max 0 (-ord x (ext (ukS S p q)))<=
   ord x (ext (PE p q r))+4*Fb D x:=by
 let P:=ext (ji p)
 let Q:=ext (ji q)
 let R:=ext (ji r)
 let M:=ext (ji jF)
 let J:=ext (ukS S p q)
 let v:=ext (Ec S)
 let k:=ext (PE p q r)
 have H:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ T)
 have j:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have O:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 w A)
 have c:M*J=Q*v+P:=by
  have h:ji jF*ukS S p q=ji q*Ec S+ji p:=by
   unfold ukS
   rw[mul_comm (ji jF),div_mul_cancel₀ _ Mn]
  simpa only[M,J,Q,P,v,map_mul,map_add] using congrArg ext h
 have m:M^2*k=P^2+Q*R:=by
  have h:(ji jF)^2*PE p q r=
    (ji p)^2+ji q*ji r:=by
   unfold PE
   rw[mul_comm ((ji jF)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only[M,k,P,Q,R,map_mul,map_pow,map_add] using congrArg ext h
 have U:0<=ord x P:=by dsimp only[P];rw[LD];positivity
 have G:0<=ord x Q:=by dsimp only[Q];rw[LD];positivity
 have R0:0<=ord x R:=by dsimp only[R];rw[LD];positivity
 have F:0<=ord x (P^2*v):=umt S 2 0 p p2 x
 have Qv:0<=ord x (Q^2*v):=umt S 2 1 q w x
 have Rv:0<=ord x (R^2*v):=umt S 1 0 r A x
 change 2*max 0 (-ord x J)<=ord x k+4*Fb D x
 have s (e:ℤ)(e0:0<=e)(me:ord x M=e)(p:Fb D x=e):
   2*max 0 (-ord x J)<=ord x k+4*Fb D x:=by
  rw[p]
  exact lSS x H j O c m e e0 me U G R0 F Qv Rv
 by_cases g:∃ i:I,x=jK (BinaryIRSProfile.domain i)
 ·obtain⟨i,ix⟩:=g
  have u:ord x M=1:=ulo x ⟨i,ix⟩
  by_cases N:2<=D.k i
  ·have l:Fb D x=0:=by
    unfold Fb
    apply if_neg
    intro hx
    obtain⟨n,h,eq⟩:=Finset.mem_map.mp hx
    change jK (BinaryIRSProfile.domain n)=x at eq
    have ni:=BinaryIRSProfile.domain.injective ((jK).injective (eq.trans ix))
    have t:=(Finset.mem_filter.mp h).2
    rw[ni] at t
    omega
   let y:=C (D.y i)
   let V:=ext (Ec S+ji y)
   let a:=ext (ji (p+q*y))
   let b:=ext (ji (r+q*y^2))
   have Ve:V=v+ext (ji y):=by simp only[V,v,map_add]
   have B:a=P+Q*ext (ji y):=by simp only[a,P,Q,map_add,map_mul]
   have Re:b=R+Q*(ext (ji y))^2:=by simp only[b,R,Q,map_add,map_mul,map_pow]
   obtain⟨e₁,e₂,_⟩:=uuy Q P R v (ext (ji y))
   have f:M*J=Q*V+a:=by rw[Ve,B,e₁];exact c
   have o:M^2*k=a^2+Q*b:=by rw[B,Re,e₂];exact m
   have W:a=0\/1<=ord x a:=by
    rw[ix]
    apply uqD _ _ 1
    have d:=(dja i N p q r p2 w A).1
    exact d.imp (by intro z;rw[z,map_zero]) (by intro z;rw[ord_algebraMap];exact_mod_cast z)
   obtain⟨R2,mixed⟩:=djp S p q r T bn p2 w A i N (cap i) x ix
   have h:=lSR x H j O f o u G W R2 mixed
   rw[l,mul_zero,add_zero]
   exact h
  ·have l:Fb D x=1:=by
    unfold Fb
    apply if_pos
    exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   exact s 1 (by decide) u l
 ·have u:=usX x g
  have l:Fb D x=0:=by
   unfold Fb
   apply if_neg
   intro h
   obtain⟨n,_,eq⟩:=Finset.mem_map.mp h
   exact g ⟨n,eq.symm⟩
  exact s 0 (by decide) u l

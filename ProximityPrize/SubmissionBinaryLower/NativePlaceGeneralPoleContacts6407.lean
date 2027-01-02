import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralCompanion6407
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by omega)
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial lY Hv Fl
open uu7 ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 3400000
set_option maxRecDepth 7300
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "J" => (algebraMap L[X] G)
noncomputable def uxJ (D:kA):Finset L:=
 ((Finset.univ:Finset I).filter fun i=>D.k i<2).map
  ⟨fun i=>jK (BinaryIRSProfile.domain i),fun _ _ h=>
   BinaryIRSProfile.domain.injective ((jK).injective h)⟩
noncomputable def Fb (D:kA)(x:L):ℤ:=
 if x∈uxJ D then 1 else 0
lemma LD(x:L)(p:K[X]):
  ord x (ext (ji p))=((p.map jK).rootMultiplicity x:ℤ):=by
 rw[show ji p=algebraMap K[X] E p from rfl,extend_algebraMap,ord_algebraMap]
lemma uiZ(x:L)(c:K):ord x (ext (ji (C c)))=0:=by
 rw[LD,Polynomial.map_C,rootMultiplicity_C,Nat.cast_zero]
lemma uqD(x:K)(z:E)(n:ℤ)
  (bound:z=0\/n<=ord x z):
  ext z=0\/n<=ord (jK x) (ext z):=by
 by_cases h:z=0
 ·exact Or.inl (by rw[h,map_zero])
 ·exact Or.inr (aWQ jK x z h ▸ bound.resolve_left h)
lemma ulo(x:L):
  (∃ i:I,x=jK (BinaryIRSProfile.domain i))->ord x (ext (ji jF))=1:=by
 rintro⟨i,rfl⟩
 obtain⟨_,_,_,_,_,_,_,_,_,_,root,_⟩:=cbA
 rw[LD,<-eq_rootMultiplicity_map (jK).injective,root i,Nat.cast_one]
lemma usX(x:L)
  (a:¬∃ i:I,x=jK (BinaryIRSProfile.domain i)):
  ord x (ext (ji jF))=0:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,root⟩:=cbA
 rw[LD,rootMultiplicity_eq_zero (mt (root x).mp a),Nat.cast_zero]
lemma umt
  {D:kA}(S:pX D)(a q:Fin 3)(p:K[X])
  (b:p^2=(D.gj a*D.gj q).derivative)(x:L):
  0<=ord x ((ext (ji p))^2*ext (Ec S)):=by
 rw[<-map_pow,<-map_pow,b,<-map_mul,uy7,LD]
 positivity
lemma u1m{D:kA}(S:pX D)
  (a:Fin 3)(x:L):
  0<=ord x (rationalDerivative (ext (ji (D.gj a))*ext (Ec S))):=by
 rw[<-map_mul,uh8,us8,LD]
 positivity
end
section
open Polynomial ubl lY lY.kA
open Hv Fl uu7
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 4200000
set_option maxRecDepth 7300
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "J" => (algebraMap L[X] G)
lemma mHl(D:kA):(uxJ D).card=D.n0+D.n1:=by
 unfold uxJ
 rw[Finset.card_map]
 let z:=(Finset.univ:Finset I).filter (fun i=>D.k i=0)
 let o:=(Finset.univ:Finset I).filter (fun i=>D.k i=1)
 have b:(Finset.univ.filter fun i=>D.k i<2)=z∪o:=by
  ext i
  simp only[z,o,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
  omega
 have a:Disjoint z o:=by
  apply Finset.disjoint_left.mpr
  intro i d c
  have h:=(Finset.mem_filter.mp d).2
  have g:=(Finset.mem_filter.mp c).2
  omega
 rw[b,Finset.card_union_of_disjoint a]
 have f:z.card=D.n0:=by unfold n0;rfl
 have e:o.card=D.n1:=by unfold n1;rfl
 rw[f,e]
lemma umP(D:kA)(S:Finset L):
  (∑ x∈S,Fb D x)<=((D.n0+D.n1:ℕ):ℤ):=by
 unfold Fb
 rw[<-Finset.sum_filter]
 simp only[Finset.sum_const,nsmul_eq_mul,Nat.cast_ofNat,mul_one]
 rw[<-mHl D]
 exact_mod_cast Finset.card_le_card (show S.filter (·∈uxJ D)⊆uxJ D from
  fun x a=>(Finset.mem_filter.mp a).2)
end
section
open Polynomial
section
set_option maxHeartbeats 2300000
lemma lSX(e m θ d h:ℤ)
  (j:e=0\/e=1)(m0:0<=m)(r:0<=θ)
  (b:min (-2*e) (θ-2*m-2*e)<=h)
  (f:θ< m->2*m-θ-2*e<=d)
  (g:m<=θ->θ-1-e<=d)
  (c:e=0->θ=m->θ<=d):
  -4*e<=d+h:=by
 by_cases n:θ< m
 ·have o:=f n
  rw[min_eq_right oQ] at b
  omega
 have q:=g oQ
 rcases j with k | k
 ·by_cases l:θ=m
  ·have p:=c k l
   obtain a|a:=le_total (-2*e) (θ-2*m-2*e)
   ·rw[min_eq_left a] at b
    omega
   ·rw[min_eq_right a] at b
    omega
  ·obtain a|a:=le_total (-2*e) (θ-2*m-2*e)
   ·rw[min_eq_left a] at b
    omega
   ·rw[min_eq_right a] at b
    omega
 ·obtain a|a:=le_total (-2*e) (θ-2*m-2*e)
  ·rw[min_eq_left a] at b
   omega
  ·rw[min_eq_right a] at b
   omega
lemma lSV(m θ d h:ℤ)(m0:0<=m)(j:0<=θ)
  (c:min 0 (θ-2*m-2)<=h)
  (e:θ<=m->2*m+2-θ<=d)
  (g:m<θ->m+1<=d):
  0<=d+h:=by
 by_cases f:θ<=m
 ·have b:=e f
  rw[min_eq_right oQ] at c
  omega
 have b:=g oQ
 rcases le_total (0:ℤ) (θ-2*m-2) with a|a
 ·rw[min_eq_left a] at c
  omega
 ·rw[min_eq_right a] at c
  omega
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
lemma usS(x:F){f:E}
  (b:f≠0)(a:rationalDerivative f≠0)(m:ℤ)(h:m<=ord x f):
  m-m%2<=ord x (rationalDerivative f):=by
 have d:=ugV x b a
 omega
lemma eg6(x:F){a v:E}
  (e:a≠0)(g:v≠0)(l:0<=ord x a)
  {m:ℤ}(j:0< m)(k:m%2=1)(b:ord x v= -m)
  (f:rationalDerivative (a*v)=0\/0<=ord x (rationalDerivative (a*v))):
  1<=ord x a:=by
 by_contra h
 have c:ord x a=0:=by omega
 obtain⟨dn,ordD⟩:=uq2 x (mul_ne_zero e g) (by
  rw[sC x e g,c,b]
  omega)
 have d:=f.resolve_left dn
 rw[ordD,sC x e g,c,b] at d
 omega
lemma lSP(x:F){a b v M f O:E}
  (o:a≠0)(p:b≠0)(t:v≠0)(q:M≠0)(r:O≠0)
  (u:0<=ord x a)(w:0<=ord x b)
  (l:rationalDerivative (a*v)=0\/0<=ord x (rationalDerivative (a*v)))
  (n:rationalDerivative (b*v)=0\/0<=ord x (rationalDerivative (b*v)))
  {m:ℤ}(e:0< m)(k:m%2=1)(g:ord x v= -m)
  (j:ord x M=0)(c:f=a*b/M)(s:rationalDerivative f=O^2):
  1<=ord x O:=by
 have A:=eg6 x o t u e k g l
 have B:=eg6 x p t w e k g n
 have z:f≠0:=c.symm ▸ div_ne_zero (mul_ne_zero o p) q
 have y:rationalDerivative f≠0:=s.symm ▸ pow_ne_zero _ r
 have h:2<=ord x f:=by
  rw[c,Xq x (mul_ne_zero o p) q,sC x o p,j,sub_zero]
  omega
 have d:=usS x z y 2 h
 rw[s,tI x r] at d
 omega
end
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6600
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
lemma uli(x:F):ord x (0:E)=0:=
 mHo x
lemma umm:rationalDerivative (0:E)=0:=by
 rw[<-map_zero (algebraMap F[X] E),ufU,derivative_zero,map_zero]
lemma uhn(x:F){a b:E}(c:a+b≠0){u v:ℤ}
  (f:a=0\/u<=ord x a)(g:b=0\/v<=ord x b):
  min u v<=ord x (a+b):=by
 by_cases d:a=0
 ·rw[d,zero_add] at c ⊢
  exact(min_le_right _ _).trans (g.resolve_left c)
 by_cases e:b=0
 ·rw[e,add_zero] at c ⊢
  exact(min_le_left _ _).trans (f.resolve_left c)
 exact(min_le_min (f.resolve_left d) (g.resolve_left e)).trans (ulG x d e c)
lemma cLt(x:F){q v p M a g R:E}
  (k:q≠0)(l:v≠0)(o:M≠0)(s:a≠0)(m:g≠0)
  (t:ord x g=0)(d:q*v+p=M*a*(g*R)^2)
  (b:p=0\/ord x q+ord x v< ord x p):
  R≠0/\ord x q+ord x v=ord x M+ord x a+2*ord x R:=by
 have f:=mul_ne_zero k l
 have h:q*v+p≠0/\ord x (q*v+p)=ord x q+ord x v:=by
  by_cases n:p=0
  ·rw[n,add_zero,sC x k l]
   exact⟨f,rfl⟩
  have c:=b.resolve_left n
  rw[<-sC x k l] at c
  have r:=uiJ x f n c
  exact⟨r.1,r.2.trans (sC x k l)⟩
 have j:R≠0:=fun z=>h.1 (by
  rw[d,z,mul_zero,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have e:=congrArg (ord x) d
 rw[h.2,sC x (mul_ne_zero o s) (pow_ne_zero _ (mul_ne_zero m j)),
  sC x o s,tI x (mul_ne_zero m j),sC x m j,t,zero_add] at e
 exact⟨j,by simpa only[Nat.cast_ofNat] using e⟩
lemma eeW(x:F){q v r M U:E}
  (g:q≠0)(e:M≠0)(f:U≠0)(c:M^2*U=r+q*v^2)
  (b:-ord x v<=max 0 (-ord x v))(d:r=0\/0<=ord x r):
  min 0 (ord x q-2*max 0 (-ord x v))-2*ord x M<=ord x U:=by
 have n:r+q*v^2≠0:=c ▸ mul_ne_zero (pow_ne_zero _ e) f
 have h:q*v^2=0\/ord x q-2*max 0 (-ord x v)<=ord x (q*v^2):=by
  by_cases z:v=0
  ·exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
  rw[sC x g (pow_ne_zero _ z),tI x z]
  exact Or.inr oQ
 have a:=uhn x n d h
 rw[<-c,sC x (pow_ne_zero _ e) f,tI x e] at a
 omega
lemma lSY(x:F){a b p q r v M f O g R k U:E}
  (W:a≠0)(bn:b≠0)(n:q≠0)(s:M≠0)(gn:g≠0)
  (kn:k≠0)(Un:U≠0)(gu:ord x g=0)
  (ds:rationalDerivative (q*O)≠0)
  (D:q*v+p=M*a*(g*R)^2)(w:M^2*k=p^2+q*r)
  (u:rationalDerivative k=rationalDerivative (q*O)*R^2)
  (P:M^2*U=r+q*v^2)(C:f=a*b/M)(of:rationalDerivative f=O^2)
  (e:ℤ)(T:ord x M=e)(A:e=0\/e=1)
  (a0:0<=ord x a)(b0:0<=ord x b)(p0:0<=ord x p)
  (q0:0<=ord x q)(r0:0<=ord x r)(wg:-e<=ord x O)
  (wc:0<=ord x (p^2*v))(wd:0<=ord x (q^2*v))(wf:0<=ord x (r^2*v))
  (aD:rationalDerivative (a*v)=0\/0<=ord x (rationalDerivative (a*v)))
  (bD:rationalDerivative (b*v)=0\/0<=ord x (rationalDerivative (b*v))):
  -4*e<=ord x (rationalDerivative (q*O)*U):=by
 let θ:=ord x q
 let m:=max 0 (-ord x v)
 let d:=ord x (rationalDerivative (q*O))
 let h:=ord x U
 have S:O≠0:=fun z=>ds (by rw[z,mul_zero,umm])
 have N:=mul_ne_zero n S
 have H:=ugV x N ds
 rw[sC x n S] at H
 have m0:0<=m:=le_max_left _ _
 have vm:-ord x v<=m:=le_max_right _ _
 have vn (mp:0< m):v≠0:=fun z=>by
  unfold m at mp
  rw[z,uli,neg_zero,max_self] at mp
  omega
 have o (mp:0< m):ord x v= -m:=by
  unfold m at mp ⊢
  have wi:ord x v<0:=by
   by_contra! h
   rw[max_eq_left oQ] at mp
   omega
  rw[max_eq_right oQ,neg_neg]
 have c:=eeW x n s Un P vm (Or.inr r0)
 rw[T] at c
 have hb:min (-2*e) (θ-2*m-2*e)<=h:=by
  change min 0 (θ-2*m)-2*e<=h at c
  rcases le_total (0:ℤ) (θ-2*m) with i|i
  ·rw[min_eq_left i] at c
   rw[min_eq_left oQ]
   omega
  ·rw[min_eq_right i] at c
   rw[min_eq_right oQ]
   omega
 have B (f:θ< m):2*m-θ-2*e<=d:=by
  have mp:0< m:=by change 0<=θ at q0;omega
  have j:=vn mp
  have t:=o mp
  have V:=cLt x n j s W gn gu D (Or.inr (by
   rw[t]
   change θ-m< ord x p
   omega))
  have l:=V.2
  rw[t,T] at l
  change θ + -m=e+ord x a+2*ord x R at l
  have wb:p^2=0\/m<=ord x (p^2):=by
   by_cases z:p=0
   ·exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
   rw[sC x (pow_ne_zero _ z) j,t] at wc
   exact Or.inr oQ
  have we:q*r=0\/m<=ord x (q*r):=by
   by_cases z:r=0
   ·exact Or.inl (by rw[z,mul_zero])
   rw[sC x (pow_ne_zero _ n) j,tI x n,t] at wd
   rw[sC x (pow_ne_zero _ z) j,tI x z,t] at wf
   rw[sC x n z]
   exact Or.inr oQ
  have b:=uhn x (w ▸ mul_ne_zero (pow_ne_zero _ s) kn) wb we
  rw[min_self,<-w,sC x (pow_ne_zero _ s) kn,tI x s,T] at b
  have dk:=usS x kn (u.symm ▸ mul_ne_zero ds (pow_ne_zero _ V.1))
   (m-2*e) oQ
  rw[u,sC x ds (pow_ne_zero _ V.1),tI x V.1] at dk
  change (m-2*e)-(m-2*e)%2<=d+2*ord x R at dk
  rcases A with e0 | e1
  ·by_cases od:m%2=1
   ·have ap:=eg6 x W j a0 mp od t aD
    omega
   ·omega
  ·omega
 have Q (_:m<=θ):θ-1-e<=d:=by
  unfold θ d
  omega
 have y (e0:e=0)(qeq:θ=m):θ<=d:=by
  by_cases wh:m%2=0
  ·have d0:=usS x N ds m (by
    rw[sC x n S]
    change θ+ord x O>=m
    omega)
   change m-m%2<=d at d0
   omega
  ·have wa:m%2=1:=by omega
   have mp:0< m:=by omega
   have Bo:=lSP x W bn (vn mp) s S a0 b0 aD bD mp wa
    (o mp) (T.trans e0) C of
   unfold θ d at *
   omega
 rw[sC x ds Un]
 exact lSX e m θ d h A m0 q0 hb B Q y
end
section
set_option maxHeartbeats 3300000
set_option maxRecDepth 6900
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
private lemma wk(x:F){a b q M f O lam:E}
  (h:a≠0)(j:b≠0)(o:q≠0)(d:M≠0)(g:O≠0)(s:lam≠0)
  (m:ord x M=1)(u:ord x O=0)(r:ord x lam=0)
  (p:1<=ord x q)(l:1<=ord x b)
  (w:q^2=lam*f+M*O^2)(c:f=a*b/M):
  ord x a<=1:=by
 have e:lam*f=M*O^2+q^2:=by
  rw[w]
  linear_combination -(M*O^2)*CharTwo.two_eq_zero (R:=E)
 have k:f≠0:=c.symm ▸ div_ne_zero (mul_ne_zero h j) d
 have n:ord x (M*O^2)=1:=by
  rw[sC x d (pow_ne_zero _ g),tI x g,m,u]
  norm_num
 have v:ord x (q^2)=2*ord x q:=by rw[tI x o];rfl
 have t:ord x (M*O^2)< ord x (q^2):=by rw[n,v];omega
 have z:=uiJ x (mul_ne_zero d (pow_ne_zero _ g)) (pow_ne_zero _ o) t
 have y:=z.2
 rw[<-e,sC x s k,r,zero_add,c,Xq x (mul_ne_zero h j) d,
  sC x h j,m,n] at y
 omega
lemma lSU(x:F){a b p q r V M f O g R k U lam:E}
  (an:a≠0)(bn:b≠0)(y:q≠0)(j:M≠0)(gn:g≠0)(ln:lam≠0)
  (W:k≠0)(S:U≠0)(gu:ord x g=0)(l0:ord x lam=0)
  (ds:rationalDerivative (q*O)≠0)
  (v:q*V+p=M*a*(g*R)^2)(D:M^2*k=p^2+q*r)
  (A:rationalDerivative k=rationalDerivative (q*O)*R^2)
  (s:M^2*U=r+q*V^2)(P:f=a*b/M)(qf:q^2=lam*f+M*O^2)
  (B:ord x M=1)(a0:0<=ord x a)(b1:1<=ord x b)
  (q0:0<=ord x q)(O0:0<=ord x O)(r2:r=0\/2<=ord x r)
  (wb:V≠0->ord x V<=0 ->
   (p=0\/3<=2*ord x p+ord x V)/\(1<=2*ord x q+ord x V) /\
   (r=0\/5<=2*ord x r+ord x V)):
  0<=ord x (rationalDerivative (q*O)*U):=by
 let θ:=ord x q
 let d:=ord x (rationalDerivative (q*O))
 let h:=ord x U
 have i:O≠0:=fun z=>ds (by rw[z,mul_zero,umm])
 have wc:=mul_ne_zero y i
 have w:=ugV x wc ds
 rw[sC x y i] at w
 change θ+ord x O-(θ+ord x O)%2<=d at w
 rw[sC x ds S]
 change 0<=d+h
 have n:r+q*V^2≠0:=s ▸ mul_ne_zero (pow_ne_zero _ j) S
 have l:(V=0\/1<=ord x V)->0<=d+h:=by
  intro e
  have qV:q*V^2=0\/2<=ord x (q*V^2):=by
   by_cases z:V=0
   ·exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
   rw[sC x y (pow_ne_zero _ z),tI x z]
   exact Or.inr (by have h:=e.resolve_left z;omega)
  have o:=uhn x n r2 qV
  rw[min_self,<-s,sC x (pow_ne_zero _ j) S,tI x j,B] at o
  have qz:0<=θ:=q0
  change 2<=2+h at o
  omega
 by_cases z:V=0
 ·exact l (Or.inl z)
 by_cases o:1<=ord x V
 ·exact l (Or.inr o)
 let m:= -ord x V
 have C:ord x V= -m:=by simp only[m,neg_neg]
 have m0:0<=m:=by unfold m;omega
 obtain⟨pp,qq,rr⟩:=wb z oQ
 rw[C] at pp qq rr
 change 1<=2*θ+ -m at qq
 have qv:q*V^2=0\/θ-2*m<=ord x (q*V^2):=by
  rw[sC x y (pow_ne_zero _ z),tI x z,C]
  exact Or.inr (by unfold θ;omega)
 have T:=uhn x n r2 qv
 rw[<-s,sC x (pow_ne_zero _ j) S,tI x j,B] at T
 have hb:min 0 (θ-2*m-2)<=h:=by
  change min 2 (θ-2*m)<=2+h at T
  rcases le_total (2:ℤ) (θ-2*m) with p|p
  ·rw[min_eq_left p] at T
   rw[min_eq_left oQ]
   omega
  ·rw[min_eq_right p] at T
   rw[min_eq_right oQ]
   omega
 have t (extra:ℤ)
   (pPay:p=0\/m+3+extra<=2*ord x p)
   (rPay:r=0\/m+3+extra<=θ+ord x r):
   m+1+extra<=ord x k:=by
  have a:p^2=0\/m+3+extra<=ord x (p^2):=by
   by_cases pz:p=0
   ·exact Or.inl (by rw[pz,zero_pow (by decide:(2:ℕ)≠0)])
   rw[tI x pz]
   exact Or.inr (by simpa only[Nat.cast_ofNat] using pPay.resolve_left pz)
  have b:q*r=0\/m+3+extra<=ord x (q*r):=by
   by_cases rz:r=0
   ·exact Or.inl (by rw[rz,mul_zero])
   rw[sC x y rz]
   exact Or.inr (rPay.resolve_left rz)
  have e:=uhn x (D ▸ mul_ne_zero (pow_ne_zero _ j) W) a b
  rw[min_self,<-D,sC x (pow_ne_zero _ j) W,tI x j,B] at e
  omega
 have kd (Rn:R≠0):m+1<=d+2*ord x R:=by
  have dz:rationalDerivative k≠0:=A.symm ▸ mul_ne_zero ds (pow_ne_zero _ Rn)
  by_cases H:m%2=0
  ·have e:=t 1 (pp.imp_right oQ) (rr.imp_right oQ)
   have u:=usS x W dz (m+2) oQ
   rw[A,sC x ds (pow_ne_zero _ Rn),tI x Rn] at u
   change (m+2)-(m+2)%2<=d+2*ord x R at u
   omega
  ·have e:=t 0 (pp.imp_right oQ) (rr.imp_right oQ)
   have u:=usS x W dz (m+1) oQ
   rw[A,sC x ds (pow_ne_zero _ Rn),tI x Rn] at u
   change (m+1)-(m+1)%2<=d+2*ord x R at u
   omega
 have N (r:θ<=m):2*m+2-θ<=d:=by
  have c:p=0\/ord x q+ord x V< ord x p:=by
   rw[C]
   change p=0\/θ+ -m< ord x p
   exact pp.imp_right oQ
  obtain⟨Rn,eq⟩:=cLt x y z j an gn gu v c
  rw[C,B] at eq
  change θ + -m=1+ord x a+2*ord x R at eq
  have k:=kd Rn
  omega
 have Q (r:m<θ):m+1<=d:=by
  by_cases we:m+2<=θ
  ·omega
  have wd:θ=m+1:=by omega
  by_cases wf:1<=ord x O
  ·omega
  have wa:ord x O=0:=by omega
  by_cases H:θ%2=0
  ·omega
  have la:=wk x an bn y j i ln B wa l0 (by change 1<=θ;omega) b1 qf P
  have c:p=0\/ord x q+ord x V< ord x p:=by
   rw[C]
   change p=0\/θ+ -m< ord x p
   exact pp.imp_right oQ
  obtain⟨Rn,eq⟩:=cLt x y z j an gn gu v c
  rw[C,B] at eq
  change θ+ -m=1+ord x a+2*ord x R at eq
  have k:=kd Rn
  omega
 exact lSV m θ d h m0 q0 hb N Q
lemma lSW(x:F){a b p q r V M f O g R k U lam:E}
  (an:a≠0)(bn:b≠0)(v:q≠0)(s:M≠0)(gn:g≠0)(ln:lam≠0)
  (P:k≠0)(C:U≠0)(gu:ord x g=0)(l0:ord x lam=0)
  (ds:rationalDerivative (q*O)≠0)
  (B:q*V+p=M*a*(g*R)^2)(y:M^2*k=p^2+q*r)
  (w:rationalDerivative k=rationalDerivative (q*O)*R^2)
  (l:M^2*U=r+q*V^2)(wa:f=a*b/M)(qf:q^2=lam*f+M*O^2)
  (H:ord x M=1)(a0:1<=ord x a)(b1:1<=ord x b)
  (q0:2<=ord x q)(O0:1<=ord x O)(r2:r=0\/4<=ord x r)
  (Q:V≠0->ord x V<=0 ->
   (p=0\/7<=2*ord x p+ord x V)/\(5<=2*ord x q+ord x V) /\
   (r=0\/9<=2*ord x r+ord x V)):
  4<=ord x (rationalDerivative (q*O)*U):=by
 let θ:=ord x q
 let d:=ord x (rationalDerivative (q*O))
 let h:=ord x U
 have On:O≠0:=fun z=>ds (by rw[z,mul_zero,umm])
 have T:=mul_ne_zero v On
 have t:=ugV x T ds
 rw[sC x v On] at t
 change θ+ord x O-(θ+ord x O)%2<=d at t
 rw[sC x ds C]
 change 4<=d+h
 have n:r+q*V^2≠0:=l ▸ mul_ne_zero (pow_ne_zero _ s) C
 have j:(V=0\/1<=ord x V)->4<=d+h:=by
  intro e
  have qV:q*V^2=0\/4<=ord x (q*V^2):=by
   by_cases z:V=0
   ·exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
   rw[sC x v (pow_ne_zero _ z),tI x z]
   exact Or.inr (by have h:=e.resolve_left z;omega)
  have o:=uhn x n r2 qV
  rw[min_self,<-l,sC x (pow_ne_zero _ s) C,tI x s,H] at o
  have qz:2<=θ:=q0
  change 4<=2+h at o
  omega
 by_cases z:V=0
 ·exact j (Or.inl z)
 by_cases o:1<=ord x V
 ·exact j (Or.inr o)
 let m:= -ord x V
 have N:ord x V= -m:=by simp only[m,neg_neg]
 have m0:0<=m:=by unfold m;omega
 obtain⟨pp,qq,rr⟩:=Q z oQ
 rw[N] at pp qq rr
 change 5<=2*θ+ -m at qq
 have qv:q*V^2=0\/θ-2*m<=ord x (q*V^2):=by
  rw[sC x v (pow_ne_zero _ z),tI x z,N]
  exact Or.inr (by unfold θ;omega)
 have D:=uhn x n r2 qv
 rw[<-l,sC x (pow_ne_zero _ s) C,tI x s,H] at D
 have hb:min 2 (θ-2*m-2)<=h:=by
  change min 4 (θ-2*m)<=2+h at D
  rcases le_total (4:ℤ) (θ-2*m) with p|p
  ·rw[min_eq_left p] at D
   rw[min_eq_left oQ]
   omega
  ·rw[min_eq_right p] at D
   rw[min_eq_right oQ]
   omega
 have A (extra:ℤ)
   (pPay:p=0\/m+3+extra<=2*ord x p)
   (rPay:r=0\/m+3+extra<=θ+ord x r):
   m+1+extra<=ord x k:=by
  have a:p^2=0\/m+3+extra<=ord x (p^2):=by
   by_cases S:p=0
   ·exact Or.inl (by rw[S,zero_pow (by decide:(2:ℕ)≠0)])
   rw[tI x S]
   exact Or.inr (by simpa only[Nat.cast_ofNat] using pPay.resolve_left S)
  have b:q*r=0\/m+3+extra<=ord x (q*r):=by
   by_cases W:r=0
   ·exact Or.inl (by rw[W,mul_zero])
   rw[sC x v W]
   exact Or.inr (rPay.resolve_left W)
  have e:=uhn x (y ▸ mul_ne_zero (pow_ne_zero _ s) P) a b
  rw[min_self,<-y,sC x (pow_ne_zero _ s) P,tI x s,H] at e
  omega
 have kd (Rn:R≠0):m+4<=d+2*ord x R:=by
  have dz:rationalDerivative k≠0:=w.symm ▸ mul_ne_zero ds (pow_ne_zero _ Rn)
  have e:=A 4 (pp.imp_right oQ) (rr.imp_right oQ)
  have u:=usS x P dz (m+5) oQ
  rw[w,sC x ds (pow_ne_zero _ Rn),tI x Rn] at u
  change (m+5)-(m+5)%2<=d+2*ord x R at u
  omega
 by_cases i:θ<=m+2
 ·have c:p=0\/ord x q+ord x V< ord x p:=by
   rw[N]
   change p=0\/θ+ -m< ord x p
   exact pp.imp_right oQ
  obtain⟨Rn,eq⟩:=cLt x v z s an gn gu B c
  rw[N,H] at eq
  change θ + -m=1+ord x a+2*ord x R at eq
  have k1:=kd Rn
  rw[min_eq_right oQ] at hb
  omega
 ·omega
end
end
section
open Polynomial lY VE Fl
open ujA ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private lemma wj(x:K)(a b:E)(d:a≠0)
  (n m:ℤ)(h:n<=ord x a)(k:b=0\/m<=ord x b):
  a*b=0\/n+m<=ord x (a*b):=by
 by_cases c:b=0
 ·exact Or.inl (by rw[c,mul_zero])
 rw[sC x d c]
 exact Or.inr (add_le_add h (k.resolve_left c))
lemma uA9k{D:kA}(i:I)(m:2<=D.k i)
  (f:D.gj 1≠0)(p q r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)
  (n:q^2=(D.gj 2*D.gj 1).derivative)(o:r^2=(D.gj 1*D.gj 0).derivative):
  let x:=BinaryIRSProfile.domain i
  let a:=r+q*(C (D.y i))^2
  a=0\/2<=a.rootMultiplicity x:=by
 let x:=BinaryIRSProfile.domain i
 let y:=C (D.y i)
 let a:=r+q*y^2
 let c:=D.f1.eval y
 have l:a^2=(D.gj 1*c).derivative:=(urZ p q r y p2 n o).2
 by_cases b:a=0
 ·exact Or.inl b
 have j:(D.gj 1*c).derivative≠0:=fun e=>pow_ne_zero _ b (l.trans e)
 have h:c≠0:=fun z=>j (by rw[z,mul_zero,derivative_zero])
 have s:0<(D.gj 1).rootMultiplicity x:=
  (rootMultiplicity_pos f).mpr (upT i m)
 have g:2*D.k i-1<=c.rootMultiplicity x:=
  (le_rootMultiplicity_iff h).mpr (uqS i)
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (D.gj 1*c) x j
 rw[rootMultiplicity_mul (mul_ne_zero f h),<-l,pow_two,rootMultiplicity_mul (mul_ne_zero b b)] at d
 exact Or.inr (by change 2<=a.rootMultiplicity x;omega)
lemma uA9l{D:kA}(S:pX D)
  (i:I)(hi:2<=D.k i)(cap:D.k i<=3)(T:D.gj 1≠0)
  (p q r:K[X])(N:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)
  (F:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
  (B:Ec S+ji (C (D.y i))≠0):
  let x:=BinaryIRSProfile.domain i
  let V:=Ec S+ji (C (D.y i))
  let P:=ji (p+q*C (D.y i))
  let Q:=ji q
  let R:=ji (r+q*(C (D.y i))^2)
  (P=0\/3<=2*ord x P+ord x V) /\
  (1<=2*ord x Q+ord x V) /\
  (R=0\/5<=2*ord x R+ord x V):=by
 let x:=BinaryIRSProfile.domain i
 let y:=C (D.y i)
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*y
 let V:=Ec S+ji y
 let P:=p+q*y
 let R:=r+q*y^2
 let c:=D.f1.eval y
 have H:δ≠0:=fun z=>S.hp ((uhb _).mp z)
 have v:V=ji U/ji δ:=by
  unfold V U
  change ji S.R/ji δ+ji y=_
  rw[map_add,map_mul,add_div]
  field_simp[nz _ H]<;>ring
 have A:U≠0:=fun z=>B (by change V=0;rw[v,z,map_zero,zero_div])
 have o:(X-C x)^8∣y-C (D.y i):=by
  unfold y
  rw[sub_self]
  exact dvd_zero _
 obtain⟨dc,db,da⟩:=u0q S i oQ y derivative_C o
 obtain⟨ps,rs⟩:=urZ p q r y p2 F r2
 have bs:0<(D.gj 1).rootMultiplicity x:=
  (rootMultiplicity_pos T).mpr (upT i hi)
 have w (a u:K[X])(A:u≠0)(u2:u^2=(a*c).derivative):c≠0:=
  fun z=>pow_ne_zero _ A (by rw[u2,z,mul_zero,derivative_zero])
 have d (w:c≠0):2*D.k i-1<=c.rootMultiplicity x:=
  (le_rootMultiplicity_iff w).mpr (uqS i)
 have f:ji P=0\/3<=2*ord x (ji P)+ord x V:=by
  by_cases M:P=0
  ·exact Or.inl (by rw[M,map_zero])
  have m:=uw6 x (D.gj 2) c U δ P (2*D.k i-4) (2*D.k i)
   A H M ps da dc
  rw[<-v] at m
  have h:=d (w (D.gj 2) P M ps)
  right
  rw[ord_algebraMap]
  apply le_trans _ m
  apply le_min<;>omega
 have j:ji R=0\/5<=2*ord x (ji R)+ord x V:=by
  by_cases O:R=0
  ·exact Or.inl (by rw[O,map_zero])
  have m:=uw6 x (D.gj 1) c U δ R (2*D.k i-2) (2*D.k i)
   A H O rs db dc
  rw[<-v] at m
  have h:=d (w (D.gj 1) R O rs)
  right
  rw[ord_algebraMap]
  apply le_trans _ m
  apply le_min<;>omega
 have g:1<=2*ord x (ji q)+ord x V:=by
  let a:=ji (D.gj 2)
  let b:=ji (D.gj 1)
  let s:=rationalDerivative (a*V)
  let t:=rationalDerivative (b*V)
  have W:(ji q)^2*V=a*t+b*s:=eiR S q F (D.y i)
  have en:(ji q)^2*V≠0:=mul_ne_zero (pow_ne_zero _ (nz _ N)) B
  obtain⟨ac,bc⟩:=u4x S i cap
  have aa:0<=ord x a:=by change 0<=ord x (ji (D.gj 2));rw[ord_algebraMap];positivity
  have bb:1<=ord x b:=by change 1<=ord x (ji (D.gj 1));rw[ord_algebraMap];omega
  have l:s=0\/0<=ord x s:=
   ac.imp_right ((by positivity:(0:ℤ)<=↑(2*D.k i-4:ℕ)).trans ·)
  have n:t=0\/2<=ord x t:=by
   have r:(2:ℤ)<=↑(2*D.k i-2:ℕ):=by omega
   exact bc.imp_right (r.trans ·)
  have e:=uhn x (W ▸ en)
   (wj x a t (nz _ D.GV) 0 2 aa n)
   (wj x b s (nz _ T) 1 0 bb l)
  rw[<-W,sC x (pow_ne_zero _ (nz _ N)) B,tI x (nz _ N)] at e
  exact e
 exact⟨f,g,j⟩
lemma fua{D:kA}(i:I)(n:D.k i=3)
  (f:D.gj 1≠0)(p q r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)
  (o:q^2=(D.gj 2*D.gj 1).derivative)(s:r^2=(D.gj 1*D.gj 0).derivative):
  let x:=BinaryIRSProfile.domain i
  let a:=r+q*(C (D.y i))^2
  a=0\/4<=a.rootMultiplicity x:=by
 let x:=BinaryIRSProfile.domain i
 let y:=C (D.y i)
 let a:=r+q*y^2
 let c:=D.f1.eval y
 have m:a^2=(D.gj 1*c).derivative:=(urZ p q r y p2 o s).2
 by_cases b:a=0
 ·exact Or.inl b
 have l:(D.gj 1*c).derivative≠0:=fun e=>pow_ne_zero _ b (m.trans e)
 have j:c≠0:=fun z=>l (by rw[z,mul_zero,derivative_zero])
 have t:3<=(D.gj 1).rootMultiplicity x:=by
  have h:=(le_rootMultiplicity_iff f).mpr (ujA.ul2 i)
  change 2*D.k i-3<=(D.gj 1).rootMultiplicity x at h
  omega
 have g:5<=c.rootMultiplicity x:=by
  have h:=(le_rootMultiplicity_iff j).mpr (uqS i)
  change 2*D.k i-1<=c.rootMultiplicity x at h
  omega
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (D.gj 1*c) x l
 rw[rootMultiplicity_mul (mul_ne_zero f j),<-m,pow_two,rootMultiplicity_mul (mul_ne_zero b b)] at d
 exact Or.inr (by change 4<=a.rootMultiplicity x;omega)
lemma hB5{D:kA}(S:pX D)
  (i:I)(wa:D.k i=3)(F:D.gj 1≠0)
  (p q r:K[X])(N:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
  (B:Ec S+ji (C (D.y i))≠0):
  let x:=BinaryIRSProfile.domain i
  let V:=Ec S+ji (C (D.y i))
  let P:=ji (p+q*C (D.y i))
  let Q:=ji q
  let R:=ji (r+q*(C (D.y i))^2)
  (P=0\/7<=2*ord x P+ord x V) /\
  (5<=2*ord x Q+ord x V) /\
  (R=0\/9<=2*ord x R+ord x V):=by
 let x:=BinaryIRSProfile.domain i
 let y:=C (D.y i)
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*y
 let V:=Ec S+ji y
 let P:=p+q*y
 let R:=r+q*y^2
 let c:=D.f1.eval y
 have H:δ≠0:=fun z=>S.hp ((uhb _).mp z)
 have v:V=ji U/ji δ:=by
  unfold V U
  change ji S.R/ji δ+ji y=_
  rw[map_add,map_mul,add_div]
  field_simp[nz _ H]
 have A:U≠0:=fun z=>B (by change V=0;rw[v,z,map_zero,zero_div])
 have o:(X-C x)^8∣y-C (D.y i):=by
  unfold y
  rw[sub_self]
  exact dvd_zero _
 obtain⟨dc,db,da⟩:=u0q S i oQ y derivative_C o
 obtain⟨ps,rs⟩:=urZ p q r y p2 q2 r2
 have T:1<=(D.gj 2).rootMultiplicity x:=by
  have h:=(le_rootMultiplicity_iff D.GV).mpr (D.utB i)
  change 2*D.k i-5<=(D.gj 2).rootMultiplicity x at h
  omega
 have W:3<=(D.gj 1).rootMultiplicity x:=by
  have h:=(le_rootMultiplicity_iff F).mpr (ujA.ul2 i)
  change 2*D.k i-3<=(D.gj 1).rootMultiplicity x at h
  omega
 have w (a u:K[X])(A:u≠0)(u2:u^2=(a*c).derivative):c≠0:=
  fun z=>pow_ne_zero _ A (by rw[u2,z,mul_zero,derivative_zero])
 have d (w:c≠0):5<=c.rootMultiplicity x:=by
  have h:=(le_rootMultiplicity_iff w).mpr (uqS i)
  change 2*D.k i-1<=c.rootMultiplicity x at h
  omega
 have f:ji P=0\/7<=2*ord x (ji P)+ord x V:=by
  by_cases M:P=0
  ·exact Or.inl (by rw[M,map_zero])
  have m:=uw6 x (D.gj 2) c U δ P (2*D.k i-4) (2*D.k i)
   A H M ps da dc
  rw[<-v] at m
  have h:=d (w (D.gj 2) P M ps)
  right
  rw[ord_algebraMap]
  apply le_trans _ m
  apply le_min<;>omega
 have j:ji R=0\/9<=2*ord x (ji R)+ord x V:=by
  by_cases O:R=0
  ·exact Or.inl (by rw[O,map_zero])
  have m:=uw6 x (D.gj 1) c U δ R (2*D.k i-2) (2*D.k i)
   A H O rs db dc
  rw[<-v] at m
  have h:=d (w (D.gj 1) R O rs)
  right
  rw[ord_algebraMap]
  apply le_trans _ m
  apply le_min<;>omega
 have g:5<=2*ord x (ji q)+ord x V:=by
  let a:=ji (D.gj 2)
  let b:=ji (D.gj 1)
  let s:=rationalDerivative (a*V)
  let t:=rationalDerivative (b*V)
  have eq:(ji q)^2*V=a*t+b*s:=eiR S q q2 (D.y i)
  have en:(ji q)^2*V≠0:=mul_ne_zero (pow_ne_zero _ (nz _ N)) B
  obtain⟨ac,bc⟩:=u4x S i oQ
  have aa:1<=ord x a:=by change 1<=ord x (ji (D.gj 2));rw[ord_algebraMap];omega
  have bb:3<=ord x b:=by change 3<=ord x (ji (D.gj 1));rw[ord_algebraMap];omega
  have l:s=0\/2<=ord x s:=by
   have r:(2:ℤ)<=↑(2*D.k i-4:ℕ):=by omega
   exact ac.imp_right (r.trans ·)
  have n:t=0\/4<=ord x t:=by
   have r:(4:ℤ)<=↑(2*D.k i-2:ℕ):=by omega
   exact bc.imp_right (r.trans ·)
  have e:=uhn x (eq ▸ en)
   (wj x a t (nz _ D.GV) 1 4 aa n)
   (wj x b s (nz _ F) 3 2 bb l)
  rw[<-eq,sC x (pow_ne_zero _ (nz _ N)) B,tI x (nz _ N)] at e
  exact e
 exact⟨f,g,j⟩

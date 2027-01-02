import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceOddLocal6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial
set_option maxHeartbeats 1700000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
lemma uv8(p q:F[X])(a:ι q≠0):
  rationalDerivative (ι p/ι q)=ι (p*q).derivative/(ι q)^2:=by
 rw[uv7 _ _ a,ufU,ufU,
  derivative_mul,map_add,map_mul,map_mul]
lemma uq2(x:F){v:E}(f:v≠0)(h:ord x v%2=1):
  rationalDerivative v≠0/\ord x (rationalDerivative v)=ord x v-1:=by
 obtain⟨p,q,qreg,repr⟩:=IsFractionRing.div_surjective F[X] v
 have b:=nonZeroDivisors.ne_zero qreg
 have d:p≠0:=fun z=>f (by rw[<- repr,z,map_zero,zero_div])
 have c (p:F[X])(d:p≠0):ι p≠0:=fun z=>d
  ((IsFractionRing.injective F[X] E) (by simpa using z))
 have or:=egy (x:=x) d b repr.symm
 rw[or] at h
 have e:(p*q).rootMultiplicity x%2=1:=by
  rw[rootMultiplicity_mul (mul_ne_zero d b)]
  omega
 obtain⟨nzD,ordD⟩:=(u4G x (p*q) (mul_ne_zero d b)).1 e
 have a:rationalDerivative v=ι (p*q).derivative/(ι q)^2:=by
  rw[<- repr,uv8 _ _ (c _ b)]
 refine⟨a ▸ div_ne_zero (c _ nzD) (pow_ne_zero 2 (c _ b)),?_⟩
 rw[a,Xq x (c _ nzD) (pow_ne_zero 2 (c _ b))]
 rw[tI _ (c _ b),ord_algebraMap,ord_algebraMap,or,ordD,rootMultiplicity_mul (mul_ne_zero d b)]
 omega
lemma ugV(x:F){v:E}(h:v≠0)(g:rationalDerivative v≠0):
  ord x v-ord x v%2<=ord x (rationalDerivative v):=by
 obtain⟨p,q,qn,repr⟩:=IsFractionRing.div_surjective F[X] v
 have a:=nonZeroDivisors.ne_zero qn
 have b:p≠0:=fun z=>h (by rw[<- repr,z,map_zero,zero_div])
 have c (f:F[X])(hn:f≠0):ι f≠0:=fun z=>hn ((IsFractionRing.injective F[X] E) (by simpa using z))
 have e:(p*q).derivative≠0:=fun z=>g (by
  rw[<- repr,uv8 _ _ (c _ a),z,map_zero,zero_div])
 have d:=(eiA x (p*q) (mul_ne_zero b a) e).1
 rw[rootMultiplicity_mul (mul_ne_zero b a)] at d
 rw[<- repr,uv8 _ _ (c _ a),Xq x (c _ e) (pow_ne_zero 2 (c _ a)),
  tI x (c _ a),ord_algebraMap,ord_algebraMap,uo4 _ b a]
 omega
lemma uhJ(v:E):rationalDerivative (v^2)=0:=by
 rw[pow_two,TA,mul_comm (rationalDerivative v) v]
 exact CharTwo.add_self_eq_zero _
lemma u5L(v:E):rationalDerivative (v^4)=0:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,uhJ]
lemma mi6(v:E):rationalDerivative (v^3)=v^2*rationalDerivative v:=by
 rw[show (3:ℕ)=2+1 by decide,pow_add,pow_one,TA,uhJ,zero_mul,zero_add]
lemma u8Q(x:F)(p q:F[X])(b:q≠0)
  (c:q.derivative=0)(n:ℕ)(a:(X-C x)^n*q∣p.derivative):
  rationalDerivative (ι p/ι q)=0\/(n:ℤ)<=ord x (rationalDerivative (ι p/ι q)):=by
 have j:ι q≠0:=fun z=>b ((IsFractionRing.injective F[X] E) (by simpa using z))
 have d:rationalDerivative (ι p/ι q)=ι p.derivative/ι q:=by
  rw[uv7 _ _ j,ufU,ufU,c,
   map_zero,mul_zero,add_zero]
  field_simp
 by_cases e:p.derivative=0
 ·exact Or.inl (by rw[d,e,map_zero,zero_div])
 refine Or.inr ?_
 obtain⟨U,hU⟩:=a
 have g:U≠0:=fun z=>e (by rw[hU,z,mul_zero])
 have h:=congrArg (Polynomial.rootMultiplicity x) hU
 have f:=pow_ne_zero n (X_sub_C_ne_zero x)
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero f b) g),
  rootMultiplicity_mul (mul_ne_zero f b),rootMultiplicity_X_sub_C_pow] at h
 rw[d,uo4 x e b]
 omega
omit [PerfectRing F 2] in
lemma u2Z(x:F){a b c:E}(f:a≠0)(g:b≠0)(j:c≠0)
  (d:ord x a<ord x b)(e:ord x a<ord x c):ord x (a+b+c)=ord x a:=by
 rw[add_assoc]
 by_cases z:b+c=0
 ·rw[z,add_zero]
 have h:=ulG x g j z
 exact(uiJ x f z (by omega)).2
end
section
set_option maxRecDepth 4200
set_option maxHeartbeats 1500000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
open Polynomial
local notation "E" => FractionRing F[X]
omit [PerfectRing F 2] in
private lemma fmv(a b c V M d e R:E)(g:d≠0)(h:R≠0)
  (f:c=a*V^4+b*V^2+a*M^3*(M*e^8+d^8)*R^4/d^8):
  c=a*R^4*(((V+M*e^2*R/d^2)/R)^4+M^3)+b*V^2:=by
 rw[f,div_pow,show (V+M*e^2*R/d^2)^4=V^4+(M*e^2*R/d^2)^4 from
  add_pow_char_pow V (M*e^2*R/d^2) 2 2]
 field_simp
 ring
lemma hJW(x:F)(U M lam:E)(a:M≠0)(c:lam≠0)
  (g:ord x M=0)(d:ord x lam=0)(f:rationalDerivative M=lam):
  U^4+M^3≠0/\ord x (U^4+M^3)<=1:=by
 have e:rationalDerivative (U^4+M^3)=M^2*lam:=by
  rw[ufR,u5L,mi6,f,zero_add]
 have b:rationalDerivative (U^4+M^3)≠0:=e ▸ mul_ne_zero (pow_ne_zero 2 a) c
 have n:U^4+M^3≠0:=by
  intro z
  apply b
  rw[z]
  exact(uh9 _).mpr ⟨0,by simp⟩
 have h:=ugV x n b
 rw[e,sC _ (pow_ne_zero 2 a) c,tI _ a,g,d] at h
 exact⟨n,by omega⟩
omit [CharP F 2] [PerfectRing F 2] in
private lemma hOi(x:F)(U M:E)(a:M≠0)(d:ord x M=1):
  U^4+M^3≠0/\ord x (U^4+M^3)<=3:=by
 have m:ord x (M^3)=3:=by rw[tI _ a,d];norm_num
 by_cases b:U=0
 ·simpa only[b,zero_pow (by decide:4≠0),zero_add,m] using
   (show M^3≠0/\(3:ℤ)<=3 from ⟨pow_ne_zero 3 a,le_rfl⟩)
 have u:=tI x b 4
 by_cases h:ord x (U^4)< ord x (M^3)
 ·obtain⟨n,e⟩:=uiJ x (pow_ne_zero 4 b) (pow_ne_zero 3 a) h
  exact⟨n,by omega⟩
 ·have c:ord x (M^3)< ord x (U^4):=by omega
  obtain⟨n,e⟩:=uiJ x (pow_ne_zero 3 a) (pow_ne_zero 4 b) c
  rw[add_comm] at n e
  exact⟨n,by omega⟩
omit [CharP F 2] [PerfectRing F 2] in
private lemma fur(x:F)(U M:E)(c:U≠0)(b:M≠0)
  (d:ord x M=1):ord x (U^4+M^3)=min (4*ord x U) 3:=by
 have m:ord x (M^3)=3:=by rw[tI _ b,d];norm_num
 have u:ord x (U^4)=4*ord x U:=by rw[tI _ c];norm_num
 by_cases h:4*ord x U<3
 ·have a:ord x (U^4)< ord x (M^3):=by omega
  rw[(uiJ x (pow_ne_zero 4 c) (pow_ne_zero 3 b) a).2,u,min_eq_left h.le]
 ·have a:ord x (M^3)< ord x (U^4):=by omega
  rw[add_comm,(uiJ x (pow_ne_zero 3 b) (pow_ne_zero 4 c) a).2,m,min_eq_right (by omega)]
omit [CharP F 2] [PerfectRing F 2] in
private lemma eil(x:F)(a b c:E)(g:a≠0)(j:b≠0)
  (d:c=a+b)(k:ord x a< ord x c):ord x a=ord x b:=by
 by_contra! h
 rcases lt_or_gt_of_ne h with f|f
 ·have e:=(uiJ x g j f).2
  rw[<-d] at e
  omega
 ·have e:=(uiJ x j g f).2
  rw[add_comm,<-d] at e
  omega
lemma liT(x:F)(a b c V M d e R lam:E)(yn τ:ℤ)
  (r:a≠0)(w:b≠0)(u:V≠0)(z:M≠0)(B:d≠0)(n:R≠0)(C:lam≠0)
  (h:ord x M=0)(k:ord x lam=0)(D:rationalDerivative M=lam)
  (G:0<=ord x b)(H:0<=ord x c)(y:ord x R<0)
  (f:c=a*V^4+b*V^2+a*M^3*(M*e^8+d^8)*R^4/d^8)
  (I:5*(-ord x V)<=ord x a+ord x b-yn+8*τ)
  (p:(ord x a+ord x b-yn)%2=0)(o:0<=yn/\yn<=1):
  3*(-ord x R)<=ord x a\/20*(-ord x R)+3*ord x b-3*yn<=7*ord x a+16*τ:=by
 let U:=(V+M*e^2*R/d^2)/R
 let g:=U^4+M^3
 obtain⟨zn,zo⟩:=hJW x U M lam z C h k D
 change g≠0 at zn
 change ord x g<=1 at zo
 have m:c=a*R^4*g+b*V^2:=fmv a b c V M d e R B n f
 have l:ord x (a*R^4*g)=ord x a+4*ord x R+ord x g:=by
  rw[sC _ (mul_ne_zero r (pow_ne_zero 4 n)) zn,sC _ r (pow_ne_zero 4 n),tI _ n]
  ring
 have A:ord x (b*V^2)=ord x b+2*ord x V:=by rw[sC _ w (pow_ne_zero 2 u),tI _ u];ring
 by_cases j:3*(-ord x R)<=ord x a
 ·exact Or.inl j
 have s:ord x (a*R^4*g)< ord x c:=by rw[l];omega
 have t:=eil x _ _ _ (mul_ne_zero (mul_ne_zero r (pow_ne_zero 4 n)) zn)
  (mul_ne_zero w (pow_ne_zero 2 u)) m s
 rw[l,A] at t
 have v:20*(-ord x R)<=7*ord x a-3*ord x b+5*ord x g-2*yn+16*τ:=by omega
 by_cases J:yn=0
 ·have q:ord x g%2=0:=by omega
  exact Or.inr (by omega)
 ·exact Or.inr (by omega)
lemma liX(a b:ℤ)(e:0< a)(d:20*a<=7*b+3):
  11*a<=4*b:=by
 by_cases c:4<=a
 ·omega
 have h:a=1\/a=2\/a=3:=by omega
 rcases h with h|h|h<;>rw[h] at d ⊢<;>omega
omit [PerfectRing F 2] in
lemma fmu(x:F)(a b c V M d e R:E)(f g:ℤ)
  (o:a≠0)(s:b≠0)(r:V≠0)(t:M≠0)(v:d≠0)(m:R≠0)
  (n:ord x M=1)(w:f<=ord x c)
  (k:c=a*V^4+b*V^2+a*M^3*(M*e^8+d^8)*R^4/d^8)
  (y:5*(-ord x V)+g<=ord x a+ord x b-1):
  4*(-ord x R)+f-3<=ord x a \/
   20*(-ord x R)<=7*ord x a-3*(ord x b-1)+10-2*g:=by
 let U:=(V+M*e^2*R/d^2)/R
 let h:=U^4+M^3
 obtain⟨zn,zo⟩:=hOi x U M t n
 change h≠0 at zn
 change ord x h<=3 at zo
 have C:c=a*R^4*h+b*V^2:=fmv a b c V M d e R v m k
 have j:ord x (a*R^4*h)=ord x a+4*ord x R+ord x h:=by
  rw[sC _ (mul_ne_zero o (pow_ne_zero 4 m)) zn,sC _ o (pow_ne_zero 4 m),tI _ m]
  ring
 have u:ord x (b*V^2)=ord x b+2*ord x V:=by rw[sC _ s (pow_ne_zero 2 r),tI _ r];ring
 by_cases l:f<=ord x (a*R^4*h)
 ·rw[j] at l
  exact Or.inl (by omega)
 have p:ord x (a*R^4*h)< ord x c:=by omega
 have q:=eil x _ _ _ (mul_ne_zero (mul_ne_zero o (pow_ne_zero 4 m)) zn)
  (mul_ne_zero s (pow_ne_zero 2 r)) C p
 rw[j,u] at q
 exact Or.inr (by omega)
def cqV(a H ρ τ m b:ℤ):Prop:=
 ∃ F₀:ℤ,
  ((-m-ρ<1-2*τ/\F₀=a-4*m) \/
   (1-2*τ< -m-ρ/\F₀=a+4+4*ρ-8*τ) \/
   (-m-ρ=1-2*τ/\a+4+4*ρ-8*τ<=F₀/\F₀<=a+4*ρ+3)) /\
  ((b<=F₀/\b<=1+H-2*m)\/F₀=1+H-2*m)
omit [PerfectRing F 2] in
lemma liW(x:F)(a b c V M d e R:E)(p:ℤ)
  (H:a≠0)(L:b≠0)(B:V≠0)(v:M≠0)(I:d≠0)(J:e≠0)(w:R≠0)
  (q:ord x M=1)(y:ord x e=0)(W:0< ord x d)(T:p<=ord x c)
  (C:c=a*V^4+b*V^2+a*M^3*(M*e^8+d^8)*R^4/d^8):
  cqV (ord x a) (ord x b-1) (ord x R) (ord x d) (-ord x V) p:=by
 let g:=V/R
 let f:=M*e^2/d^2
 let U:=(V+M*e^2*R/d^2)/R
 let k:=U^4+M^3
 have j:U=g+f:=by unfold U g f;field_simp
 have m:g≠0:=div_ne_zero B w
 have o:f≠0:=div_ne_zero (mul_ne_zero v (pow_ne_zero 2 J)) (pow_ne_zero 2 I)
 have O:ord x g=ord x V-ord x R:=Xq x B w
 have P:ord x f=1-2*ord x d:=by
  unfold f
  rw[Xq _ (mul_ne_zero v (pow_ne_zero 2 J)) (pow_ne_zero 2 I),
   sC _ v (pow_ne_zero 2 J),tI _ J,tI _ I,q,y]
  ring
 obtain⟨zn,zo⟩:=hOi x U M v q
 change k≠0 at zn
 change ord x k<=3 at zo
 have D:c=a*R^4*k+b*V^2:=fmv a b c V M d e R I w C
 have t:ord x (a*R^4*k)=ord x a+4*ord x R+ord x k:=by
  rw[sC _ (mul_ne_zero H (pow_ne_zero 4 w)) zn,sC _ H (pow_ne_zero 4 w),tI _ w]
  ring
 have s:ord x (b*V^2)=ord x b+2*ord x V:=by rw[sC _ L (pow_ne_zero 2 B),tI _ B];ring
 refine⟨ord x (a*R^4*k),?_,?_⟩
 ·rcases lt_trichotomy (ord x g) (ord x f) with h|h|h
  ·obtain⟨n,e⟩:=uiJ x m o h
   have K:U≠0:=j.symm ▸ n
   have l:4*ord x U<=3:=by rw[j,e];omega
   have N:ord x k=4*ord x U:=by
    unfold k
    rw[fur x U M K v q,min_eq_left l]
   rw[t,N,j,e]
   exact Or.inl ⟨by omega,by omega⟩
  ·have i:4*(1-2*ord x d)<=ord x k:=by
    by_cases u:U=0
    ·unfold k
     rw[u,zero_pow (by decide:4≠0),zero_add,tI _ v,q]
     omega
    have r:min (ord x g) (ord x f)<=ord x U:=
     j.symm ▸ ulG x m o (j ▸ u)
    unfold k
    rw[fur x U M u v q]
    omega
   rw[t]
   exact Or.inr (Or.inr ⟨by omega,by omega,by omega⟩)
  ·obtain⟨n,e⟩:=uiJ x o m h
   rw[add_comm] at n e
   have K:U≠0:=j.symm ▸ n
   have l:4*ord x U<=3:=by rw[j,e];omega
   have N:ord x k=4*ord x U:=by
    unfold k
    rw[fur x U M K v q,min_eq_left l]
   rw[t,N,j,e]
   exact Or.inr (Or.inl ⟨by omega,by omega⟩)
 ·by_cases Q:p<=ord x (a*R^4*k)
  ·by_cases S:p<=1+(ord x b-1)-2*(-ord x V)
   ·exact Or.inl ⟨Q,S⟩
   have z:ord x (b*V^2)< ord x c:=by rw[s];omega
   have G:c=b*V^2+a*R^4*k:=D.trans (add_comm _ _)
   have A:=eil x _ _ _ (mul_ne_zero L (pow_ne_zero 2 B))
    (mul_ne_zero (mul_ne_zero H (pow_ne_zero 4 w)) zn) G z
   rw[s] at A
   omega
  ·have z:ord x (a*R^4*k)< ord x c:=by omega
   have A:=eil x _ _ _ (mul_ne_zero (mul_ne_zero H (pow_ne_zero 4 w)) zn)
    (mul_ne_zero L (pow_ne_zero 2 B)) D z
   rw[s] at A
   exact Or.inr (by omega)

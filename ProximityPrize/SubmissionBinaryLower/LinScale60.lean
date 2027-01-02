import ProximityPrize.SubmissionBinaryLower.LinPiece60
set_option Elab.async false
set_option linter.all false
section UnitLinScale60
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
set_option maxHeartbeats 900000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}(f:ubr S q)
noncomputable section
namespace HE
variable {f}(j:f.HE)
namespace Iu
variable {j}(p:j.Iu)
section
lemma hsq(V U:K[X])(h:f.H∣V):f.H^2∣(f.H*U*V).derivative:=by
 obtain⟨W,e⟩:=h
 rw[e,show f.H*U*(f.H*W)=f.H^2*(U*W) by ring,derivative_mul,
    RA,zero_mul,zero_add]
 exact dvd_mul_right _ _
section
structure bKh (z:K) where
 good:p.Tt z
 M:K[X]
 md:M.natDegree+2*(p.r z).natDegree+(1048580-f.aCO)<=2*f.H.natDegree
 hit:f.H^2∣M+(f.H*p.g*j.h z*f.msg z).derivative
lemma keep(r:f.abH)(k:∀c∈S,(r.M1 c).natDegree+(1048580-f.aCO)<=2*f.H.natDegree)(z:K)(a:p.Tt z)(b:(p.r z)^2∣r.M1 z):
  Nonempty (p.bKh z):=by
 obtain⟨M,eq⟩:=b
 refine⟨a,M,?_,?_⟩
 ·by_cases n:M=0
  ·rw[n,natDegree_zero]
   have:=a.rg
   have:=f.hd
   omega
  have d:=k z a.mem
  rw[eq,natDegree_mul (pow_ne_zero _ a.rn) n,natDegree_pow] at d
  omega
 ·have e:=r.m1 z a.mem
  rw[eq,p.br z a.mem,show f.H*(j.h z*p.g*p.r z^2)*f.msg z=
    (p.r z)^2*(f.H*p.g*j.h z*f.msg z) by ring,derivative_mul,
    RA,zero_mul,zero_add,<-mul_add] at e
  exact(a.XA.symm.pow).dvd_of_dvd_mul_left e
def ofs(z y:K):=(x q z+x q y)*p.L
lemma f2t(z y:K):(p.ofs z y).natDegree<=p.L.natDegree:=by
 unfold ofs x
 apply natDegree_mul_le.trans
 rw[<-map_add,natDegree_C,zero_add]
lemma eyK(z y:K):
  f.H∣p.g*(p.r y*f.msg z+p.r z*f.msg y)+p.ofs z y:=by
 convert dvd_mul_of_dvd_right p.hit (x q z+x q y) using 1
 unfold ofs Iu.r msg x
 linear_combination p.g*(p.r₀*f.Y0+C (z^q)*C (y^q)*p.r₁*f.Y1)*
  CharTwo.two_eq_zero (R:=K[X])
def pair{z y:K}(a:p.bKh z)(b:p.bKh y):=
 p.xh y*a.M+p.xh z*b.M+(f.H*j.h z*j.h y*p.ofs z y).derivative
lemma iAj{z y:K}(a:p.bKh z)(b:p.bKh y):
  f.H^2∣p.pair a b+f.H*(p.g*((p.xh y).derivative*j.h z*f.msg z+
   (p.xh z).derivative*j.h y*f.msg y)):=by
 have v:=hsq (f:=f) _ (j.h z*j.h y) (p.eyK z y)
 rw[show f.H*(j.h z*j.h y)*(p.g*(p.r y*f.msg z+p.r z*f.msg y)+p.ofs z y)=
    p.xh y*(f.H*p.g*j.h z*f.msg z)+p.xh z*(f.H*p.g*j.h y*f.msg y)+f.H*j.h z*j.h y*p.ofs z y
    by unfold xh;ring,derivative_add,derivative_add,
    derivative_mul (f:=p.xh y),derivative_mul (f:=p.xh z)] at v
 have d:=dvd_add (dvd_mul_of_dvd_right a.hit (p.xh y))
   (dvd_mul_of_dvd_right b.hit (p.xh z))
 convert dvd_sub v d using 1
 unfold pair
 linear_combination (p.xh y*a.M+p.xh z*b.M)*CharTwo.two_eq_zero (R:=K[X])
lemma iAl{z y:K}(a:p.bKh z)(b:p.bKh y):
  ∃Q:K[X],p.pair a b=f.H*Q /\
   f.H∣(p.r z*Q+(p.xh z).derivative*j.h y*p.ofs z y)+p.g*p.d z y*f.msg z:=by
 have e:=p.iAj a b
 obtain⟨Q,eq⟩:=(dvd_add_left (dvd_mul_right f.H _)).mp
  ((dvd_pow_self _ (by decide:2≠0)).trans e)
 rw[eq,<-mul_add,sq] at e
 have d:=(mul_dvd_mul_iff_left f.hn).mp e
 refine⟨Q,eq,?_⟩
 convert dvd_add (dvd_mul_of_dvd_right d (p.r z))
   (dvd_mul_of_dvd_right (p.eyK z y) ((p.xh z).derivative*j.h y)) using 1
 rw[Iu.d,derivative_mul]
 have h:p.xh z=j.h z*p.r z:=rfl
 have c:p.xh y=j.h y*p.r y:=rfl
 unfold xh
 linear_combination -(p.g*p.r z*(j.h z*p.r z).derivative*j.h y*f.msg y)*
   CharTwo.two_eq_zero (R:=K[X])
end
section
private lemma lqX(U V R:K[X]):
 R*(U*V).derivative+(U*R).derivative*V=U*(V*R).derivative:=by
 simp only[derivative_mul]
 linear_combination (U.derivative*V*R)*CharTwo.two_eq_zero (R:=K[X])
private lemma eBC{D H B:K[X]}(a:D∣H)(db:D∣B)(P:K[X]):
 D^2∣(H*B*P).derivative:=by
 obtain⟨h,rfl⟩:=a
 obtain⟨b,rfl⟩:=db
 rw[show D*h*(D*b)*P=D^2*(h*b*P) by ring,derivative_mul,show (D^2).derivative=0 by rw[derivative_pow];simp[CharTwo.two_eq_zero],zero_mul,zero_add]
 exact dvd_mul_right _ _
private lemma l8y{H B M N U V F G Q R S O:K[X]}
 (a:H^2∣M+(H*B*F).derivative)(b:H^2∣N+(H*B*G).derivative)
 (e:B*V*S*M+B*U*R*N+(H*(B*U)*(B*V)*O).derivative=H*Q)
 (D:K[X])(c:D∣H)(db:D∣B):
 B*D^2∣H*(R*Q+(B*U*R).derivative*(B*V)*O):=by
 have f:D^2∣M:=(dvd_add_left (eBC c db F)).mp ((pow_dvd_pow_of_dvd c _).trans a)
 have g:D^2∣N:=(dvd_add_left (eBC c db G)).mp ((pow_dvd_pow_of_dvd c _).trans b)
 have d:H*(R*Q+(B*U*R).derivative*(B*V)*O)=
   B*(R*V*S*M+R*U*R*N)+
   (R*((B*U)*(H*(B*V)*O)).derivative+(B*U*R).derivative*(H*(B*V)*O)):=by
  rw[show (B*U)*(H*(B*V)*O)=H*(B*U)*(B*V)*O by ring]
  linear_combination -R*e
 rw[d,lqX,show H*(B*V)*O*R=H*B*(V*O*R) by ring]
 exact dvd_add (mul_dvd_mul_left _ (dvd_add (dvd_mul_of_dvd_right f _) (dvd_mul_of_dvd_right g _)))
  (mul_dvd_mul (dvd_mul_right _ _) (eBC c db _))
lemma fQT(c:f.atD){z y:K}(a:p.bKh z)(b:p.bKh y)(w:(p.r z).natDegree=(p.r y).natDegree)
 (s:(j.h y).natDegree<=(j.h z).natDegree)
 (B u v:K[X])(e:j.h z=B*u)(k:j.h y=B*v)(l:IsCoprime u (jF*p.q0)):
  p.d z y=0:=by
 by_contra C
 obtain⟨Q,eq,hit⟩:=p.iAl a b
 let V:=p.r z*Q+(p.xh z).derivative*j.h y*p.ofs z y
 let W:=p.g*p.d z y
 have hd:=f.hd
 have hu:=f.hu
 have P:f.H.natDegree+f.abQ=2097152:=by unfold abQ;omega
 have m:=f.cao
 have L:=(p.u7Z c a.good).2.2
 have O:=p.k2l c a.good
 have t:=p.f2t z y
 have J:W.natDegree+f.abQ<=f.aCO+(j.h z).natDegree:=by
  have R:W.natDegree<=_:=natDegree_mul_le.trans (Nat.add_le_add (le_refl p.g.natDegree) (p.dd z y))
  omega
 have E:V.natDegree+f.abQ<=(1048580+f.aCO)+(j.h z).natDegree:=by
  apply Nat.add_le_of_le_sub (by omega)
  apply(natDegree_add_le _ _).trans
  apply max_le
  ·by_cases n:Q=0
   ·simp[n]
   have h:=(natDegree_add_le _ _).trans (max_le_max
    ((natDegree_add_le _ _).trans (max_le_max
     (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=j.h y) (q:=p.r y)) (le_refl a.M.natDegree)))
     (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=j.h z) (q:=p.r z)) (le_refl b.M.natDegree)))))
    ((natDegree_derivative_le (f.H*j.h z*j.h y*p.ofs z y)).trans ((Nat.sub_le _ _).trans
     (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add natDegree_mul_le (le_refl _))) t)))))
   change (p.pair a b).natDegree<=_ at h
   rw[eq,natDegree_mul f.hn n] at h
   have:=a.md
   have:=b.md
   apply natDegree_mul_le.trans
   omega
  ·apply(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
    (Nat.add_le_add ((natDegree_derivative_le (p.xh z)).trans
     ((Nat.sub_le _ _).trans (natDegree_mul_le (p:=j.h z) (q:=p.r z)))) (le_refl _))) t)).trans
   omega
 have o:=pow_dvd_pow_of_dvd hit 2
 rw[add_pow_char _ _ 2,mul_pow W] at o
 have A:B^2∣W:=by
  apply dvd_mul_of_dvd_right
  unfold d xh
  rw[e,k,show B*u*p.r z*(B*v*p.r y)=B^2*(u*p.r z*(v*p.r y)) by ring,
     derivative_mul,RA,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have x:∀D:K[X],D∣f.H->D∣B->B*D^2∣f.H*V:=by
  unfold V xh
  rw[e,k]
  apply l8y (M:=a.M) (N:=b.M) (S:=p.r y)
    (F:=p.g*u*f.msg z) (G:=p.g*v*f.msg y)
  ·have h:=a.hit
   rw[e,show f.H*p.g*(B*u)*f.msg z=f.H*B*(p.g*u*f.msg z) by ring] at h
   exact h
  ·have h:=b.hit
   rw[k,show f.H*p.g*(B*v)*f.msg y=f.H*B*(p.g*v*f.msg y) by ring] at h
   exact h
  ·rw[<-eq,pair,xh,xh,e,k]
 exact p.mnj c a.good V W (mul_ne_zero p.gn C) E J B u e l A x o
end
end
section
variable (u:K->K[X]){A:K[X]}
def aqE(z:K):=u z*p.r z
def smd(z y:K):=(p.aqE u z*p.aqE u y).derivative
def aOA(z y:K):=(p.r z)^2*(p.r y)^2*p.smd u z y
def smw(z y t:K):=u z*p.smd u y t
lemma iYS(z y:K):(p.smd u z y).derivative=0:=ukK _
lemma esL(z y:K):(p.aOA u z y).derivative=0:=by
 simp[aOA,derivative_mul,p.iYS,RA]
lemma hyD(z y:K):(p.smd u z y).natDegree<=(u z).natDegree+(p.r z).natDegree+
  ((u y).natDegree+(p.r y).natDegree):=
 ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans (natDegree_mul_le.trans
  (Nat.add_le_add natDegree_mul_le natDegree_mul_le))
lemma fk2(z y t:K):(p.smw u z y t).natDegree<=(u z).natDegree+
  ((u y).natDegree+(p.r y).natDegree+((u t).natDegree+(p.r t).natDegree)):=
 natDegree_mul_le.trans (Nat.add_le_add (le_refl _) (p.hyD u y t))
lemma gbF{z y:K}(b:j.h z=A*u z)(a:j.h y=A*u y):p.d z y=A^2*p.smd u z y:=by
 unfold d xh
 rw[b,a,show A*u z*p.r z*(A*u y*p.r y)=A^2*(p.aqE u z*p.aqE u y) by unfold aqE;ring,
  derivative_mul,RA,zero_mul,zero_add]
 rfl
lemma gzp{z y:K}(g:p.Tt z)(f:p.Tt y)
 (e:j.h z=A*u z)(c:j.h y=A*u y)(b:IsCoprime (u z) (jF*p.q0))
 (a:IsCoprime (u y) (jF*p.q0)):(p.aOA u z y).natDegree<=633777:=by
 apply natDegree_mul_le.trans
 have d:=(natDegree_mul_le (p:=(p.r z)^2) (q:=(p.r y)^2))
 rw[natDegree_pow,natDegree_pow] at d
 have:=g.rem60 _ _ e b
 have:=f.rem60 _ _ c a
 have:=p.hyD u z y
 omega
def bfF(z y t:K):=p.smw u z y t+p.smw u y t z+p.smw u t z y
def bfG(z y t:K):=x q z*p.smw u z y t+x q y*p.smw u y t z+x q t*p.smw u t z y
def cKL(z y t:K):=(p.r z)^2*(p.r y)^2*(p.r t)^2
lemma iOq(z y t:K):(p.cKL z y t).derivative=0:=by
 simp[cKL,derivative_mul,RA]
lemma hOD(z y t:K):
  p.r₀*p.bfF u z y t+p.r₁*p.bfG u z y t=0:=by
 have r:p.aqE u z*p.smd u y t+p.aqE u y*p.smd u t z+p.aqE u t*p.smd u z y=0:=by
  rw[smd,smd,smd,derivative_mul,derivative_mul,derivative_mul]
  linear_combination (p.aqE u z*p.aqE u y*(p.aqE u t).derivative+
   p.aqE u y*p.aqE u t*(p.aqE u z).derivative+p.aqE u t*p.aqE u z*(p.aqE u y).derivative)*
   CharTwo.two_eq_zero (R:=K[X])
 unfold bfF bfG smw
 unfold aqE Iu.r at r
 linear_combination r
lemma jWo(z y t:K): ∃B:K[X],
  p.bfF u z y t=p.r₁*B/\p.bfG u z y t=p.r₀*B:=by
 obtain⟨u0,v,c⟩:=p.XA
 refine⟨u0*p.bfG u z y t+v*p.bfF u z y t,?_,?_⟩
 ·have h:=p.hOD u z y t
  rw[show p.r₁*(u0*p.bfG u z y t+v*p.bfF u z y t)=
   u0*(p.r₁*p.bfG u z y t)+v*p.r₁*p.bfF u z y t by ring,
   (eq_neg_of_add_eq_zero_right h).trans (CharTwo.neg_eq _)]
  linear_combination -p.bfF u z y t*c
 ·have h:=p.hOD u z y t
  rw[show p.r₀*(u0*p.bfG u z y t+v*p.bfF u z y t)=
   v*(p.r₀*p.bfF u z y t)+u0*p.r₀*p.bfG u z y t by ring,
   (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)]
  linear_combination -p.bfG u z y t*c
lemma iZf(z y t:K){B:K[X]}
  (e:p.bfF u z y t=p.r₁*B)(b:p.bfG u z y t=p.r₀*B):
  f.H∣p.g*(p.smw u z y t*f.msg z+p.smw u y t z*f.msg y+p.smw u t z y*f.msg t)+B*p.L:=by
 convert dvd_mul_of_dvd_right p.hit B using 1
 have h:p.smw u z y t*f.msg z+p.smw u y t z*f.msg y+p.smw u t z y*f.msg t =
   p.bfF u z y t*f.Y0+p.bfG u z y t*f.Y1:=by
  unfold msg bfF bfG x
  ring
 rw[h,e,b]
 ring
lemma iCf(z y t:K)(o:p.Tt z)(m:p.Tt y)(l:p.Tt t)
  (O:j.h z=A*u z)(N:j.h y=A*u y)(M:j.h t=A*u t)
  (C:IsCoprime (u z) (jF*p.q0))(w:IsCoprime (u y) (jF*p.q0))(v:IsCoprime (u t) (jF*p.q0)){B:K[X]}
  (e:p.bfF u z y t=p.r₁*B)(b:p.bfG u z y t=p.r₀*B):
  (p.cKL z y t*(f.H*(A*B)*p.L).derivative).natDegree<2*f.H.natDegree:=by
 have hd:=f.hd
 by_cases n:B=0
 ·rw[n,mul_zero,mul_zero,zero_mul,map_zero,mul_zero,natDegree_zero]
  omega
 let k:=max (max (p.smw u z y t).natDegree (p.smw u y t z).natDegree) (p.smw u t z y).natDegree
 have J:(p.bfF u z y t).natDegree<=k:=
  (natDegree_add_le _ _).trans (max_le_max (natDegree_add_le _ _) (le_refl _))
 have d (a:K)(W:K[X]):(x q a*W).natDegree<=W.natDegree:=by
  apply natDegree_mul_le.trans
  rw[x,natDegree_C,zero_add]
 have P:(p.bfG u z y t).natDegree<=k:=
  (natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans
   (max_le_max (d _ _) (d _ _))) (d _ _))
 have g (a:K)(ha:p.Tt a):(p.r a).natDegree+B.natDegree<=k:=by
  rw[<-natDegree_mul ha.rn n,Iu.r,add_mul,mul_assoc,<-e,<-b]
  exact(natDegree_add_le _ _).trans (max_le P ((d _ _).trans J))
 have s:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add (natDegree_mul_le (p:=(p.r z)^2) (q:=(p.r y)^2))
    (le_refl ((p.r t)^2).natDegree))) ((natDegree_derivative_le (f.H*(A*B)*p.L)).trans
    ((Nat.sub_le _ _).trans (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (le_refl _) natDegree_mul_le)) (le_refl _))))))
 rw[natDegree_pow,natDegree_pow,natDegree_pow] at s
 apply lt_of_le_of_lt s
 have c {a:K}(ha:p.Tt a)(ea:j.h a=A*u a)(ca:IsCoprime (u a) (jF*p.q0)):
    p.L.natDegree+A.natDegree+(u a).natDegree+(p.r a).natDegree+643514<=f.H.natDegree /\
    (u a).natDegree+3*(p.r a).natDegree<=316888:=by
  have n:=j.hn a ha.mem
  rw[ea] at n
  have h:=p.keT ha
  rw[ea,natDegree_mul (left_ne_zero_of_mul n) (right_ne_zero_of_mul n)] at h
  have:=ha.rem60 _ _ ea ca
  omega
 have:=c o O C
 have:=c m N w
 have:=c l M v
 have:=p.fk2 u z y t
 have:=p.fk2 u y t z
 have:=p.fk2 u t z y
 have G:=g z o
 have E:=g y m
 have D:=g t l
 unfold k at G E D
 omega
lemma jdk(r:f.abH)(N:∀c∈S,(r.M1 c).natDegree+(1048580-f.aCO)<=2*f.H.natDegree)(z y t:K)(q:p.Tt z)(o:p.Tt y)(l:p.Tt t)
  (x:j.h z=A*u z)(w:j.h y=A*u y)(s:j.h t=A*u t)
  (E:IsCoprime (u z) (jF*p.q0))(D:IsCoprime (u y) (jF*p.q0))(C:IsCoprime (u t) (jF*p.q0)){B:K[X]}
  (e:p.bfF u z y t=p.r₁*B)(b:p.bfG u z y t=p.r₀*B):
  p.aOA u y t*r.M1 z+p.aOA u t z*r.M1 y+p.aOA u z y*r.M1 t+
  p.cKL z y t*(f.H*(A*B)*p.L).derivative=0:=by
 let R:=p.cKL z y t
 let m:=p.smw u z y t*f.msg z+p.smw u y t z*f.msg y+p.smw u t z y*f.msg t
 have v:=hsq (f:=f) _ (A*R) (p.iZf u z y t e b)
 have M:f.H*(A*R)*(p.g*m+B*p.L)=p.aOA u y t*(f.H*f.b z*f.msg z)+
   p.aOA u t z*(f.H*f.b y*f.msg y)+p.aOA u z y*(f.H*f.b t*f.msg t)+R*(f.H*(A*B)*p.L):=by
  rw[p.br z q.mem,p.br y o.mem,p.br t l.mem,x,w,s]
  unfold aOA R m smw cKL
  ring
 change f.H^2∣(f.H*(A*R)*(p.g*m+B*p.L)).derivative at v
 have O:R.derivative=0:=p.iOq _ _ _
 rw[M,derivative_add,derivative_add,derivative_add,
   derivative_mul (f:=p.aOA u y t),derivative_mul (f:=p.aOA u t z),derivative_mul (f:=p.aOA u z y),
   p.esL,p.esL,p.esL,derivative_mul (f:=R),O] at v
 simp only[zero_mul,zero_add] at v
 have d:=dvd_add (dvd_add (dvd_mul_of_dvd_right (r.m1 z q.mem) (p.aOA u y t))
   (dvd_mul_of_dvd_right (r.m1 y o.mem) (p.aOA u t z)))
   (dvd_mul_of_dvd_right (r.m1 t l.mem) (p.aOA u z y))
 have J:f.H^2∣p.aOA u y t*r.M1 z+p.aOA u t z*r.M1 y+p.aOA u z y*r.M1 t+
    R*(f.H*(A*B)*p.L).derivative:=by
  convert dvd_sub v d using 1
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  linear_combination -(p.aOA u y t*(f.H*f.b z*f.msg z).derivative+
   p.aOA u t z*(f.H*f.b y*f.msg y).derivative+
   p.aOA u z y*(f.H*f.b t*f.msg t).derivative)*CharTwo.two_eq_zero (R:=K[X])
 by_contra n
 have G:=natDegree_le_of_dvd J n
 rw[natDegree_pow] at G
 have hd:=f.hd
 have k {a b c:K}(ha:p.Tt a)(hb:p.Tt b)(hc:p.Tt c)
   (ea:j.h a=A*u a)(eb:j.h b=A*u b)(ca:IsCoprime (u a) (jF*p.q0))
   (cb:IsCoprime (u b) (jF*p.q0)):
   (p.aOA u a b*r.M1 c).natDegree<2*f.H.natDegree:=by
  apply lt_of_le_of_lt natDegree_mul_le
  have:=p.gzp u ha hb ea eb ca cb
  have:=N c hc.mem
  have:=f.cao
  omega
 have h (u v:K[X])(hu:u.natDegree<2*f.H.natDegree)(hv:v.natDegree<2*f.H.natDegree):
   (u+v).natDegree<2*f.H.natDegree:=lt_of_le_of_lt (natDegree_add_le u v) (max_lt hu hv)
 exact(not_lt_of_ge G) (h _ _ (h _ _ (h _ _ (k o l q w s D C) (k l q o s x C E))
   (k q o l x w E D)) (p.iCf u z y t q o l x w s E D C e b))
lemma iZe(r:f.abH)(w:∀c∈S,(r.M1 c).natDegree+(1048580-f.aCO)<=2*f.H.natDegree)(z y t:K)(v:p.Tt z)(s:p.Tt y)(q:p.Tt t)
  (o:j.h z=A*u z)(n:j.h y=A*u y)(m:j.h t=A*u t)
  (l:IsCoprime (u z) (jF*p.q0))(k:IsCoprime (u y) (jF*p.q0))(g:IsCoprime (u t) (jF*p.q0))
  (a:IsCoprime (p.r z) (p.aOA u y t)):(p.r z)^2∣r.M1 z:=by
 obtain⟨B,e,b⟩:=p.jWo u z y t
 have d:=p.jdk u r w z y t v s q o n m l k g e b
 rw[add_assoc,add_assoc] at d
 apply a.pow_left.dvd_of_dvd_mul_left
 rw[(eq_neg_of_add_eq_zero_left d).trans (CharTwo.neg_eq _)]
 exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _))
end
section
lemma mmr(k:q=1\/q=2)(U:Finset K):
  ∃V⊆U,U.card<=V.card+1/\∀ z∈V,∀ y∈V,(p.r z).natDegree=(p.r y).natDegree:=by
 rcases U.eq_empty_or_nonempty with h|h
 ·exact⟨U,Finset.Subset.rfl,by omega,by simp[h]⟩
 obtain⟨v,hv,m⟩:=Finset.exists_min_image U (fun z=>(p.r z).natDegree) h
 refine⟨U.erase v,Finset.erase_subset _ _,?_,?_⟩
 ·rw[Finset.card_erase_of_mem hv];omega
 have a (z:K)(c:z∈U.erase v)(y:K):(p.r y).natDegree<=(p.r z).natDegree:=by
  obtain⟨n,w⟩:=Finset.mem_erase.mp c
  have b:IsUnit (x q z-x q v):=by
   have e:(x q z-x q v)^2=Mt q z-Mt q v:=by
    rw[sub_eq_add_neg,CharTwo.neg_eq,sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2]
    rfl
   have u:=uoh k n
   rw[<-e,sq] at u
   exact isUnit_of_mul_isUnit_left u
  have d:p.r₁.natDegree<=(p.r z).natDegree:=by
   have j:p.r z-p.r v=(x q z-x q v)*p.r₁:=by unfold Iu.r;ring
   by_cases f:p.r₁=0
   ·simp[f]
   have g:=natDegree_sub_le (p.r z) (p.r v)
   rw[j,natDegree_mul b.ne_zero f] at g
   have:=m z w
   omega
  rw[show p.r y=p.r z+(x q y-x q z)*p.r₁ by unfold Iu.r;ring]
  apply(natDegree_add_le _ _).trans
  apply max_le (le_refl _)
  apply natDegree_mul_le.trans
  rwa [x,x,<-map_sub,natDegree_C,zero_add]
 exact fun z c y l=>le_antisymm (a y l z) (a z c y)
end
section
structure aG6 (z y:K) where
 B:K[X]
 u:K->K[X]
 bn:B≠0
 ez:j.h z=B*u z
 ey:j.h y=B*u y
 rz:(u z).natDegree+2*(p.r z).natDegree<=211259
 ry:(u y).natDegree+2*(p.r y).natDegree<=211259
 nz:100*(u z).natDegree<=8470000+72*f.abQ
 ny:100*(u y).natDegree<=8470000+72*f.abQ
 XA:IsCoprime (p.r z) B
 dz:((u z).natDegree+2*(p.r z).natDegree<=(denominator (f.a z)).natDegree+5880/\1000000*((u z).natDegree+2*(p.r z).natDegree)<=167105000000+149484*(denominator (f.a z)).natDegree)
structure dxv where
 U:Finset K
 size:52000000<=U.card
 Di:S.card<=U.card+500000000
 good: ∀z∈U,p.Tt z
 abl: ∀z∈U,∀y∈U,(p.r z).natDegree=(p.r y).natDegree
 flat: ∀z∈U,∀y∈U,p.d z y=0
 strip:∀z∈U,∀y∈U,Nonempty (p.aG6 z y)
lemma izd(u:f.atD)(F:TD.ueG S 84 f.a)(L:q=1\/q=2)(sz:1000000000<=S.card):
  Nonempty p.dxv:=by
 obtain⟨U,szU,good⟩:=p.iGa u L (by omega)
 obtain⟨V₀,sub₀,szV₀,same₀⟩:=p.mmr L U
 have qd:p.q0.natDegree<=_:=((natDegree_derivative_le (j.A*f.H*p.g)).trans (Nat.sub_le _ _)).trans
   (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add j.ad f.hu)) p.gd))
 have v:=(natDegree_mul_le (p:=jF) (q:=p.q0)).trans (Nat.add_le_add UZ.le qd)
 obtain⟨V₁,sub₁,szV₁,B,m,bn,all⟩:=mmp j F _ (mul_ne_zero aat p.qn) V₀
  (fun z o=>(good z (sub₀ o)).mem) (by omega)
 obtain⟨b,hb⟩:=Finset.card_pos.mp (show 0<V₁.card by omega)
 have bd:=(natDegree_le_of_dvd (show B∣j.h b from ⟨_,(all _ hb).1⟩)
   (j.hn b (good _ (sub₀ (sub₁ hb))).mem)).trans (good _ (sub₀ (sub₁ hb))).hw
 obtain⟨V,sub₂,szV,cb⟩:=p.clean L V₁ _ bn
 have l:=sub₂.trans sub₁
 have k:=fun z (o:z∈V)=>all z (sub₂ o)
 have O:=l.trans sub₀
 have G:∀ z∈V,∀ y∈V,(p.r z).natDegree=(p.r y).natDegree:=
   fun _ o _ x=>same₀ _ (l o) _ (l x)
 have g: ∀ z∈V,p.Tt z:=fun z o=>good z (O o)
 have C (z:K)(o:z∈V)(y:K)(x:y∈V):Nonempty (p.aG6 z y):=
  ⟨B,m,bn,(k z o).1,(k y x).1,
   (g z o).rem60 _ _ (k z o).1 (k z o).2,
   (g y x).rem60 _ _ (k y x).1 (k y x).2,
   (p.gyH u (g z o) B _ (k z o).1 (k z o).2).2,
   (p.gyH u (g y x) B _ (k y x).1 (k y x).2).2,cb z o,
   (g z o).remDen _ _ (k z o).1 (k z o).2⟩
 by_cases E: ∀z∈V,∀y∈V,p.d z y=0
 ·exact⟨V,by omega,by omega,g,G,E,C⟩
 push Not at E
 obtain⟨y,x,t,ht,n⟩:=E
 obtain⟨ey,cy⟩:=k y x
 obtain⟨et,ct⟩:=k t ht
 rw[p.gbF m ey et] at n
 have e:p.aOA m y t≠0:=mul_ne_zero (mul_ne_zero
   (pow_ne_zero _ (g _ x).rn) (pow_ne_zero _ (g _ ht).rn)) (right_ne_zero_of_mul n)
 obtain⟨W,l,szW,cp⟩:=p.clean L V _ e
 have:=p.gzp m (g _ x) (g _ ht) ey et cy ct
 refine⟨W,by omega,by omega,fun z o=>g z (l o),
  fun z o w hw=>G z (l o) w (l hw),?_,fun z o w hw=>C z (l o) w (l hw)⟩
 have⟨_,_,rich,rt⟩:=u
 have T (c:K)(hc:c∈S):(rich.M1 c).natDegree+(1048580-f.aCO)<=2*f.H.natDegree:=by
  obtain⟨_,D,s,_,_,_,h,v,_,_,m,_⟩:=rt c hc
  have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
   rw[h,ada,uk0]
   have:=D.asJ
   unfold N at *
   omega
  rw[m]
  have i:=D.ulA 1
  have P:=v.2.1
  have Q:=v.1
  have M:=f.dxk (D:=D) (by unfold abQ;omega)
   v.2.2.2.2.2.2.1 v.2.1 v.2.2.2.2.2.2.2 v.2.2.1.2
  unfold abQ at M
  unfold cost at P Q M
  norm_num[Mi,ujX,wY] at i P Q M ⊢
  omega
 have J (z:K)(o:z∈W):Nonempty (p.bKh z):=
  p.keep rich T z (g _ (l o)) (p.iZe m rich T z y t (g _ (l o)) (g _ x) (g _ ht)
    (k _ (l o)).1 ey et (k _ (l o)).2 cy ct (cp _ o))
 intro z o w hw
 obtain⟨a⟩:=J z o
 obtain⟨b⟩:=J w hw
 have R:=G _ (l o) _ (l hw)
 rcases le_total (j.h w).natDegree (j.h z).natDegree with le|le
 ·exact p.fQT u a b R le B (m z) (m w) (k _ (l o)).1 (k _ (l hw)).1
   (k _ (l o)).2
 rw[d,mul_comm]
 exact p.fQT u b a R.symm le B (m w) (m z) (k _ (l hw)).1 (k _ (l o)).1
   (k _ (l hw)).2
end
section
open DF
section
structure NO where
 t:K[X]
 V:K[X]
 tn:t≠0
 XA:IsCoprime t V
 gv:p.g*V=p.L*t
 tp:t^2*j.P=p.g*V^2
 at4:t^4∣j.A
lemma reduced:Nonempty p.NO:=by
 obtain⟨u,t,V,un,XA,hg,hl⟩:=TD.bcR (B:=p.L) (Or.inl p.gn)
 have c:t≠0:=right_ne_zero_of_mul (hg ▸ p.gn:u*t≠0)
 have a:p.g*V=p.L*t:=by rw[hg,hl];ring
 have b:t^2*j.P=p.g*V^2:=by
  apply mul_left_cancel₀ p.gn
  rw[show p.g*(t^2*j.P)=p.g*j.P*t^2 by ring,p.lp,<-mul_pow,<-a,mul_pow]
  ring
 refine⟨t,V,c,XA,a,b,?_⟩
 apply(show IsCoprime (t^4) (V^4) from XA.pow).dvd_of_dvd_mul_right
 apply(mul_dvd_mul_iff_left (pow_ne_zero 2 p.gn)).mp
 have h:=j.polar
 rw[p.e0,p.e1] at h
 refine⟨-(p.r₁^4*j.C₀+p.r₀^4*j.C₁+f.H*p.r₀^2*p.r₁^2*j.P),?_⟩
 have e:=congrArg (fun x:K[X]=>x^2) b
 change (t^2*j.P)^2=(p.g*V^2)^2 at e
 linear_combination t^4*h-j.A*e
lemma cNZ{F:Type*} [Field F]{a b:F[X]}(x:b∣a)(y:b∣a.derivative):
 b∣akY a:=EuclideanDomain.dvd_gcd x y
lemma erY{F:Type*} [Field F](a:F[X]):akY a∣a:=
 EuclideanDomain.gcd_dvd_left _ _
def pi(z:K):=akY (f.a z)
lemma hC6(a:f.axo){z:K}(b:p.Tt z):
  (pi (f:=f) z).natDegree+f.abQ<=122083 /\
  2*(j.h z).natDegree+2*(p.r z).natDegree+3*(pi (f:=f) z).natDegree<=723847:=by
 have:=unP _ (f.an z b.mem)
 have:=a z b.mem
 apply b.fund53<;>unfold pi<;>omega
lemma iHk(a:f.axo){z:K}(b:p.Tt z):(pi (f:=f) z).natDegree<=122083:=by
 have:=(p.hC6 a b).1
 omega
lemma b0s(a:f.axo){z:K}(b:p.Tt z):(pi (f:=f) z).natDegree+f.abQ<=122083:=
 (p.hC6 a b).1
lemma uvx:f.H.natDegree+f.abQ=2097152:=by
 have:=f.hu
 unfold abQ
 omega
namespace NO
variable {p}(v:p.NO)
def u(z y:K):=(x q z+x q y)*v.V
lemma gu(z y:K):p.g*v.u z y=v.t*p.ofs z y:=by
 unfold u ofs
 rw[mul_left_comm,v.gv]
 ring
lemma td4{z:K}(c:p.Tt z):4*v.t.natDegree<=(pi (f:=f) z).natDegree:=by
 have a:v.t^4∣f.a z:=by rw[j.ea _ c.mem];exact dvd_mul_of_dvd_right v.at4 _
 have b:v.t^4∣(f.a z).derivative:=by
  obtain⟨q0,eq⟩:=a
  rw[eq,derivative_mul,ufG,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have n:pi (f:=f) z≠0:=by
  intro h
  have d:pi (f:=f) z∣f.a z:=erY _
  rw[h] at d
  exact f.an z c.mem (zero_dvd_iff.mp d)
 have d:=natDegree_le_of_dvd (cNZ a b) n
 rw[natDegree_pow] at d
 exact d
lemma td(c:f.axo){z:K}(e:p.Tt z):v.t.natDegree<=30520:=by
 have a:v.t^4∣f.a z:=by rw[j.ea _ e.mem];exact dvd_mul_of_dvd_right v.at4 _
 have b:v.t^4∣(f.a z).derivative:=by
  obtain⟨q0,eq⟩:=a
  rw[eq,derivative_mul,ufG,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have n:pi (f:=f) z≠0:=by
  intro h
  have d:pi (f:=f) z∣f.a z:=erY _
  rw[h] at d
  exact f.an z e.mem (zero_dvd_iff.mp d)
 have d:=(natDegree_le_of_dvd (cNZ a b) n).trans
  (p.iHk c e)
 rw[natDegree_pow] at d
 omega
lemma gaz(z y:K):
  p.g^2*p.r y^4*j.Pz z+p.g^2*p.r z^4*j.Pz y+
   j.A*j.P^2*(x q z+x q y)^4+
   f.H*p.g^2*p.r z^2*p.r y^2*j.P*(x q z+x q y)^2=0:=by
 have h:=p.cr z
 have e:j.Pz y=j.Pz z+(x q z+x q y)^2*f.H*j.P+(x q z+x q y)^4*j.C₁:=by
  unfold Pz x Mt
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  linear_combination -(C (z^q)^2*f.H*j.P+C (z^q)^4*j.C₁)*CharTwo.two_eq_zero (R:=K[X])
 have d:p.r y=p.r z+(x q z+x q y)*p.r₁:=by
  unfold Iu.r
  linear_combination -(x q z*p.r₁)*CharTwo.two_eq_zero (R:=K[X])
 rw[e,d,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,
   add_pow_char (p.r z) _ 2]
 linear_combination (x q z+x q y)^4*h+
  p.g^2*p.r z^4*(j.Pz z+f.H*j.P*(x q z+x q y)^2)*CharTwo.two_eq_zero (R:=K[X])
lemma Bk(z y:K):
  p.r y^4*v.t^4*j.Pz z+p.r z^4*v.t^4*j.Pz y+
   j.A*(v.u z y)^4+f.H*p.g*p.r z^2*p.r y^2*v.t^2*(v.u z y)^2=0:=by
 apply mul_left_cancel₀ (pow_ne_zero 2 p.gn)
 have e:=congrArg (fun x:K[X]=>x^2) v.tp
 change (v.t^2*j.P)^2=(p.g*v.V^2)^2 at e
 unfold u
 linear_combination v.t^4*gaz (p:=p) z y-j.A*(x q z+x q y)^4*e -
  f.H*p.g^2*p.r z^2*p.r y^2*v.t^2*(x q z+x q y)^2*v.tp
end NO
end
namespace NO
variable {p}(v:p.NO)
def eta(z y:K):=v.t*(p.r y*f.msg z+p.r z*f.msg y)+v.u z y
lemma kkF(z y:K):f.H^2∣p.g*v.eta z y^2:=by
 have e:p.r y*f.msg z+p.r z*f.msg y =
   (x q z+x q y)*(p.r₁*f.Y0+p.r₀*f.Y1):=by
  unfold Iu.r msg x
  linear_combination (p.r₀*f.Y0+C (z^q)*C (y^q)*p.r₁*f.Y1)*
    CharTwo.two_eq_zero (R:=K[X])
 convert dvd_mul_of_dvd_right j.j2 (v.t^2*(x q z+x q y)^2) using 1
 rw[eta,e,add_pow_char _ _ 2,mul_pow,mul_pow,add_pow_char (p.r₁*f.Y0) _ 2,p.e0,p.e1,u]
 linear_combination -(x q z+x q y)^2*v.tp
lemma kkG(z y:K):f.H^3∣j.A*v.eta z y^4:=by
 have u:=j.bGr z
 have w:=j.bGr y
 rw[p.r2] at u w
 have a:=dvd_add (dvd_mul_of_dvd_right u (p.r y^4*v.t^4))
   (dvd_mul_of_dvd_right w (p.r z^4*v.t^4))
 have b:=mul_dvd_mul_left f.H (v.kkF z y)
 rw[<-pow_succ' _ 2] at b
 convert dvd_sub (dvd_add a (dvd_mul_of_dvd_right b (p.r z^2*p.r y^2*v.t^2)))
   (show f.H^3∣0 from dvd_zero _) using 1
 rw[sub_zero,eta,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,mul_pow,
   add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2,mul_pow (v.t) _ 2,
   add_pow_char _ _ 2]
 linear_combination -v.Bk z y+j.A*(v.u z y)^4*CharTwo.two_eq_zero (R:=K[X])-
  f.H*p.g*p.r z^2*p.r y^2*v.t^4*((p.r y*f.msg z)^2+(p.r z*f.msg y)^2)*
  CharTwo.two_eq_zero (R:=K[X])
end NO
end
section
def form(z:K)(P Q:K[X]):=
 j.A*P^4+f.H*p.g*(p.r z)^2*P^2*Q^2+j.Pz z*Q^4
def con(w:f.abH)(z:K)(P Q:K[X]):=
 Q^6*w.M0 z+Q^4*w.M1 z*P^2+Q^2*w.M2 z*P^4+(j.h z*Q*P*p.form z P Q).derivative
lemma b01(w:f.abH)(z:K)(P Q l:K[X]):
  p.con w z (l*P) (l*Q)=l^6*p.con w z P Q:=by
 have e:(l^6).derivative=0:=by rw[show (6:ℕ)=3*2 from rfl,pow_mul,RA]
 rw[con,con,show p.form z (l*P) (l*Q)=l^4*p.form z P Q by unfold form;ring,
  show j.h z*(l*Q)*(l*P)*(l^4*p.form z P Q)=l^6*(j.h z*Q*P*p.form z P Q) by ring,
  derivative_mul (f:=l^6),e,zero_mul,zero_add]
 ring
lemma f1H(w:f.abH)(z:K)(k:z∈S)(P Q:K[X])
  (m:f.H∣P+Q*f.msg z):f.H^4∣p.con w z P Q:=by
 let a:=Q*f.a z
 let b:=Q^3*(f.H*f.b z)
 let c:=Q^5*f.c z
 have e:a*(Q*f.msg z)^4+b*(Q*f.msg z)^2+c =
   Q^5*(f.c z+f.a z*(f.Y0+C (z^q)*f.Y1)^4+f.H*f.b z*(f.Y0+C (z^q)*f.Y1)^2):=by
  unfold a b c msg
  ring
 have o:f.H^3∣a*(Q*f.msg z)^4+b*(Q*f.msg z)^2+c:=by
  rw[e];exact dvd_mul_of_dvd_right (f.fit z k) _
 have n:f.H∣b:=dvd_mul_of_dvd_right (dvd_mul_right _ _) _
 have g:f.H^2∣Q^4*w.M1 z+(b*(Q*f.msg z)).derivative:=by
  rw[show b*(Q*f.msg z)=Q^4*(f.H*f.b z*f.msg z) by unfold b;ring,derivative_mul,
    ufG,zero_mul,zero_add,<-mul_add]
  exact dvd_mul_of_dvd_right (w.m1 z k) _
 have l:f.H^4∣Q^6*w.M0 z+Q^4*w.M1 z*(Q*f.msg z)^2+Q^2*w.M2 z*(Q*f.msg z)^4+
   ((a*(Q*f.msg z)^4+b*(Q*f.msg z)^2+c)*(Q*f.msg z)).derivative:=by
  have d:(Q^6).derivative=0:=by rw[show (6:ℕ)=3*2 from rfl,pow_mul,RA]
  rw[show (a*(Q*f.msg z)^4+b*(Q*f.msg z)^2+c)*(Q*f.msg z)=
   Q^6*((f.a z*(f.msg z)^4+f.H*f.b z*(f.msg z)^2+f.c z)*f.msg z)
   by unfold a b c;ring,derivative_mul (f:=Q^6),d,zero_mul,zero_add]
  convert dvd_mul_of_dvd_right (w.m0 z k) (Q^6) using 1
  ring
 have h:=(aNt (x:=f.H) (Yp:=P) (y:=Q*f.msg z) (a:=a) (b:=b) (c:=c) (p0:=Q^6*w.M0 z) (p1:=Q^4*w.M1 z) (p2:=Q^2*w.M2 z) (by rw[sub_eq_add_neg,CharTwo.neg_eq];exact m)
  o n g l).2.2
 rw[con,show j.h z*Q*P*p.form z P Q=(a*P^4+b*P^2+c)*P by
  unfold a b c form
  rw[j.ea _ k,p.br z k,show f.c z=j.h z*j.Pz z from j.ec z k]
  ring]
 exact h
open DF
namespace NO
variable {p}(v:p.NO)
lemma cQG(z y:K)(P Q:K[X]):
  p.form y (p.r y*v.t*P+v.u z y*Q) (p.r z*v.t*Q)=(p.r y)^4*v.t^4*p.form z P Q:=by
 unfold form
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
 linear_combination Q^4*v.Bk z y-
  (p.r y)^4*v.t^4*j.Pz z*Q^4*CharTwo.two_eq_zero (R:=K[X])
end NO
end
section
def cG(w:f.abH)(z y:K):=
 (j.h z)^2*(p.r z)^4*w.M1 y+p.xh z*p.xh y*(p.r y)^2*w.M1 z+
 (j.h z)^2*(p.r z)^2*(p.r y)^2*(f.H*j.h y*p.r z*p.ofs z y).derivative
def dGY(w:f.abH)(z y:K)(s:p.aG6 z y):=
 (s.u z)^2*(p.r z)^4*w.M1 y+p.aqE s.u z*p.aqE s.u y*(p.r y)^2*w.M1 z+
 (s.u z)^2*(p.r z)^2*(p.r y)^2*(f.H*j.h y*p.r z*p.ofs z y).derivative
lemma i49(w:f.abH)(z y:K)(s:p.aG6 z y)(d:p.Tt z)(c:p.Tt y)
  (a:p.smd s.u z y=0):f.H^2∣p.dGY w z y s:=by
 let m:=(s.u z)^2*(p.r z)^4
 let n:=p.aqE s.u z*p.aqE s.u y*(p.r y)^2
 let u:=(s.u z)^2*(p.r z)^2*(p.r y)^2
 have k:m.derivative=0:=by simp[m,derivative_mul,RA,ufG]
 have l:n.derivative=0:=by
  unfold n
  rw[derivative_mul,show (p.aqE s.u z*p.aqE s.u y).derivative=0 from a,RA]
  ring
 have o:u.derivative=0:=by simp[u,derivative_mul,RA]
 have v:=hsq (f:=f) _ (u*j.h y*p.r z) (p.eyK z y)
 have e:f.H*(u*j.h y*p.r z)*(p.g*(p.r y*f.msg z+p.r z*f.msg y)+p.ofs z y)=
   m*(f.H*f.b y*f.msg y)+n*(f.H*f.b z*f.msg z)+u*(f.H*j.h y*p.r z*p.ofs z y):=by
  rw[p.br z d.mem,p.br y c.mem]
  rw[s.ez,s.ey]
  unfold m n u aqE
  ring
 rw[e,derivative_add,derivative_add,derivative_mul (f:=m),derivative_mul (f:=n),
  derivative_mul (f:=u),k,l,o] at v
 simp only[zero_mul,zero_add] at v
 change f.H^2∣m*w.M1 y+n*w.M1 z+u*(f.H*j.h y*p.r z*p.ofs z y).derivative
 convert dvd_sub v (dvd_add (dvd_mul_of_dvd_right (w.m1 y c.mem) m)
   (dvd_mul_of_dvd_right (w.m1 z d.mem) n)) using 1
 linear_combination (m*w.M1 y+n*w.M1 z)*CharTwo.two_eq_zero (R:=K[X])
lemma aG6.flat{p:j.Iu}{z y:K}(s:p.aG6 z y)(flat:p.d z y=0):p.smd s.u z y=0:=by
 rw[p.gbF s.u s.ez s.ey] at flat
 exact(mul_eq_zero.mp flat).resolve_left (pow_ne_zero _ s.bn)
lemma iL8(w:f.abH)(z y:K)(s:p.aG6 z y)(e:p.Tt z)(c:p.Tt y)
  (g:(p.r z).natDegree=(p.r y).natDegree)(flat:p.d z y=0):p.dGY w z y s=0:=by
 by_contra n
 have d:=natDegree_le_of_dvd (p.i49 w z y s e c (s.flat flat)) n
 rw[natDegree_pow] at d
 have a:=s.rz
 have b:=s.ry
 have l:((s.u z)^2*(p.r z)^4*w.M1 y).natDegree<=1853689+f.H.natDegree:=by
  apply(natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le (show (w.M1 y).natDegree<=1431169+f.H.natDegree by have:=(w.tight54 y c.mem).2.1;omega))).trans
  rw[natDegree_pow,natDegree_pow]
  omega
 have m:(p.aqE s.u z*p.aqE s.u y*(p.r y)^2*w.M1 z).natDegree<=1853689+f.H.natDegree:=by
  apply(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add
     (natDegree_mul_le (p:=s.u z) (q:=p.r z)) (natDegree_mul_le (p:=s.u y) (q:=p.r y)))) (le_refl _)))
    (show (w.M1 z).natDegree<=1431169+f.H.natDegree by have:=(w.tight54 z e.mem).2.1;omega))).trans
  rw[natDegree_pow]
  omega
 have t:(f.H*j.h y*p.r z*p.ofs z y).natDegree<=1431171+f.H.natDegree:=by
  have k:(f.H*j.h y*p.r z*p.ofs z y).natDegree<=_:=
   natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
    (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (le_refl _) (le_refl _)))
     (le_refl _))) (p.f2t z y))
  have:=p.Ld c
  omega
 have o:((s.u z)^2*(p.r z)^2*(p.r y)^2*(f.H*j.h y*p.r z*p.ofs z y).derivative).natDegree<=1853689+f.H.natDegree:=by
  apply(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add natDegree_mul_le (le_refl _))) ((natDegree_derivative_le _).trans
   (Nat.sub_le _ _)))).trans
  rw[natDegree_pow,natDegree_pow,natDegree_pow]
  omega
 have x:(p.dGY w z y s).natDegree<=1853689+f.H.natDegree:=
  (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le l m)) o)
 have:=f.hd
 omega
lemma glf(w:f.abH)(z y:K)(s:p.aG6 z y)(g:p.Tt z)(c:p.Tt y)
  (b:(p.r z).natDegree=(p.r y).natDegree)(a:p.d z y=0):p.cG w z y=0:=by
 have e:=p.iL8 w z y s g c b a
 unfold cG xh
 rw[s.ez,s.ey]
 unfold dGY aqE at e
 rw[s.ey] at e
 linear_combination s.B^2*e
end
section
open DF
namespace NO
variable {p}(v:p.NO)
section
def pc(z y:K):=j.h y*p.r z*v.t*v.u z y
def cE(w:f.abH)(z y:K):=
 p.xh z^2*v.t^2*w.M2 y+p.xh z*p.xh y*v.t^2*w.M2 z+
  j.h z^2*(v.pc z y*j.A).derivative
def cD(w:f.abH)(z y:K):=v.t^4*p.r y^4*v.cE w z y
def cA(w:f.abH)(z y:K):=
 j.h z^2*p.r z^6*v.t^6*w.M0 y+p.xh z*p.xh y*p.r y^4*v.t^6*w.M0 z+
 j.h z^2*p.r z^4*v.t^4*v.u z y^2*w.M1 y+
 j.h z^2*p.r z^2*v.t^2*v.u z y^4*w.M2 y+
 j.h z^2*p.r y^4*v.t^4*(v.pc z y*j.Pz z).derivative
def nE(w:f.abH)(z y:K)(s:p.aG6 z y):=
 p.aqE s.u z^2*v.t^2*w.M2 y+p.aqE s.u z*p.aqE s.u y*v.t^2*w.M2 z+
  s.u z^2*(v.pc z y*j.A).derivative
def nD(w:f.abH)(z y:K)(s:p.aG6 z y):=v.t^4*p.r y^4*v.nE w z y s
def nA(w:f.abH)(z y:K)(s:p.aG6 z y):=
 s.u z^2*p.r z^6*v.t^6*w.M0 y+p.aqE s.u z*p.aqE s.u y*p.r y^4*v.t^6*w.M0 z+
 s.u z^2*p.r z^4*v.t^4*v.u z y^2*w.M1 y+
 s.u z^2*p.r z^2*v.t^2*v.u z y^4*w.M2 y+
 s.u z^2*p.r y^4*v.t^4*(v.pc z y*j.Pz z).derivative
lemma eC5(w:f.abH)(z y:K)(s:p.aG6 z y):
 v.cA w z y=s.B^2*v.nA w z y s:=by
 unfold cA nA xh aqE
 rw[s.ez,s.ey]
 ring
lemma dH1(w:f.abH)(z y:K)(s:p.aG6 z y):
 v.cE w z y=s.B^2*v.nE w z y s:=by
 unfold cE nE xh aqE
 rw[s.ez,s.ey]
 ring
lemma jb9(w:f.abH)(z y:K)(s:p.aG6 z y):
 v.cD w z y=s.B^2*v.nD w z y s:=by
 rw[cD,nD,v.dH1 w _ _ s,mul_left_comm]
lemma aj2(x:K[X]):(x^6).derivative=0:=by
 rw[show (6:ℕ)=3*2 from rfl,pow_mul,RA]
lemma jmr(w:f.abH)(z y:K)(c:p.Tt z)(b:p.Tt y)
  (a:p.d z y=0):(v.cA w z y).derivative=0:=by
 change (p.xh z*p.xh y).derivative=0 at a
 simp only[cA,derivative_add,derivative_mul,ukK,RA,
  ufG,aj2,w.flat0 y b.mem,w.flat0 z c.mem,w.flat1 y b.mem,
  w.flat2 y b.mem,zero_mul,mul_zero,zero_add,add_zero]
 rw[derivative_mul] at a
 rw[a]
 linear_combination p.r y^4*v.t^4*j.h z^2*(v.pc z y).derivative*(j.Pz z).derivative*CharTwo.two_eq_zero (R:=K[X])
lemma jms(w:f.abH)(z y:K)(c:p.Tt z)(b:p.Tt y)
  (a:p.d z y=0):(v.cE w z y).derivative=0:=by
 change (p.xh z*p.xh y).derivative=0 at a
 simp only[cE,derivative_add,derivative_mul,ukK,RA,
  w.flat2 y b.mem,w.flat2 z c.mem,zero_mul,mul_zero,zero_add,add_zero]
 rw[derivative_mul] at a
 rw[a]
 linear_combination j.h z^2*(v.pc z y).derivative*j.A.derivative*CharTwo.two_eq_zero (R:=K[X])
lemma lvi(z y:K)(a:p.d z y=0)(P Q:K[X]):
  j.h z^2*(j.h y*(p.r z*v.t*Q)*(p.r y*v.t*P+v.u z y*Q)*
   p.form y (p.r y*v.t*P+v.u z y*Q) (p.r z*v.t*Q)).derivative=
  p.xh z*p.xh y*p.r y^4*v.t^6*(j.h z*Q*P*p.form z P Q).derivative+
   j.h z^2*p.r y^4*v.t^4*Q^2*(v.pc z y*p.form z P Q).derivative:=by
 let m:=p.xh z*p.xh y*p.r y^4*v.t^6
 let n:=j.h z^2*p.r y^4*v.t^4*Q^2
 have c:m.derivative=0:=by
  rw[show m=(p.xh z*p.xh y)*p.r y^4*v.t^6 from rfl,
   derivative_mul,derivative_mul,show (p.xh z*p.xh y).derivative=0 from a,
   ufG,aj2]
  ring
 have g:n.derivative=0:=by simp[n,derivative_mul,ufG,RA]
 rw[v.cQG]
 let b:=j.h y*(p.r z*v.t*Q)*(p.r y*v.t*P+v.u z y*Q)*(p.r y^4*v.t^4*p.form z P Q)
 have e:j.h z^2*b=m*(j.h z*Q*P*p.form z P Q)+n*(v.pc z y*p.form z P Q):=by
  unfold b m n pc xh
  ring
 have d:=congrArg derivative e
 rw[derivative_mul (f:=j.h z^2),RA,derivative_add,derivative_mul (f:=m),
   derivative_mul (f:=n),c,g,zero_mul,zero_add,zero_mul,zero_add,zero_mul,zero_add] at d
 exact d
end
section
lemma iXM(z y:K)(P Q:K[X]):
  (v.pc z y*p.form z P Q).derivative =
   (v.pc z y*j.A).derivative*P^4+(p.r z)^2*P^2*Q^2*v.t^2*
   (f.H*j.h y*p.r z*p.ofs z y).derivative+(v.pc z y*j.Pz z).derivative*Q^4:=by
 have b:v.pc z y*(f.H*p.g*p.r z^2*P^2*Q^2)=
   (p.r z^2*P^2*Q^2*v.t^2)*(f.H*j.h y*p.r z*p.ofs z y):=by
  unfold pc
  linear_combination j.h y*p.r z^3*v.t*P^2*Q^2*f.H*v.gu z y
 have a:(p.r z^2*P^2*Q^2*v.t^2).derivative=0:=by
  simp[derivative_mul,RA]
 rw[form,mul_add,mul_add,b,<-mul_assoc (v.pc z y) j.A,
   <-mul_assoc (v.pc z y) (j.Pz z),derivative_add,derivative_add,
   derivative_mul (g:=P^4),derivative_mul (g:=Q^4),
   derivative_mul (f:=p.r z^2*P^2*Q^2*v.t^2),a,ufG,ufG]
 ring
lemma pull(w:f.abH)(z y:K)(s:p.aG6 z y)(g:p.Tt z)(c:p.Tt y)
  (b:(p.r z).natDegree=(p.r y).natDegree)(a:p.d z y=0)(P Q:K[X]):
 j.h z^2*p.con w y (p.r y*v.t*P+v.u z y*Q) (p.r z*v.t*Q)+
  p.xh z*p.xh y*p.r y^4*v.t^6*p.con w z P Q =
  v.cA w z y*Q^6+v.cD w z y*P^4*Q^2:=by
 have d:=v.lvi z y a P Q
 rw[v.iXM] at d
 have e:=p.glf w z y s g c b a
 unfold cG at e
 unfold con cA cD cE
 rw[show p.xh z^2=(j.h z)^2*(p.r z)^2 by rw[xh,mul_pow]]
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow (p.r y*v.t*P) _ 2 2,
   add_pow_char (p.r y*v.t*P) _ 2]
 linear_combination d+v.t^6*p.r y^2*P^2*Q^4*e+
  p.xh z*p.xh y*p.r y^4*v.t^6*(j.h z*Q*P*p.form z P Q).derivative*
  CharTwo.two_eq_zero (R:=K[X])
lemma iMB(z y:K)(e:p.Tt z){a:K[X]}
  (d:pi (f:=f) z=a^2):f.H∣a*v.eta z y:=by
 have b:f.H^2∣f.a z*(v.eta z y^2)^2:=by
  rw[j.ea _ e.mem,mul_assoc,<-pow_mul]
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by decide:2<=3)).trans (v.kkG z y)) _
 have c:=lse d.symm b
 apply(f.hs.dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[mul_pow]
 exact c.trans (mul_dvd_mul (dvd_pow_self _ (by decide:2≠0)) dvd_rfl)
lemma fTI(w:f.abH)(z y:K)(s:p.aG6 z y)(j:p.Tt z)(l:p.Tt y)
  (c:(p.r z).natDegree=(p.r y).natDegree)(b:p.d z y=0):
  f.H^4∣(pi (f:=f) z)^4*(v.nA w z y s+v.nD w z y s*(f.msg z)^4):=by
 obtain⟨a,eq⟩:=(uiP _).mp (cpm (f.a z))
 let P:=p.r y*v.t*f.msg z+v.u z y
 let Q:=p.r z*v.t
 have h:f.H∣a*P+(a*Q)*f.msg y:=by
  convert v.iMB z y j eq using 1
  unfold P Q eta
  ring
 have k:=p.f1H w y l.mem (a*P) (a*Q) h
 rw[p.b01] at k
 have g:f.H^4∣p.con w z (f.msg z) 1:=
  p.f1H w z j.mem _ _ (by rw[one_mul,CharTwo.add_self_eq_zero];exact dvd_zero _)
 have e:=v.pull w z y s j l c b (f.msg z) 1
 simp only[one_pow,mul_one] at e
 rw[v.eC5 w _ _ s,v.jb9 w _ _ s,mul_assoc (s.B^2),<-mul_add,
   xh,xh,s.ez,s.ey] at e
 have m:(s.u z)^2*p.con w y P Q+
   p.aqE s.u z*p.aqE s.u y*p.r y^4*v.t^6*p.con w z (f.msg z) 1=
   v.nA w z y s+v.nD w z y s*(f.msg z)^4:=by
  apply mul_left_cancel₀ (pow_ne_zero 2 s.bn)
  unfold P Q aqE
  linear_combination e
 rw[<-m,mul_add]
 apply dvd_add
 ·rw[mul_left_comm]
  apply dvd_mul_of_dvd_right
  rw[pi,eq,<-pow_mul]
  exact k.trans (mul_dvd_mul (pow_dvd_pow a (by decide:6<=2*4)) dvd_rfl)
 exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right g _) _

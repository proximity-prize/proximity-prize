import ProximityPrize.SubmissionBinaryLower.LinPiece60
set_option Elab.async false
set_option linter.all false
section UnitLinScale60
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
set_option maxHeartbeats 900000
namespace Wz
open Matrix
variable {S:Finset K} {q:ℕ} (f:Wz S q)
noncomputable section
namespace vP
variable {f} (j:f.vP)
namespace AAA
variable {j} (p:j.AAA)
section
theorem hsq (V U:K[X]) (h:f.H∣V):f.H^2∣(f.H*U*V).derivative:=by
 obtain ⟨W,e⟩:=h
 rw[e,show f.H*U*(f.H*W)=f.H^2*(U*W) by ring,derivative_mul,
    uc9,zero_mul,zero_add]
 exact dvd_mul_right _ _
section
structure EJ0 (z:K) where
 good:p.AJK z
 M:K[X]
 md:M.natDegree+2*(p.r z).natDegree+(1048580-f.Bro)<=2*f.H.natDegree
 UZ:f.H^2∣M+(f.H*p.g*j.h z*f.msg z).derivative
theorem keep (r:f.ARE) (md:∀c∈S,(r.M1 c).natDegree+(1048580-f.Bro)<=2*f.H.natDegree) (z:K) (hz:p.AJK z) (dvd:(p.r z)^2∣r.M1 z):
  Nonempty (p.EJ0 z):=by
 obtain ⟨M,eq⟩:=dvd
 refine ⟨hz,M,?_,?_⟩
 .by_cases n:M=0
  .rw[n,natDegree_zero]
   have:=hz.rg
   have:=f.hd
   omega
  have d:=md z hz.mem
  rw[eq,natDegree_mul (pow_ne_zero _ hz.rn) n,natDegree_pow] at d
  omega
 .have e:=r.m1 z hz.mem
  rw[eq,p.br z hz.mem,show f.H*(j.h z*p.g*p.r z^2)*f.msg z=
    (p.r z)^2*(f.H*p.g*j.h z*f.msg z) by ring,derivative_mul,
    uc9,zero_mul,zero_add,<-mul_add] at e
  exact (hz.WU.symm.pow).dvd_of_dvd_mul_left e
def ofs (z y:K):=(x q z+x q y)*p.L
theorem LRz (z y:K):(p.ofs z y).natDegree<=p.L.natDegree:=by
 unfold ofs x
 apply natDegree_mul_le.trans
 rw[<-map_add,natDegree_C,zero_add]
theorem Iin (z y:K):
  f.H∣p.g*(p.r y*f.msg z+p.r z*f.msg y)+p.ofs z y:=by
 convert dvd_mul_of_dvd_right p.UZ (x q z+x q y) using 1
 unfold ofs AAA.r msg x
 linear_combination p.g*(p.AE9*f.Y0+C (z^q)*C (y^q)*p.AIo*f.Y1)*
  CharTwo.two_eq_zero (R:=K[X])
def pair {z y:K} (a:p.EJ0 z) (b:p.EJ0 y):=
 p.xh y*a.M+p.xh z*b.M+(f.H*j.h z*j.h y*p.ofs z y).derivative
theorem OfC {z y:K} (a:p.EJ0 z) (b:p.EJ0 y):
  f.H^2∣p.pair a b+f.H*(p.g*((p.xh y).derivative*j.h z*f.msg z+
   (p.xh z).derivative*j.h y*f.msg y)):=by
 have v:=hsq (f:=f) _ (j.h z*j.h y) (p.Iin z y)
 rw[show f.H*(j.h z*j.h y)*(p.g*(p.r y*f.msg z+p.r z*f.msg y)+p.ofs z y)=
    p.xh y*(f.H*p.g*j.h z*f.msg z)+p.xh z*(f.H*p.g*j.h y*f.msg y)+f.H*j.h z*j.h y*p.ofs z y
    by unfold xh;ring,derivative_add,derivative_add,
    derivative_mul (f:=p.xh y),derivative_mul (f:=p.xh z)] at v
 have d:=dvd_add (dvd_mul_of_dvd_right a.UZ (p.xh y))
   (dvd_mul_of_dvd_right b.UZ (p.xh z))
 convert dvd_sub v d using 1
 unfold pair
 linear_combination  (p.xh y*a.M+p.xh z*b.M)*CharTwo.two_eq_zero (R:=K[X])
theorem OfD {z y:K} (a:p.EJ0 z) (b:p.EJ0 y):
  ∃Q:K[X],p.pair a b=f.H*Q/\
   f.H∣(p.r z*Q+(p.xh z).derivative*j.h y*p.ofs z y)+p.g*p.d z y*f.msg z:=by
 have e:=p.OfC a b
 obtain ⟨Q,eq⟩:=(dvd_add_left (dvd_mul_right f.H _)).mp
  ((dvd_pow_self _ (by decide:2≠0)).trans e)
 rw[eq,<-mul_add,sq] at e
 have d:=(mul_dvd_mul_iff_left f.hn).mp e
 refine ⟨Q,eq,?_⟩
 convert dvd_add (dvd_mul_of_dvd_right d (p.r z))
   (dvd_mul_of_dvd_right (p.Iin z y) ((p.xh z).derivative*j.h y)) using 1
 rw[AAA.d,derivative_mul]
 have h:p.xh z=j.h z*p.r z:=rfl
 have h2:p.xh y=j.h y*p.r y:=rfl
 unfold xh
 linear_combination -(p.g*p.r z*(j.h z*p.r z).derivative*j.h y*f.msg y)*
   CharTwo.two_eq_zero (R:=K[X])
end
section
private theorem K3 (U V R:K[X]):
 R*(U*V).derivative+(U*R).derivative*V=U*(V*R).derivative:=by
 simp only [derivative_mul]
 linear_combination (U.derivative*V*R)*CharTwo.two_eq_zero (R:=K[X])
private theorem K2 {D H B:K[X]} (dh:D∣H) (db:D∣B) (P:K[X]):
 D^2∣(H*B*P).derivative:=by
 obtain ⟨h,rfl⟩:=dh
 obtain ⟨b,rfl⟩:=db
 rw[show D*h*(D*b)*P=D^2*(h*b*P) by ring,derivative_mul,show (D^2).derivative=0 by rw[derivative_pow];simp [CharTwo.two_eq_zero],zero_mul,zero_add]
 exact dvd_mul_right _ _
private theorem K4 {H B M N U V F G Q R S O:K[X]}
 (a:H^2∣M+(H*B*F).derivative) (b:H^2∣N+(H*B*G).derivative)
 (eq:B*V*S*M+B*U*R*N+(H*(B*U)*(B*V)*O).derivative=H*Q)
 (D:K[X]) (dh:D∣H) (db:D∣B):
 B*D^2∣H*(R*Q+(B*U*R).derivative*(B*V)*O):=by
 have mm:D^2∣M:=(dvd_add_left (K2 dh db F)).mp ((pow_dvd_pow_of_dvd dh _).trans a)
 have nn:D^2∣N:=(dvd_add_left (K2 dh db G)).mp ((pow_dvd_pow_of_dvd dh _).trans b)
 have eq1:H*(R*Q+(B*U*R).derivative*(B*V)*O)=
   B*(R*V*S*M+R*U*R*N)+
   (R*((B*U)*(H*(B*V)*O)).derivative+(B*U*R).derivative*(H*(B*V)*O)):=by
  rw[show (B*U)*(H*(B*V)*O)=H*(B*U)*(B*V)*O by ring]
  linear_combination -R*eq
 rw[eq1,K3,show H*(B*V)*O*R=H*B*(V*O*R) by ring]
 exact dvd_add (mul_dvd_mul_left _ (dvd_add (dvd_mul_of_dvd_right mm _) (dvd_mul_of_dvd_right nn _)))
  (mul_dvd_mul (dvd_mul_right _ _) (K2 dh db _))
theorem LI1 (AJO:f.BNf) {z y:K} (a:p.EJ0 z) (b:p.EJ0 y) (oY:(p.r z).natDegree=(p.r y).natDegree)
 (Cfp:(j.h y).natDegree<=(j.h z).natDegree)
 (B u v:K[X]) (eu:j.h z=B*u) (ev:j.h y=B*v) (WU:IsCoprime u (LY*p.q0*p.g)):
  p.d z y=0:=by
 by_contra ng
 obtain ⟨Q,eq,UZ⟩:=p.OfD a b
 let V:=p.r z*Q+(p.xh z).derivative*j.h y*p.ofs z y
 let W:=p.g*p.d z y
 have hd:=f.hd
 have hu:=f.hu
 have lo:f.H.natDegree+f.AUU=2097152:=by unfold AUU;omega
 have K5:=f.EqW
 have bg:=(p.u7Z AJO a.good).2.2
 have ld:=p.RS8 AJO a.good
 have od:=p.LRz z y
 have wd:W.natDegree+f.AUU<=f.Bro+(j.h z).natDegree:=by
  have ww:W.natDegree<=_:=natDegree_mul_le.trans (Nat.add_le_add (le_refl p.g.natDegree) (p.dd z y))
  omega
 have vd:V.natDegree+f.AUU<=(1048580+f.Bro)+(j.h z).natDegree:=by
  apply Nat.add_le_of_le_sub (by omega)
  apply (natDegree_add_le _ _).trans
  apply max_le
  .by_cases n:Q=0
   .simp[n]
   have h:=(natDegree_add_le _ _).trans (max_le_max
    ((natDegree_add_le _ _).trans (max_le_max
     (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=j.h y) (q:=p.r y)) (le_refl a.M.natDegree)))
     (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=j.h z) (q:=p.r z)) (le_refl b.M.natDegree)))))
    ((natDegree_derivative_le (f.H*j.h z*j.h y*p.ofs z y)).trans ((Nat.sub_le _ _).trans
     (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add natDegree_mul_le (le_refl _))) od)))))
   change (p.pair a b).natDegree<=_ at h
   rw[eq,natDegree_mul f.hn n] at h
   have:=a.md
   have:=b.md
   apply natDegree_mul_le.trans
   omega
  .apply (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
    (Nat.add_le_add ((natDegree_derivative_le (p.xh z)).trans
     ((Nat.sub_le _ _).trans (natDegree_mul_le (p:=j.h z) (q:=p.r z)))) (le_refl _))) od)).trans
   omega
 have dv:=pow_dvd_pow_of_dvd UZ 2
 rw[add_pow_char _ _ 2,mul_pow W] at dv
 have bt:B^2∣W:=by
  apply dvd_mul_of_dvd_right
  unfold d xh
  rw[eu,ev,show B*u*p.r z*(B*v*p.r y)=B^2*(u*p.r z*(v*p.r y)) by ring,
     derivative_mul,uc9,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have bn:∀D:K[X],D∣f.H ->D∣B ->B*D^2∣f.H*V:=by
  unfold V xh
  rw[eu,ev]
  apply K4 (M:=a.M) (N:=b.M) (S:=p.r y)
    (F:=p.g*u*f.msg z) (G:=p.g*v*f.msg y)
  .have h:=a.UZ
   rw[eu,show f.H*p.g*(B*u)*f.msg z=f.H*B*(p.g*u*f.msg z) by ring] at h
   exact h
  .have h:=b.UZ
   rw[ev,show f.H*p.g*(B*v)*f.msg y=f.H*B*(p.g*v*f.msg y) by ring] at h
   exact h
  .rw[<-eq,pair,xh,xh,eu,ev]
 exact p.SlZ AJO a.good V W (mul_ne_zero p.gn ng) vd wd B u eu WU bt bn dv
end
end
section
variable (u:K->K[X]) {A:K[X]}
def BEK (z:K):=u z*p.r z
def smd (z y:K):=(p.BEK u z*p.BEK u y).derivative
def CFL (z y:K):=(p.r z)^2*(p.r y)^2*p.smd u z y
def smw (z y t:K):=u z*p.smd u y t
theorem OuJ (z y:K):(p.smd u z y).derivative=0:=ukK _
theorem Ifc (z y:K):(p.CFL u z y).derivative=0:=by
 simp[CFL,derivative_mul,p.OuJ,uc9]
theorem MpJ (z y:K):(p.smd u z y).natDegree<=(u z).natDegree+(p.r z).natDegree+
  ((u y).natDegree+(p.r y).natDegree):=
 ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans (natDegree_mul_le.trans
  (Nat.add_le_add natDegree_mul_le natDegree_mul_le))
theorem JgQ (z y t:K):(p.smw u z y t).natDegree<=(u z).natDegree+
  ((u y).natDegree+(p.r y).natDegree+((u t).natDegree+(p.r t).natDegree)):=
 natDegree_mul_le.trans (Nat.add_le_add (le_refl _) (p.MpJ u y t))
theorem LYd {z y:K} (ez:j.h z=A*u z) (ey:j.h y=A*u y):p.d z y=A^2*p.smd u z y:=by
 unfold d xh
 rw[ez,ey,show A*u z*p.r z*(A*u y*p.r y)=A^2*(p.BEK u z*p.BEK u y) by unfold BEK;ring,
  derivative_mul,uc9,zero_mul,zero_add]
 rfl
theorem LqS {z y:K} (hz:p.AJK z) (hy:p.AJK y)
 (ez:j.h z=A*u z) (ey:j.h y=A*u y) (cz:IsCoprime (u z) (LY*p.q0*p.g))
 (cy:IsCoprime (u y) (LY*p.q0*p.g)):(p.CFL u z y).natDegree<=622986:=by
 apply natDegree_mul_le.trans
 have d:=(natDegree_mul_le (p:=(p.r z)^2) (q:=(p.r y)^2))
 rw[natDegree_pow,natDegree_pow] at d
 have:=hz.FtZ _ _ ez cz.of_mul_right_left
 have:=hy.FtZ _ _ ey cy.of_mul_right_left
 have:=p.MpJ u z y
 omega
def DIM (z y t:K):=p.smw u z y t+p.smw u y t z+p.smw u t z y
def DIU (z y t:K):=x q z*p.smw u z y t+x q y*p.smw u y t z+x q t*p.smw u t z y
def F8o (z y t:K):=(p.r z)^2*(p.r y)^2*(p.r t)^2
theorem Oob (z y t:K):(p.F8o z y t).derivative=0:=by
 simp[F8o,derivative_mul,uc9]
theorem M2F (z y t:K):
  p.AE9*p.DIM u z y t+p.AIo*p.DIU u z y t=0:=by
 have r:p.BEK u z*p.smd u y t+p.BEK u y*p.smd u t z+p.BEK u t*p.smd u z y=0:=by
  rw[smd,smd,smd,derivative_mul,derivative_mul,derivative_mul]
  linear_combination (p.BEK u z*p.BEK u y*(p.BEK u t).derivative+
   p.BEK u y*p.BEK u t*(p.BEK u z).derivative+p.BEK u t*p.BEK u z*(p.BEK u y).derivative)*
   CharTwo.two_eq_zero (R:=K[X])
 unfold DIM DIU smw
 unfold BEK AAA.r at r
 linear_combination r
theorem Pe7 (z y t:K):∃B:K[X],
  p.DIM u z y t=p.AIo*B/\p.DIU u z y t=p.AE9*B:=by
 obtain ⟨u0,v,c⟩:=p.WU
 refine ⟨u0*p.DIU u z y t+v*p.DIM u z y t,?_,?_⟩
 .have h:=p.M2F u z y t
  rw[show p.AIo*(u0*p.DIU u z y t+v*p.DIM u z y t)=
   u0*(p.AIo*p.DIU u z y t)+v*p.AIo*p.DIM u z y t by ring,
   (eq_neg_of_add_eq_zero_right h).trans (CharTwo.neg_eq _)]
  linear_combination -p.DIM u z y t*c
 .have h:=p.M2F u z y t
  rw[show p.AE9*(u0*p.DIU u z y t+v*p.DIM u z y t)=
   v*(p.AE9*p.DIM u z y t)+u0*p.AE9*p.DIU u z y t by ring,
   (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)]
  linear_combination -p.DIU u z y t*c
theorem OuW (z y t:K) {B:K[X]}
  (e:p.DIM u z y t=p.AIo*B) (b:p.DIU u z y t=p.AE9*B):
  f.H∣p.g*(p.smw u z y t*f.msg z+p.smw u y t z*f.msg y+p.smw u t z y*f.msg t)+B*p.L:=by
 convert dvd_mul_of_dvd_right p.UZ B using 1
 have h:p.smw u z y t*f.msg z+p.smw u y t z*f.msg y+p.smw u t z y*f.msg t=
   p.DIM u z y t*f.Y0+p.DIU u z y t*f.Y1:=by
  unfold msg DIM DIU x
  ring
 rw[h,e,b]
 ring
theorem OgD (z y t:K) (hz:p.AJK z) (hy:p.AJK y) (ht:p.AJK t)
  (ez:j.h z=A*u z) (ey:j.h y=A*u y) (et:j.h t=A*u t)
  (cz:IsCoprime (u z) (LY*p.q0*p.g)) (cy:IsCoprime (u y) (LY*p.q0*p.g)) (ct:IsCoprime (u t) (LY*p.q0*p.g)) {B:K[X]}
  (e:p.DIM u z y t=p.AIo*B) (b:p.DIU u z y t=p.AE9*B):
  (p.F8o z y t*(f.H*(A*B)*p.L).derivative).natDegree<2*f.H.natDegree:=by
 have hd:=f.hd
 by_cases n:B=0
 .rw[n,mul_zero,mul_zero,zero_mul,map_zero,mul_zero,natDegree_zero]
  omega
 let k:=max (max (p.smw u z y t).natDegree (p.smw u y t z).natDegree) (p.smw u t z y).natDegree
 have ed:(p.DIM u z y t).natDegree<=k:=
  (natDegree_add_le _ _).trans (max_le_max (natDegree_add_le _ _) (le_refl _))
 have xd (a:K) (W:K[X]):(x q a*W).natDegree<=W.natDegree:=by
  apply natDegree_mul_le.trans
  rw[x,natDegree_C,zero_add]
 have fd:(p.DIU u z y t).natDegree<=k:=
  (natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans
   (max_le_max (xd _ _) (xd _ _))) (xd _ _))
 have rd (a:K) (ha:p.AJK a):(p.r a).natDegree+B.natDegree<=k:=by
  rw[<-natDegree_mul ha.rn n,AAA.r,add_mul,mul_assoc,<-e,<-b]
  exact (natDegree_add_le _ _).trans (max_le fd ((xd _ _).trans ed))
 have td:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add (natDegree_mul_le (p:=(p.r z)^2) (q:=(p.r y)^2))
    (le_refl ((p.r t)^2).natDegree))) ((natDegree_derivative_le (f.H*(A*B)*p.L)).trans
    ((Nat.sub_le _ _).trans (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (le_refl _) natDegree_mul_le)) (le_refl _))))))
 rw[natDegree_pow,natDegree_pow,natDegree_pow] at td
 apply lt_of_le_of_lt td
 have rem {a:K} (ha:p.AJK a) (ea:j.h a=A*u a) (ca:IsCoprime (u a) (LY*p.q0*p.g)):
    p.L.natDegree+A.natDegree+(u a).natDegree+(p.r a).natDegree+652168<=f.H.natDegree/\
    (u a).natDegree+3*(p.r a).natDegree<=311493:=by
  have n:=j.hn a ha.mem
  rw[ea] at n
  have h:=p.PiV ha
  rw[ea,natDegree_mul (left_ne_zero_of_mul n) (right_ne_zero_of_mul n)] at h
  have:=ha.FtZ _ _ ea ca.of_mul_right_left
  omega
 have:=rem hz ez cz
 have:=rem hy ey cy
 have:=rem ht et ct
 have:=p.JgQ u z y t
 have:=p.JgQ u y t z
 have:=p.JgQ u t z y
 have dz:=rd z hz
 have dy:=rd y hy
 have dt:=rd t ht
 unfold k at dz dy dt
 omega
theorem O46 (r:f.ARE) (md:∀c∈S,(r.M1 c).natDegree+(1048580-f.Bro)<=2*f.H.natDegree) (z y t:K) (hz:p.AJK z) (hy:p.AJK y) (ht:p.AJK t)
  (ez:j.h z=A*u z) (ey:j.h y=A*u y) (et:j.h t=A*u t)
  (cz:IsCoprime (u z) (LY*p.q0*p.g)) (cy:IsCoprime (u y) (LY*p.q0*p.g)) (ct:IsCoprime (u t) (LY*p.q0*p.g)) {B:K[X]}
  (e:p.DIM u z y t=p.AIo*B) (b:p.DIU u z y t=p.AE9*B):
  p.CFL u y t*r.M1 z+p.CFL u t z*r.M1 y+p.CFL u z y*r.M1 t+
  p.F8o z y t*(f.H*(A*B)*p.L).derivative=0:=by
 let R:=p.F8o z y t
 let m:=p.smw u z y t*f.msg z+p.smw u y t z*f.msg y+p.smw u t z y*f.msg t
 have v:=hsq (f:=f) _ (A*R) (p.OuW u z y t e b)
 have f1:f.H*(A*R)*(p.g*m+B*p.L)=p.CFL u y t*(f.H*f.b z*f.msg z)+
   p.CFL u t z*(f.H*f.b y*f.msg y)+p.CFL u z y*(f.H*f.b t*f.msg t)+R*(f.H*(A*B)*p.L):=by
  rw[p.br z hz.mem,p.br y hy.mem,p.br t ht.mem,ez,ey,et]
  unfold CFL R m smw F8o
  ring
 change f.H^2∣(f.H*(A*R)*(p.g*m+B*p.L)).derivative at v
 have rf:R.derivative=0:=p.Oob _ _ _
 rw[f1,derivative_add,derivative_add,derivative_add,
   derivative_mul (f:=p.CFL u y t),derivative_mul (f:=p.CFL u t z),derivative_mul (f:=p.CFL u z y),
   p.Ifc,p.Ifc,p.Ifc,derivative_mul (f:=R),rf] at v
 simp only[zero_mul,zero_add] at v
 have d:=dvd_add (dvd_add (dvd_mul_of_dvd_right (r.m1 z hz.mem) (p.CFL u y t))
   (dvd_mul_of_dvd_right (r.m1 y hy.mem) (p.CFL u t z)))
   (dvd_mul_of_dvd_right (r.m1 t ht.mem) (p.CFL u z y))
 have dd:f.H^2∣p.CFL u y t*r.M1 z+p.CFL u t z*r.M1 y+p.CFL u z y*r.M1 t+
    R*(f.H*(A*B)*p.L).derivative:=by
  convert dvd_sub v d using 1
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  linear_combination -(p.CFL u y t*(f.H*f.b z*f.msg z).derivative+
   p.CFL u t z*(f.H*f.b y*f.msg y).derivative+
   p.CFL u z y*(f.H*f.b t*f.msg t).derivative)*CharTwo.two_eq_zero (R:=K[X])
 by_contra n
 have d2:=natDegree_le_of_dvd dd n
 rw[natDegree_pow] at d2
 have hd:=f.hd
 have step {a b c:K} (ha:p.AJK a) (hb:p.AJK b) (hc:p.AJK c)
   (ea:j.h a=A*u a) (eb:j.h b=A*u b) (ca:IsCoprime (u a) (LY*p.q0*p.g))
   (cb:IsCoprime (u b) (LY*p.q0*p.g)):
   (p.CFL u a b*r.M1 c).natDegree<2*f.H.natDegree:=by
  apply lt_of_le_of_lt natDegree_mul_le
  have:=p.LqS u ha hb ea eb ca cb
  have:=md c hc.mem
  have:=f.EqW
  omega
 have h (u v:K[X]) (hu:u.natDegree<2*f.H.natDegree) (hv:v.natDegree<2*f.H.natDegree):
   (u+v).natDegree<2*f.H.natDegree:=lt_of_le_of_lt (natDegree_add_le u v) (max_lt hu hv)
 exact (not_lt_of_ge d2) (h _ _ (h _ _ (h _ _ (step hy ht hz ey et cy ct) (step ht hz hy et ez ct cz))
   (step hz hy ht ez ey cz cy)) (p.OgD u z y t hz hy ht ez ey et cz cy ct e b))
theorem OuV (r:f.ARE) (md:∀c∈S,(r.M1 c).natDegree+(1048580-f.Bro)<=2*f.H.natDegree) (z y t:K) (hz:p.AJK z) (hy:p.AJK y) (ht:p.AJK t)
  (ez:j.h z=A*u z) (ey:j.h y=A*u y) (et:j.h t=A*u t)
  (cz:IsCoprime (u z) (LY*p.q0*p.g)) (cy:IsCoprime (u y) (LY*p.q0*p.g)) (ct:IsCoprime (u t) (LY*p.q0*p.g))
  (WU:IsCoprime (p.r z) (p.CFL u y t)):(p.r z)^2∣r.M1 z:=by
 obtain ⟨B,e,b⟩:=p.Pe7 u z y t
 have eq:=p.O46 u r md z y t hz hy ht ez ey et cz cy ct e b
 rw[add_assoc,add_assoc] at eq
 apply WU.pow_left.dvd_of_dvd_mul_left
 rw[(eq_neg_of_add_eq_zero_left eq).trans (CharTwo.neg_eq _)]
 exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _))
end
section
theorem Skz (hq:q=1\/q=2) (U:Finset K):
  ∃V⊆U,U.card<=V.card+1/\∀ z∈V,∀ y∈V,(p.r z).natDegree=(p.r y).natDegree:=by
 rcases U.eq_empty_or_nonempty with h|h
 .exact ⟨U,Finset.Subset.rfl,by omega,by simp[h]⟩
 obtain ⟨v,hv,m⟩:=Finset.exists_min_image U (fun z=>(p.r z).natDegree) h
 refine ⟨U.erase v,Finset.erase_subset _ _,?_,?_⟩
 .rw[Finset.card_erase_of_mem hv];omega
 have Kw (z:K) (hz:z∈U.erase v) (y:K):(p.r y).natDegree<=(p.r z).natDegree:=by
  obtain ⟨n,w⟩:=Finset.mem_erase.mp hz
  have unit:IsUnit (x q z-x q v):=by
   have e:(x q z-x q v)^2=ABF q z-ABF q v:=by
    rw[sub_eq_add_neg,CharTwo.neg_eq,sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2]
    rfl
   have u:=uoh hq n
   rw[<-e,sq] at u
   exact isUnit_of_mul_isUnit_left u
  have d:p.AIo.natDegree<=(p.r z).natDegree:=by
   have h1:p.r z-p.r v=(x q z-x q v)*p.AIo:=by unfold AAA.r;ring
   by_cases fn:p.AIo=0
   .simp[fn]
   have eq:=natDegree_sub_le (p.r z) (p.r v)
   rw[h1,natDegree_mul unit.ne_zero fn] at eq
   have:=m z w
   omega
  rw[show p.r y=p.r z+(x q y-x q z)*p.AIo by unfold AAA.r;ring]
  apply (natDegree_add_le _ _).trans
  apply max_le (le_refl _)
  apply natDegree_mul_le.trans
  rwa [x,x,<-map_sub,natDegree_C,zero_add]
 exact fun z hz y hy=>le_antisymm (Kw y hy z) (Kw z hz y)
end
section
structure Bux (z y:K) where
 B:K[X]
 u:K->K[X]
 bn:B≠0
 ez:j.h z=B*u z
 ey:j.h y=B*u y
 rz:(u z).natDegree+2*(p.r z).natDegree<=207662
 ry:(u y).natDegree+2*(p.r y).natDegree<=207662
 nz:100*(u z).natDegree<=8230062+72*f.AUU
 ny:100*(u y).natDegree<=8230062+72*f.AUU
 WU:IsCoprime (p.r z) B
 dz:(u z).natDegree+2*(p.r z).natDegree<=(Px (f.a z)).natDegree
structure HSt where
 U:Finset K
 size:52000000<=U.card
 XC:S.card<=U.card+500000000
 good:∀z∈U,p.AJK z
 oY:∀z∈U,∀y∈U,(p.r z).natDegree=(p.r y).natDegree
 flat:∀z∈U,∀y∈U,p.d z y=0
 strip:∀z∈U,∀y∈U,Nonempty (p.Bux z y)
theorem OeO (AJO:f.BNf) (pa:udK.ueG S 84 f.a) (hq:q=1\/q=2) (sz:1000000000<=S.card):
  Nonempty p.HSt:=by
 obtain ⟨U,szU,good⟩:=p.Oit AJO hq (by omega)
 obtain ⟨ALt,sub₀,szV₀,same₀⟩:=p.Skz hq U
 have qd:p.q0.natDegree<=_:=((natDegree_derivative_le (j.A*f.H*p.g)).trans (Nat.sub_le _ _)).trans
   (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add j.ad f.hu)) p.gd))
 have Kw:=(natDegree_mul_le (p:=LY) (q:=p.q0)).trans (Nat.add_le_add udu.le qd)
 have ELx:=(natDegree_mul_le (p:=LY*p.q0) (q:=p.g)).trans (Nat.add_le_add Kw p.gd)
 obtain ⟨V₁,sub₁,szV₁,B,m,bn,all⟩:=Skx j pa _ (mul_ne_zero (mul_ne_zero ARA p.qn) p.gn) ALt
  (fun z hz=>(good z (sub₀ hz)).mem) (by omega)
 obtain ⟨b,hb⟩:=Finset.card_pos.mp (show 0<V₁.card by omega)
 have bd:=(natDegree_le_of_dvd (show B∣j.h b from ⟨_,(all _ hb).1⟩)
   (j.hn b (good _ (sub₀ (sub₁ hb))).mem)).trans (good _ (sub₀ (sub₁ hb))).hw
 obtain ⟨V,sub₂,szV,cb⟩:=p.clean hq V₁ _ bn
 have sub':=sub₂.trans sub₁
 have keys:=fun z (hz:z∈V)=>all z (sub₂ hz)
 have sub:=sub'.trans sub₀
 have oY:∀ z∈V,∀ y∈V,(p.r z).natDegree=(p.r y).natDegree:=
   fun _ hz _ hy=>same₀ _ (sub' hz) _ (sub' hy)
 have g:∀ z∈V,p.AJK z:=fun z hz=>good z (sub hz)
 have strips (z:K) (hz:z∈V) (y:K) (hy:y∈V):Nonempty (p.Bux z y):=
  ⟨B,m,bn,(keys z hz).1,(keys y hy).1,
   (g z hz).FtZ _ _ (keys z hz).1 (keys z hz).2.of_mul_right_left,
   (g y hy).FtZ _ _ (keys y hy).1 (keys y hy).2.of_mul_right_left,
   (p.Lp2 AJO (g z hz) B _ (keys z hz).1 (keys z hz).2).2,
   (p.Lp2 AJO (g y hy) B _ (keys y hy).1 (keys y hy).2).2,cb z hz,
   (g z hz).O3u _ _ (keys z hz).1 (keys z hz).2.of_mul_right_left⟩
 by_cases flat:∀z∈V,∀y∈V,p.d z y=0
 .exact ⟨V,by omega,by omega,g,oY,flat,strips⟩
 push Not at flat
 obtain ⟨y,hy,t,ht,n⟩:=flat
 obtain ⟨ey,cy⟩:=keys y hy
 obtain ⟨et,ct⟩:=keys t ht
 rw[p.LYd m ey et] at n
 have e:p.CFL m y t≠0:=mul_ne_zero (mul_ne_zero
   (pow_ne_zero _ (g _ hy).rn) (pow_ne_zero _ (g _ ht).rn)) (right_ne_zero_of_mul n)
 obtain ⟨W,sub',szW,cp⟩:=p.clean hq V _ e
 have:=p.LqS m (g _ hy) (g _ ht) ey et cy ct
 refine ⟨W,by omega,by omega,fun z hz=>g z (sub' hz),
  fun z hz w hw=>oY z (sub' hz) w (sub' hw),?_,fun z hz w hw=>strips z (sub' hz) w (sub' hw)⟩
 have ⟨_,_,CJi,rt⟩:=AJO
 have md (c:K) (hc:c∈S):(CJi.M1 c).natDegree+(1048580-f.Bro)<=2*f.H.natDegree:=by
  obtain ⟨_,D,s,_,_,_,h,Kw,_,_,m,_⟩:=rt c hc
  have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
   rw[h,AXZ,uk0]
   have:=D.BMA
   unfold N at*
   omega
  rw[m]
  have d1:=D.ulA 1
  have cc:=Kw.2.1
  have co:=Kw.1
  have sp:=f.HSq (D:=D) (by unfold AUU;omega)
   Kw.2.2.2.2.2.2.1 Kw.2.1 Kw.2.2.2.2.2.2.2
  unfold AUU at sp
  unfold cost at cc co sp
  norm_num[Mi,ujX,wY] at d1 cc co sp ⊢
  omega
 have kept (z:K) (hz:z∈W):Nonempty (p.EJ0 z):=
  p.keep CJi md z (g _ (sub' hz)) (p.OuV m CJi md z y t (g _ (sub' hz)) (g _ hy) (g _ ht)
    (keys _ (sub' hz)).1 ey et (keys _ (sub' hz)).2 cy ct (cp _ hz))
 intro z hz w hw
 obtain ⟨a⟩:=kept z hz
 obtain ⟨b⟩:=kept w hw
 have eq:=oY _ (sub' hz) _ (sub' hw)
 rcases le_total (j.h w).natDegree (j.h z).natDegree with le|le
 .exact p.LI1 AJO a b eq le B (m z) (m w) (keys _ (sub' hz)).1 (keys _ (sub' hw)).1
   (keys _ (sub' hz)).2
 rw[d,mul_comm]
 exact p.LI1 AJO b a eq.symm le B (m w) (m z) (keys _ (sub' hw)).1 (keys _ (sub' hz)).1
   (keys _ (sub' hw)).2
end
section
open Yx
section
structure Reduced where
 t:K[X]
 V:K[X]
 tn:t≠0
 WU:IsCoprime t V
 gv:p.g*V=p.L*t
 tp:t^2*j.P=p.g*V^2
 at4:t^4∣j.A
theorem reduced:Nonempty p.Reduced:=by
 obtain ⟨u,t,V,un,WU,hg,hl⟩:=udK.DD5 (B:=p.L) (Or.inl p.gn)
 have tn:t≠0:=right_ne_zero_of_mul (hg ▸ p.gn:u*t≠0)
 have gv:p.g*V=p.L*t:=by rw[hg,hl];ring
 have tp:t^2*j.P=p.g*V^2:=by
  apply mul_left_cancel₀ p.gn
  rw[show p.g*(t^2*j.P)=p.g*j.P*t^2 by ring,p.lp,<-mul_pow,<-gv,mul_pow]
  ring
 refine ⟨t,V,tn,WU,gv,tp,?_⟩
 apply (show IsCoprime (t^4) (V^4) from WU.pow).dvd_of_dvd_mul_right
 apply (mul_dvd_mul_iff_left (pow_ne_zero 2 p.gn)).mp
 have h:=j.polar
 rw[p.e0,p.e1] at h
 refine ⟨-(p.AIo^4*j.XP+p.AE9^4*j.BBy+f.H*p.AE9^2*p.AIo^2*j.P),?_⟩
 have e:=congrArg (fun x:K[X]=>x^2) tp
 change (t^2*j.P)^2=(p.g*V^2)^2 at e
 linear_combination t^4*h-j.A*e
theorem G1t {F:Type*} [Field F] {a b:F[X]} (x:b∣a) (y:b∣a.derivative):
  b∣A2k a:=EuclideanDomain.dvd_gcd x y
theorem IeJ {F:Type*} [Field F] (a:F[X]):A2k a∣a:=
  EuclideanDomain.gcd_dvd_left _ _
def pi (z:K):=A2k (f.a z)
theorem Jop (Yw:f.BTq) {z:K} (hz:p.AJK z):
  (pi (f:=f) z).natDegree+f.AUU<=112051/\
  2*(j.h z).natDegree+2*(p.r z).natDegree+3*(pi (f:=f) z).natDegree<=688871:=by
 have:=unP _ (f.an z hz.mem)
 have:=Yw z hz.mem
 apply hz.O08<;>unfold pi<;>omega
theorem Ojn (Yw:f.BTq) {z:K} (hz:p.AJK z):(pi (f:=f) z).natDegree<=112051:=by
 have:=(p.Jop Yw hz).1
 omega
theorem DaH (Yw:f.BTq) {z:K} (hz:p.AJK z):(pi (f:=f) z).natDegree+f.AUU<=112051:=
 (p.Jop Yw hz).1
theorem uvx:f.H.natDegree+f.AUU=2097152:=by
 have:=f.hu
 unfold AUU
 omega
namespace Reduced
variable {p} (v:p.Reduced)
def u (z y:K):=(x q z+x q y)*v.V
theorem gu (z y:K):p.g*v.u z y=v.t*p.ofs z y:=by
 unfold u ofs
 rw[mul_left_comm,v.gv]
 ring
theorem td4 {z:K} (hz:p.AJK z):4*v.t.natDegree<=(pi (f:=f) z).natDegree:=by
 have a:v.t^4∣f.a z:=by rw[j.ea _ hz.mem];exact dvd_mul_of_dvd_right v.at4 _
 have b:v.t^4∣(f.a z).derivative:=by
  obtain ⟨q0,eq⟩:=a
  rw[eq,derivative_mul,ufG,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have n:pi (f:=f) z≠0:=by
  intro h
  have d:pi (f:=f) z∣f.a z:=IeJ _
  rw[h] at d
  exact f.an z hz.mem (zero_dvd_iff.mp d)
 have d:=natDegree_le_of_dvd (G1t a b) n
 rw[natDegree_pow] at d
 exact d
theorem td (Yw:f.BTq) {z:K} (hz:p.AJK z):v.t.natDegree<=28012:=by
 have a:v.t^4∣f.a z:=by rw[j.ea _ hz.mem];exact dvd_mul_of_dvd_right v.at4 _
 have b:v.t^4∣(f.a z).derivative:=by
  obtain ⟨q0,eq⟩:=a
  rw[eq,derivative_mul,ufG,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have n:pi (f:=f) z≠0:=by
  intro h
  have d:pi (f:=f) z∣f.a z:=IeJ _
  rw[h] at d
  exact f.an z hz.mem (zero_dvd_iff.mp d)
 have d:=(natDegree_le_of_dvd (G1t a b) n).trans
  (p.Ojn Yw hz)
 rw[natDegree_pow] at d
 omega
theorem LXv (z y:K):
  p.g^2*p.r y^4*j.Pz z+p.g^2*p.r z^4*j.Pz y+
   j.A*j.P^2*(x q z+x q y)^4+
   f.H*p.g^2*p.r z^2*p.r y^2*j.P*(x q z+x q y)^2=0:=by
 have h:=p.cr z
 have e:j.Pz y=j.Pz z+(x q z+x q y)^2*f.H*j.P+(x q z+x q y)^4*j.BBy:=by
  unfold Pz x ABF
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  linear_combination -(C (z^q)^2*f.H*j.P+C (z^q)^4*j.BBy)*CharTwo.two_eq_zero (R:=K[X])
 have d:p.r y=p.r z+(x q z+x q y)*p.AIo:=by
  unfold AAA.r
  linear_combination -(x q z*p.AIo)*CharTwo.two_eq_zero (R:=K[X])
 rw[e,d,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,
   add_pow_char (p.r z) _ 2]
 linear_combination (x q z+x q y)^4*h+
  p.g^2*p.r z^4*(j.Pz z+f.H*j.P*(x q z+x q y)^2)*CharTwo.two_eq_zero (R:=K[X])
theorem OJ (z y:K):
  p.r y^4*v.t^4*j.Pz z+p.r z^4*v.t^4*j.Pz y+
   j.A*(v.u z y)^4+f.H*p.g*p.r z^2*p.r y^2*v.t^2*(v.u z y)^2=0:=by
 apply mul_left_cancel₀ (pow_ne_zero 2 p.gn)
 have e:=congrArg (fun x:K[X]=>x^2) v.tp
 change (v.t^2*j.P)^2=(p.g*v.V^2)^2 at e
 unfold u
 linear_combination v.t^4*LXv (p:=p) z y-j.A*(x q z+x q y)^4*e -
  f.H*p.g^2*p.r z^2*p.r y^2*v.t^2*(x q z+x q y)^2*v.tp
end Reduced
end
namespace Reduced
variable {p} (v:p.Reduced)
def eta (z y:K):=v.t*(p.r y*f.msg z+p.r z*f.msg y)+v.u z y
theorem Pjf (z y:K):f.H^2∣p.g*v.eta z y^2:=by
 have e:p.r y*f.msg z+p.r z*f.msg y=
   (x q z+x q y)*(p.AIo*f.Y0+p.AE9*f.Y1):=by
  unfold AAA.r msg x
  linear_combination (p.AE9*f.Y0+C (z^q)*C (y^q)*p.AIo*f.Y1)*
    CharTwo.two_eq_zero (R:=K[X])
 convert dvd_mul_of_dvd_right j.j2 (v.t^2*(x q z+x q y)^2) using 1
 rw[eta,e,add_pow_char _ _ 2,mul_pow,mul_pow,add_pow_char (p.AIo*f.Y0) _ 2,p.e0,p.e1,u]
 linear_combination -(x q z+x q y)^2*v.tp
theorem Pjg (z y:K):f.H^3∣j.A*v.eta z y^4:=by
 have u:=j.BXD z
 have w:=j.BXD y
 rw[p.r2] at u w
 have a:=dvd_add (dvd_mul_of_dvd_right u (p.r y^4*v.t^4))
   (dvd_mul_of_dvd_right w (p.r z^4*v.t^4))
 have b:=mul_dvd_mul_left f.H (v.Pjf z y)
 rw[<-pow_succ' _ 2] at b
 convert dvd_sub (dvd_add a (dvd_mul_of_dvd_right b (p.r z^2*p.r y^2*v.t^2)))
   (show f.H^3∣0 from dvd_zero _) using 1
 rw[sub_zero,eta,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,mul_pow,
   add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2,mul_pow (v.t) _ 2,
   add_pow_char _ _ 2]
 linear_combination -v.OJ z y+j.A*(v.u z y)^4*CharTwo.two_eq_zero (R:=K[X])-
  f.H*p.g*p.r z^2*p.r y^2*v.t^4*((p.r y*f.msg z)^2+(p.r z*f.msg y)^2)*
  CharTwo.two_eq_zero (R:=K[X])
end Reduced
end
section
def form (z:K) (P Q:K[X]):=
 j.A*P^4+f.H*p.g*(p.r z)^2*P^2*Q^2+j.Pz z*Q^4
def con (w:f.ARE) (z:K) (P Q:K[X]):=
 Q^6*w.M0 z+Q^4*w.M1 z*P^2+Q^2*w.M2 z*P^4+(j.h z*Q*P*p.form z P Q).derivative
theorem Eqz (w:f.ARE) (z:K) (P Q l:K[X]):
  p.con w z (l*P) (l*Q)=l^6*p.con w z P Q:=by
 have e:(l^6).derivative=0:=by rw[show (6:ℕ)=3*2 from rfl,pow_mul,uc9]
 rw[con,con,show p.form z (l*P) (l*Q)=l^4*p.form z P Q by unfold form;ring,
  show j.h z*(l*Q)*(l*P)*(l^4*p.form z P Q)=l^6*(j.h z*Q*P*p.form z P Q) by ring,
  derivative_mul (f:=l^6),e,zero_mul,zero_add]
 ring
theorem LRO (w:f.ARE) (z:K) (hz:z∈S) (P Q:K[X])
  (UZ:f.H∣P+Q*f.msg z):f.H^4∣p.con w z P Q:=by
 let a:=Q*f.a z
 let b:=Q^3*(f.H*f.b z)
 let c:=Q^5*f.c z
 have e:a*(Q*f.msg z)^4+b*(Q*f.msg z)^2+c=
   Q^5*(f.c z+f.a z*(f.Y0+C (z^q)*f.Y1)^4+f.H*f.b z*(f.Y0+C (z^q)*f.Y1)^2):=by
  unfold a b c msg
  ring
 have f1:f.H^3∣a*(Q*f.msg z)^4+b*(Q*f.msg z)^2+c:=by
  rw[e];exact dvd_mul_of_dvd_right (f.SP z hz) _
 have mid:f.H∣b:=dvd_mul_of_dvd_right (dvd_mul_right _ _) _
 have small:f.H^2∣Q^4*w.M1 z+(b*(Q*f.msg z)).derivative:=by
  rw[show b*(Q*f.msg z)=Q^4*(f.H*f.b z*f.msg z) by unfold b;ring,derivative_mul,
    ufG,zero_mul,zero_add,<-mul_add]
  exact dvd_mul_of_dvd_right (w.m1 z hz) _
 have Qm:f.H^4∣Q^6*w.M0 z+Q^4*w.M1 z*(Q*f.msg z)^2+Q^2*w.M2 z*(Q*f.msg z)^4+
   ((a*(Q*f.msg z)^4+b*(Q*f.msg z)^2+c)*(Q*f.msg z)).derivative:=by
  have d:(Q^6).derivative=0:=by rw[show (6:ℕ)=3*2 from rfl,pow_mul,uc9]
  rw[show (a*(Q*f.msg z)^4+b*(Q*f.msg z)^2+c)*(Q*f.msg z)=
   Q^6*((f.a z*(f.msg z)^4+f.H*f.b z*(f.msg z)^2+f.c z)*f.msg z)
   by unfold a b c;ring,derivative_mul (f:=Q^6),d,zero_mul,zero_add]
  convert dvd_mul_of_dvd_right (w.m0 z hz) (Q^6) using 1
  ring
 have h:=(CC4 (x:=f.H) (Yp:=P) (y:=Q*f.msg z) (a:=a) (b:=b) (c:=c) (p0:=Q^6*w.M0 z) (p1:=Q^4*w.M1 z) (p2:=Q^2*w.M2 z) (by rw[sub_eq_add_neg,CharTwo.neg_eq];exact UZ)
  f1 mid small Qm).2.2
 rw[con,show j.h z*Q*P*p.form z P Q=(a*P^4+b*P^2+c)*P by
  unfold a b c form
  rw[j.ea _ hz,p.br z hz,show f.c z=j.h z*j.Pz z from j.ec z hz]
  ring]
 exact h
open Yx
namespace Reduced
variable {p} (v:p.Reduced)
theorem GTa (z y:K) (P Q:K[X]):
  p.form y (p.r y*v.t*P+v.u z y*Q) (p.r z*v.t*Q)=(p.r y)^4*v.t^4*p.form z P Q:=by
 unfold form
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
 linear_combination Q^4*v.OJ z y-
  (p.r y)^4*v.t^4*j.Pz z*Q^4*CharTwo.two_eq_zero (R:=K[X])
end Reduced
end
section
def cG (w:f.ARE) (z y:K):=
 (j.h z)^2*(p.r z)^4*w.M1 y+p.xh z*p.xh y*(p.r y)^2*w.M1 z+
 (j.h z)^2*(p.r z)^2*(p.r y)^2*(f.H*j.h y*p.r z*p.ofs z y).derivative
def HZw (w:f.ARE) (z y:K) (s:p.Bux z y):=
 (s.u z)^2*(p.r z)^4*w.M1 y+p.BEK s.u z*p.BEK s.u y*(p.r y)^2*w.M1 z+
 (s.u z)^2*(p.r z)^2*(p.r y)^2*(f.H*j.h y*p.r z*p.ofs z y).derivative
theorem Oyg (w:f.ARE) (z y:K) (s:p.Bux z y) (hz:p.AJK z) (hy:p.AJK y)
  (flat:p.smd s.u z y=0):f.H^2∣p.HZw w z y s:=by
 let m:=(s.u z)^2*(p.r z)^4
 let n:=p.BEK s.u z*p.BEK s.u y*(p.r y)^2
 let u:=(s.u z)^2*(p.r z)^2*(p.r y)^2
 have mf:m.derivative=0:=by simp[m,derivative_mul,uc9,ufG]
 have nf:n.derivative=0:=by
  unfold n
  rw[derivative_mul,show (p.BEK s.u z*p.BEK s.u y).derivative=0 from flat,uc9]
  ring
 have uf:u.derivative=0:=by simp[u,derivative_mul,uc9]
 have v:=hsq (f:=f) _ (u*j.h y*p.r z) (p.Iin z y)
 have e:f.H*(u*j.h y*p.r z)*(p.g*(p.r y*f.msg z+p.r z*f.msg y)+p.ofs z y)=
   m*(f.H*f.b y*f.msg y)+n*(f.H*f.b z*f.msg z)+u*(f.H*j.h y*p.r z*p.ofs z y):=by
  rw[p.br z hz.mem,p.br y hy.mem]
  rw[s.ez,s.ey]
  unfold m n u BEK
  ring
 rw[e,derivative_add,derivative_add,derivative_mul (f:=m),derivative_mul (f:=n),
  derivative_mul (f:=u),mf,nf,uf] at v
 simp only[zero_mul,zero_add] at v
 change f.H^2∣m*w.M1 y+n*w.M1 z+u*(f.H*j.h y*p.r z*p.ofs z y).derivative
 convert dvd_sub v (dvd_add (dvd_mul_of_dvd_right (w.m1 y hy.mem) m)
   (dvd_mul_of_dvd_right (w.m1 z hz.mem) n)) using 1
 linear_combination (m*w.M1 y+n*w.M1 z)*CharTwo.two_eq_zero (R:=K[X])
theorem Bux.flat {p:j.AAA} {z y:K} (s:p.Bux z y) (flat:p.d z y=0):p.smd s.u z y=0:=by
 rw[p.LYd s.u s.ez s.ey] at flat
 exact (mul_eq_zero.mp flat).resolve_left (pow_ne_zero _ s.bn)
theorem Omn (w:f.ARE) (z y:K) (s:p.Bux z y) (hz:p.AJK z) (hy:p.AJK y)
  (oY:(p.r z).natDegree=(p.r y).natDegree) (flat:p.d z y=0):p.HZw w z y s=0:=by
 by_contra n
 have d:=natDegree_le_of_dvd (p.Oyg w z y s hz hy (s.flat flat)) n
 rw[natDegree_pow] at d
 have a:=s.rz
 have b:=s.ry
 have md:((s.u z)^2*(p.r z)^4*w.M1 y).natDegree<=3936782:=by
  apply (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le (w.md1 y hy.mem))).trans
  rw[natDegree_pow,natDegree_pow]
  omega
 have nd:(p.BEK s.u z*p.BEK s.u y*(p.r y)^2*w.M1 z).natDegree<=3936782:=by
  apply (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add
     (natDegree_mul_le (p:=s.u z) (q:=p.r z)) (natDegree_mul_le (p:=s.u y) (q:=p.r y)))) (le_refl _)))
    (w.md1 z hz.mem))).trans
  rw[natDegree_pow]
  omega
 have gd:(f.H*j.h y*p.r z*p.ofs z y).natDegree<=3521458:=by
  have k:(f.H*j.h y*p.r z*p.ofs z y).natDegree<=_:=
   natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
    (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add f.hu (le_refl _)))
     (le_refl _))) (p.LRz z y))
  have:=p.Ld hy
  omega
 have ud:((s.u z)^2*(p.r z)^2*(p.r y)^2*(f.H*j.h y*p.r z*p.ofs z y).derivative).natDegree<=3936782:=by
  apply (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add natDegree_mul_le (le_refl _))) ((natDegree_derivative_le _).trans
   (Nat.sub_le _ _)))).trans
  rw[natDegree_pow,natDegree_pow,natDegree_pow]
  omega
 have x:(p.HZw w z y s).natDegree<=3936782:=
  (natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max md nd)) ud)
 have:=f.hd
 omega
theorem Lc2 (w:f.ARE) (z y:K) (s:p.Bux z y) (hz:p.AJK z) (hy:p.AJK y)
  (oY:(p.r z).natDegree=(p.r y).natDegree) (flat:p.d z y=0):p.cG w z y=0:=by
 have e:=p.Omn w z y s hz hy oY flat
 unfold cG xh
 rw[s.ez,s.ey]
 unfold HZw BEK at e
 rw[s.ey] at e
 linear_combination s.B^2*e
end
section
open Yx
namespace Reduced
variable {p} (v:p.Reduced)
section
def pc (z y:K):=j.h y*p.r z*v.t*v.u z y
def cE (w:f.ARE) (z y:K):=
 p.xh z^2*v.t^2*w.M2 y+p.xh z*p.xh y*v.t^2*w.M2 z+
  j.h z^2*(v.pc z y*j.A).derivative
def cD (w:f.ARE) (z y:K):=v.t^4*p.r y^4*v.cE w z y
def cA (w:f.ARE) (z y:K):=
 j.h z^2*p.r z^6*v.t^6*w.M0 y+p.xh z*p.xh y*p.r y^4*v.t^6*w.M0 z+
 j.h z^2*p.r z^4*v.t^4*v.u z y^2*w.M1 y+
 j.h z^2*p.r z^2*v.t^2*v.u z y^4*w.M2 y+
 j.h z^2*p.r y^4*v.t^4*(v.pc z y*j.Pz z).derivative
def nE (w:f.ARE) (z y:K) (s:p.Bux z y):=
 p.BEK s.u z^2*v.t^2*w.M2 y+p.BEK s.u z*p.BEK s.u y*v.t^2*w.M2 z+
  s.u z^2*(v.pc z y*j.A).derivative
def nD (w:f.ARE) (z y:K) (s:p.Bux z y):=v.t^4*p.r y^4*v.nE w z y s
def nA (w:f.ARE) (z y:K) (s:p.Bux z y):=
 s.u z^2*p.r z^6*v.t^6*w.M0 y+p.BEK s.u z*p.BEK s.u y*p.r y^4*v.t^6*w.M0 z+
 s.u z^2*p.r z^4*v.t^4*v.u z y^2*w.M1 y+
 s.u z^2*p.r z^2*v.t^2*v.u z y^4*w.M2 y+
 s.u z^2*p.r y^4*v.t^4*(v.pc z y*j.Pz z).derivative
theorem Imr (w:f.ARE) (z y:K) (s:p.Bux z y):
 v.cA w z y=s.B^2*v.nA w z y s:=by
 unfold cA nA xh BEK
 rw[s.ez,s.ey]
 ring
theorem Hax (w:f.ARE) (z y:K) (s:p.Bux z y):
 v.cE w z y=s.B^2*v.nE w z y s:=by
 unfold cE nE xh BEK
 rw[s.ez,s.ey]
 ring
theorem O4E (w:f.ARE) (z y:K) (s:p.Bux z y):
 v.cD w z y=s.B^2*v.nD w z y s:=by
 rw[cD,nD,v.Hax w _ _ s,mul_left_comm]
theorem Aud (x:K[X]):(x^6).derivative=0:=by
 rw[show (6:ℕ)=3*2 from rfl,pow_mul,uc9]
theorem O9F (w:f.ARE) (z y:K) (hz:p.AJK z) (hy:p.AJK y)
  (flat:p.d z y=0):(v.cA w z y).derivative=0:=by
 change (p.xh z*p.xh y).derivative=0 at flat
 simp only[cA,derivative_add,derivative_mul,ukK,uc9,
  ufG,Aud,w.Gbw y hy.mem,w.Gbw z hz.mem,w.Itz y hy.mem,
  w.HeT y hy.mem,zero_mul,mul_zero,zero_add,add_zero]
 rw[derivative_mul] at flat
 rw[flat]
 linear_combination p.r y^4*v.t^4*j.h z^2*(v.pc z y).derivative*(j.Pz z).derivative*CharTwo.two_eq_zero (R:=K[X])
theorem O9G (w:f.ARE) (z y:K) (hz:p.AJK z) (hy:p.AJK y)
  (flat:p.d z y=0):(v.cE w z y).derivative=0:=by
 change (p.xh z*p.xh y).derivative=0 at flat
 simp only[cE,derivative_add,derivative_mul,ukK,uc9,
  w.HeT y hy.mem,w.HeT z hz.mem,zero_mul,mul_zero,zero_add,add_zero]
 rw[derivative_mul] at flat
 rw[flat]
 linear_combination j.h z^2*(v.pc z y).derivative*j.A.derivative*CharTwo.two_eq_zero (R:=K[X])
theorem Rta (z y:K) (flat:p.d z y=0) (P Q:K[X]):
  j.h z^2*(j.h y*(p.r z*v.t*Q)*(p.r y*v.t*P+v.u z y*Q)*
   p.form y (p.r y*v.t*P+v.u z y*Q) (p.r z*v.t*Q)).derivative=
  p.xh z*p.xh y*p.r y^4*v.t^6*(j.h z*Q*P*p.form z P Q).derivative+
   j.h z^2*p.r y^4*v.t^4*Q^2*(v.pc z y*p.form z P Q).derivative:=by
 let m:=p.xh z*p.xh y*p.r y^4*v.t^6
 let n:=j.h z^2*p.r y^4*v.t^4*Q^2
 have mf:m.derivative=0:=by
  rw[show m=(p.xh z*p.xh y)*p.r y^4*v.t^6 from rfl,
   derivative_mul,derivative_mul,show (p.xh z*p.xh y).derivative=0 from flat,
   ufG,Aud]
  ring
 have nf:n.derivative=0:=by simp[n,derivative_mul,ufG,uc9]
 rw[v.GTa]
 let Z0:=j.h y*(p.r z*v.t*Q)*(p.r y*v.t*P+v.u z y*Q)*(p.r y^4*v.t^4*p.form z P Q)
 have e:j.h z^2*Z0=m*(j.h z*Q*P*p.form z P Q)+n*(v.pc z y*p.form z P Q):=by
  unfold Z0 m n pc xh
  ring
 have d:=congrArg derivative e
 rw[derivative_mul (f:=j.h z^2),uc9,derivative_add,derivative_mul (f:=m),
   derivative_mul (f:=n),mf,nf,zero_mul,zero_add,zero_mul,zero_add,zero_mul,zero_add] at d
 exact d
end
section
theorem Ote (z y:K) (P Q:K[X]):
  (v.pc z y*p.form z P Q).derivative=
   (v.pc z y*j.A).derivative*P^4+(p.r z)^2*P^2*Q^2*v.t^2*
   (f.H*j.h y*p.r z*p.ofs z y).derivative+(v.pc z y*j.Pz z).derivative*Q^4:=by
 have b:v.pc z y*(f.H*p.g*p.r z^2*P^2*Q^2)=
   (p.r z^2*P^2*Q^2*v.t^2)*(f.H*j.h y*p.r z*p.ofs z y):=by
  unfold pc
  linear_combination j.h y*p.r z^3*v.t*P^2*Q^2*f.H*v.gu z y
 have flat:(p.r z^2*P^2*Q^2*v.t^2).derivative=0:=by
  simp[derivative_mul,uc9]
 rw[form,mul_add,mul_add,b,<-mul_assoc (v.pc z y) j.A,
   <-mul_assoc (v.pc z y) (j.Pz z),derivative_add,derivative_add,
   derivative_mul (g:=P^4),derivative_mul (g:=Q^4),
   derivative_mul (f:=p.r z^2*P^2*Q^2*v.t^2),flat,ufG,ufG]
 ring
theorem pull (w:f.ARE) (z y:K) (s:p.Bux z y) (hz:p.AJK z) (hy:p.AJK y)
  (oY:(p.r z).natDegree=(p.r y).natDegree) (flat:p.d z y=0) (P Q:K[X]):
 j.h z^2*p.con w y (p.r y*v.t*P+v.u z y*Q) (p.r z*v.t*Q)+
  p.xh z*p.xh y*p.r y^4*v.t^6*p.con w z P Q=
  v.cA w z y*Q^6+v.cD w z y*P^4*Q^2:=by
 have d:=v.Rta z y flat P Q
 rw[v.Ote] at d
 have e:=p.Lc2 w z y s hz hy oY flat
 unfold cG at e
 unfold con cA cD cE
 rw[show p.xh z^2=(j.h z)^2*(p.r z)^2 by rw[xh,mul_pow]]
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow (p.r y*v.t*P) _ 2 2,
   add_pow_char (p.r y*v.t*P) _ 2]
 linear_combination d+v.t^6*p.r y^2*P^2*Q^4*e+
  p.xh z*p.xh y*p.r y^4*v.t^6*(j.h z*Q*P*p.form z P Q).derivative*
  CharTwo.two_eq_zero (R:=K[X])
theorem OnB (z y:K) (hz:p.AJK z) {a:K[X]}
  (eq:pi (f:=f) z=a^2):f.H∣a*v.eta z y:=by
 have b:f.H^2∣f.a z*(v.eta z y^2)^2:=by
  rw[j.ea _ hz.mem,mul_assoc,<-pow_mul]
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by decide:2<=3)).trans (v.Pjg z y)) _
 have c:=Rqx eq.symm b
 apply (f.hs.dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[mul_pow]
 exact c.trans (mul_dvd_mul (dvd_pow_self _ (by decide:2≠0)) dvd_rfl)
theorem LKa (w:f.ARE) (z y:K) (s:p.Bux z y) (hz:p.AJK z) (hy:p.AJK y)
  (oY:(p.r z).natDegree=(p.r y).natDegree) (flat:p.d z y=0):
  f.H^4∣(pi (f:=f) z)^4*(v.nA w z y s+v.nD w z y s*(f.msg z)^4):=by
 obtain ⟨a,eq⟩:=(uiP _).mp (G1s (f.a z))
 let P:=p.r y*v.t*f.msg z+v.u z y
 let Q:=p.r z*v.t
 have h:f.H∣a*P+(a*Q)*f.msg y:=by
  convert v.OnB z y hz eq using 1
  unfold P Q eta
  ring
 have h1:=p.LRO w y hy.mem (a*P) (a*Q) h
 rw[p.Eqz] at h1
 have h2':f.H^4∣p.con w z (f.msg z) 1:=
  p.LRO w z hz.mem _ _ (by rw[one_mul,CharTwo.add_self_eq_zero];exact dvd_zero _)
 have e:=v.pull w z y s hz hy oY flat (f.msg z) 1
 simp only[one_pow,mul_one] at e
 rw[v.Imr w _ _ s,v.O4E w _ _ s,mul_assoc (s.B^2),<-mul_add,
   xh,xh,s.ez,s.ey] at e
 have en:(s.u z)^2*p.con w y P Q+
   p.BEK s.u z*p.BEK s.u y*p.r y^4*v.t^6*p.con w z (f.msg z) 1=
   v.nA w z y s+v.nD w z y s*(f.msg z)^4:=by
  apply mul_left_cancel₀ (pow_ne_zero 2 s.bn)
  unfold P Q BEK
  linear_combination e
 rw[<-en,mul_add]
 apply dvd_add
 .rw[mul_left_comm]
  apply dvd_mul_of_dvd_right
  rw[pi,eq,<-pow_mul]
  exact h1.trans (mul_dvd_mul (pow_dvd_pow a (by decide:6<=2*4)) dvd_rfl)
 exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h2' _) _
end
end Reduced
end
end AAA
end vP
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitLinScale60

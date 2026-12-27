import ProximityPrize.SubmissionBinaryLower.LinPiece60
set_option Elab.async false

set_option linter.all false

section UnitLinScale60
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
namespace Pencil
variable {j} (p:j.Pencil)
section
theorem hsq (V U:K[X]) (h:f.H∣V):f.H^2∣(f.H*U*V).derivative:=by
 obtain ⟨W,e⟩:=h
 rw[e,show f.H*U*(f.H*W)=f.H^2*(U*W) by ring,derivative_mul,
    derivative_square,zero_mul,zero_add]
 exact dvd_mul_right _ _
section
structure Kept (z:K) where
 good:p.Good z
 M:K[X]
 md:M.natDegree+2*(p.r z).natDegree+669940≤2*f.H.natDegree
 hit:f.H^2∣M+(f.H*p.g*j.h z*f.msg z).derivative
theorem keep (r:f.Rich) (md:∀c∈S,(r.M1 c).natDegree+669940≤2*f.H.natDegree) (z:K) (hz:p.Good z) (dvd:(p.r z)^2∣r.M1 z):
  Nonempty (p.Kept z):=by
 obtain ⟨M,eq⟩:=dvd
 refine ⟨hz,M,?_,?_⟩
 ·by_cases n:M=0
  ·rw[n,natDegree_zero]
   have:=hz.rg
   have:=f.hd
   omega
  have d:=md z hz.mem
  rw[eq,natDegree_mul (pow_ne_zero _ hz.rn) n,natDegree_pow] at d
  omega
 ·have e:=r.m1 z hz.mem
  rw[eq,p.br z hz.mem,show f.H*(j.h z*p.g*p.r z^2)*f.msg z=
    (p.r z)^2*(f.H*p.g*j.h z*f.msg z) by ring,derivative_mul,
    derivative_square,zero_mul,zero_add,←mul_add] at e
  exact (hz.cop.symm.pow).dvd_of_dvd_mul_left e
def ofs (z y:K):=(x q z+x q y)*p.L
theorem ofs_deg (z y:K):(p.ofs z y).natDegree≤ p.L.natDegree:=by
 unfold ofs x
 apply natDegree_mul_le.trans
 rw[←map_add,natDegree_C,zero_add]
theorem ofs_hit (z y:K):
  f.H∣ p.g*(p.r y*f.msg z+p.r z*f.msg y)+p.ofs z y:=by
 convert dvd_mul_of_dvd_right p.hit (x q z+x q y) using 1
 unfold ofs Pencil.r msg x
 linear_combination p.g*(p.r₀*f.Y0+C (z^q)*C (y^q)*p.r₁*f.Y1)*
  CharTwo.two_eq_zero (R:=K[X])
def pair {z y:K} (a:p.Kept z) (b:p.Kept y):=
 p.xh y*a.M+p.xh z*b.M+(f.H*j.h z*j.h y*p.ofs z y).derivative
theorem pair_congr {z y:K} (a:p.Kept z) (b:p.Kept y):
  f.H^2∣p.pair a b+f.H*(p.g*((p.xh y).derivative*j.h z*f.msg z+
   (p.xh z).derivative*j.h y*f.msg y)):=by
 have v:=hsq (f:=f) _ (j.h z*j.h y) (p.ofs_hit z y)
 rw[show f.H*(j.h z*j.h y)*(p.g*(p.r y*f.msg z+p.r z*f.msg y)+p.ofs z y)=
    p.xh y*(f.H*p.g*j.h z*f.msg z)+p.xh z*(f.H*p.g*j.h y*f.msg y)+f.H*j.h z*j.h y*p.ofs z y
    by unfold xh;ring,derivative_add,derivative_add,
    derivative_mul (f:=p.xh y),derivative_mul (f:=p.xh z)] at v
 have d:=dvd_add (dvd_mul_of_dvd_right a.hit (p.xh y))
   (dvd_mul_of_dvd_right b.hit (p.xh z))
 convert dvd_sub v d using 1
 unfold pair
 linear_combination  (p.xh y*a.M+p.xh z*b.M)*CharTwo.two_eq_zero (R:=K[X])
theorem pair_solve {z y:K} (a:p.Kept z) (b:p.Kept y):
  ∃Q:K[X],p.pair a b=f.H*Q ∧
   f.H∣(p.r z*Q+(p.xh z).derivative*j.h y*p.ofs z y)+p.g*p.d z y*f.msg z:=by
 have e:=p.pair_congr a b
 obtain ⟨Q,eq⟩:=(dvd_add_left (dvd_mul_right f.H _)).mp
  ((dvd_pow_self _ (by decide:2≠0)).trans e)
 rw[eq,←mul_add,sq] at e
 have d:=(mul_dvd_mul_iff_left f.hn).mp e
 refine ⟨Q,eq,?_⟩
 convert dvd_add (dvd_mul_of_dvd_right d (p.r z))
   (dvd_mul_of_dvd_right (p.ofs_hit z y) ((p.xh z).derivative*j.h y)) using 1
 rw[Pencil.d,derivative_mul]
 have h:p.xh z=j.h z*p.r z:=rfl
 have h2:p.xh y=j.h y*p.r y:=rfl
 unfold xh
 linear_combination -(p.g*p.r z*(j.h z*p.r z).derivative*j.h y*f.msg y)*
   CharTwo.two_eq_zero (R:=K[X])
end
section
/-- The two differentiated terms cancel the derivative of the shared
factor in characteristic two, including along the contact grid. -/
private theorem combine66 (U V R:K[X]):
 R*(U*V).derivative+(U*R).derivative*V=U*(V*R).derivative:=by
 simp only [derivative_mul]
 linear_combination (U.derivative*V*R)*CharTwo.two_eq_zero (R:=K[X])

private theorem flat66 {D H B:K[X]} (dh:D∣H) (db:D∣B) (P:K[X]):
 D^2∣(H*B*P).derivative:=by
 obtain ⟨h,rfl⟩:=dh
 obtain ⟨b,rfl⟩:=db
 rw[show D*h*(D*b)*P=D^2*(h*b*P) by ring,derivative_mul,show (D^2).derivative=0 by rw[derivative_pow]; simp [CharTwo.two_eq_zero],zero_mul,zero_add]
 exact dvd_mul_right _ _

private theorem overlap66 {H B M N U V F G Q R S O:K[X]}
 (a:H^2∣M+(H*B*F).derivative) (b:H^2∣N+(H*B*G).derivative)
 (eq:B*V*S*M+B*U*R*N+(H*(B*U)*(B*V)*O).derivative=H*Q)
 (D:K[X]) (dh:D∣H) (db:D∣B):
 B*D^2∣H*(R*Q+(B*U*R).derivative*(B*V)*O):=by
 have mm:D^2∣M:=(dvd_add_left (flat66 dh db F)).mp ((pow_dvd_pow_of_dvd dh _).trans a)
 have nn:D^2∣N:=(dvd_add_left (flat66 dh db G)).mp ((pow_dvd_pow_of_dvd dh _).trans b)
 have eq1:H*(R*Q+(B*U*R).derivative*(B*V)*O)=
   B*(R*V*S*M+R*U*R*N)+
   (R*((B*U)*(H*(B*V)*O)).derivative+(B*U*R).derivative*(H*(B*V)*O)):=by
  rw[show (B*U)*(H*(B*V)*O)=H*(B*U)*(B*V)*O by ring]
  linear_combination -R*eq
 rw[eq1,combine66,show H*(B*V)*O*R=H*B*(V*O*R) by ring]
 exact dvd_add (mul_dvd_mul_left _ (dvd_add (dvd_mul_of_dvd_right mm _) (dvd_mul_of_dvd_right nn _)))
  (mul_dvd_mul (dvd_mul_right _ _) (flat66 dh db _))

theorem pair_kill (hard:f.Hard) {z y:K} (a:p.Kept z) (b:p.Kept y) (same:(p.r z).natDegree=(p.r y).natDegree)
 (less:(j.h y).natDegree≤(j.h z).natDegree)
 (B u v:K[X]) (eu:j.h z=B*u) (ev:j.h y=B*v) (cop:IsCoprime u (Ndom*p.q0)):
  p.d z y=0:=by
 by_contra ng
 obtain ⟨Q,eq,hit⟩:=p.pair_solve a b
 let V:=p.r z*Q+(p.xh z).derivative*j.h y*p.ofs z y
 let W:=p.g*p.d z y
 have hd:=f.hd
 have hu:=f.hu
 have lo:f.H.natDegree+f.low51=2097152:=by unfold low51;omega
 have bg:=(p.joint60 hard a.good).2.2
 have ld:=p.ld60 hard a.good
 have od:=p.ofs_deg z y
 have wd:W.natDegree+f.low51≤378641+(j.h z).natDegree:=by
  have ww:W.natDegree≤_:=natDegree_mul_le.trans (Nat.add_le_add (le_refl p.g.natDegree) (p.dd z y))
  omega
 have vd:V.natDegree+f.low51≤1427221+(j.h z).natDegree:=by
  apply Nat.add_le_of_le_sub (by omega)
  apply (natDegree_add_le _ _).trans
  apply max_le
  ·by_cases n:Q=0
   ·simp[n]
   have h:=(natDegree_add_le _ _).trans (max_le_max
    ((natDegree_add_le _ _).trans (max_le_max
     (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=j.h y) (q:=p.r y)) (le_refl a.M.natDegree)))
     (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=j.h z) (q:=p.r z)) (le_refl b.M.natDegree)))))
    ((natDegree_derivative_le (f.H*j.h z*j.h y*p.ofs z y)).trans ((Nat.sub_le _ _).trans
     (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add natDegree_mul_le (le_refl _))) od)))))
   change (p.pair a b).natDegree≤_ at h
   rw[eq,natDegree_mul f.hn n] at h
   have:=a.md
   have:=b.md
   apply natDegree_mul_le.trans
   omega
  ·apply (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
    (Nat.add_le_add ((natDegree_derivative_le (p.xh z)).trans
     ((Nat.sub_le _ _).trans (natDegree_mul_le (p:=j.h z) (q:=p.r z)))) (le_refl _))) od)).trans
   omega
 have dv:=pow_dvd_pow_of_dvd hit 2
 rw[add_pow_char _ _ 2,mul_pow W] at dv
 have bt:B^2∣W:=by
  apply dvd_mul_of_dvd_right
  unfold d xh
  rw[eu,ev,show B*u*p.r z*(B*v*p.r y)=B^2*(u*p.r z*(v*p.r y)) by ring,
     derivative_mul,derivative_square,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have bn:∀D:K[X],D∣f.H → D∣B → B*D^2∣f.H*V:=by
  unfold V xh
  rw[eu,ev]
  apply overlap66 (M:=a.M) (N:=b.M) (S:=p.r y)
    (F:=p.g*u*f.msg z) (G:=p.g*v*f.msg y)
  ·have h:=a.hit
   rw[eu,show f.H*p.g*(B*u)*f.msg z=f.H*B*(p.g*u*f.msg z) by ring] at h
   exact h
  ·have h:=b.hit
   rw[ev,show f.H*p.g*(B*v)*f.msg y=f.H*B*(p.g*v*f.msg y) by ring] at h
   exact h
  ·rw[←eq,pair,xh,xh,eu,ev]
 exact p.short60 hard a.good V W (mul_ne_zero p.gn ng) vd wd B u eu cop bt bn dv
end
end
section
variable (u:K→K[X]) {A:K[X]}
def smxh (z:K):=u z*p.r z
def smd (z y:K):=(p.smxh u z*p.smxh u y).derivative
def smwt (z y:K):=(p.r z)^2*(p.r y)^2*p.smd u z y
def smw (z y t:K):=u z*p.smd u y t
theorem smdflat (z y:K):(p.smd u z y).derivative=0:=derivative_twice_zero _
theorem smwtflat (z y:K):(p.smwt u z y).derivative=0:=by
 simp[smwt,derivative_mul,p.smdflat,derivative_square]
theorem smdd (z y:K):(p.smd u z y).natDegree≤(u z).natDegree+(p.r z).natDegree+
  ((u y).natDegree+(p.r y).natDegree):=
 ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans (natDegree_mul_le.trans
  (Nat.add_le_add natDegree_mul_le natDegree_mul_le))
theorem smwd (z y t:K):(p.smw u z y t).natDegree≤(u z).natDegree+
  ((u y).natDegree+(p.r y).natDegree+((u t).natDegree+(p.r t).natDegree)):=
 natDegree_mul_le.trans (Nat.add_le_add (le_refl _) (p.smdd u y t))
theorem smd_eq {z y:K} (ez:j.h z=A*u z) (ey:j.h y=A*u y):p.d z y=A^2*p.smd u z y:=by
 unfold d xh
 rw[ez,ey,show A*u z*p.r z*(A*u y*p.r y)=A^2*(p.smxh u z*p.smxh u y) by unfold smxh;ring,
  derivative_mul,derivative_square,zero_mul,zero_add]
 rfl
theorem smwtd {z y:K} (hz:p.Good z) (hy:p.Good y)
 (ez:j.h z=A*u z) (ey:j.h y=A*u y) (cz:IsCoprime (u z) (Ndom*p.q0))
 (cy:IsCoprime (u y) (Ndom*p.q0)):(p.smwt u z y).natDegree≤601704:=by
 apply natDegree_mul_le.trans
 have d:=(natDegree_mul_le (p:=(p.r z)^2) (q:=(p.r y)^2))
 rw[natDegree_pow,natDegree_pow] at d
 have:=hz.rem60 _ _ ez cz
 have:=hy.rem60 _ _ ey cy
 have:=p.smdd u z y
 omega
def eTri (z y t:K):=p.smw u z y t+p.smw u y t z+p.smw u t z y
def fTri (z y t:K):=x q z*p.smw u z y t+x q y*p.smw u y t z+x q t*p.smw u t z y
def rTri (z y t:K):=(p.r z)^2*(p.r y)^2*(p.r t)^2
theorem rTriFlat (z y t:K):(p.rTri z y t).derivative=0:=by
 simp[rTri,derivative_mul,derivative_square]
theorem pencil_relation (z y t:K):
  p.r₀*p.eTri u z y t+p.r₁*p.fTri u z y t=0:=by
 have r:p.smxh u z*p.smd u y t+p.smxh u y*p.smd u t z+p.smxh u t*p.smd u z y=0:=by
  rw[smd,smd,smd,derivative_mul,derivative_mul,derivative_mul]
  linear_combination (p.smxh u z*p.smxh u y*(p.smxh u t).derivative+
   p.smxh u y*p.smxh u t*(p.smxh u z).derivative+p.smxh u t*p.smxh u z*(p.smxh u y).derivative)*
   CharTwo.two_eq_zero (R:=K[X])
 unfold eTri fTri smw
 unfold smxh Pencil.r at r
 linear_combination r
theorem tri_b (z y t:K): ∃B:K[X],
  p.eTri u z y t=p.r₁*B∧p.fTri u z y t=p.r₀*B:=by
 obtain ⟨u0,v,c⟩:=p.cop
 refine ⟨u0*p.fTri u z y t+v*p.eTri u z y t,?_,?_⟩
 ·have h:=p.pencil_relation u z y t
  rw[show p.r₁*(u0*p.fTri u z y t+v*p.eTri u z y t)=
   u0*(p.r₁*p.fTri u z y t)+v*p.r₁*p.eTri u z y t by ring,
   (eq_neg_of_add_eq_zero_right h).trans (CharTwo.neg_eq _)]
  linear_combination -p.eTri u z y t*c
 ·have h:=p.pencil_relation u z y t
  rw[show p.r₀*(u0*p.fTri u z y t+v*p.eTri u z y t)=
   v*(p.r₀*p.eTri u z y t)+u0*p.r₀*p.fTri u z y t by ring,
   (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)]
  linear_combination -p.fTri u z y t*c
theorem tri_hit (z y t:K) {B:K[X]}
  (e:p.eTri u z y t=p.r₁*B) (b:p.fTri u z y t=p.r₀*B):
  f.H∣ p.g*(p.smw u z y t*f.msg z+p.smw u y t z*f.msg y+p.smw u t z y*f.msg t)+B*p.L:=by
 convert dvd_mul_of_dvd_right p.hit B using 1
 have h:p.smw u z y t*f.msg z+p.smw u y t z*f.msg y+p.smw u t z y*f.msg t =
   p.eTri u z y t*f.Y0+p.fTri u z y t*f.Y1:=by
  unfold msg eTri fTri x
  ring
 rw[h,e,b]
 ring
theorem tri_degree (z y t:K) (hz:p.Good z) (hy:p.Good y) (ht:p.Good t)
  (ez:j.h z=A*u z) (ey:j.h y=A*u y) (et:j.h t=A*u t)
  (cz:IsCoprime (u z) (Ndom*p.q0)) (cy:IsCoprime (u y) (Ndom*p.q0)) (ct:IsCoprime (u t) (Ndom*p.q0)) {B:K[X]}
  (e:p.eTri u z y t=p.r₁*B) (b:p.fTri u z y t=p.r₀*B):
  (p.rTri z y t*(f.H*(A*B)*p.L).derivative).natDegree<2*f.H.natDegree:=by
 have hd:=f.hd
 by_cases n:B=0
 ·rw[n,mul_zero,mul_zero,zero_mul,map_zero,mul_zero,natDegree_zero]
  omega
 let k:=max (max (p.smw u z y t).natDegree (p.smw u y t z).natDegree) (p.smw u t z y).natDegree
 have ed:(p.eTri u z y t).natDegree≤ k:=
  (natDegree_add_le _ _).trans (max_le_max (natDegree_add_le _ _) (le_refl _))
 have xd (a:K) (W:K[X]):(x q a*W).natDegree≤ W.natDegree:=by
  apply natDegree_mul_le.trans
  rw[x,natDegree_C,zero_add]
 have fd:(p.fTri u z y t).natDegree≤ k:=
  (natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans
   (max_le_max (xd _ _) (xd _ _))) (xd _ _))
 have rd (a:K) (ha:p.Good a):(p.r a).natDegree+B.natDegree≤ k:=by
  rw[←natDegree_mul ha.rn n,Pencil.r,add_mul,mul_assoc,←e,←b]
  exact (natDegree_add_le _ _).trans (max_le fd ((xd _ _).trans ed))
 have td:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add (natDegree_mul_le (p:=(p.r z)^2) (q:=(p.r y)^2))
    (le_refl ((p.r t)^2).natDegree))) ((natDegree_derivative_le (f.H*(A*B)*p.L)).trans
    ((Nat.sub_le _ _).trans (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (le_refl _) natDegree_mul_le)) (le_refl _))))))
 rw[natDegree_pow,natDegree_pow,natDegree_pow] at td
 apply lt_of_le_of_lt td
 have rem {a:K} (ha:p.Good a) (ea:j.h a=A*u a) (ca:IsCoprime (u a) (Ndom*p.q0)):
    p.L.natDegree+A.natDegree+(u a).natDegree+(p.r a).natDegree+632274≤f.H.natDegree ∧
    (u a).natDegree+3*(p.r a).natDegree≤300852:=by
  have n:=j.hn a ha.mem
  rw[ea] at n
  have h:=p.Ld51 ha
  rw[ea,natDegree_mul (left_ne_zero_of_mul n) (right_ne_zero_of_mul n)] at h
  have:=ha.rem60 _ _ ea ca
  omega
 have:=rem hz ez cz
 have:=rem hy ey cy
 have:=rem ht et ct
 have:=p.smwd u z y t
 have:=p.smwd u y t z
 have:=p.smwd u t z y
 have dz:=rd z hz
 have dy:=rd y hy
 have dt:=rd t ht
 unfold k at dz dy dt
 omega
theorem tri_eq (r:f.Rich) (md:∀c∈S,(r.M1 c).natDegree+669940≤2*f.H.natDegree) (z y t:K) (hz:p.Good z) (hy:p.Good y) (ht:p.Good t)
  (ez:j.h z=A*u z) (ey:j.h y=A*u y) (et:j.h t=A*u t)
  (cz:IsCoprime (u z) (Ndom*p.q0)) (cy:IsCoprime (u y) (Ndom*p.q0)) (ct:IsCoprime (u t) (Ndom*p.q0)) {B:K[X]}
  (e:p.eTri u z y t=p.r₁*B) (b:p.fTri u z y t=p.r₀*B):
  p.smwt u y t*r.M1 z+p.smwt u t z*r.M1 y+p.smwt u z y*r.M1 t+
  p.rTri z y t*(f.H*(A*B)*p.L).derivative=0:=by
 let R:=p.rTri z y t
 let m:=p.smw u z y t*f.msg z+p.smw u y t z*f.msg y+p.smw u t z y*f.msg t
 have v:=hsq (f:=f) _ (A*R) (p.tri_hit u z y t e b)
 have f1:f.H*(A*R)*(p.g*m+B*p.L)=p.smwt u y t*(f.H*f.b z*f.msg z)+
   p.smwt u t z*(f.H*f.b y*f.msg y)+p.smwt u z y*(f.H*f.b t*f.msg t)+R*(f.H*(A*B)*p.L):=by
  rw[p.br z hz.mem,p.br y hy.mem,p.br t ht.mem,ez,ey,et]
  unfold smwt R m smw rTri
  ring
 change f.H^2∣(f.H*(A*R)*(p.g*m+B*p.L)).derivative at v
 have rf:R.derivative=0:=p.rTriFlat _ _ _
 rw[f1,derivative_add,derivative_add,derivative_add,
   derivative_mul (f:=p.smwt u y t),derivative_mul (f:=p.smwt u t z),derivative_mul (f:=p.smwt u z y),
   p.smwtflat,p.smwtflat,p.smwtflat,derivative_mul (f:=R),rf] at v
 simp only[zero_mul,zero_add] at v
 have d:=dvd_add (dvd_add (dvd_mul_of_dvd_right (r.m1 z hz.mem) (p.smwt u y t))
   (dvd_mul_of_dvd_right (r.m1 y hy.mem) (p.smwt u t z)))
   (dvd_mul_of_dvd_right (r.m1 t ht.mem) (p.smwt u z y))
 have dd:f.H^2∣p.smwt u y t*r.M1 z+p.smwt u t z*r.M1 y+p.smwt u z y*r.M1 t+
    R*(f.H*(A*B)*p.L).derivative:=by
  convert dvd_sub v d using 1
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  linear_combination -(p.smwt u y t*(f.H*f.b z*f.msg z).derivative+
   p.smwt u t z*(f.H*f.b y*f.msg y).derivative+
   p.smwt u z y*(f.H*f.b t*f.msg t).derivative)*CharTwo.two_eq_zero (R:=K[X])
 by_contra n
 have d2:=natDegree_le_of_dvd dd n
 rw[natDegree_pow] at d2
 have hd:=f.hd
 have step {a b c:K} (ha:p.Good a) (hb:p.Good b) (hc:p.Good c)
   (ea:j.h a=A*u a) (eb:j.h b=A*u b) (ca:IsCoprime (u a) (Ndom*p.q0))
   (cb:IsCoprime (u b) (Ndom*p.q0)):
   (p.smwt u a b*r.M1 c).natDegree<2*f.H.natDegree:=by
  apply lt_of_le_of_lt natDegree_mul_le
  have:=p.smwtd u ha hb ea eb ca cb
  have:=md c hc.mem
  omega
 have h (u v:K[X]) (hu:u.natDegree<2*f.H.natDegree) (hv:v.natDegree<2*f.H.natDegree):
   (u+v).natDegree<2*f.H.natDegree:=lt_of_le_of_lt (natDegree_add_le u v) (max_lt hu hv)
 exact (not_lt_of_ge d2) (h _ _ (h _ _ (h _ _ (step hy ht hz ey et cy ct) (step ht hz hy et ez ct cz))
   (step hz hy ht ez ey cz cy)) (p.tri_degree u z y t hz hy ht ez ey et cz cy ct e b))
theorem tri_dvd (r:f.Rich) (md:∀c∈S,(r.M1 c).natDegree+669940≤2*f.H.natDegree) (z y t:K) (hz:p.Good z) (hy:p.Good y) (ht:p.Good t)
  (ez:j.h z=A*u z) (ey:j.h y=A*u y) (et:j.h t=A*u t)
  (cz:IsCoprime (u z) (Ndom*p.q0)) (cy:IsCoprime (u y) (Ndom*p.q0)) (ct:IsCoprime (u t) (Ndom*p.q0))
  (cop:IsCoprime (p.r z) (p.smwt u y t)):(p.r z)^2∣r.M1 z:=by
 obtain ⟨B,e,b⟩:=p.tri_b u z y t
 have eq:=p.tri_eq u r md z y t hz hy ht ez ey et cz cy ct e b
 rw[add_assoc,add_assoc] at eq
 apply cop.pow_left.dvd_of_dvd_mul_left
 rw[(eq_neg_of_add_eq_zero_left eq).trans (CharTwo.neg_eq _)]
 exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _))
end
section
theorem select_generic (hq:q=1∨q=2) (U:Finset K):
  ∃V⊆U,U.card≤ V.card+1∧∀ z∈V,∀ y∈V,(p.r z).natDegree=(p.r y).natDegree:=by
 rcases U.eq_empty_or_nonempty with h|h
 ·exact ⟨U,Finset.Subset.rfl,by omega,by simp[h]⟩
 obtain ⟨v,hv,m⟩:=Finset.exists_min_image U (fun z=> (p.r z).natDegree) h
 refine ⟨U.erase v,Finset.erase_subset _ _,?_,?_⟩
 ·rw[Finset.card_erase_of_mem hv];omega
 have cap (z:K) (hz:z∈U.erase v) (y:K):(p.r y).natDegree≤(p.r z).natDegree:=by
  obtain ⟨n,w⟩:=Finset.mem_erase.mp hz
  have unit:IsUnit (x q z-x q v):=by
   have e:(x q z-x q v)^2=zc47 q z-zc47 q v:=by
    rw[sub_eq_add_neg,CharTwo.neg_eq,sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2]
    rfl
   have u:=zc47_unit hq n
   rw[←e,sq] at u
   exact isUnit_of_mul_isUnit_left u
  have d:p.r₁.natDegree≤(p.r z).natDegree:=by
   have h1:p.r z-p.r v=(x q z-x q v)*p.r₁:=by unfold Pencil.r;ring
   by_cases fn:p.r₁=0
   ·simp[fn]
   have eq:=natDegree_sub_le (p.r z) (p.r v)
   rw[h1,natDegree_mul unit.ne_zero fn] at eq
   have:=m z w
   omega
  rw[show p.r y=p.r z+(x q y-x q z)*p.r₁ by unfold Pencil.r;ring]
  apply (natDegree_add_le _ _).trans
  apply max_le (le_refl _)
  apply natDegree_mul_le.trans
  rwa [x,x,←map_sub,natDegree_C,zero_add]
 exact fun z hz y hy=> le_antisymm (cap y hy z) (cap z hz y)
end
section
structure Strip (z y:K) where
 B:K[X]
 u:K→K[X]
 bn:B≠0
 ez:j.h z=B*u z
 ey:j.h y=B*u y
 rz:(u z).natDegree+2*(p.r z).natDegree≤200568
 ry:(u y).natDegree+2*(p.r y).natDegree≤200568
 nz:100*(u z).natDegree≤7754671+72*f.low51
 ny:100*(u y).natDegree≤7754671+72*f.low51
 cop:IsCoprime (p.r z) B
structure FlatFamily where
 U:Finset K
 size:52000000≤ U.card
 loss:S.card≤ U.card+500000000
 good: ∀z∈U,p.Good z
 same: ∀z∈U,∀y∈U,(p.r z).natDegree=(p.r y).natDegree
 flat: ∀z∈U,∀y∈U,p.d z y=0
 strip:∀z∈U,∀y∈U,Nonempty (p.Strip z y)
theorem flatFamily (hard:f.Hard) (pa:Span47.Param47 S 84 f.a) (hq:q=1∨q=2) (sz:1000000000≤ S.card):
  Nonempty p.FlatFamily:=by
 obtain ⟨U,szU,good⟩:=p.good_many hard hq (by omega)
 obtain ⟨V₀,sub₀,szV₀,same₀⟩:=p.select_generic hq U
 have qd:p.q0.natDegree≤_:=((natDegree_derivative_le (j.A*f.H*p.g)).trans (Nat.sub_le _ _)).trans
   (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add j.ad f.hu)) p.gd))
 have cap:=(natDegree_mul_le (p:=Ndom) (q:=p.q0)).trans (Nat.add_le_add locator_degree.le qd)
 obtain ⟨V₁,sub₁,szV₁,B,m,bn,all⟩:=select60 j pa _ (mul_ne_zero ndomN p.qn) V₀
  (fun z hz=>(good z (sub₀ hz)).mem) (by omega)
 obtain ⟨b,hb⟩:=Finset.card_pos.mp (show 0<V₁.card by omega)
 have bd:=(natDegree_le_of_dvd (show B∣j.h b from ⟨_,(all _ hb).1⟩)
   (j.hn b (good _ (sub₀ (sub₁ hb))).mem)).trans (good _ (sub₀ (sub₁ hb))).hw
 obtain ⟨V,sub₂,szV,cb⟩:=p.clean hq V₁ _ bn
 have sub':=sub₂.trans sub₁
 have keys:=fun z (hz:z∈V)=>all z (sub₂ hz)
 have sub:=sub'.trans sub₀
 have same:∀ z∈V,∀ y∈V,(p.r z).natDegree=(p.r y).natDegree:=
   fun _ hz _ hy=>same₀ _ (sub' hz) _ (sub' hy)
 have g: ∀ z∈V,p.Good z:=fun z hz=> good z (sub hz)
 have strips (z:K) (hz:z∈V) (y:K) (hy:y∈V):Nonempty (p.Strip z y):=
  ⟨B,m,bn,(keys z hz).1,(keys y hy).1,
   (g z hz).rem60 _ _ (keys z hz).1 (keys z hz).2,
   (g y hy).rem60 _ _ (keys y hy).1 (keys y hy).2,
   (p.net65 hard (g z hz) B _ (keys z hz).1 (keys z hz).2).2,
   (p.net65 hard (g y hy) B _ (keys y hy).1 (keys y hy).2).2,cb z hz⟩
 by_cases flat: ∀z∈V,∀y∈V,p.d z y=0
 ·exact ⟨V,by omega,by omega,g,same,flat,strips⟩
 push Not at flat
 obtain ⟨y,hy,t,ht,n⟩:=flat
 obtain ⟨ey,cy⟩:=keys y hy
 obtain ⟨et,ct⟩:=keys t ht
 rw[p.smd_eq m ey et] at n
 have e:p.smwt m y t≠0:=mul_ne_zero (mul_ne_zero
   (pow_ne_zero _ (g _ hy).rn) (pow_ne_zero _ (g _ ht).rn)) (right_ne_zero_of_mul n)
 obtain ⟨W,sub',szW,cp⟩:=p.clean hq V _ e
 have:=p.smwtd m (g _ hy) (g _ ht) ey et cy ct
 refine ⟨W,by omega,by omega,fun z hz=> g z (sub' hz),
  fun z hz w hw=> same z (sub' hz) w (sub' hw),?_,fun z hz w hw=>strips z (sub' hz) w (sub' hw)⟩
 have ⟨_,_,rich,rt⟩:=hard
 have md (c:K) (hc:c∈S):(rich.M1 c).natDegree+669940≤2*f.H.natDegree:=by
  obtain ⟨_,D,s,_,_,_,h,cap,_,_,m,_⟩:=rt c hc
  have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
   rw[h,loc_deg,nativeHighSites_card]
   have:=D.n_sum_eq_N
   unfold N at *
   omega
  rw[m]
  have d1:=D.two_mul_natDegree_Pj_le 1
  have cc:=cap.2.1
  have co:=cap.1
  unfold cost at cc co
  norm_num[Mi,natDegree_comp_X_sq,wY] at d1 cc co ⊢
  omega
 have kept (z:K) (hz:z∈W):Nonempty (p.Kept z):=
  p.keep rich md z (g _ (sub' hz)) (p.tri_dvd m rich md z y t (g _ (sub' hz)) (g _ hy) (g _ ht)
    (keys _ (sub' hz)).1 ey et (keys _ (sub' hz)).2 cy ct (cp _ hz))
 intro z hz w hw
 obtain ⟨a⟩:=kept z hz
 obtain ⟨b⟩:=kept w hw
 have eq:=same _ (sub' hz) _ (sub' hw)
 rcases le_total (j.h w).natDegree (j.h z).natDegree with le|le
 ·exact p.pair_kill hard a b eq le B (m z) (m w) (keys _ (sub' hz)).1 (keys _ (sub' hw)).1
   (keys _ (sub' hz)).2
 rw[d,mul_comm]
 exact p.pair_kill hard b a eq.symm le B (m w) (m z) (keys _ (sub' hw)).1 (keys _ (sub' hz)).1
   (keys _ (sub' hw)).2
end
section
open Twin
section
structure Reduced where
 t:K[X]
 V:K[X]
 tn:t≠0
 cop:IsCoprime t V
 gv:p.g*V=p.L*t
 tp:t^2*j.P=p.g*V^2
 at4:t^4∣j.A
theorem reduced:Nonempty p.Reduced:=by
 obtain ⟨u,t,V,un,cop,hg,hl⟩:=Span47.split_pair (B:=p.L) (Or.inl p.gn)
 have tn:t≠0:=right_ne_zero_of_mul (hg ▸ p.gn:u*t≠0)
 have gv:p.g*V=p.L*t:=by rw[hg,hl];ring
 have tp:t^2*j.P=p.g*V^2:=by
  apply mul_left_cancel₀ p.gn
  rw[show p.g*(t^2*j.P)=p.g*j.P*t^2 by ring,p.lp,←mul_pow,←gv,mul_pow]
  ring
 refine ⟨t,V,tn,cop,gv,tp,?_⟩
 apply (show IsCoprime (t^4) (V^4) from cop.pow).dvd_of_dvd_mul_right
 apply (mul_dvd_mul_iff_left (pow_ne_zero 2 p.gn)).mp
 have h:=j.polar
 rw[p.e0,p.e1] at h
 refine ⟨-(p.r₁^4*j.C₀+p.r₀^4*j.C₁+f.H*p.r₀^2*p.r₁^2*j.P),?_⟩
 have e:=congrArg (fun x:K[X]=> x^2) tp
 change (t^2*j.P)^2=(p.g*V^2)^2 at e
 linear_combination t^4*h-j.A*e
theorem core_factor {F:Type*} [Field F] {a b:F[X]} (x:b∣a) (y:b∣a.derivative):
  b∣core47 a:=EuclideanDomain.dvd_gcd x y
theorem core_dvd {F:Type*} [Field F] (a:F[X]):core47 a∣a:=
  EuclideanDomain.gcd_dvd_left _ _
def pi (z:K):=core47 (f.a z)
theorem hfund53 (wide:f.Wider) {z:K} (hz:p.Good z):
  (pi (f:=f) z).natDegree+f.low51≤104400 ∧
  2*(j.h z).natDegree+2*(p.r z).natDegree+3*(pi (f:=f) z).natDegree≤668672:=by
 have:=deggcd47 _ (f.an z hz.mem)
 have:=wide z hz.mem
 apply hz.fund53<;>unfold pi<;>omega
theorem pi_degree (wide:f.Wider) {z:K} (hz:p.Good z):(pi (f:=f) z).natDegree≤104400:=by
 have:=(p.hfund53 wide hz).1
 omega
theorem pi_short (wide:f.Wider) {z:K} (hz:p.Good z):(pi (f:=f) z).natDegree+f.low51≤104400:=
 (p.hfund53 wide hz).1
theorem low_sum51:f.H.natDegree+f.low51=2097152:=by
 have:=f.hu
 unfold low51
 omega
namespace Reduced
variable {p} (v:p.Reduced)
def u (z y:K):=(x q z+x q y)*v.V
theorem gu (z y:K):p.g*v.u z y=v.t*p.ofs z y:=by
 unfold u ofs
 rw[mul_left_comm,v.gv]
 ring
theorem td4 {z:K} (hz:p.Good z):4*v.t.natDegree≤(pi (f:=f) z).natDegree:=by
 have a:v.t^4∣f.a z:=by rw[j.ea _ hz.mem];exact dvd_mul_of_dvd_right v.at4 _
 have b:v.t^4∣(f.a z).derivative:=by
  obtain ⟨q0,eq⟩:=a
  rw[eq,derivative_mul,derivative_fourth,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have n:pi (f:=f) z≠0:=by
  intro h
  have d:pi (f:=f) z∣f.a z:=core_dvd _
  rw[h] at d
  exact f.an z hz.mem (zero_dvd_iff.mp d)
 have d:=natDegree_le_of_dvd (core_factor a b) n
 rw[natDegree_pow] at d
 exact d
theorem td (wide:f.Wider) {z:K} (hz:p.Good z):v.t.natDegree≤26100:=by
 have a:v.t^4∣f.a z:=by rw[j.ea _ hz.mem];exact dvd_mul_of_dvd_right v.at4 _
 have b:v.t^4∣(f.a z).derivative:=by
  obtain ⟨q0,eq⟩:=a
  rw[eq,derivative_mul,derivative_fourth,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have n:pi (f:=f) z≠0:=by
  intro h
  have d:pi (f:=f) z∣f.a z:=core_dvd _
  rw[h] at d
  exact f.an z hz.mem (zero_dvd_iff.mp d)
 have d:=(natDegree_le_of_dvd (core_factor a b) n).trans
  (p.pi_degree wide hz)
 rw[natDegree_pow] at d
 omega
theorem pair_p (z y:K):
  p.g^2*p.r y^4*j.Pz z+p.g^2*p.r z^4*j.Pz y+
   j.A*j.P^2*(x q z+x q y)^4+
   f.H*p.g^2*p.r z^2*p.r y^2*j.P*(x q z+x q y)^2=0:=by
 have h:=p.cr z
 have e:j.Pz y=j.Pz z+(x q z+x q y)^2*f.H*j.P+(x q z+x q y)^4*j.C₁:=by
  unfold Pz x zc47
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  linear_combination -(C (z^q)^2*f.H*j.P+C (z^q)^4*j.C₁)*CharTwo.two_eq_zero (R:=K[X])
 have d:p.r y=p.r z+(x q z+x q y)*p.r₁:=by
  unfold Pencil.r
  linear_combination -(x q z*p.r₁)*CharTwo.two_eq_zero (R:=K[X])
 rw[e,d,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,
   add_pow_char (p.r z) _ 2]
 linear_combination (x q z+x q y)^4*h+
  p.g^2*p.r z^4*(j.Pz z+f.H*j.P*(x q z+x q y)^2)*CharTwo.two_eq_zero (R:=K[X])
theorem pol (z y:K):
  p.r y^4*v.t^4*j.Pz z+p.r z^4*v.t^4*j.Pz y+
   j.A*(v.u z y)^4+f.H*p.g*p.r z^2*p.r y^2*v.t^2*(v.u z y)^2=0:=by
 apply mul_left_cancel₀ (pow_ne_zero 2 p.gn)
 have e:=congrArg (fun x:K[X]=> x^2) v.tp
 change (v.t^2*j.P)^2=(p.g*v.V^2)^2 at e
 unfold u
 linear_combination v.t^4*pair_p (p:=p) z y-j.A*(x q z+x q y)^4*e -
  f.H*p.g^2*p.r z^2*p.r y^2*v.t^2*(x q z+x q y)^2*v.tp
end Reduced
end
namespace Reduced
variable {p} (v:p.Reduced)
def eta (z y:K):=v.t*(p.r y*f.msg z+p.r z*f.msg y)+v.u z y
theorem eta2 (z y:K):f.H^2∣p.g*v.eta z y^2:=by
 have e:p.r y*f.msg z+p.r z*f.msg y =
   (x q z+x q y)*(p.r₁*f.Y0+p.r₀*f.Y1):=by
  unfold Pencil.r msg x
  linear_combination (p.r₀*f.Y0+C (z^q)*C (y^q)*p.r₁*f.Y1)*
    CharTwo.two_eq_zero (R:=K[X])
 convert dvd_mul_of_dvd_right j.j2 (v.t^2*(x q z+x q y)^2) using 1
 rw[eta,e,add_pow_char _ _ 2,mul_pow,mul_pow,add_pow_char (p.r₁*f.Y0) _ 2,p.e0,p.e1,u]
 linear_combination -(x q z+x q y)^2*v.tp
theorem eta3 (z y:K):f.H^3∣j.A*v.eta z y^4:=by
 have u:=j.local_eq z
 have w:=j.local_eq y
 rw[p.r2] at u w
 have a:=dvd_add (dvd_mul_of_dvd_right u (p.r y^4*v.t^4))
   (dvd_mul_of_dvd_right w (p.r z^4*v.t^4))
 have b:=mul_dvd_mul_left f.H (v.eta2 z y)
 rw[←pow_succ' _ 2] at b
 convert dvd_sub (dvd_add a (dvd_mul_of_dvd_right b (p.r z^2*p.r y^2*v.t^2)))
   (show f.H^3∣0 from dvd_zero _) using 1
 rw[sub_zero,eta,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,mul_pow,
   add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2,mul_pow (v.t) _ 2,
   add_pow_char _ _ 2]
 linear_combination -v.pol z y+j.A*(v.u z y)^4*CharTwo.two_eq_zero (R:=K[X])-
  f.H*p.g*p.r z^2*p.r y^2*v.t^4*((p.r y*f.msg z)^2+(p.r z*f.msg y)^2)*
  CharTwo.two_eq_zero (R:=K[X])
end Reduced
end
section
def form (z:K) (P Q:K[X]):=
 j.A*P^4+f.H*p.g*(p.r z)^2*P^2*Q^2+j.Pz z*Q^4
def con (w:f.Rich) (z:K) (P Q:K[X]):=
 Q^6*w.M0 z+Q^4*w.M1 z*P^2+Q^2*w.M2 z*P^4+(j.h z*Q*P*p.form z P Q).derivative
theorem con_mul (w:f.Rich) (z:K) (P Q l:K[X]):
  p.con w z (l*P) (l*Q)=l^6*p.con w z P Q:=by
 have e:(l^6).derivative=0:=by rw[show (6:ℕ)=3*2 from rfl,pow_mul,derivative_square]
 rw[con,con,show p.form z (l*P) (l*Q)=l^4*p.form z P Q by unfold form;ring,
  show j.h z*(l*Q)*(l*P)*(l^4*p.form z P Q)=l^6*(j.h z*Q*P*p.form z P Q) by ring,
  derivative_mul (f:=l^6),e,zero_mul,zero_add]
 ring
theorem con_hit (w:f.Rich) (z:K) (hz:z∈S) (P Q:K[X])
  (hit:f.H∣P+Q*f.msg z):f.H^4∣p.con w z P Q:=by
 let a:=Q*f.a z
 let b:=Q^3*(f.H*f.b z)
 let c:=Q^5*f.c z
 have e:a*(Q*f.msg z)^4+b*(Q*f.msg z)^2+c =
   Q^5*(f.c z+f.a z*(f.Y0+C (z^q)*f.Y1)^4+f.H*f.b z*(f.Y0+C (z^q)*f.Y1)^2):=by
  unfold a b c msg
  ring
 have f1:f.H^3∣a*(Q*f.msg z)^4+b*(Q*f.msg z)^2+c:=by
  rw[e];exact dvd_mul_of_dvd_right (f.fit z hz) _
 have mid:f.H∣b:=dvd_mul_of_dvd_right (dvd_mul_right _ _) _
 have small:f.H^2∣Q^4*w.M1 z+(b*(Q*f.msg z)).derivative:=by
  rw[show b*(Q*f.msg z)=Q^4*(f.H*f.b z*f.msg z) by unfold b;ring,derivative_mul,
    derivative_fourth,zero_mul,zero_add,←mul_add]
  exact dvd_mul_of_dvd_right (w.m1 z hz) _
 have big:f.H^4∣Q^6*w.M0 z+Q^4*w.M1 z*(Q*f.msg z)^2+Q^2*w.M2 z*(Q*f.msg z)^4+
   ((a*(Q*f.msg z)^4+b*(Q*f.msg z)^2+c)*(Q*f.msg z)).derivative:=by
  have d:(Q^6).derivative=0:=by rw[show (6:ℕ)=3*2 from rfl,pow_mul,derivative_square]
  rw[show (a*(Q*f.msg z)^4+b*(Q*f.msg z)^2+c)*(Q*f.msg z)=
   Q^6*((f.a z*(f.msg z)^4+f.H*f.b z*(f.msg z)^2+f.c z)*f.msg z)
   by unfold a b c;ring,derivative_mul (f:=Q^6),d,zero_mul,zero_add]
  convert dvd_mul_of_dvd_right (w.m0 z hz) (Q^6) using 1
  ring
 have h:=(lift47 (x:=f.H) (Yp:=P) (y:=Q*f.msg z) (a:=a) (b:=b) (c:=c) (p0:=Q^6*w.M0 z) (p1:=Q^4*w.M1 z) (p2:=Q^2*w.M2 z) (by rw[sub_eq_add_neg,CharTwo.neg_eq];exact hit)
  f1 mid small big).2.2
 rw[con,show j.h z*Q*P*p.form z P Q=(a*P^4+b*P^2+c)*P by
  unfold a b c form
  rw[j.ea _ hz,p.br z hz,show f.c z=j.h z*j.Pz z from j.ec z hz]
  ring]
 exact h
open Twin
namespace Reduced
variable {p} (v:p.Reduced)
theorem form_pull (z y:K) (P Q:K[X]):
  p.form y (p.r y*v.t*P+v.u z y*Q) (p.r z*v.t*Q)=(p.r y)^4*v.t^4*p.form z P Q:=by
 unfold form
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
 linear_combination Q^4*v.pol z y-
  (p.r y)^4*v.t^4*j.Pz z*Q^4*CharTwo.two_eq_zero (R:=K[X])
end Reduced
end
section
def cG (w:f.Rich) (z y:K):=
 (j.h z)^2*(p.r z)^4*w.M1 y+p.xh z*p.xh y*(p.r y)^2*w.M1 z+
 (j.h z)^2*(p.r z)^2*(p.r y)^2*(f.H*j.h y*p.r z*p.ofs z y).derivative
def gStrip (w:f.Rich) (z y:K) (s:p.Strip z y):=
 (s.u z)^2*(p.r z)^4*w.M1 y+p.smxh s.u z*p.smxh s.u y*(p.r y)^2*w.M1 z+
 (s.u z)^2*(p.r z)^2*(p.r y)^2*(f.H*j.h y*p.r z*p.ofs z y).derivative
theorem cg_div (w:f.Rich) (z y:K) (s:p.Strip z y) (hz:p.Good z) (hy:p.Good y)
  (flat:p.smd s.u z y=0):f.H^2∣p.gStrip w z y s:=by
 let m:=(s.u z)^2*(p.r z)^4
 let n:=p.smxh s.u z*p.smxh s.u y*(p.r y)^2
 let u:=(s.u z)^2*(p.r z)^2*(p.r y)^2
 have mf:m.derivative=0:=by simp[m,derivative_mul,derivative_square,derivative_fourth]
 have nf:n.derivative=0:=by
  unfold n
  rw[derivative_mul,show (p.smxh s.u z*p.smxh s.u y).derivative=0 from flat,derivative_square]
  ring
 have uf:u.derivative=0:=by simp[u,derivative_mul,derivative_square]
 have v:=hsq (f:=f) _ (u*j.h y*p.r z) (p.ofs_hit z y)
 have e:f.H*(u*j.h y*p.r z)*(p.g*(p.r y*f.msg z+p.r z*f.msg y)+p.ofs z y)=
   m*(f.H*f.b y*f.msg y)+n*(f.H*f.b z*f.msg z)+u*(f.H*j.h y*p.r z*p.ofs z y):=by
  rw[p.br z hz.mem,p.br y hy.mem]
  rw[s.ez,s.ey]
  unfold m n u smxh
  ring
 rw[e,derivative_add,derivative_add,derivative_mul (f:=m),derivative_mul (f:=n),
  derivative_mul (f:=u),mf,nf,uf] at v
 simp only[zero_mul,zero_add] at v
 change f.H^2∣m*w.M1 y+n*w.M1 z+u*(f.H*j.h y*p.r z*p.ofs z y).derivative
 convert dvd_sub v (dvd_add (dvd_mul_of_dvd_right (w.m1 y hy.mem) m)
   (dvd_mul_of_dvd_right (w.m1 z hz.mem) n)) using 1
 linear_combination (m*w.M1 y+n*w.M1 z)*CharTwo.two_eq_zero (R:=K[X])
theorem Strip.flat {p:j.Pencil} {z y:K} (s:p.Strip z y) (flat:p.d z y=0):p.smd s.u z y=0:=by
 rw[p.smd_eq s.u s.ez s.ey] at flat
 exact (mul_eq_zero.mp flat).resolve_left (pow_ne_zero _ s.bn)
theorem cg_short (w:f.Rich) (z y:K) (s:p.Strip z y) (hz:p.Good z) (hy:p.Good y)
  (same:(p.r z).natDegree=(p.r y).natDegree) (flat:p.d z y=0):p.gStrip w z y s=0:=by
 by_contra n
 have d:=natDegree_le_of_dvd (p.cg_div w z y s hz hy (s.flat flat)) n
 rw[natDegree_pow] at d
 have a:=s.rz
 have b:=s.ry
 have md:((s.u z)^2*(p.r z)^4*w.M1 y).natDegree≤3908735:=by
  apply (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le (w.md1 y hy.mem))).trans
  rw[natDegree_pow,natDegree_pow]
  omega
 have nd:(p.smxh s.u z*p.smxh s.u y*(p.r y)^2*w.M1 z).natDegree≤3908735:=by
  apply (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add
     (natDegree_mul_le (p:=s.u z) (q:=p.r z)) (natDegree_mul_le (p:=s.u y) (q:=p.r y)))) (le_refl _)))
    (w.md1 z hz.mem))).trans
  rw[natDegree_pow]
  omega
 have gd:(f.H*j.h y*p.r z*p.ofs z y).natDegree≤3507599:=by
  have k:(f.H*j.h y*p.r z*p.ofs z y).natDegree≤_:=
   natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
    (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add f.hu (le_refl _)))
     (le_refl _))) (p.ofs_deg z y))
  have:=p.Ld hy
  omega
 have ud:((s.u z)^2*(p.r z)^2*(p.r y)^2*(f.H*j.h y*p.r z*p.ofs z y).derivative).natDegree≤3908735:=by
  apply (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add natDegree_mul_le (le_refl _))) ((natDegree_derivative_le _).trans
   (Nat.sub_le _ _)))).trans
  rw[natDegree_pow,natDegree_pow,natDegree_pow]
  omega
 have x:(p.gStrip w z y s).natDegree≤3908735:=
  (natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max md nd)) ud)
 have:=f.hd
 omega
theorem cg_eq (w:f.Rich) (z y:K) (s:p.Strip z y) (hz:p.Good z) (hy:p.Good y)
  (same:(p.r z).natDegree=(p.r y).natDegree) (flat:p.d z y=0):p.cG w z y=0:=by
 have e:=p.cg_short w z y s hz hy same flat
 unfold cG xh
 rw[s.ez,s.ey]
 unfold gStrip smxh at e
 rw[s.ey] at e
 linear_combination s.B^2*e
end
section
open Twin
namespace Reduced
variable {p} (v:p.Reduced)
section
def pc (z y:K):=j.h y*p.r z*v.t*v.u z y
def cE (w:f.Rich) (z y:K):=
 p.xh z^2*v.t^2*w.M2 y+p.xh z*p.xh y*v.t^2*w.M2 z+
  j.h z^2*(v.pc z y*j.A).derivative
def cD (w:f.Rich) (z y:K):=v.t^4*p.r y^4*v.cE w z y
def cA (w:f.Rich) (z y:K):=
 j.h z^2*p.r z^6*v.t^6*w.M0 y+p.xh z*p.xh y*p.r y^4*v.t^6*w.M0 z+
 j.h z^2*p.r z^4*v.t^4*v.u z y^2*w.M1 y+
 j.h z^2*p.r z^2*v.t^2*v.u z y^4*w.M2 y+
 j.h z^2*p.r y^4*v.t^4*(v.pc z y*j.Pz z).derivative
def nE (w:f.Rich) (z y:K) (s:p.Strip z y):=
 p.smxh s.u z^2*v.t^2*w.M2 y+p.smxh s.u z*p.smxh s.u y*v.t^2*w.M2 z+
  s.u z^2*(v.pc z y*j.A).derivative
def nD (w:f.Rich) (z y:K) (s:p.Strip z y):=v.t^4*p.r y^4*v.nE w z y s
def nA (w:f.Rich) (z y:K) (s:p.Strip z y):=
 s.u z^2*p.r z^6*v.t^6*w.M0 y+p.smxh s.u z*p.smxh s.u y*p.r y^4*v.t^6*w.M0 z+
 s.u z^2*p.r z^4*v.t^4*v.u z y^2*w.M1 y+
 s.u z^2*p.r z^2*v.t^2*v.u z y^4*w.M2 y+
 s.u z^2*p.r y^4*v.t^4*(v.pc z y*j.Pz z).derivative
theorem scaleA (w:f.Rich) (z y:K) (s:p.Strip z y):
 v.cA w z y=s.B^2*v.nA w z y s:=by
 unfold cA nA xh smxh
 rw[s.ez,s.ey]
 ring
theorem scaleE (w:f.Rich) (z y:K) (s:p.Strip z y):
 v.cE w z y=s.B^2*v.nE w z y s:=by
 unfold cE nE xh smxh
 rw[s.ez,s.ey]
 ring
theorem scaleD (w:f.Rich) (z y:K) (s:p.Strip z y):
 v.cD w z y=s.B^2*v.nD w z y s:=by
 rw[cD,nD,v.scaleE w _ _ s,mul_left_comm]
theorem sixth (x:K[X]):(x^6).derivative=0:=by
 rw[show (6:ℕ)=3*2 from rfl,pow_mul,derivative_square]
theorem flatA (w:f.Rich) (z y:K) (hz:p.Good z) (hy:p.Good y)
  (flat:p.d z y=0):(v.cA w z y).derivative=0:=by
 change (p.xh z*p.xh y).derivative=0 at flat
 simp only[cA,derivative_add,derivative_mul,derivative_twice_zero,derivative_square,
  derivative_fourth,sixth,w.flat0 y hy.mem,w.flat0 z hz.mem,w.flat1 y hy.mem,
  w.flat2 y hy.mem,zero_mul,mul_zero,zero_add,add_zero]
 rw[derivative_mul] at flat
 rw[flat]
 linear_combination p.r y^4*v.t^4*j.h z^2*(v.pc z y).derivative*(j.Pz z).derivative*CharTwo.two_eq_zero (R:=K[X])
theorem flatE (w:f.Rich) (z y:K) (hz:p.Good z) (hy:p.Good y)
  (flat:p.d z y=0):(v.cE w z y).derivative=0:=by
 change (p.xh z*p.xh y).derivative=0 at flat
 simp only[cE,derivative_add,derivative_mul,derivative_twice_zero,derivative_square,
  w.flat2 y hy.mem,w.flat2 z hz.mem,zero_mul,mul_zero,zero_add,add_zero]
 rw[derivative_mul] at flat
 rw[flat]
 linear_combination j.h z^2*(v.pc z y).derivative*j.A.derivative*CharTwo.two_eq_zero (R:=K[X])
theorem derivative_pull (z y:K) (flat:p.d z y=0) (P Q:K[X]):
  j.h z^2*(j.h y*(p.r z*v.t*Q)*(p.r y*v.t*P+v.u z y*Q)*
   p.form y (p.r y*v.t*P+v.u z y*Q) (p.r z*v.t*Q)).derivative=
  p.xh z*p.xh y*p.r y^4*v.t^6*(j.h z*Q*P*p.form z P Q).derivative+
   j.h z^2*p.r y^4*v.t^4*Q^2*(v.pc z y*p.form z P Q).derivative:=by
 let m:=p.xh z*p.xh y*p.r y^4*v.t^6
 let n:=j.h z^2*p.r y^4*v.t^4*Q^2
 have mf:m.derivative=0:=by
  rw[show m=(p.xh z*p.xh y)*p.r y^4*v.t^6 from rfl,
   derivative_mul,derivative_mul,show (p.xh z*p.xh y).derivative=0 from flat,
   derivative_fourth,sixth]
  ring
 have nf:n.derivative=0:=by simp[n,derivative_mul,derivative_fourth,derivative_square]
 rw[v.form_pull]
 let Z0:=j.h y*(p.r z*v.t*Q)*(p.r y*v.t*P+v.u z y*Q)*(p.r y^4*v.t^4*p.form z P Q)
 have e:j.h z^2*Z0=m*(j.h z*Q*P*p.form z P Q)+n*(v.pc z y*p.form z P Q):=by
  unfold Z0 m n pc xh
  ring
 have d:=congrArg derivative e
 rw[derivative_mul (f:=j.h z^2),derivative_square,derivative_add,derivative_mul (f:=m),
   derivative_mul (f:=n),mf,nf,zero_mul,zero_add,zero_mul,zero_add,zero_mul,zero_add] at d
 exact d
end
section
theorem pc_pull (z y:K) (P Q:K[X]):
  (v.pc z y*p.form z P Q).derivative =
   (v.pc z y*j.A).derivative*P^4+(p.r z)^2*P^2*Q^2*v.t^2*
   (f.H*j.h y*p.r z*p.ofs z y).derivative+(v.pc z y*j.Pz z).derivative*Q^4:=by
 have b:v.pc z y*(f.H*p.g*p.r z^2*P^2*Q^2)=
   (p.r z^2*P^2*Q^2*v.t^2)*(f.H*j.h y*p.r z*p.ofs z y):=by
  unfold pc
  linear_combination j.h y*p.r z^3*v.t*P^2*Q^2*f.H*v.gu z y
 have flat:(p.r z^2*P^2*Q^2*v.t^2).derivative=0:=by
  simp[derivative_mul,derivative_square]
 rw[form,mul_add,mul_add,b,←mul_assoc (v.pc z y) j.A,
   ←mul_assoc (v.pc z y) (j.Pz z),derivative_add,derivative_add,
   derivative_mul (g:=P^4),derivative_mul (g:=Q^4),
   derivative_mul (f:=p.r z^2*P^2*Q^2*v.t^2),flat,derivative_fourth,derivative_fourth]
 ring
theorem pull (w:f.Rich) (z y:K) (s:p.Strip z y) (hz:p.Good z) (hy:p.Good y)
  (same:(p.r z).natDegree=(p.r y).natDegree) (flat:p.d z y=0) (P Q:K[X]):
 j.h z^2*p.con w y (p.r y*v.t*P+v.u z y*Q) (p.r z*v.t*Q)+
  p.xh z*p.xh y*p.r y^4*v.t^6*p.con w z P Q =
  v.cA w z y*Q^6+v.cD w z y*P^4*Q^2:=by
 have d:=v.derivative_pull z y flat P Q
 rw[v.pc_pull] at d
 have e:=p.cg_eq w z y s hz hy same flat
 unfold cG at e
 unfold con cA cD cE
 rw[show p.xh z^2=(j.h z)^2*(p.r z)^2 by rw[xh,mul_pow]]
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow (p.r y*v.t*P) _ 2 2,
   add_pow_char (p.r y*v.t*P) _ 2]
 linear_combination d+v.t^6*p.r y^2*P^2*Q^4*e+
  p.xh z*p.xh y*p.r y^4*v.t^6*(j.h z*Q*P*p.form z P Q).derivative*
  CharTwo.two_eq_zero (R:=K[X])
theorem eta_half (z y:K) (hz:p.Good z) {a:K[X]}
  (eq:pi (f:=f) z=a^2):f.H∣a*v.eta z y:=by
 have b:f.H^2∣f.a z*(v.eta z y^2)^2:=by
  rw[j.ea _ hz.mem,mul_assoc,←pow_mul]
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by decide:2≤3)).trans (v.eta3 z y)) _
 have c:=core47_square eq.symm b
 apply (f.hs.dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[mul_pow]
 exact c.trans (mul_dvd_mul (dvd_pow_self _ (by decide:2≠0)) dvd_rfl)
theorem pull_hit (w:f.Rich) (z y:K) (s:p.Strip z y) (hz:p.Good z) (hy:p.Good y)
  (same:(p.r z).natDegree=(p.r y).natDegree) (flat:p.d z y=0):
  f.H^4∣(pi (f:=f) z)^4*(v.nA w z y s+v.nD w z y s*(f.msg z)^4):=by
 obtain ⟨a,eq⟩:=(derivative_eq_zero_iff_sq _).mp (core47_flat (f.a z))
 let P:=p.r y*v.t*f.msg z+v.u z y
 let Q:=p.r z*v.t
 have h:f.H∣a*P+(a*Q)*f.msg y:=by
  convert v.eta_half z y hz eq using 1
  unfold P Q eta
  ring
 have h1:=p.con_hit w y hy.mem (a*P) (a*Q) h
 rw[p.con_mul] at h1
 have h2':f.H^4∣p.con w z (f.msg z) 1:=
  p.con_hit w z hz.mem _ _ (by rw[one_mul,CharTwo.add_self_eq_zero];exact dvd_zero _)
 have e:=v.pull w z y s hz hy same flat (f.msg z) 1
 simp only[one_pow,mul_one] at e
 rw[v.scaleA w _ _ s,v.scaleD w _ _ s,mul_assoc (s.B^2),←mul_add,
   xh,xh,s.ez,s.ey] at e
 have en:(s.u z)^2*p.con w y P Q+
   p.smxh s.u z*p.smxh s.u y*p.r y^4*v.t^6*p.con w z (f.msg z) 1=
   v.nA w z y s+v.nD w z y s*(f.msg z)^4:=by
  apply mul_left_cancel₀ (pow_ne_zero 2 s.bn)
  unfold P Q smxh
  linear_combination e
 rw[←en,mul_add]
 apply dvd_add
 ·rw[mul_left_comm]
  apply dvd_mul_of_dvd_right
  rw[pi,eq,←pow_mul]
  exact h1.trans (mul_dvd_mul (pow_dvd_pow a (by decide:6≤2*4)) dvd_rfl)
 exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h2' _) _
end
end Reduced
end
end Pencil
end LinearJet
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitLinScale60

import ProximityPrize.SubmissionBinaryLower.MuFive65
import ProximityPrize.SubmissionBinaryLower.AbRel60
set_option linter.all false

set_option Elab.async false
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
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} {f:Family47 S q}
noncomputable section
namespace Span47
variable {s:f.Span47}
namespace Square
variable (g:s.Square) {r:f.Rich} (p:Parts (s:=s) r)
open B6407NativeLabelAssembly
namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K →+* F}
variable {g:s.Square} {p:Parts (s:=s) r} (b:Batch g p i)
namespace Pen
variable {b:Batch g p i} (l:Pen b)
section
theorem ln {z:K} (h:z∈l.V):l.L z≠0:=by
 intro e
 apply b.βn (l.sub h)
 rw[l.ce z h,e,zero_mul]
def d (g:s.Square) (p:Parts (s:=s) r) (j:Fin 2):=g.h j+p.B j
def u0:=l.a0^2*p.A 0^2+Ndom*l.c0^2*(d g p 0)^2
def u1:=l.a0^2*p.A 1^2+l.a1^2*p.A 0^2+
  Ndom*(l.c0^2*(d g p 1)^2+l.c1^2*(d g p 0)^2)
def u2:=l.a1^2*p.A 1^2+Ndom*l.c1^2*(d g p 1)^2
theorem de (z:K):p.dd g z=d g p 0+C (z^q)*d g p 1:=by
 unfold Parts.dd d hz Parts.BB part;ring
theorem second (z:K) (h:z∈l.V):
  g.t^2∣l.u0*(l.L z)^2+l.u1*(C (z^q)^2*l.L z^2)+l.u2*(C (z^q)^4*l.L z^2)+
    (g.t*g.h 0)*b.m z+(g.t*g.h 1)*(C (z^q)*b.m z):=by
 have hz:=l.sub h
 have e:=(b.row _ hz).first.2
 rw[←b.ae hz,←b.βe hz,←b.me hz,l.ae z h,l.ce z h,de] at e
 convert e using 1
 unfold u0 u1 u2 Parts.FF Square.hz part
 simp only[mul_pow,add_pow_char _ _ 2]
 ring
def μ (u v w a:Fin 4→ K[X]):=
  (Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]).det
theorem charge62 (M D H E R:K[X]) (x:F)
 (unit:IsUnit M.derivative) (eq:D^2+M*H^4=E*R):
 At4 i x D (v4 i x E/2) ∧ At4 i x (H^4) (v4 i x E-1) ∧
    (v4 i x E=3∨1≤v4 i x M → At4 i x D ((v4 i x E+1)/2)):=by
 let n:=v4 i x E
 have z:At4 i x (E*R) n:=((a4 i x E).mul (a40 i x R)).weaken (by unfold n;omega)
 have e:=congrArg derivative eq
 rw[derivative_add,derivative_square,zero_add,derivative_mul,derivative_fourth,
  mul_zero,add_zero] at e
 have h:At4 i x (H^4) (n-1):=by
  obtain ⟨Q,hQ⟩:=(unit.dvd : M.derivative ∣ (1:K[X]))
  have eq:H^4=(E*R).derivative*Q:=by rw[←e,mul_right_comm,←hQ,one_mul]
  rw[eq]
  exact (z.deriv.mul (a40 i x _)).weaken (by omega)
 have d:At4 i x (D^2) (n-1):=by
  rw[show D^2=E*R+M*H^4 by rw[←eq,add_assoc,CharTwo.add_self_eq_zero,add_zero]]
  exact (z.weaken (by omega)).add (((a40 i x M).mul h).weaken (by omega))
 refine ⟨?_,h,?_⟩
 ·intro dn
  have v:=d (pow_ne_zero 2 dn)
  rw[vpow i x dn] at v
  unfold n at v
  omega
 intro extra dn
 have hg:At4 i x (M*H^4) n:=by
  rcases extra with e3|mn
  ·have four:At4 i x (H^4) n:=by
    intro nz
    have hn:H≠0:=by intro e;rw[e,zero_pow (by decide)] at nz;contradiction
    have v:=h nz
    rw[vpow i x hn] at v ⊢
    unfold n at *
    omega
   exact ((a40 i x M).mul four).weaken (by omega)
  exact ((a4 i x M).mul h).weaken (by omega)
 have dt:At4 i x (D^2) n:=by
  rw[show D^2=E*R+M*H^4 by rw[←eq,add_assoc,CharTwo.add_self_eq_zero,add_zero]]
  exact z.add hg
 have v:=dt (pow_ne_zero 2 dn)
 rw[vpow i x dn] at v
 unfold n at v
 omega
theorem residual62 {z:K} (hz:z∈b.W) (D H:K[X]) (x:F)
 (ed:(b.row z hz).A^2*p.FF z^2+Ndom*(b.row z hz).β^2*(p.dd g z)^2+
    (b.row z hz).m*g.hz z*g.t=g.t^2*D)
 (eh:(b.row z hz).A*p.dd g z+(b.row z hz).β*p.FF z=g.t*H):
 At4 i x D (v4 i x (b.row z hz).E/2) ∧ At4 i x (H^4) (v4 i x (b.row z hz).E-1) ∧
    (v4 i x (b.row z hz).E=3∨1≤v4 i x Ndom → At4 i x D ((v4 i x (b.row z hz).E+1)/2)):=by
 let y:=b.row z hz
 have md:IsUnit Ndom.derivative:=by rw[y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
 have ae:(C y.w.γ)^2*f.a z*y.E=y.A^4+Ndom*y.β^4:=by
  rw[←map_pow,y.w.mg,←y.w.md,y.aeq]
 have row:=s.vz_dvd z y.hz
 rw[g.dn,g.uz_sq] at row
 obtain ⟨P,ep⟩:=row
 change y.A^2*p.FF z^2+Ndom*y.β^2*(p.dd g z)^2+C y.w.γ*y.c.n*g.hz z*g.t=g.t^2*D at ed
 change y.A*p.dd g z+y.β*p.FF z=g.t*H at eh
 apply charge62 Ndom D H y.E ((C y.w.γ)^2*r.l*P) x md
 apply mul_left_cancel₀ (pow_ne_zero 4 g.tn)
 have w:=dual_factor47 y.A y.β (p.FF z) (p.dd g z) Ndom (C y.w.γ) y.c.n (g.hz z) g.t
 rw[ed,eh,←ae,←p.jet g z,y.mm] at w
 linear_combination w+(C y.w.γ)^2*y.E*r.l*g.t^2*ep
theorem second66 {z:K} (h:z∈l.V) (D:K[X])
 (eq:l.u0*(l.L z)^2+l.u1*(C (z^q)^2*l.L z^2)+l.u2*(C (z^q)^4*l.L z^2)+
    (g.t*g.h 0)*b.m z+(g.t*g.h 1)*(C (z^q)*b.m z)=g.t^2*D) (x:F):
 At4 i x D (v4 i x (b.row z (l.sub h)).E/2) ∧
 (v4 i x (b.row z (l.sub h)).E=3∨1≤v4 i x Ndom → At4 i x D ((v4 i x (b.row z (l.sub h)).E+1)/2)):=by
 have hz:=l.sub h
 let y:=b.row z hz
 obtain ⟨H,eh⟩:=y.first.1
 have ed:y.A^2*p.FF z^2+Ndom*y.β^2*(p.dd g z)^2+C y.w.γ*y.c.n*g.hz z*g.t=g.t^2*D:=by
  change _+y.m*g.hz z*g.t=_
  unfold y
  rw[←b.ae hz,←b.βe hz,←b.me hz,l.ae z h,l.ce z h,de]
  convert eq using 1
  unfold u0 u1 u2 Parts.FF Square.hz part
  simp only[mul_pow,add_pow_char _ _ 2]
  ring
 have j:=residual62 hz D H x ed eh
 exact ⟨j.1,j.2.2⟩
theorem second62 {z:K} (h:z∈l.V) (D:K[X])
 (eq:l.u0*(l.L z)^2+l.u1*(C (z^q)^2*l.L z^2)+l.u2*(C (z^q)^4*l.L z^2)+
    (g.t*g.h 0)*b.m z+(g.t*g.h 1)*(C (z^q)*b.m z)=g.t^2*D) (x:F):
 At4 i x D (v4 i x (b.row z (l.sub h)).E/2):=
 (l.second66 h D eq x).1
theorem μlinQ60 (u v w a a':Fin 4→ K[X]) (A B Cx E G t:K[X])
  (tn:t≠0)
  (e:∀j,t^2∣A*u j+B*v j+Cx*w j+(t*E)*a j+(t*G)*a' j):
  ∃h:Fin 4→K[X],(∀j,A*u j+B*v j+Cx*w j+(t*E)*a j+(t*G)*a' j=t^2*h j) ∧
   μ u v w a*E+μ u v w a'*G=t*μ u v w h:=by
 choose h eq using e
 let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]
 have mm (y:Fin 4→ K[X]):(R.updateCol 0 y).det=μ u v w y:=by
  unfold μ
  congr 1;ext j k:1
  fin_cases k<;>simp[R]
 have q:A • (fun j=>R j 1)+B • (fun j=>R j 2)+Cx • (fun j=>R j 3)
   +(t*E) • a+(t*G) • a'=t^2 • h:=funext eq
 have q1:=congrArg (fun y=>(R.updateCol 0 y).det) q
 simp only[Matrix.det_updateCol_add,Matrix.det_updateCol_smul,
  Matrix.det_updateCol_eq_zero (M:=R) (by decide:(1:Fin 4)≠0),
  Matrix.det_updateCol_eq_zero (M:=R) (by decide:(2:Fin 4)≠0),
  Matrix.det_updateCol_eq_zero (M:=R) (by decide:(3:Fin 4)≠0),mul_zero,zero_add] at q1
 rw[mm a,mm a'] at q1
 refine ⟨h,eq,?_⟩
 rw[←mm h]
 apply mul_left_cancel₀ tn
 linear_combination q1
theorem μlin (u v w a a':Fin 4→ K[X]) (A B Cx E G t D:K[X])
  (tn:t≠0)
  (e:∀j,t*D∣A*u j+B*v j+Cx*w j+(t*E)*a j+(t*G)*a' j):
  D∣μ u v w a*E+μ u v w a'*G:=by
 choose h eq using e
 let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]
 have mm (y:Fin 4→ K[X]):(R.updateCol 0 y).det=μ u v w y:=by
  unfold μ
  congr 1;ext j k:1
  fin_cases k<;>simp[R]
 have q:A • (fun j=>R j 1)+B • (fun j=>R j 2)+Cx • (fun j=>R j 3)
   +(t*E) • a+(t*G) • a'=(t*D) • h:=funext eq
 have q1:=congrArg (fun y=>(R.updateCol 0 y).det) q
 simp only[Matrix.det_updateCol_add,Matrix.det_updateCol_smul,
  Matrix.det_updateCol_eq_zero (M:=R) (by decide:(1:Fin 4)≠0),
  Matrix.det_updateCol_eq_zero (M:=R) (by decide:(2:Fin 4)≠0),
  Matrix.det_updateCol_eq_zero (M:=R) (by decide:(3:Fin 4)≠0),mul_zero,zero_add] at q1
 rw[mm a,mm a'] at q1
 refine ⟨(R.updateCol 0 h).det,?_⟩
 apply mul_left_cancel₀ tn
 linear_combination q1
end
section
structure Orth (g:s.Square) (p:Parts (s:=s) r) (m n D:K[X]):Prop where
 hh:D∣m*g.h 0+n*g.h 1
 bb:m*p.B 0+n*p.B 1=0
 ff:m*p.A 0+n*p.A 1=0
def X0 (w:Fin 4→ K) (j:Fin 4):=l.L (w j)^2
def X1 (w:Fin 4→ K) (j:Fin 4):=C ((w j)^q)^2*l.L (w j)^2
def X2 (w:Fin 4→ K) (j:Fin 4):=C ((w j)^q)^4*l.L (w j)^2
def P0 (w:Fin 4→ K) (j:Fin 4):=b.m (w j)
def P1 (w:Fin 4→ K) (j:Fin 4):=C ((w j)^q)*b.m (w j)
def m0 (w:Fin 4→ K) (c:Fin 4→ K[X]):=μ (l.X0 w) (l.X1 w) c (P0 (b:=b) w)
def m1 (w:Fin 4→ K) (c:Fin 4→ K[X]):=μ (l.X0 w) (l.X1 w) c (P1 (b:=b) w)
def mask:Fin 4→ K[X]:= ![0,0,0,1]
theorem minor (u v a:Fin 4→ K[X]):
  μ u v mask a =
  a 0*(u 1*v 2-u 2*v 1)+a 1*(u 2*v 0-u 0*v 2)+a 2*(u 0*v 1-u 1*v 0):=by
 let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,mask j]
 change R.det=_
 rw[Matrix.det_succ_column R 3,Fin.sum_univ_four]
 have e0:R 0 3=0:=rfl
 have e1:R 1 3=0:=rfl
 have e2:R 2 3=0:=rfl
 have e3:R 3 3=1:=rfl
 rw[e0,e1,e2,e3]
 simp only[mul_zero,zero_mul,zero_add,mul_one]
 rw[Matrix.det_fin_three]
 change (-1:K[X])^(3+3:ℕ)*(a 0*u 1*v 2-a 0*v 1*u 2-u 0*a 1*v 2+u 0*v 1*a 2
  +v 0*a 1*u 2-v 0*u 1*a 2)=_
 ring
def weight (y z:K):=l.L y^2*l.L z^2*(C (z^q)^2-C (y^q)^2)
def Rz (z:K):=b.m z*p.BB z
end
end Pen
section
def cross (z y:K):=b.A z*b.β y-b.A y*b.β z
theorem cross_degree {z y:K} (hz:z∈b.W) (hy:y∈b.W)
  (le:(b.β y).natDegree≤(b.β z).natDegree):
  (b.cross z y).natDegree≤111695+(b.β z).natDegree:=by
 have e:b.cross z y=b.u z*b.β y-b.u y*b.β z:=by
  rw[cross,b.au hz,b.au hy];ring
 rw[e]
 apply (natDegree_sub_le _ _).trans
 exact max_le (natDegree_mul_le.trans (Nat.add_le_add (show (b.u z).natDegree≤111695 by have:=b.udg hz;omega) le))
  (natDegree_mul_le.trans (Nat.add_le_add (show (b.u y).natDegree≤111695 by have:=b.udg hy;omega) le_rfl))
theorem cross_inside {z y:K} (hz:z∈b.W) (hy:y∈b.W)
  (dn:b.cross z y≠0) (x:F) (ht:0< v4 i x b.T):
  2*v4 i x (b.row z hz).Δ+5*v4 i x (loc (Twin.triple49 (b.row z hz).D))≤4*v4 i x (b.cross z y)+v4 i x b.B:=by
 let n:ℤ:=(2*v4 i x (b.row z hz).Δ+5*v4 i x (loc (Twin.triple49 (b.row z hz).D))-v4 i x b.B+3)/4
 have c (w:K) (h:w∈b.W) (Q:K[X]):At4 i x (b.A w*Q) n:=by
  apply ((a4 _ _ _).mul (a40 i x Q)).weaken
  have:=b.inside52 hz h x ht
  unfold n
  omega
 have e:At4 i x (b.cross z y) n:=by
  rw[cross,sub_eq_add_neg,CharTwo.neg_eq]
  exact (c _ hz _).add (c _ hy _)
 have:=e dn
 unfold n at this
 omega
theorem common54 {z w:K} (hz:z∈b.W) (hw:w∈b.W):
  loc (Twin.triple49 (b.row z hz).D)∣b.A w∧loc (Twin.triple49 (b.row z hz).D)∣b.β w:=by
 constructor
 ·apply at4_dvd47 i (loc_nonzero _)
  intro x _
  by_cases ht:0<v4 i x (loc (Twin.triple49 (b.row z hz).D))
  ·exact (Twin.vtriple49 i x ht).2.le.trans (b.triple_row53 hz hw x ht).2.1
  exact (le_of_not_gt ht).trans (vnn i x _)
 apply at4_dvd47 i (loc_nonzero _)
 intro x _
 by_cases ht:0<v4 i x (loc (Twin.triple49 (b.row z hz).D))
 ·exact (Twin.vtriple49 i x ht).2.le.trans (b.triple_row53 hz hw x ht).2.2
 exact (le_of_not_gt ht).trans (vnn i x _)
theorem fd0 {z:K} (hz:z∈b.W):
  g.t*loc (Twin.triple49 (b.row z hz).D)∣b.A z*p.dd g z+b.β z*p.FF z:=by
 rw[b.ae hz,b.βe hz]
 obtain ⟨H,eH⟩:=(b.row z hz).first.1
 obtain ⟨D,eD⟩:=(b.row z hz).first.2
 rw[eH]
 apply mul_dvd_mul (dvd_refl _)
 apply at4_dvd47 i (loc_nonzero _)
 intro x hn
 have r0:=(Pen.residual62 hz D H x eD eH).2.1 (pow_ne_zero 4 hn)
 rw[vpow i x hn] at r0
 have h1:=(b.triple_score50 hz x).2
 have h2:=vnn i x H
 have h3:=vnode i x
 have h4:=(b.triple_score50 hz x).1
 omega
namespace Pen
variable {b:Batch g p i} (l:Pen b)
theorem cross_formula {z y:K} (hz:z∈l.V) (hy:y∈l.V):
  b.cross z y=(C (y^q)-C (z^q))*(l.L z*l.L y)*(l.a0*l.c1+l.a1*l.c0):=by
 rw[cross,l.ae z hz,l.ae y hy,l.ce y hy,l.ce z hz]
 rw[←show l.a0*l.c1-l.a1*l.c0=l.a0*l.c1+l.a1*l.c0 by rw[sub_eq_add_neg,CharTwo.neg_eq]]
 ring
theorem cross_ne (hq:q=1∨q=2) (ok:l.a0*l.c1+l.a1*l.c0≠0)
  {z y:K} (hz:z∈l.V) (hy:y∈l.V) (n:y≠z):b.cross z y≠0:=by
 rw[l.cross_formula hz hy]
 exact mul_ne_zero (mul_ne_zero (Mob47.unit_diff hq n).ne_zero
  (mul_ne_zero (l.ln hz) (l.ln hy))) ok
namespace Orth
variable {m n T:K[X]} (o:Orth g p m n T)
include o
theorem shift (z y:K):
  T∣(n-C (y^q)*m)*p.dd g z-(n-C (z^q)*m)*p.dd g y ∧
  (n-C (y^q)*m)*p.FF z=(n-C (z^q)*m)*p.FF y:=by
 have hh:T∣m*d g p 0+n*d g p 1:=by
  rw[show m*d g p 0+n*d g p 1=m*g.h 0+n*g.h 1+(m*p.B 0+n*p.B 1) by unfold d;ring,
   o.bb,add_zero]
  exact o.hh
 constructor
 ·convert dvd_mul_of_dvd_right hh (C (z^q)-C (y^q)) using 1
  rw[de,de];ring
 ·unfold Parts.FF part
  linear_combination (C (z^q)-C (y^q))*o.ff
theorem apply_row {z y:K} (hy:y∈b.W) (eq:T=g.t*loc (Twin.triple49 (b.row y hy).D)):
  T∣(n-C (y^q)*m)*(b.A y*p.dd g z+b.β y*p.FF z):=by
 obtain ⟨ds,fs⟩:=o.shift z y
 rw[eq] at ds ⊢
 convert dvd_add (dvd_mul_of_dvd_right ds (b.A y))
  (dvd_mul_of_dvd_right (b.fd0 hy) (n-C (z^q)*m)) using 1
 linear_combination b.β y*fs
theorem carry {z y:K} (hz:z∈b.W) (hy:y∈b.W) (eq:T=g.t*loc (Twin.triple49 (b.row z hz).D)):
  g.t*loc (Twin.triple49 (b.row z hz).D)^2∣(n+C (y^q)*m)*b.cross z y*p.FF z ∧
  g.t*loc (Twin.triple49 (b.row z hz).D)^2∣(n+C (y^q)*m)*b.cross z y*p.dd g z:=by
 have h:=o.apply_row (z:=z) hy (by rw[eq];unfold Twin.triple49;rw[b.orders z hz y hy])
 rw[eq,sub_eq_add_neg,CharTwo.neg_eq] at h
 rw[sq,←mul_assoc]
 have r0:=dvd_mul_of_dvd_right (b.fd0 hz) (n+C (y^q)*m)
 constructor
 ·convert dvd_sub (mul_dvd_mul h (b.common54 hz hz).1) (mul_dvd_mul r0 (b.common54 hz hy).1) using 1
  unfold cross;ring
 ·convert dvd_sub (mul_dvd_mul r0 (b.common54 hz hy).2) (mul_dvd_mul h (b.common54 hz hz).2) using 1
  unfold cross;ring
end Orth
end Pen
end
end Batch
end Square
end Span47
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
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
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} {s:f.Span47}
namespace Square
open B6407NativeLabelAssembly
variable {r:f.Rich} {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K →+* F}
variable {g:s.Square} {p:Parts (s:=s) r}
namespace Batch
namespace Pen
variable {b:Batch g p i} (l:Pen b)
section
def core60 (z:K):=Twin.core47 (f.a z)
def triple60 {z:K} (h:z∈l.V):=loc (Twin.triple49 (b.row z (l.sub h)).D)
theorem trip60 {z y:K} (h:z∈l.V) (g0:y∈l.V):l.triple60 h=l.triple60 g0:=by
 unfold triple60 Twin.triple49
 rw[b.orders z (l.sub h) y (l.sub g0)]
theorem coreOrd60 {z:K} (h:z∈l.V) (x:F):
 let a:=v4 i x (f.a z)
 let c:=v4 i x (core60 (f:=f) z)
 a≤c+1∧c%2=0:=by
 intro a c
 have n:=AbRow.cgne (f.an z (b.sub (l.sub h)))
 have ac:At4 i x (Twin.core47 (f.a z)) (a-1):=by
  obtain ⟨u,v,j⟩:=AbRow.cgbez53 (f.a z)
  rw[j]
  exact (((a4 i x _).mul (a40 i x _)).weaken (by unfold a;omega)).add
    (((a4 i x _).deriv.mul (a40 i x _)).weaken (by omega))
 have le:=ac n
 obtain ⟨H,e⟩:=(derivative_eq_zero_iff_sq _).mp (Twin.core47_flat (f.a z))
 have hn:H≠0:=by intro t;rw[e,t,sq,zero_mul] at n;contradiction
 unfold c core60
 rw[e] at le ⊢
 rw[vpow i x hn] at le ⊢
 omega
theorem L60 {z:K} (h:z∈l.V) (x:F):
 4*v4 i x (l.L z)≤v4 i x (f.a z)+v4 i x (b.row z (l.sub h)).E:=by
 let y:=b.row z (l.sub h)
 have u:IsUnit Ndom.derivative:=by rw[y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
 have da:l.L z∣y.A:=by unfold y;rw[←b.ae (l.sub h),l.ae _ h];exact dvd_mul_right _ _
 have db:l.L z∣y.β:=by unfold y;rw[←b.βe (l.sub h),l.ce _ h];exact dvd_mul_right _ _
 have dv:l.L z^4∣f.a z*y.E:=by
  apply u.dvd_mul_left.mp
  rw[←mul_assoc,y.aeq]
  exact dvd_add (pow_dvd_pow_of_dvd da _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd db _) _)
 have e:=vdvd i x (mul_ne_zero (f.an _ y.hz) y.en) dv
 rw[vpow i x (l.ln h),vmul i x (f.an _ y.hz) y.en] at e
 exact e
theorem mv60 {z:K} (h:z∈l.V) (x:F):
 2*v4 i x (b.m z)=v4 i x (f.b z)+v4 i x r.l+v4 i x (b.row z (l.sub h)).E:=by
 rw[b.me (l.sub h)]
 exact (b.row z (l.sub h)).vmb i x
-- Two roots of a residual affine row force the entire row to vanish.
-- If the pencil is constant we only need one root.
theorem affine67 (x:F) (A D:K[X]) {s t z:K}
 (mode:D=0 ∨ s≠t)
 (hs:At4 i x (A+C (s^q)*D) 1) (ht:At4 i x (A+C (t^q)*D) 1)
 (hq:q=1∨q=2):
 At4 i x (A+C (z^q)*D) 1:=by
 rcases mode with e|ne
 ·simpa only[e,mul_zero,add_zero] using hs
 have unit:s^q-t^q≠0:=by
  intro e
  have h:=(zc47_unit hq ne).ne_zero
  apply h
  rw[zc47,zc47,sub_eq_zero.mp e,sub_self]
 have pay:At4 i x (C (s^q-t^q)*(A+C (z^q)*D)) 1:=by
  rw[map_sub,show (C (s^q)-C (t^q))*(A+C (z^q)*D)=
    (C (z^q)-C (t^q))*(A+C (s^q)*D)+(C (s^q)-C (z^q))*(A+C (t^q)*D) by ring]
  exact (((a40 i x _).mul hs).weaken (by decide)).add (((a40 i x _).mul ht).weaken (by decide))
 intro n
 have u:=C_ne_zero.mpr unit
 have h:=pay (mul_ne_zero u n)
 rw[vmul i x u n,vconst,zero_add] at h
 exact h

theorem pair67 (x:F) {s t z:K} (hs:s∈l.V) (ht:t∈l.V) (hz:z∈l.V)
 (mode:(l.a1=0∧l.c1=0) ∨ s≠t)
 (us:v4 i x (l.L s)=0) (ut:v4 i x (l.L t)=0)
 (tr:0<v4 i x (l.triple60 hz)):
 4*(v4 i x (l.L z)+1)≤v4 i x (f.a z)+v4 i x (b.row z (l.sub hz)).E:=by
 let y:=b.row z (l.sub hz)
 have be {w:K} (hw:w∈l.V) (zero:v4 i x (l.L w)=0):
    At4 i x (l.a0+C (w^q)*l.a1) 1 ∧ At4 i x (l.c0+C (w^q)*l.c1) 1:=by
  obtain ⟨_,a,c⟩:=b.triple_row53 (l.sub hz) (l.sub hw) x tr
  rw[l.ae _ hw] at a
  rw[l.ce _ hw] at c
  constructor
  ·intro n
   rw[vmul i x (l.ln hw) n,zero,zero_add] at a
   exact a
  intro n
  rw[vmul i x (l.ln hw) n,zero,zero_add] at c
  exact c
 obtain ⟨as0,cs⟩:=be hs us
 obtain ⟨at0,ct⟩:=be ht ut
 have a:At4 i x y.A (v4 i x (l.L z)+1):=by
  unfold y
  rw[←b.ae (l.sub hz),l.ae _ hz]
  exact (a4 i x _).mul (affine67 x _ _ (mode.imp_left And.left) as0 at0 l.qual)
 have c:At4 i x y.β (v4 i x (l.L z)+1):=by
  unfold y
  rw[←b.βe (l.sub hz),l.ce _ hz]
  exact (a4 i x _).mul (affine67 x _ _ (mode.imp_left And.right) cs ct l.qual)
 have h:At4 i x (Ndom.derivative*f.a z*y.E) (4*(v4 i x (l.L z)+1)):=by
  rw[y.aeq]
  exact (a.pow 4).add (((a40 i x _).mul (c.pow 4)).weaken (by omega))
 have na:=f.an z y.hz
 have nd:Ndom.derivative≠0:=by rw[y.w.md];exact C_ne_zero.mpr y.w.mn
 have p:=h (mul_ne_zero (mul_ne_zero nd na) y.en)
 rw[vmul i x (mul_ne_zero nd na) y.en,vmul i x nd na,y.w.md,vconst,zero_add] at p
 exact p

-- With fewer than two spare orders off column k, some two of the
-- four entries of U vanish.
theorem twoZero67 (U:Fin 4→ℤ) (nn:∀j,0≤U j) (k:Fin 4)
 (small:(∑j,U j)<U k+2):
 ∃s t:Fin 4,s≠t∧U s=0∧U t=0:=by
 rw[Fin.sum_univ_four] at small
 by_contra bad
 push Not at bad
 have h (s t:Fin 4) (st:s≠t):1≤U s+U t:=by
  have:=nn s
  have:=nn t
  by_cases z:U s=0
  ·have:=bad s t st z;omega
  omega
 have h01:=h 0 1 (by decide)
 have h02:=h 0 2 (by decide)
 have h03:=h 0 3 (by decide)
 have h12:=h 1 2 (by decide)
 have h13:=h 1 3 (by decide)
 have h23:=h 2 3 (by decide)
 have ks:∀j:Fin 4,j=0∨j=1∨j=2∨j=3:=by decide
 rcases ks k with rfl|rfl|rfl|rfl <;>omega
theorem out60 {z:K} (h:z∈l.V) (x:F) (t:v4 i x b.T=0):
 32*(2*v4 i x (l.L z)-v4 i x (b.m z))≤16*v4 i x (l.L z)+8*v4 i x (core60 (f:=f) z):=by
 let y:=b.row z (l.sub h)
 obtain ⟨n,g0,_,_⟩:=b.external60 (l.sub h) x t
 have e:=l.mv60 h x
 have v:=y.va i x
 rw[←b.me (l.sub h)] at v
 have j:=y.vj i x
 have d:=vnn i x r.l
 have k:=vnn i x (f.b z)
 obtain ⟨a,c⟩:=l.coreOrd60 h x
 apply MuCut60.out _ _ _ _ _ (l.L60 h x) a c (vnn ..) (vnn ..) _ (vnn ..) (vnn ..)
 all_goals unfold y at *;omega
end
section
variable (w:Fin 4→K) (hw:∀j,w j∈l.V)
def cost60 (pen:Pen b) (w:Fin 4→K) (_:∀j,w j∈pen.V) (x:F) (j:Fin 4):ℤ:=
 8*v4 i x (core60 (f:=f) (w j))
theorem costnn60 (x:F) (j:Fin 4):0≤l.cost60 w hw x j:=by
 unfold cost60; exact mul_nonneg (by decide) (vnn ..)
theorem fixed60 (mode:(l.a1=0∧l.c1=0) ∨ Function.Injective w) (j k:Fin 4) (x:F) (ht:0<v4 i x b.T):
 let U:=fun j=>v4 i x (l.L (w j))
 let y0:=fun j=>2*U j-v4 i x (b.m (w j))
 16*y0 j+16*(2*U k-v4 i x (b.row (w k) (l.sub (hw k))).E/2)+88*v4 i x (l.triple60 (hw 0))≤
 8*v4 i x b.B+16*(∑j,U j)+∑j,l.cost60 w hw x j:=by
 intro U y0
 let e:=fun j=>v4 i x (b.row (w j) (l.sub (hw j))).E
 let D:=v4 i x (l.triple60 (hw 0))
 let a:=v4 i x (f.a (w 0))
 let B:=v4 i x (f.b (w 0))
 have av (d:Fin 4):v4 i x (f.a (w d))=a:=b.sameA _ (l.sub (hw d)) _ (l.sub (hw 0)) x ht
 have bv (d:Fin 4):v4 i x (f.b (w d))=B:=(b.same _ (l.sub (hw d)) _ (l.sub (hw 0)) x ht).1
 have eq (d:Fin 4):2*v4 i x (b.m (w d))=B+v4 i x r.l+e d:=by
  rw[l.mv60 (hw d),bv]
 have ua (d:Fin 4):4*U d≤a+e d:=by
  rw[←av d];exact l.L60 (hw d) x
 obtain ⟨t₀,_,tm⟩:=Finset.exists_min_image Finset.univ e Finset.univ_nonempty
 have td:e t₀≤e k:=tm _ (Finset.mem_univ _)
 have hi:2*y0 j+B+v4 i x r.l≤a:=by have:=eq j;have:=ua j;unfold y0;omega
 have tr:D=0∨(D=1∧2≤B∧3≤e t₀∧(e t₀=3→3≤B)):=by
  by_cases h:0<D
  ·have h0:0<v4 i x (l.triple60 (hw t₀)):=by rw[l.trip60 (hw t₀) (hw 0)];exact h
   obtain ⟨m,m'⟩:=b.triple_b52 (l.sub (hw t₀)) x ht h0
   have i0:=(b.triple_score50 (l.sub (hw t₀)) x).2
   rw[bv] at m m'
   exact .inr ⟨(Twin.vtriple49 i x h).2,m,by change 3*v4 i x (l.triple60 (hw t₀))≤e t₀ at i0;omega,m'⟩
  exact .inl (le_antisymm (not_lt.mp h) (vnn ..))
 have pay:=MuCut60.ins a B (v4 i x r.l) (y0 j) (U k) (e k) (e t₀) D
   (vnn ..) (vnn ..) (vnn ..) (vnn ..) hi (by have:=eq k;omega) (ua k) td (vnn ..)
   (by have:=eq t₀;omega) tr
 let C0:=2*(a/2)
 have low:32*C0≤∑j,l.cost60 w hw x j:=by
  have le (d:Fin 4) (_:d∈Finset.univ):8*C0≤l.cost60 w hw x d:=by
   obtain ⟨h1,h2⟩:=l.coreOrd60 (hw d) x
   rw[av] at h1
   unfold C0 cost60
   omega
  have h:=Finset.sum_le_sum le
  simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  omega
 have ub:=Finset.single_le_sum (f:=U) (fun j _=>vnn ..) (Finset.mem_univ k)
 have bb:B+2*D≤v4 i x b.B:=b.extra60 _ (l.sub (hw 0)) x ht
 change _+88*D≤_
 unfold C0 at low
 by_cases small:(∑d,U d)<U k+2*D
 ·have dp:0<D:=by omega
  have one:D=1:=(Twin.vtriple49 i x dp).2
  obtain ⟨s,t,ne,us,ut⟩:=twoZero67 U (fun _=>vnn ..) k (by omega)
  have trj:0<v4 i x (l.triple60 (hw j)):=by rw[l.trip60 (hw j) (hw 0)];exact dp
  have alt:(l.a1=0∧l.c1=0) ∨ w s≠w t:=mode.imp_right (fun f=>f.ne ne)
  have aa:=l.pair67 x (hw s) (hw t) (hw j) alt us ut trj
  rw[av] at aa
  have plus:2*(y0 j+2)+B+v4 i x r.l≤a:=by
   change 4*(U j+1)≤a+e j at aa
   have:=eq j
   unfold y0
   omega
  have gain:=MuCut60.ins a B (v4 i x r.l) (y0 j+2) (U k) (e k) (e t₀) D
    (vnn ..) (vnn ..) (vnn ..) (vnn ..) plus (by have:=eq k;omega) (ua k) td (vnn ..)
    (by have:=eq t₀;omega) tr
  unfold e at gain
  clear * - gain low ub bb one
  omega
 unfold e at pay
 clear * - pay low small bb
 omega
end
section
theorem muSum60 (u v w a e:Fin 4→K[X]) (r s:K[X]):
 μ u v w a*r+μ u v w e*s=μ u v w (fun j=>a j*r+e j*s):=by
 let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]
 have mm (y:Fin 4→K[X]):(R.updateCol 0 y).det=μ u v w y:=by
  unfold μ
  congr 1;ext j k:1
  fin_cases k<;>simp[R]
 rw[←mm,←mm e,←mm,show (fun j=>a j*r+e j*s)=r • a+s • e by funext j;simp;ring,
   Matrix.det_updateCol_add,Matrix.det_updateCol_smul,Matrix.det_updateCol_smul];ring
theorem muAt60 (x:F) (u v w a:Fin 4→K[X]) (L:Fin 4→ℤ) (d:ℤ)
 (ul:∀j,At4 i x (u j) (L j)) (vl:∀j,At4 i x (v j) (L j)) (wl:∀j,At4 i x (w j) (L j))
 (al:∀j,At4 i x (a j) (L j+d)):
 At4 i x (μ u v w a) ((∑j,L j)+d):=by
 let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]
 let c:Fin 4→ℤ:=![d,0,0,0]
 have e (j k:Fin 4):At4 i x (R j k) (L j+c k):=by
  fin_cases k<;>simp[R,c]
  ·exact al _
  ·exact ul _
  ·exact vl _
  ·exact wl _
 change At4 i x R.det _
 rw[Matrix.det_apply']
 apply Batch.sumA
 intro σ _
 have b:=Order60.prodA (i:=i) x (fun j=>R (σ j) j) Finset.univ (fun j=>L (σ j)+c j)
  (fun j _=>e (σ j) j)
 rw[Finset.sum_add_distrib,Equiv.sum_comp σ,show (∑j,c j)=d by simp[Fin.sum_univ_four,c]] at b
 simpa only [zero_add] using (a40 i x (↑(↑(Equiv.Perm.sign σ):ℤ):K[X])).mul b
def col60 (w:Fin 4→K) (c:Fin 4→K[X]) (j:Fin 4):=c j*(l.L (w j))^2
def hit60 (w:Fin 4→K) (c:Fin 4→K[X]):=
 l.m0 w (l.col60 w c)*p.B 0+l.m1 w (l.col60 w c)*p.B 1
theorem hitEq60 (w:Fin 4→K) (c:Fin 4→K[X]):
 l.hit60 w c=μ (l.X0 w) (l.X1 w) (l.col60 w c) (fun j=>Rz (b:=b) (w j)):=by
 unfold hit60 m0 m1
 rw[muSum60]
 congr 1
 funext j
 unfold P0 P1 Rz Parts.BB part;ring
theorem muH60 (w:Fin 4→K) (hw:∀j,w j∈l.V)
 (c:Fin 4→K[X]) (fit:∀j,l.u2*l.X2 w j=l.u2*l.col60 w c j):
 ∃a:Fin 4→K[X],(∀j,∀x:F,At4 i x (a j) (v4 i x (b.row (w j) (l.sub (hw j))).E/2)) ∧
 l.hit60 w c=μ (l.X0 w) (l.X1 w) (l.col60 w c) (fun j=>b.m (w j)*p.dd g (w j))+
 g.t*μ (l.X0 w) (l.X1 w) (l.col60 w c) a:=by
 obtain ⟨a,ah,h⟩:=μlinQ60 (l.X0 w) (l.X1 w) (l.col60 w c) (P0 (b:=b) w) (P1 (b:=b) w)
   l.u0 l.u1 l.u2 (g.h 0) (g.h 1) g.t g.tn (by
    intro j
    rw[←fit]
    exact l.second _ (hw j))
 refine ⟨a,?_,?_⟩
 ·intro j x
  apply l.second62 (hw j) (a j) _ x
  rw[show C ((w j)^q)^4*l.L (w j)^2=l.X2 w j by rfl,fit]
  exact ah j
 rw[←h,←sub_eq_iff_eq_add,sub_eq_add_neg,CharTwo.neg_eq]
 unfold hit60 m0 m1
 rw[show ∀A B x y u v:K[X],A*x+B*y+(A*u+B*v)=A*(x+u)+B*(y+v) by intros;ring,muSum60]
 congr 1
 funext j
 unfold P0 P1 Parts.dd Square.hz Parts.BB part
 ring
theorem dd60 (g:s.Square) (p:Parts (s:=s) r) (i:K→+*F) (x:F) (z:K):
 At4 i x (p.dd g z) ((v4 i x g.t+1)/2):=by
 intro n
 have d:g.t^2∣Ndom*(p.dd g z)^4:=by
  have t:g.t^2∣(p.FF z)^4:=by rw[show (4:ℕ)=2*2 from rfl,pow_mul];exact pow_dvd_pow_of_dvd (p.fd g z) _
  apply (dvd_add_right t).mp
  rw[←p.jet g z];exact dvd_mul_right _ _
 have v:=vdvd i x (mul_ne_zero ndomN (pow_ne_zero _ n)) d
 rw[vpow i x g.tn,vmul i x ndomN (pow_ne_zero _ n),vpow i x n] at v
 have h:=vnode i x
 omega
end
section
theorem order60 (w:Fin 4→K) (hw:∀j,w j∈l.V)
 (c:Fin 4→K[X]) (fit:∀j,l.u2*l.X2 w j=l.u2*l.col60 w c j)
 (ne:l.hit60 w c≠0) (x:F):
 let U:=fun j=>v4 i x (l.L (w j))
 let y0:=fun j=>2*U j-v4 i x (b.m (w j))
 let V:=v4 i x (l.hit60 w c)
 ∃j k:Fin 4,2*(∑a,U a)≤V+y0 j ∧
  4*v4 i x g.t+16*(∑a,U a)≤8*V+4*y0 j+4*(2*U k-v4 i x (b.row (w k) (l.sub (hw k))).E/2):=by
 intro U y0 V
 let T:Fin 4→ℤ:=fun j=>2*U j
 obtain ⟨j,_,ym⟩:=Finset.exists_max_image Finset.univ y0 Finset.univ_nonempty
 let e:Fin 4→ℤ:=fun j=>v4 i x (b.row (w j) (l.sub (hw j))).E
 let Qeff:Fin 4→ℤ:=fun j=>T j-e j/2
 obtain ⟨k,_,um⟩:=Finset.exists_max_image Finset.univ Qeff Finset.univ_nonempty
 have jc (j':Fin 4):T j'-y0 j≤v4 i x (b.m (w j')):=by
  have e:=ym j' (Finset.mem_univ _)
  change 2*U j'-v4 i x (b.m (w j'))≤_ at e
  unfold T;omega
 have kc (j':Fin 4):T j'-e j'/2≤Qeff k:=um j' (Finset.mem_univ _)
 have a0 (j:Fin 4):At4 i x (l.X0 w j) (T j):=(a4 i x _).pow 2
 have a1 (j:Fin 4):At4 i x (l.X1 w j) (T j):=((a40 i x _).mul (a0 j)).weaken (by omega)
 have a2 (j:Fin 4):At4 i x (l.col60 w c j) (T j):=((a40 i x _).mul (a0 j)).weaken (by omega)
 have mu (d:ℤ) (z:Fin 4→K[X]) (h:∀j,At4 i x (z j) (T j+d)):
  At4 i x (μ (l.X0 w) (l.X1 w) (l.col60 w c) z) (2*(∑a,U a)+d):=by
  rw[Finset.mul_sum];exact muAt60 x _ _ _ _ T d a0 a1 a2 h
 have small:2*(∑a,U a)≤V+y0 j:=by
  have f:At4 i x (l.hit60 w c) (2*(∑a,U a)+ -y0 j):=by
   rw[hitEq60]
   apply mu
   intro d
   have:=jc d
   exact ((a4 i x (b.m (w d))).mul (a40 i x _)).weaken (by omega)
  have:=f ne
  unfold V;omega
 obtain ⟨a,ah,ea⟩:=l.muH60 w hw c fit
 let τ:=v4 i x g.t
 have fbound:At4 i x (l.hit60 w c) (2*(∑a,U a)+min ((τ+1)/2-y0 j) (τ-Qeff k)):=by
  rw[ea]
  apply At4.add
  ·apply mu
   intro d
   have:=jc d
   exact ((a4 i x (b.m (w d))).mul (dd60 g p i x (w d))).weaken (by unfold τ;omega)
  have g0:=mu (-(Qeff k)) a (fun d=>(ah d x).weaken (by have:=kc d;unfold e at this;omega))
  exact ((a4 i x _).mul g0).weaken (by unfold τ;omega)
 refine ⟨j,k,small,?_⟩
 have h:y0 j≤Qeff k:=by
  have k0:=kc j
  have m0:=l.mv60 (hw j) x
  have fn:=vnn i x (f.b (w j))
  have ln:=vnn i x r.l
  unfold T e at k0
  unfold y0;omega
 have fd:=fbound ne
 change _≤_+4*Qeff k
 unfold τ at fd
 unfold V at *
 clear * - fd h small;omega
end
section
theorem point60 (w:Fin 4→K) (hw:∀j,w j∈l.V)
 (mode:(l.a1=0∧l.c1=0) ∨ Function.Injective w)
 (c:Fin 4→K[X]) (fit:∀j,l.u2*l.X2 w j=l.u2*l.col60 w c j)
 (ne:l.hit60 w c≠0) (x:F):
 16*v4 i x g.t+88*v4 i x (l.triple60 (hw 0))+48*(∑j,v4 i x (l.L (w j)))≤
 32*v4 i x (l.hit60 w c)+8*v4 i x b.B+∑j,l.cost60 w hw x j:=by
 obtain ⟨j,k,lo,hi⟩:=l.order60 w hw c fit ne x
 dsimp only at hi lo
 by_cases ht:0<v4 i x b.T
 ·have p0:=l.fixed60 w hw mode j k x ht
  dsimp only at p0
  clear * - hi p0
  omega
 have h0:v4 i x b.T=0:=le_antisymm (not_lt.mp ht) (vnn ..)
 obtain ⟨_,t0,tr,_⟩:=b.external60 (l.sub (hw 0)) x h0
 change v4 i x (l.triple60 (hw 0))=0 at tr
 have c0:=Finset.single_le_sum (f:=l.cost60 w hw x) (fun j _=>l.costnn60 w hw x j) (Finset.mem_univ j)
 have u:=Finset.single_le_sum (f:=fun j=>v4 i x (l.L (w j))) (fun j _=>vnn ..) (Finset.mem_univ j)
 have bn:=vnn i x b.B
 have a:=l.out60 (hw j) x h0
 unfold cost60 at *
 clear * - a u bn c0 tr t0 lo;omega
theorem count60 (w:Fin 4→K) (hw:∀j,w j∈l.V)
 (mode:(l.a1=0∧l.c1=0) ∨ Function.Injective w)
 {u:ℕ} (u0:∀j,(l.L (w j)).natDegree=u)
 (c:Fin 4→K[X]) (fit:∀j,l.u2*l.X2 w j=l.u2*l.col60 w c j)
 (ne:l.hit60 w c≠0):
 16*g.t.natDegree+88*(l.triple60 (hw 0)).natDegree+192*u≤
 32*(l.hit60 w c).natDegree+8*b.B.natDegree+
  (∑j:Fin 4,(8*(core60 (f:=f) (w j)).natDegree)):=by
 let R:K[X]→Finset F:=fun p=>(p.map i).roots.toFinset
 let G:Finset F:=(R g.t∪R (l.triple60 (hw 0)))∪Finset.univ.biUnion fun j=>R (l.L (w j))
 have p0:=Finset.sum_le_sum (s:=G) (fun x _=>l.point60 w hw mode c fit ne x)
 simp only[Finset.sum_add_distrib,←Finset.mul_sum] at p0
 have tt:=vFull i g.t G (Finset.subset_union_left.trans Finset.subset_union_left)
 have uu:=vFull i (l.triple60 (hw 0)) G (Finset.subset_union_right.trans Finset.subset_union_left)
 have a0 (j:Fin 4) (_:j∈Finset.univ):∑x∈G,v4 i x (l.L (w j))=(u:ℤ):=by
  rw[vFull,u0]
  exact (Finset.subset_biUnion_of_mem (fun j=>R (l.L (w j))) (Finset.mem_univ j)).trans Finset.subset_union_right
 have a:=Finset.sum_congr (s₂:=Finset.univ) rfl a0
 rw[Finset.sum_comm] at a
 simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a
 have d (j:Fin 4) (_:j∈Finset.univ):∑x∈G,l.cost60 w hw x j≤
   ((8*(core60 (f:=f) (w j)).natDegree:ℕ):ℤ):=by
  unfold cost60
  simp only[Finset.sum_add_distrib,←Finset.mul_sum,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (vSum ..) (by decide)
 have cost:=Finset.sum_le_sum d
 rw[Finset.sum_comm,←Nat.cast_sum] at cost
 have hit:=vSum i (l.hit60 w c) G
 have bb:=vSum i b.B G
 omega
end
section
open Five65
theorem ell65 {z:K} (hz:z∈l.V) (x:F):
  2*v4 i x (l.L z)≤v4 i x (b.row z (l.sub hz)).E:=by
 let y:=b.row z (l.sub hz)
 have h:=y.w.valuation60 i x
 rw[←y.a] at h
 have t:=l.L60 hz x
 change _≤v4 i x y.E at h
 unfold y at *
 omega
def quotient65 (z:K):=b.m z/l.L z
theorem mul65 {z:K} (hz:z∈l.V):l.L z*l.quotient65 z=b.m z:=by
 apply EuclideanDomain.mul_div_cancel' (l.ln hz)
 apply at4_dvd47 i (l.ln hz)
 intro x _
 have h:=l.ell65 hz x
 have v:=l.mv60 hz x
 have b0:=vnn i x (f.b z)
 have l0:=vnn i x r.l
 omega
theorem qn65 {z:K} (hz:z∈l.V):l.quotient65 z≠0:=by
 exact right_ne_zero_of_mul (show l.L z*l.quotient65 z≠0 by rw[l.mul65 hz];exact b.mn (l.sub hz))
theorem scaled65 {z:K} (hz:z∈l.V) {c:K[X]} (fit:l.u2*(C (z^q)^4*l.L z^2)=l.u2*(c*l.L z^2)):
 rowrel g.t (g.h 0) (g.h 1) l.u0 l.u1 l.u2
  (Five65.row (l.quotient65 z) (C (z^q)) (l.L z) c):=by
 obtain ⟨D,e⟩:=l.second z hz
 have d:l.L z∣D:=by
  apply at4_dvd47 i (l.ln hz)
  intro x dn
  have s:=l.ell65 hz x
  have q:=l.second62 hz D e x dn
  omega
 rw[fit,←l.mul65 hz] at e
 obtain ⟨k,ek⟩:=d
 refine ⟨k,?_⟩
 apply mul_left_cancel₀ (l.ln hz)
 rw[ek] at e
 change l.L z*(g.t*g.h 0*l.quotient65 z+g.t*g.h 1*(C (z^q)*l.quotient65 z)+l.u0*l.L z+l.u1*(C (z^q)^2*l.L z)+l.u2*(c*l.L z))=_
 linear_combination e

theorem triple65 {z:K} (hz:z∈l.V):4*(b.row z (l.sub hz)).D.n3≤b.B.natDegree:=by
 let y:=b.row z (l.sub hz)
 let T:=loc (Twin.triple49 y.D)
 have dv:T^4∣b.B:=by
  apply at4_dvd47 i (pow_ne_zero _ (loc_nonzero _))
  intro x _
  rw[vpow i x (show T≠0 from loc_nonzero _)]
  by_cases gt:0<v4 i x T
  ·have ht:0<v4 i x b.T:=by
    have p0:=(b.triple_score50 (l.sub hz) x).1
    change v4 i x T≤_ at p0
    rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) (p.fn g _ b.hy),vmul i x ndomN g.tn]
    have:=vnn i x (p.FF b.y)
    have:=vnn i x g.t
    omega
   have p0:=(b.triple_b52 (l.sub hz) x ht gt).1
   have p1:=b.extra60 z (l.sub hz) x ht
   change _+2*v4 i x T≤_ at p1
   have e:v4 i x T=1:=(Twin.vtriple49 i x gt).2
   omega
  have:=vnn i x b.B
  omega
 have h:=natDegree_le_of_dvd dv b.bn
 rw[natDegree_pow,show T.natDegree=y.D.n3 from Twin.triple_degree49] at h
 exact h

theorem qdeg65 {z:K} (hz:z∈l.V):
  2*((l.quotient65 z).natDegree+(l.L z).natDegree)≤b.κ+r.l.natDegree+(b.row z (l.sub hz)).E.natDegree:=by
 have e:=congrArg natDegree (l.mul65 hz)
 rw[natDegree_mul (l.ln hz) (l.qn65 hz),Nat.add_comm] at e
 rw[e]
 let a:=b.row z (l.sub hz)
 rw[b.me (l.sub hz)]
 change 2*a.m.natDegree≤b.κ+r.l.natDegree+a.E.natDegree
 have sm:=a.w.deg_m
 rw[←a.lh] at sm
 have me:=congrArg natDegree a.c.m2
 rw[natDegree_pow,natDegree_mul a.w.m0 a.w.en] at me
 rw[AbRow.m,natDegree_mul a.w.γn a.c.nn,natDegree_C,zero_add]
 have st:cost a.D+r.l.natDegree=b.κ:=b.sameκ z (l.sub hz)
 unfold AbRow.E;omega

include l in
theorem shift65 (j:Fin 2):g.t∣(g.h j+p.B j)^2:=by
 have dv (z:K):g.t∣(p.dd g z)^2:=by
  apply at4_dvd47 i g.tn
  intro x n
  have nn:p.dd g z≠0:=by intro e;apply n;rw[e,zero_pow (by decide:2≠0)]
  rw[vpow i x nn]
  have:=dd60 g p i x z nn
  omega
 have qp:0<q:=by have:=l.qual;omega
 have h0:=dv 0
 rw[de,zero_pow qp.ne',map_zero,zero_mul,add_zero] at h0
 fin_cases j
 ·exact h0
 have h1:=dv 1
 rw[de,one_pow,map_one,one_mul,add_pow_char _ _ 2] at h1
 exact (dvd_add_right h0).mp h1

set_option maxHeartbeats 650000 in
-- Reduce the three entries together, including the residue of the relation.
private theorem abGcd66 (x:F) (P Q:K[X]) {n:ℤ}
    (a:At4 i x P n) (b:At4 i x Q n) :
    At4 i x (EuclideanDomain.gcd P Q) n:=by
 rw[EuclideanDomain.gcd_eq_gcd_ab]
 exact ((a.mul (a40 i x _)).weaken (by omega)).add
    ((b.mul (a40 i x _)).weaken (by omega))

private theorem rowCost66 (u a c n e v d:ℤ)
    (un:0≤u) (ac:a≤c+1) (ev:c%2=0) (cn:0≤c)
    (au:4*u≤a+e) (ue:2*u≤e) (ne:e≤2*n)
    (vn:0≤v) (ve:3*v≤e) (vs:v≤1)
    (base:e/2≤d) (sharp:e=3∨0<v → (e+1)/2≤d) :
    let r:=max u ((20*u+6*v-5*c-2*e+9)/10)
    r≤2*u ∧ r≤n ∧ r≤d :=by
 intro r
 have hit:20*u+6*v≤10*d+5*c+2*e:=by
  by_cases p:e=3∨0<v
  ·have:=sharp p;omega
  by_cases h:e≥5
  ·omega
  omega
 unfold r
 omega

set_option maxHeartbeats 2600000 in
theorem normal66 {z:K} (hz:z∈l.V) :
 ∃G A M:K[X], G*A=l.L z^2 ∧ G*M=b.m z ∧ A≠0 ∧ M≠0 ∧
   A.natDegree≤(l.L z).natDegree ∧
   10*A.natDegree+6*(b.row z (l.sub hz)).D.n3≤
     5*(core60 (f:=f) z).natDegree+2*(b.row z (l.sub hz)).E.natDegree ∧
   2*(M.natDegree+(l.L z).natDegree)≤b.κ+r.l.natDegree+(b.row z (l.sub hz)).E.natDegree ∧
   ∀c:K[X], l.u2*(C (z^q)^4*l.L z^2)=l.u2*(c*l.L z^2) →
     rowrel g.t (g.h 0) (g.h 1) l.u0 l.u1 l.u2 (Five65.row M (C (z^q)) A c):=by
 obtain ⟨D,eq⟩:=l.second z hz
 let G:=EuclideanDomain.gcd (l.L z^2) (EuclideanDomain.gcd (b.m z) D)
 have ga:G∣l.L z^2:=EuclideanDomain.gcd_dvd_left _ _
 have gm:G∣b.m z:=(EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_left _ _)
 have gd:G∣D:=(EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_right _ _)
 have gn:=ne_zero_of_dvd_ne_zero (b.mn (l.sub hz)) gm
 obtain ⟨A,eA⟩:=ga
 obtain ⟨M,eM⟩:=gm
 obtain ⟨R,eR⟩:=gd
 have an:=right_ne_zero_of_mul (show G*A≠0 by rw[←eA];exact pow_ne_zero _ (l.ln hz))
 have mn:=right_ne_zero_of_mul (show G*M≠0 by rw[←eM];exact b.mn (l.sub hz))
 let T:=l.triple60 hz
 let E:=(b.row z (l.sub hz)).E
 let C₀:=core60 (f:=f) z
 have localBound (x:F) :
    v4 i x (l.L z)≤v4 i x G ∧
    20*v4 i x (l.L z)+6*v4 i x T≤10*v4 i x G+5*v4 i x C₀+2*v4 i x E:=by
  obtain ⟨ac,ev⟩:=l.coreOrd60 hz x
  have ve:3*v4 i x T≤v4 i x E:=(b.triple_score50 (l.sub hz) x).2
  have vt:0<v4 i x T→v4 i x Ndom=1∧v4 i x T=1:=fun hv=>Twin.vtriple49 i x hv
  have vn:=vnn i x T
  have vs:v4 i x T≤1:=by by_cases h:0<v4 i x T;exact (vt h).2.le;omega
  have nn:v4 i x E≤2*v4 i x (b.m z):=by
   have mv:=l.mv60 hz x
   have:=vnn i x (f.b z)
   have:=vnn i x r.l
   unfold E;omega
  let u:=v4 i x (l.L z)
  let w:=max u ((20*u+6*v4 i x T-5*v4 i x C₀-2*v4 i x E+9)/10)
  have un:=vnn i x (l.L z)
  have bound (d:ℤ) (lo:v4 i x E/2≤d)
     (hi:v4 i x E=3∨0<v4 i x T → (v4 i x E+1)/2≤d) :
     w≤2*u ∧ w≤v4 i x (b.m z) ∧ w≤d:=
   rowCost66 u _ _ _ _ _ d un ac ev (vnn ..) (l.L60 hz x) (l.ell65 hz x) nn vn ve vs lo hi
  have ub:=bound (v4 i x E) (by omega) (by omega)
  have hD:At4 i x D w:=by
   intro dn
   obtain ⟨q0,q1⟩:=l.second66 hz D eq x
   apply (bound (v4 i x D) (q0 dn) ?_).2.2
   intro h
   exact q1 (h.imp_right (fun t=>(vt t).1.symm.le)) dn
  have sq:At4 i x (l.L z^2) w:=by
   intro _
   rw[vpow i x (l.ln hz)]
   simpa only[Nat.cast_ofNat] using ub.1
  have gw:w≤v4 i x G:=abGcd66 x _ _ sq (abGcd66 x _ _ (fun _=>ub.2.1) hD) gn
  unfold w u at gw
  omega
 let Sites:=((l.L z).map i).roots.toFinset ∪ (T.map i).roots.toFinset
 have p0:=Finset.sum_le_sum (s:=Sites) (fun x _=>(localBound x).1)
 have p1:=Finset.sum_le_sum (s:=Sites) (fun x _=>(localBound x).2)
 simp only[Finset.sum_add_distrib,←Finset.mul_sum] at p1
 have ll:=vFull i (l.L z) Sites Finset.subset_union_left
 have tt:=vFull i T Sites Finset.subset_union_right
 have cc:=vSum i C₀ Sites
 have ee:=vSum i E Sites
 have gg:=vSum i G Sites
 have ca:=congrArg natDegree eA
 rw[natDegree_pow,natDegree_mul gn an] at ca
 have cm:=congrArg natDegree eM
 rw[natDegree_mul gn mn,←l.mul65 hz,natDegree_mul (l.ln hz) (l.qn65 hz)] at cm
 have d:=l.qdeg65 hz
 have td:T.natDegree=(b.row z (l.sub hz)).D.n3:=Twin.triple_degree49
 refine ⟨G,A,M,eA.symm,eM.symm,an,mn,by omega,?_,by omega,?_⟩
 ·change _≤5*C₀.natDegree+2*E.natDegree
  omega
 intro c fit
 rw[fit,eA,eM,eR] at eq
 refine ⟨R,?_⟩
 apply mul_left_cancel₀ gn
 change G*(g.t*g.h 0*M+g.t*g.h 1*(C (z^q)*M)+l.u0*A+l.u1*(C (z^q)^2*A)+l.u2*(c*A))=_
 linear_combination eq

theorem reduce65 (w:Fin 4→K) (hw:∀j,w j∈l.V)
 (same:∀j k,(l.L (w j)).natDegree=(l.L (w k)).natDegree)
 (c:Fin 4→K[X]) (cd:∀j,(c j).natDegree=0)
 (fit:∀j,l.u2*l.X2 w j=l.u2*l.col60 w c j)
 {z:K} (hz:z∈l.V)
 (em:∀j∈l.V,∀h:j∈l.V,(b.row j (l.sub h)).E.natDegree≤(b.row z (l.sub hz)).E.natDegree)
 {z₀:K} (hz₀:z₀∈l.V)
 (cm:∀y∈l.V,(core60 (f:=f) y).natDegree≤(core60 (f:=f) z₀).natDegree)
 (large:¬5*(2097156+4*(b.row z (l.sub hz)).D.n3)+6*(b.row z (l.sub hz)).D.n3≤5*(6*b.κ+4*r.l.natDegree+2*(b.row z (l.sub hz)).E.natDegree+2000+(core60 (f:=f) z₀).natDegree)+2*(b.row z (l.sub hz)).E.natDegree):
 l.hit60 w c=0:=by
 let y:=b.row z (l.sub hz)
 let u₀:=(l.L z).natDegree
 let u:=min u₀ ((5*(core60 (f:=f) z₀).natDegree+2*y.E.natDegree-6*y.D.n3)/10)
 let m:=(b.κ+r.l.natDegree+y.E.natDegree)/2-u₀
 have uc:u₀≤40036:=l.ld _ hz
 have ut:u≤u₀:=min_le_left ..
 choose Q N R qn qr nn rn ad fee md roweq using fun v (h:v∈l.V) => l.normal66 h
 have uq (v:K) (h:v∈l.V):(N v h).natDegree≤u:=by
  have eq:(l.L v).natDegree=u₀:=l.common65 _ h _ hz
  have e:(b.row v (l.sub h)).D.n3=y.D.n3:=by
   unfold y KerD45Data.n3
   rw[b.orders v (l.sub h) z (l.sub hz)]
  have c1:=cm v h
  have e1:=(em v h h)
  have c2:=fee v h
  have d:=ad v h
  rw[e] at c2
  unfold u y at *
  omega
 have qm (v:K) (h:v∈l.V):(R v h).natDegree≤m:=by
  have a:=md v h
  have eq:(l.L v).natDegree=u₀:=l.common65 _ h _ hz
  have hb:=em _ h h
  unfold m y
  omega
 have mc:m≤400000:=by
  have h:=b.meas z (l.sub hz)
  have j:=h.caps
  unfold m y;omega
 let r0:=max (p.B 0).natDegree (p.B 1).natDegree
 have dg (j:Fin 2):4*(p.B j).natDegree+2097156+b.B.natDegree≤
  2*(g.t.natDegree+r.l.natDegree)+4*b.κ:=by
  by_cases zn:p.B j=0
  ·have:=p.bz48 g b.B b.κ b.bn b.vd y
   rw[zn,natDegree_zero];omega
  exact p.bdegree48 g b.B b.κ b.bn b.vd j zn
 have gap:m+3*u+max m u+2*r0+1000<g.t.natDegree:=by
  have a:=dg 0
  have b0:=dg 1
  have v:=l.triple65 hz
  have h:=(b.meas z (l.sub hz)).joint
  have ds:=p.tmin g y
  have ub:10*u+6*y.D.n3≤5*(core60 (f:=f) z₀).natDegree+2*y.E.natDegree:=by
   have e0:=fee z hz
   have c1:=cm z hz
   unfold u y
   omega
  clear * - a b0 v h ds ub large uc ut
  unfold m r0 y at *
  omega
 let x (j:Fin 4):=C ((w j)^q)
 let L (j:Fin 4):=N (w j) (hw j)
 let H (j:Fin 4):=Q (w j) (hw j)
 let M (j:Fin 4):=R (w j) (hw j)
 let P (j:Fin 4):=x j*M j
 let U (j:Fin 4):=x j^2*L j
 let V (j:Fin 4):=c j*L j
 let a:Rows65:=fun j=>Five65.row (M j) (x j) (L j) (c j)
 have rel (j:Fin 4):rowrel g.t (g.h 0) (g.h 1) l.u0 l.u1 l.u2 (a j):=roweq _ (hw j) _ (fit j)
 have e0:cof a 0=μ L U V P:=by
  have col:(0:Fin 5).succAbove=(![1,2,3,4]:Fin 4→Fin 5):=by funext j;fin_cases j<;>decide
  unfold cof μ
  rw[col]
  apply congrArg Matrix.det
  ext i j:1
  rw[Matrix.submatrix_apply]
  simp only[box,Matrix.of_apply,Fin.cons_succ]
  fin_cases j<;>simp [a,Five65.row,P,U,V,-map_pow]
 have e1:cof a 1=μ L U V M:=by
  have col:(1:Fin 5).succAbove=(![0,2,3,4]:Fin 4→Fin 5):=by funext j;fin_cases j<;>decide
  unfold cof μ
  rw[col]
  apply congrArg Matrix.det
  ext i j:1
  rw[Matrix.submatrix_apply]
  simp only[box,Matrix.of_apply,Fin.cons_succ]
  fin_cases j<;>simp [a,Five65.row,P,U,V,-map_pow]
 have hh:g.t∣cof a 1*g.h 0+cof a 0*g.h 1:=by
  rw[e0,e1]
  apply μlin L U V M P l.u0 l.u1 l.u2 _ _ _ _ g.tn
  intro j
  rw[←sq,show l.u0*L j+l.u1*U j+l.u2*V j+g.t*g.h 0*M j+g.t*g.h 1*P j=
    (g.t*g.h 0)*M j+(g.t*g.h 1)*P j+l.u0*L j+l.u1*U j+l.u2*V j by ring]
  exact rel j
 have bd (i j):(a i j).natDegree≤Five65.cap m u j:=
  row_bound (qm _ (hw i)) (natDegree_C _) (uq _ (hw i)) (cd i) _
 have test (v:K) (hv:v∈l.V):∃A N:K[X],A≠0∧N≠0∧A.natDegree≤u∧N.natDegree≤m∧
   rowrel g.t (g.h 0) (g.h 1) l.u0 l.u1 l.u2 (Five65.row N (C (v^q)) A (C (v^q)^4)):=
  ⟨_,_,nn _ hv,rn _ hv,uq _ hv,qm _ hv,roweq _ hv _ rfl⟩
 have cut:=Five65.close a g.tn (l.shift65 0) (l.shift65 1) l.qual l.size rel hh
  (w:=r0) (le_max_left ..) (le_max_right ..) bd test mc (by omega) gap
 have el (j:Fin 4):l.L (w j)^2=H j*L j:=(qn _ (hw j)).symm
 have scale (t a0:Fin 4→K[X]) (e:∀j,t j=H j*a0 j):
   μ (l.X0 w) (l.X1 w) (l.col60 w c) t=(∏j,H j)*μ L U V a0:=by
  unfold μ
  rw[←Matrix.det_mul_column]
  apply congrArg Matrix.det;ext i j:1
  fin_cases j<;>simp [e,X0,X1,col60,U,V,x,el,-map_pow]<;>ring
 have f0 (j:Fin 4):P0 (b:=b) w j=H j*M j:=(qr _ (hw j)).symm
 have f1 (j:Fin 4):P1 (b:=b) w j=H j*P j:=by
  unfold P1 P x
  rw[mul_left_comm,show b.m (w j)=H j*M j from f0 j]
 rw[e0,e1] at cut
 unfold hit60 m0 m1
 rw[scale _ _ f0,scale _ _ f1,mul_assoc,mul_assoc (∏j,H j),←mul_add,cut,mul_zero]

theorem pay60 {z w y:K} (hy:y∈l.V) (hw:w∈l.V) (mm:(b.row y (l.sub hy)).E.natDegree≤(b.row w (l.sub hw)).E.natDegree) (hz:z∈l.V) (em:(b.row z (l.sub hz)).E.natDegree≤(b.row w (l.sub hw)).E.natDegree)
 {z₀:K} (hz₀:z₀∈l.V)
 (cm:∀y∈l.V,(core60 (f:=f) y).natDegree≤(core60 (f:=f) z₀).natDegree)
 (large:5*(2097156+4*(b.row w (l.sub hw)).D.n3)+6*(b.row w (l.sub hw)).D.n3≤5*(6*b.κ+4*r.l.natDegree+2*(b.row w (l.sub hw)).E.natDegree+2000+(core60 (f:=f) z₀).natDegree)+2*(b.row w (l.sub hw)).E.natDegree):
 let v:=(b.row w (l.sub hw)).D.n3
 8*(b.m y).natDegree+8*b.κ+4*r.l.natDegree+8*(core60 (f:=f) z).natDegree≤
 4194310+22*v:=by
 intro v
 let a:=b.row y (l.sub hy)
 have m:2*(b.m y).natDegree≤b.κ+r.l.natDegree+a.E.natDegree:=by
  rw[b.me (l.sub hy)]
  change 2*a.m.natDegree≤_
  have sm:=a.w.deg_m
  rw[←a.lh] at sm
  have me:=congrArg natDegree a.c.m2
  rw[natDegree_pow,natDegree_mul a.w.m0 a.w.en] at me
  rw[AbRow.m,natDegree_mul a.w.γn a.c.nn,natDegree_C,zero_add]
  have st:cost a.D+r.l.natDegree=b.κ:=b.sameκ y (l.sub hy)
  unfold AbRow.E;omega
 have eq:(b.row z₀ (l.sub hz₀)).D.n3=v:=by
  unfold v KerD45Data.n3
  rw[b.orders z₀ (l.sub hz₀) w (l.sub hw)]
 obtain ⟨low,fee⟩:=b.cheap60 (l.sub hz₀)
 obtain ⟨even63,mu63⟩:=b.cheap64 (l.sub hz₀)
 have mu65:=(b.cheap63 (l.sub hz₀)).2
 rw[eq] at fee even63 mu63 mu65
 have h:=b.meas w (l.sub hw)
 have h0:=MuCut60.global60 b.κ r.l.natDegree v (b.row w (l.sub hw)).E.natDegree (core60 (f:=f) z₀).natDegree
  (by unfold core60;omega) (by unfold core60;omega) (by unfold core60;omega) (by unfold core60;omega) (by unfold v;omega) h.wid h.joint h.caps.2.2.2 (by positivity) (by positivity) (by positivity)
 have tc:=cm z hz
 unfold a at *;omega
theorem limit60 (w:Fin 4→K) (hw:∀j,w j∈l.V)
 {u:ℕ} (u0:∀j,(l.L (w j)).natDegree=u)
 (c:Fin 4→K[X]) (cd:∀j,(c j).natDegree=0)
 {z:K} (hz:z∈l.V)
 (em:∀j∈l.V,∀h:j∈l.V,(b.row j (l.sub h)).E.natDegree≤(b.row z (l.sub hz)).E.natDegree)
 {z₀:K} (hz₀:z₀∈l.V)
 (cm:∀y∈l.V,(core60 (f:=f) y).natDegree≤(core60 (f:=f) z₀).natDegree)
 (large:5*(2097156+4*(b.row z (l.sub hz)).D.n3)+6*(b.row z (l.sub hz)).D.n3≤5*(6*b.κ+4*r.l.natDegree+2*(b.row z (l.sub hz)).E.natDegree+2000+(core60 (f:=f) z₀).natDegree)+2*(b.row z (l.sub hz)).E.natDegree):
 32*(l.hit60 w c).natDegree+8*b.B.natDegree+
  (∑j:Fin 4,(8*(core60 (f:=f) (w j)).natDegree))<
  16*g.t.natDegree+88*(l.triple60 (hw 0)).natDegree+192*u:=by
 obtain ⟨k,_,mx⟩:=Finset.exists_max_image Finset.univ
  (fun j=>(Rz (b:=b) (w j)).natDegree) Finset.univ_nonempty
 let n:=(Rz (b:=b) (w k)).natDegree
 have deg:(l.hit60 w c).natDegree≤n+6*u:=by
  rw[hitEq60]
  apply (det_degree _ ![n,2*u,2*u,2*u] ?_).trans
  ·simp[Fin.sum_univ_four];omega
  intro j t
  have v:(l.X0 w j).natDegree=2*u:=by rw[X0,natDegree_pow,u0]
  have d:(C ((w j)^q)^2).natDegree=0:=by rw[natDegree_pow,natDegree_C,mul_zero]
  fin_cases t<;>simp only[Matrix.of_apply]<;>simp[X1,X0,col60,natDegree_pow,u0,-map_pow]
  ·exact mx _ (Finset.mem_univ _)
  ·apply natDegree_mul_le.trans;rw[d,natDegree_pow,u0,zero_add]
  ·apply natDegree_mul_le.trans;rw[cd,natDegree_pow,u0,zero_add]
 have eq:(l.triple60 (hw 0)).natDegree=(b.row z (l.sub hz)).D.n3:=by
  rw[l.trip60 (hw 0) hz,triple60,Twin.triple_degree49]
 have bz:=p.bz48 g b.B b.κ b.bn b.vd (b.row _ (l.sub (hw k)))
 have bd:n≤(b.m (w k)).natDegree+(p.BB (w k)).natDegree:=natDegree_mul_le
 have h (j:Fin 4) (_:j∈Finset.univ):8*n+8*(core60 (f:=f) (w j)).natDegree+2*b.B.natDegree+1≤
  4*g.t.natDegree+22*(l.triple60 (hw 0)).natDegree:=by
  have q:=l.pay60 (hw k) hz (em _ (hw k) (hw k)) (hw j) (em _ (hw j) (hw j)) hz₀ cm large
  omega
 have d:=Finset.sum_le_sum h
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at d
 simp only[Finset.sum_add_distrib,←Finset.mul_sum]
 omega
end
section
theorem vanish60 (w:Fin 4→K) (hw:∀j,w j∈l.V)
 (same:∀j k,(l.L (w j)).natDegree=(l.L (w k)).natDegree)
 (c:Fin 4→K[X]) (cd:∀j,(c j).natDegree=0)
 (fit:∀j,l.u2*l.X2 w j=l.u2*l.col60 w c j)
 (consistent:(l.a1=0∧l.c1=0) ∨ ∀j k,w j=w k→c j=c k):l.hit60 w c=0:=by
 let e (z:K):=if h:z∈l.V then (b.row z (l.sub h)).E.natDegree else 0
 obtain ⟨z,hz,he⟩:=Finset.exists_max_image l.V e ⟨_,hw 0⟩
 have em (j:K) (hj:j∈l.V) (h:j∈l.V):(b.row j (l.sub h)).E.natDegree≤(b.row z (l.sub hz)).E.natDegree:=by
  simpa only[e,dite_eq_left hj,dite_eq_left hz] using he j hj
 obtain ⟨z₀,hz₀,cm⟩:=Finset.exists_max_image l.V (fun v=>(core60 (f:=f) v).natDegree) ⟨_,hw 0⟩
 by_cases large:5*(2097156+4*(b.row z (l.sub hz)).D.n3)+6*(b.row z (l.sub hz)).D.n3≤5*(6*b.κ+4*r.l.natDegree+2*(b.row z (l.sub hz)).E.natDegree+2000+(core60 (f:=f) z₀).natDegree)+2*(b.row z (l.sub hz)).E.natDegree
 ·by_contra n
  have mode:(l.a1=0∧l.c1=0) ∨ Function.Injective w:=by
   refine consistent.imp_right ?_
   intro same j k eq
   by_contra ne
   apply n
   rw[hitEq60,μ]
   apply Matrix.det_zero_of_row_eq ne
   funext idx
   simp only[Matrix.of_apply,X0,X1,col60,same j k eq,eq]
  exact (not_lt_of_ge (l.count60 w hw mode (fun j=>same j 0) c fit n)) (l.limit60 w hw (fun j=>same j 0) c cd hz em hz₀ cm large)
 exact l.reduce65 w hw same c cd fit hz em hz₀ cm large
theorem orth_std (w:Fin 4→K) (hw:∀j,w j∈l.V)
 (same:∀j k,(l.L (w j)).natDegree=(l.L (w k)).natDegree):
 Orth g p (l.m0 w (l.X2 w)) (l.m1 w (l.X2 w)) g.t:=by
 have h:g.t∣l.m0 w (l.X2 w)*g.h 0+l.m1 w (l.X2 w)*g.h 1:=by
  refine μlin _ _ _ _ _ l.u0 l.u1 l.u2 _ _ _ _ g.tn ?_
  intro j;rw[←sq];exact l.second _ (hw j)
 have bb:l.m0 w (l.X2 w)*p.B 0+l.m1 w (l.X2 w)*p.B 1=0:=
  l.vanish60 w hw same (fun j=>C ((w j)^q)^4) (by intro j;rw[natDegree_pow,natDegree_C,mul_zero]) (fun _=>rfl)
   (.inr (by intro j k eq;rw[eq]))
 refine ⟨h,bb,?_⟩
 apply mul_right_cancel₀ (b.row _ (l.sub (hw 0))).bb
 rw[zero_mul,Parts.BB,part]
 linear_combination (p.A 0+C ((w 0)^q)*p.A 1)*bb+
   (l.m0 w (l.X2 w)*C ((w 0)^q)-l.m1 w (l.X2 w))*p.pair_AB g 0 1
theorem scaleMask60 (w:Fin 4→K) (a:Fin 4→K[X]):
 μ (l.X0 w) (l.X1 w) (l.col60 w mask) a=l.L (w 3)^2*μ (l.X0 w) (l.X1 w) mask a:=by
 let R:=Matrix.of fun j:Fin 4=> ![a j,l.X0 w j,l.X1 w j,mask j]
 have eq (c:Fin 4→K[X]):(R.updateCol 3 c).det=μ (l.X0 w) (l.X1 w) c a:=by
  unfold μ
  congr 1;ext j k:1
  fin_cases k<;>simp[R]
 rw[←eq,←eq,show l.col60 w mask=l.L (w 3)^2 • mask by funext j;fin_cases j<;>simp[col60,mask],
   Matrix.det_updateCol_smul]
theorem interpolate3 (k:l.a1=0∧l.c1=0)
 {z y v:K} (hz:z∈l.V) (hy:y∈l.V) (hv:v∈l.V)
 (sy:(l.L z).natDegree=(l.L y).natDegree) (sv:(l.L z).natDegree=(l.L v).natDegree):
 Rz (b:=b) z*l.weight y v+Rz (b:=b) y*l.weight v z+Rz (b:=b) v*l.weight z y=0:=by
 let w:Fin 4→ K:=![z,y,v,z]
 have hw (j:Fin 4):w j∈l.V:=by fin_cases j<;>simp[w,hz,hy,hv]
 have md (j:Fin 4):(mask j).natDegree=0:=by fin_cases j<;>simp[mask]
 have zero:l.u2=0:=by simp[u2,k.1,k.2]
 have si:∀j,(l.L (w j)).natDegree=(l.L z).natDegree:=by
  intro j;fin_cases j<;>simp[w,←sy,←sv]
 have eq:=l.vanish60 w hw (fun j t=>(si j).trans (si t).symm) mask md (by simp[zero]) (.inl k)
 rw[hitEq60,scaleMask60] at eq
 have e:=(mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ (l.ln (hw 3)))
 rw[minor] at e
 simp[X0,X1,w,Rz,weight,-map_pow] at e ⊢
 linear_combination e
theorem subset60:∃U⊆l.V,3000≤U.card∧∀z∈U,∀y∈U,(l.L z).natDegree=(l.L y).natDegree:=by
 exact ⟨l.V,Finset.Subset.rfl,by have:=l.size;omega,l.common65⟩
theorem interpolation (hq:q=1∨q=2) (k:l.a1=0∧l.c1=0):
  ∃U⊆l.V,100≤U.card∧∃R X0p X1p:K[X],R≠0∧∀z∈U,R*(b.m z*p.BB z)=l.L z^2*(X0p+C (z^q)^2*X1p):=by
 obtain ⟨U,sub,sz,same⟩:=l.subset60
 refine ⟨U,sub,by omega,?_⟩
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0< U.card)
 have:=Finset.card_erase_of_mem hy
 obtain ⟨v,hv⟩:=Finset.card_pos.mp (by omega:0<(U.erase y).card)
 obtain ⟨ne,hv⟩:=Finset.mem_erase.mp hv
 have nz:l.weight y v≠0:=by
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (l.ln (sub hy))) (pow_ne_zero _ (l.ln (sub hv)))) ?_
  exact (zc47_unit hq ne).ne_zero
 let d:=b.m y*p.BB y*l.L v^2
 let e:=b.m v*p.BB v*l.L y^2
 refine ⟨l.weight y v,d*C (v^q)^2-e*C (y^q)^2,e-d,nz,?_⟩
 intro z hz
 have q0:=l.interpolate3 k (sub hz) (sub hy) (sub hv) (same _ hz _ hy) (same _ hz _ hv)
 unfold d e weight
 unfold Rz weight at q0
 linear_combination q0

import ProximityPrize.SubmissionBinaryLower.AbRel60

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
 At4 i x D (v4 i x E/2) ∧ At4 i x (H^4) (v4 i x E-1):=by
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
 refine ⟨?_,h⟩
 intro dn
 have v:=d (pow_ne_zero 2 dn)
 rw[vpow i x dn] at v
 unfold n at v
 omega
theorem residual62 {z:K} (hz:z∈b.W) (D H:K[X]) (x:F)
 (ed:(b.row z hz).A^2*p.FF z^2+Ndom*(b.row z hz).β^2*(p.dd g z)^2+
    (b.row z hz).m*g.hz z*g.t=g.t^2*D)
 (eh:(b.row z hz).A*p.dd g z+(b.row z hz).β*p.FF z=g.t*H):
 At4 i x D (v4 i x (b.row z hz).E/2) ∧ At4 i x (H^4) (v4 i x (b.row z hz).E-1):=by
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
theorem second62 {z:K} (h:z∈l.V) (D:K[X])
 (eq:l.u0*(l.L z)^2+l.u1*(C (z^q)^2*l.L z^2)+l.u2*(C (z^q)^4*l.L z^2)+
    (g.t*g.h 0)*b.m z+(g.t*g.h 1)*(C (z^q)*b.m z)=g.t^2*D) (x:F):
 At4 i x D (v4 i x (b.row z (l.sub h)).E/2):=by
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
 exact (residual62 hz D H x ed eh).1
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
  (b.cross z y).natDegree≤105255+(b.β z).natDegree:=by
 have e:b.cross z y=b.u z*b.β y-b.u y*b.β z:=by
  rw[cross,b.au hz,b.au hy];ring
 rw[e]
 apply (natDegree_sub_le _ _).trans
 exact max_le (natDegree_mul_le.trans (Nat.add_le_add (show (b.u z).natDegree≤105255 by have:=b.udg hz;omega) le))
  (natDegree_mul_le.trans (Nat.add_le_add (show (b.u y).natDegree≤105255 by have:=b.udg hy;omega) le_rfl))
theorem cross_inside {z y:K} (hz:z∈b.W) (hy:y∈b.W)
  (dn:b.cross z y≠0) (x:F) (ht:0< v4 i x b.T):
  2*v4 i x (b.row z hz).Δ≤4*v4 i x (b.cross z y)+v4 i x b.B:=by
 let n:ℤ:=(2*v4 i x (b.row z hz).Δ-v4 i x b.B+3)/4
 have c (w:K) (h:w∈b.W) (Q:K[X]):At4 i x (b.A w*Q) n:=by
  apply ((a4 _ _ _).mul (a40 i x Q)).weaken
  have:=b.inside hz h x ht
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
 have r0:=(Pen.residual62 hz D H x eD eH).2 (pow_ne_zero 4 hn)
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
theorem out60 {z:K} (h:z∈l.V) (x:F) (t:v4 i x b.T=0):
 32*(2*v4 i x (l.L z)-v4 i x (b.m z))≤16*v4 i x (l.L z)+6*v4 i x (core60 (f:=f) z)+
 2*v4 i x (b.row z (l.sub h)).E:=by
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
def cost60 (x:F) (j:Fin 4):ℤ:=
 6*v4 i x (core60 (f:=f) (w j))+2*v4 i x (b.row (w j) (l.sub (hw j))).E
theorem costnn60 (x:F) (j:Fin 4):0≤l.cost60 w hw x j:=by
 unfold cost60; exact add_nonneg (mul_nonneg (by decide) (vnn ..)) (mul_nonneg (by decide) (vnn ..))
theorem fixed60 (j k:Fin 4) (x:F) (ht:0<v4 i x b.T):
 let U:=fun j=>v4 i x (l.L (w j))
 let y0:=fun j=>2*U j-v4 i x (b.m (w j))
 16*y0 j+16*(2*U k-v4 i x (b.row (w k) (l.sub (hw k))).E/2)+72*v4 i x (l.triple60 (hw 0))≤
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
 obtain ⟨t,_,tm⟩:=Finset.exists_min_image Finset.univ e Finset.univ_nonempty
 have td:e t≤e k:=tm _ (Finset.mem_univ _)
 have hi:2*y0 j+B+v4 i x r.l≤a:=by have:=eq j;have:=ua j;unfold y0;omega
 have tr:D=0∨(D=1∧2≤B∧3≤e t∧(e t=3→3≤B)):=by
  by_cases h:0<D
  ·have h0:0<v4 i x (l.triple60 (hw t)):=by rw[l.trip60 (hw t) (hw 0)];exact h
   obtain ⟨m,m'⟩:=b.triple_b52 (l.sub (hw t)) x ht h0
   have i0:=(b.triple_score50 (l.sub (hw t)) x).2
   rw[bv] at m m'
   exact .inr ⟨(Twin.vtriple49 i x h).2,m,by change 3*v4 i x (l.triple60 (hw t))≤e t at i0;omega,m'⟩
  exact .inl (le_antisymm (not_lt.mp h) (vnn ..))
 have pay:=MuCut60.ins a B (v4 i x r.l) (y0 j) (U k) (e k) (e t) D
   (vnn ..) (vnn ..) (vnn ..) (vnn ..) hi (by have:=eq k;omega) (ua k) td (vnn ..)
   (by have:=eq t;omega) tr
 let C0:=2*(a/2)
 have low:24*C0+2*e k+6*e t≤∑j,l.cost60 w hw x j:=by
  have le (d:Fin 4) (_:d∈Finset.univ):6*C0+2*e t+(if d=k then 2*e k-2*e t else 0)≤l.cost60 w hw x d:=by
   obtain ⟨h1,h2⟩:=l.coreOrd60 (hw d) x
   rw[av] at h1
   have h:=tm d (Finset.mem_univ _)
   change _≤_+2*e d
   unfold C0
   split
   ·subst d;omega
   omega
  have h:=Finset.sum_le_sum le
  rw[Finset.sum_add_distrib] at h
  simp at h
  omega
 have ub:=Finset.single_le_sum (f:=U) (fun j _=>vnn ..) (Finset.mem_univ k)
 have bb:B+2*D≤v4 i x b.B:=b.extra60 _ (l.sub (hw 0)) x ht
 change _+72*D≤_
 unfold C0 at low;unfold e at pay low
 clear * - pay low ub bb;omega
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
 (c:Fin 4→K[X]) (fit:∀j,l.u2*l.X2 w j=l.u2*l.col60 w c j)
 (ne:l.hit60 w c≠0) (x:F):
 16*v4 i x g.t+72*v4 i x (l.triple60 (hw 0))+48*(∑j,v4 i x (l.L (w j)))≤
 32*v4 i x (l.hit60 w c)+8*v4 i x b.B+∑j,l.cost60 w hw x j:=by
 obtain ⟨j,k,lo,hi⟩:=l.order60 w hw c fit ne x
 dsimp only at hi lo
 by_cases ht:0<v4 i x b.T
 ·have p0:=l.fixed60 w hw j k x ht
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
 {u:ℕ} (u0:∀j,(l.L (w j)).natDegree=u)
 (c:Fin 4→K[X]) (fit:∀j,l.u2*l.X2 w j=l.u2*l.col60 w c j)
 (ne:l.hit60 w c≠0):
 16*g.t.natDegree+72*(l.triple60 (hw 0)).natDegree+192*u≤
 32*(l.hit60 w c).natDegree+8*b.B.natDegree+
  (∑j:Fin 4,(6*(core60 (f:=f) (w j)).natDegree+2*(b.row (w j) (l.sub (hw j))).E.natDegree)):=by
 let R:K[X]→Finset F:=fun p=>(p.map i).roots.toFinset
 let G:Finset F:=(R g.t∪R (l.triple60 (hw 0)))∪Finset.univ.biUnion fun j=>R (l.L (w j))
 have p0:=Finset.sum_le_sum (s:=G) (fun x _=>l.point60 w hw c fit ne x)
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
   ((6*(core60 (f:=f) (w j)).natDegree+2*(b.row (w j) (l.sub (hw j))).E.natDegree:ℕ):ℤ):=by
  unfold cost60
  simp only[Finset.sum_add_distrib,←Finset.mul_sum,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact add_le_add (mul_le_mul_of_nonneg_left (vSum ..) (by decide)) (mul_le_mul_of_nonneg_left (vSum ..) (by decide))
 have cost:=Finset.sum_le_sum d
 rw[Finset.sum_comm,←Nat.cast_sum] at cost
 have hit:=vSum i (l.hit60 w c) G
 have bb:=vSum i b.B G
 omega
end
section
theorem pay60 (miss:b.Missed63) {z w y:K} (hy:y∈l.V) (hw:w∈l.V) (mm:(b.row y (l.sub hy)).E.natDegree≤(b.row w (l.sub hw)).E.natDegree) (hz:z∈l.V) (em:(b.row z (l.sub hz)).E.natDegree≤(b.row w (l.sub hw)).E.natDegree):
 let v:=(b.row w (l.sub hw)).D.n3
 8*(b.m y).natDegree+8*b.κ+4*r.l.natDegree+6*(core60 (f:=f) z).natDegree+2*(b.row z (l.sub hz)).E.natDegree≤
 4194310+18*v:=by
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
 have eq:(b.row z (l.sub hz)).D.n3=v:=by
  unfold v KerD45Data.n3
  rw[b.orders z (l.sub hz) w (l.sub hw)]
 obtain ⟨low,fee⟩:=b.cheap60 (l.sub hz)
 have bonus:=b.fee63 miss (l.sub hz)
 rw[eq] at fee bonus
 have h:=b.meas w (l.sub hw)
 have h0:=MuCut60.global60 b.κ r.l.natDegree v (b.row w (l.sub hw)).E.natDegree (core60 (f:=f) z).natDegree
  (by unfold core60;omega) (by unfold core60;exact bonus) h.wid h.joint h.caps.2.2.2 (by positivity) (by positivity) (by positivity)
 unfold a at *;omega
theorem limit60 (miss:b.Missed63) (w:Fin 4→K) (hw:∀j,w j∈l.V)
 {u:ℕ} (u0:∀j,(l.L (w j)).natDegree=u)
 (c:Fin 4→K[X]) (cd:∀j,(c j).natDegree=0):
 32*(l.hit60 w c).natDegree+8*b.B.natDegree+
  (∑j:Fin 4,(6*(core60 (f:=f) (w j)).natDegree+2*(b.row (w j) (l.sub (hw j))).E.natDegree))<
  16*g.t.natDegree+72*(l.triple60 (hw 0)).natDegree+192*u:=by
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
 obtain ⟨s,_,em⟩:=Finset.exists_max_image Finset.univ
  (fun j=>(b.row (w j) (l.sub (hw j))).E.natDegree) Finset.univ_nonempty
 have eq:(l.triple60 (hw 0)).natDegree=(b.row (w s) (l.sub (hw s))).D.n3:=by
  rw[l.trip60 (hw 0) (hw s),triple60,Twin.triple_degree49]
 have bz:=p.bz48 g b.B b.κ b.bn b.vd (b.row _ (l.sub (hw k)))
 have bd:n≤(b.m (w k)).natDegree+(p.BB (w k)).natDegree:=natDegree_mul_le
 have h (j:Fin 4) (_:j∈Finset.univ):8*n+6*(core60 (f:=f) (w j)).natDegree+2*(b.row (w j) (l.sub (hw j))).E.natDegree+2*b.B.natDegree+1≤
  4*g.t.natDegree+18*(l.triple60 (hw 0)).natDegree:=by
  have q:=l.pay60 miss (hw k) (hw s) (em _ (Finset.mem_univ _)) (hw j) (em _ (Finset.mem_univ _))
  omega
 have d:=Finset.sum_le_sum h
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at d
 simp only[Finset.sum_add_distrib,←Finset.mul_sum]
 omega
end
section
theorem vanish60 (miss:b.Missed63) (w:Fin 4→K) (hw:∀j,w j∈l.V)
 (same:∀j k,(l.L (w j)).natDegree=(l.L (w k)).natDegree)
 (c:Fin 4→K[X]) (cd:∀j,(c j).natDegree=0)
 (fit:∀j,l.u2*l.X2 w j=l.u2*l.col60 w c j):l.hit60 w c=0:=by
 by_contra n
 exact (not_lt_of_ge (l.count60 w hw (fun j=>same j 0) c fit n)) (l.limit60 miss w hw (fun j=>same j 0) c cd)
theorem orth_std (miss:b.Missed63) (w:Fin 4→K) (hw:∀j,w j∈l.V)
 (same:∀j k,(l.L (w j)).natDegree=(l.L (w k)).natDegree):
 Orth g p (l.m0 w (l.X2 w)) (l.m1 w (l.X2 w)) g.t:=by
 have h:g.t∣l.m0 w (l.X2 w)*g.h 0+l.m1 w (l.X2 w)*g.h 1:=by
  refine μlin _ _ _ _ _ l.u0 l.u1 l.u2 _ _ _ _ g.tn ?_
  intro j;rw[←sq];exact l.second _ (hw j)
 have bb:l.m0 w (l.X2 w)*p.B 0+l.m1 w (l.X2 w)*p.B 1=0:=
  l.vanish60 miss w hw same (fun j=>C ((w j)^q)^4) (by intro j;rw[natDegree_pow,natDegree_C,mul_zero]) (fun _=>rfl)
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
theorem interpolate3 (miss:b.Missed63) (k:l.a1=0∧l.c1=0)
 {z y v:K} (hz:z∈l.V) (hy:y∈l.V) (hv:v∈l.V)
 (sy:(l.L z).natDegree=(l.L y).natDegree) (sv:(l.L z).natDegree=(l.L v).natDegree):
 Rz (b:=b) z*l.weight y v+Rz (b:=b) y*l.weight v z+Rz (b:=b) v*l.weight z y=0:=by
 let w:Fin 4→ K:=![z,y,v,z]
 have hw (j:Fin 4):w j∈l.V:=by fin_cases j<;>simp[w,hz,hy,hv]
 have md (j:Fin 4):(mask j).natDegree=0:=by fin_cases j<;>simp[mask]
 have zero:l.u2=0:=by simp[u2,k.1,k.2]
 have si:∀j,(l.L (w j)).natDegree=(l.L z).natDegree:=by
  intro j;fin_cases j<;>simp[w,←sy,←sv]
 have eq:=l.vanish60 miss w hw (fun j t=>(si j).trans (si t).symm) mask md (by simp[zero])
 rw[hitEq60,scaleMask60] at eq
 have e:=(mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ (l.ln (hw 3)))
 rw[minor] at e
 simp[X0,X1,w,Rz,weight,-map_pow] at e ⊢
 linear_combination e
theorem subset60:∃U⊆l.V,3000≤U.card∧∀z∈U,∀y∈U,(l.L z).natDegree=(l.L y).natDegree:=by
 let M:=fun j=>(l.L j).natDegree
 obtain ⟨a,_,big⟩:∃a∈Finset.range 31773,2999<(l.V.filter fun j=>M j=a).card:=by
  by_contra! h
  have c:=Finset.sum_le_sum h
  rw[←Finset.card_eq_sum_card_fiberwise (s:=l.V) (t:=Finset.range 31773) (f:=M)
    (fun {j} hj=>Finset.mem_range.mpr (by have:=l.ld _ hj;unfold M;omega)),
    Finset.sum_const,Finset.card_range,smul_eq_mul] at c
  have:=l.size;omega
 exact ⟨_,Finset.filter_subset ..,big,fun _ hj _ hk=>(Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm⟩
theorem interpolation (miss:b.Missed63) (hq:q=1∨q=2) (k:l.a1=0∧l.c1=0):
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
 have q0:=l.interpolate3 miss k (sub hz) (sub hy) (sub hv) (same _ hz _ hy) (same _ hz _ hv)
 unfold d e weight
 unfold Rz weight at q0
 linear_combination q0

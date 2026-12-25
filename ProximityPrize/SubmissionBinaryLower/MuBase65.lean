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
 At4 i x D ((v4 i x E+min 1 (v4 i x M))/2) ∧ At4 i x (H^4) (v4 i x E-1):=by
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
 have d:At4 i x (D^2) (n-1+min 1 (v4 i x M)):=by
  rw[show D^2=E*R+M*H^4 by rw[←eq,add_assoc,CharTwo.add_self_eq_zero,add_zero]]
  exact (z.weaken (by omega)).add (((a4 i x M).mul h).weaken (by omega))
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
 At4 i x D ((v4 i x (b.row z hz).E+min 1 (v4 i x Ndom))/2) ∧ At4 i x (H^4) (v4 i x (b.row z hz).E-1):=by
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
 At4 i x D ((v4 i x (b.row z (l.sub h)).E+min 1 (v4 i x Ndom))/2):=by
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
  (b.cross z y).natDegree≤108230+(b.β z).natDegree:=by
 have e:b.cross z y=b.u z*b.β y-b.u y*b.β z:=by
  rw[cross,b.au hz,b.au hy];ring
 rw[e]
 apply (natDegree_sub_le _ _).trans
 exact max_le (natDegree_mul_le.trans (Nat.add_le_add (show (b.u z).natDegree≤108230 by have:=b.udg hz;omega) le))
  (natDegree_mul_le.trans (Nat.add_le_add (show (b.u y).natDegree≤108230 by have:=b.udg hy;omega) le_rfl))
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
 ∃a:Fin 4→K[X],(∀j,∀x:F,At4 i x (a j) ((v4 i x (b.row (w j) (l.sub (hw j))).E+min 1 (v4 i x Ndom))/2)) ∧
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
  4*v4 i x g.t+16*(∑a,U a)≤8*V+4*y0 j+4*(2*U k-(v4 i x (b.row (w k) (l.sub (hw k))).E+min 1 (v4 i x Ndom))/2):=by
 intro U y0 V
 let T:Fin 4→ℤ:=fun j=>2*U j
 obtain ⟨j,_,ym⟩:=Finset.exists_max_image Finset.univ y0 Finset.univ_nonempty
 let e:Fin 4→ℤ:=fun j=>v4 i x (b.row (w j) (l.sub (hw j))).E+min 1 (v4 i x Ndom)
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
end
section
end
end Pen
end Batch
end Square
end Span47
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end

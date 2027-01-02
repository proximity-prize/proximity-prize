import ProximityPrize.SubmissionBinaryLower.MuFive65
import ProximityPrize.SubmissionBinaryLower.AbPencil60
set_option Elab.async false
set_option linter.all false
section UnitMuEnd60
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
set_option maxHeartbeats 1300000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}{f:ubr S q}
noncomputable section
namespace TD
variable {s:f.TD}
namespace adR
variable (g:s.adR){r:f.abH}(p:age (s:=s) r)
open ucb
namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]{i:K →+* F}
variable {g:s.adR}{p:age (s:=s) r}(b:Batch g p i)
namespace Pen
variable {b:Batch g p i}(l:Pen b)
section
lemma ln{z:K}(h:z∈l.V):l.L z≠0:=by
 intro e
 apply b.βn (l.sub h)
 rw[l.ce z h,e,zero_mul]
def d(g:s.adR)(p:age (s:=s) r)(j:Fin 2):=g.h j+p.B j
def u0:=l.a0^2*p.A 0^2+jF*l.c0^2*(d g p 0)^2
def u1:=l.a0^2*p.A 1^2+l.a1^2*p.A 0^2+
 jF*(l.c0^2*(d g p 1)^2+l.c1^2*(d g p 0)^2)
def u2:=l.a1^2*p.A 1^2+jF*l.c1^2*(d g p 1)^2
lemma de(z:K):p.dd g z=d g p 0+C (z^q)*d g p 1:=by
 unfold age.dd d hz age.BB part;ring
lemma second(z:K)(h:z∈l.V):
  g.t^2∣l.u0*(l.L z)^2+l.u1*(C (z^q)^2*l.L z^2)+l.u2*(C (z^q)^4*l.L z^2)+
   (g.t*g.h 0)*b.m z+(g.t*g.h 1)*(C (z^q)*b.m z):=by
 have hz:=l.sub h
 have e:=(b.row _ hz).first.2
 rw[<-b.ae hz,<-b.βe hz,<-b.me hz,l.ae z h,l.ce z h,de] at e
 convert e using 1
 unfold u0 u1 u2 age.FF adR.hz part
 simp only[mul_pow,add_pow_char _ _ 2]
 ring
def μ(u v w a:Fin 4->K[X]):=
 (Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]).det
lemma drP(M D H E R:K[X])(x:F)
 (f:IsUnit M.derivative)(eq:D^2+M*H^4=E*R):
 GF i x D (v4 i x E/2)/\GF i x (H^4) (v4 i x E-1) /\
    (v4 i x E%4=3\/1<=v4 i x M->GF i x D ((v4 i x E+1)/2)):=by
 let n:=v4 i x E
 have z:GF i x (E*R) n:=((a4 i x E).mul (PY i x R)).weaken (by unfold n;omega)
 have e:=congrArg derivative eq
 rw[derivative_add,RA,zero_add,derivative_mul,ufG,
  mul_zero,add_zero] at e
 have h:GF i x (H^4) (n-1):=by
  obtain⟨Q,hQ⟩:=(f.dvd:M.derivative∣(1:K[X]))
  have eq:H^4=(E*R).derivative*Q:=by rw[<-e,mul_right_comm,<-hQ,one_mul]
  rw[eq]
  exact(z.deriv.mul (PY i x _)).weaken (by omega)
 have d:GF i x (D^2) (n-1):=by
  rw[show D^2=E*R+M*H^4 by rw[<-eq,add_assoc,CharTwo.add_self_eq_zero,add_zero]]
  exact(z.weaken (by omega)).add (((PY i x M).mul h).weaken (by omega))
 refine⟨?_,h,?_⟩
 ·intro b
  have v:=d (pow_ne_zero 2 b)
  rw[Qg i x b] at v
  unfold n at v
  omega
 intro a b
 have k:GF i x (M*H^4) n:=by
  rcases a with m|o
  ·have c:GF i x (H^4) n:=by
    intro g
    have l:H≠0:=by intro e;rw[e,zero_pow (by decide)] at g;contradiction
    have v:=h g
    rw[Qg i x l] at v ⊢
    unfold n at *
    omega
   exact((PY i x M).mul c).weaken (by omega)
  exact((a4 i x M).mul h).weaken (by omega)
 have j:GF i x (D^2) n:=by
  rw[show D^2=E*R+M*H^4 by rw[<-eq,add_assoc,CharTwo.add_self_eq_zero,add_zero]]
  exact z.add k
 have v:=j (pow_ne_zero 2 b)
 rw[Qg i x b] at v
 unfold n at v
 omega
lemma hRd{z:K}(hz:z∈b.W)(D H:K[X])(x:F)
 (d:(b.row z hz).A^2*p.FF z^2+jF*(b.row z hz).β^2*(p.dd g z)^2+
    (b.row z hz).m*g.hz z*g.t=g.t^2*D)
 (e:(b.row z hz).A*p.dd g z+(b.row z hz).β*p.FF z=g.t*H):
 GF i x D (v4 i x (b.row z hz).E/2)/\GF i x (H^4) (v4 i x (b.row z hz).E-1) /\
    (v4 i x (b.row z hz).E%4=3\/1<=v4 i x jF->GF i x D ((v4 i x (b.row z hz).E+1)/2)):=by
 let y:=b.row z hz
 have md:IsUnit jF.derivative:=by rw[y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
 have h:(C y.w.γ)^2*f.a z*y.E=y.A^4+jF*y.β^4:=by
  rw[<-map_pow,y.w.mg,<-y.w.md,y.aeq]
 have row:=s.aXf z y.hz
 rw[g.dn,g.boy] at row
 obtain⟨P,ep⟩:=row
 change y.A^2*p.FF z^2+jF*y.β^2*(p.dd g z)^2+C y.w.γ*y.c.n*g.hz z*g.t=g.t^2*D at d
 change y.A*p.dd g z+y.β*p.FF z=g.t*H at e
 apply drP jF D H y.E ((C y.w.γ)^2*r.l*P) x md
 apply mul_left_cancel₀ (pow_ne_zero 4 g.tn)
 have w:=eiC y.A y.β (p.FF z) (p.dd g z) jF (C y.w.γ) y.c.n (g.hz z) g.t
 rw[d,e,<-h,<-p.LS g z,y.mm] at w
 linear_combination w+(C y.w.γ)^2*y.E*r.l*g.t^2*ep
lemma fvC{z:K}(h:z∈l.V)(D:K[X])
 (d:l.u0*(l.L z)^2+l.u1*(C (z^q)^2*l.L z^2)+l.u2*(C (z^q)^4*l.L z^2)+
    (g.t*g.h 0)*b.m z+(g.t*g.h 1)*(C (z^q)*b.m z)=g.t^2*D)(x:F):
 GF i x D (v4 i x (b.row z (l.sub h)).E/2) /\
 (v4 i x (b.row z (l.sub h)).E%4=3\/1<=v4 i x jF->GF i x D ((v4 i x (b.row z (l.sub h)).E+1)/2)):=by
 have hz:=l.sub h
 let y:=b.row z hz
 obtain⟨H,eh⟩:=y.first.1
 have a:y.A^2*p.FF z^2+jF*y.β^2*(p.dd g z)^2+C y.w.γ*y.c.n*g.hz z*g.t=g.t^2*D:=by
  change _+y.m*g.hz z*g.t=_
  unfold y
  rw[<-b.ae hz,<-b.βe hz,<-b.me hz,l.ae z h,l.ce z h,de]
  convert d using 1
  unfold u0 u1 u2 age.FF adR.hz part
  simp only[mul_pow,add_pow_char _ _ 2]
  ring
 have j:=hRd hz D H x a eh
 exact⟨j.1,j.2.2⟩
lemma i9C{z:K}(hz:z∈b.W)(D H:K[X])(x:F)
 (d:(b.row z hz).A^2*p.FF z^2+jF*(b.row z hz).β^2*(p.dd g z)^2+
    (b.row z hz).m*g.hz z*g.t=g.t^2*D)
 (e:(b.row z hz).A*p.dd g z+(b.row z hz).β*p.FF z=g.t*H):
 1<=v4 i x jF->GF i x D ((v4 i x (b.row z hz).E+v4 i x r.l+1)/2):=by
 intro j
 let y:=b.row z hz
 have md:IsUnit jF.derivative:=by rw[y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
 have h:(C y.w.γ)^2*f.a z*y.E=y.A^4+jF*y.β^4:=by
  rw[<-map_pow,y.w.mg,<-y.w.md,y.aeq]
 have row:=s.aXf z y.hz
 rw[g.dn,g.boy] at row
 obtain⟨P,ep⟩:=row
 change y.A^2*p.FF z^2+jF*y.β^2*(p.dd g z)^2+C y.w.γ*y.c.n*g.hz z*g.t=g.t^2*D at d
 change y.A*p.dd g z+y.β*p.FF z=g.t*H at e
 rw[<-Kh i x (b.row z hz).en ah5.low]
 refine(drP jF D H (y.E*r.l) ((C y.w.γ)^2*P) x md ?_).2.2 (.inr j)
 apply mul_left_cancel₀ (pow_ne_zero 4 g.tn)
 have w:=eiC y.A y.β (p.FF z) (p.dd g z) jF (C y.w.γ) y.c.n (g.hz z) g.t
 rw[d,e,<-h,<-p.LS g z,y.mm] at w
 linear_combination w+(C y.w.γ)^2*y.E*r.l*g.t^2*ep
lemma dDj{z:K}(h:z∈l.V)(D:K[X])
 (d:l.u0*(l.L z)^2+l.u1*(C (z^q)^2*l.L z^2)+l.u2*(C (z^q)^4*l.L z^2)+
    (g.t*g.h 0)*b.m z+(g.t*g.h 1)*(C (z^q)*b.m z)=g.t^2*D)(x:F):
 1<=v4 i x jF->GF i x D ((v4 i x (b.row z (l.sub h)).E+v4 i x r.l+1)/2):=by
 have hz:=l.sub h
 let y:=b.row z hz
 obtain⟨H,eh⟩:=y.first.1
 have a:y.A^2*p.FF z^2+jF*y.β^2*(p.dd g z)^2+C y.w.γ*y.c.n*g.hz z*g.t=g.t^2*D:=by
  change _+y.m*g.hz z*g.t=_
  unfold y
  rw[<-b.ae hz,<-b.βe hz,<-b.me hz,l.ae z h,l.ce z h,de]
  convert d using 1
  unfold u0 u1 u2 age.FF adR.hz part
  simp only[mul_pow,add_pow_char _ _ 2]
  ring
 have j:=i9C hz D H x a eh
 exact j
lemma μlinQ60(u v w a b:Fin 4->K[X])(A B c E G t:K[X])
  (g:t≠0)
  (e:∀j,t^2∣A*u j+B*v j+c*w j+(t*E)*a j+(t*G)*b j):
  ∃h:Fin 4->K[X],(∀j,A*u j+B*v j+c*w j+(t*E)*a j+(t*G)*b j=t^2*h j) /\
   μ u v w a*E+μ u v w b*G=t*μ u v w h:=by
 choose h eq using e
 let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]
 have d (y:Fin 4->K[X]):(R.updateCol 0 y).det=μ u v w y:=by
  unfold μ
  congr 1;ext j k:1
  fin_cases k<;>simp[R]
 have q:A • (fun j=>R j 1)+B • (fun j=>R j 2)+c • (fun j=>R j 3)
   +(t*E) • a+(t*G) • b=t^2 • h:=funext eq
 have f:=congrArg (fun y=>(R.updateCol 0 y).det) q
 simp only[Matrix.det_updateCol_add,Matrix.det_updateCol_smul,
  Matrix.det_updateCol_eq_zero (M:=R) (by decide:(1:Fin 4)≠0),
  Matrix.det_updateCol_eq_zero (M:=R) (by decide:(2:Fin 4)≠0),
  Matrix.det_updateCol_eq_zero (M:=R) (by decide:(3:Fin 4)≠0),mul_zero,zero_add] at f
 rw[d a,d b] at f
 refine⟨h,eq,?_⟩
 rw[<-d h]
 apply mul_left_cancel₀ g
 linear_combination f
lemma μlin(u v w a b:Fin 4->K[X])(A B d E G t D:K[X])
  (g:t≠0)
  (e:∀j,t*D∣A*u j+B*v j+d*w j+(t*E)*a j+(t*G)*b j):
  D∣μ u v w a*E+μ u v w b*G:=by
 choose h eq using e
 let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]
 have f (y:Fin 4->K[X]):(R.updateCol 0 y).det=μ u v w y:=by
  unfold μ
  congr 1;ext j k:1
  fin_cases k<;>simp[R]
 have q:A • (fun j=>R j 1)+B • (fun j=>R j 2)+d • (fun j=>R j 3)
   +(t*E) • a+(t*G) • b=(t*D) • h:=funext eq
 have c:=congrArg (fun y=>(R.updateCol 0 y).det) q
 simp only[Matrix.det_updateCol_add,Matrix.det_updateCol_smul,
  Matrix.det_updateCol_eq_zero (M:=R) (by decide:(1:Fin 4)≠0),
  Matrix.det_updateCol_eq_zero (M:=R) (by decide:(2:Fin 4)≠0),
  Matrix.det_updateCol_eq_zero (M:=R) (by decide:(3:Fin 4)≠0),mul_zero,zero_add] at c
 rw[f a,f b] at c
 refine⟨(R.updateCol 0 h).det,?_⟩
 apply mul_left_cancel₀ g
 linear_combination c
end
section
structure b5L (g:s.adR)(p:age (s:=s) r)(m n D:K[X]):Prop where
 hh:D∣m*g.h 0+n*g.h 1
 bb:m*p.B 0+n*p.B 1=0
 ff:m*p.A 0+n*p.A 1=0
def X0(w:Fin 4->K)(j:Fin 4):=l.L (w j)^2
def X1(w:Fin 4->K)(j:Fin 4):=C ((w j)^q)^2*l.L (w j)^2
def X2(w:Fin 4->K)(j:Fin 4):=C ((w j)^q)^4*l.L (w j)^2
def P0(w:Fin 4->K)(j:Fin 4):=b.m (w j)
def P1(w:Fin 4->K)(j:Fin 4):=C ((w j)^q)*b.m (w j)
def m0(w:Fin 4->K)(c:Fin 4->K[X]):=μ (l.X0 w) (l.X1 w) c (P0 (b:=b) w)
def m1(w:Fin 4->K)(c:Fin 4->K[X]):=μ (l.X0 w) (l.X1 w) c (P1 (b:=b) w)
def mask:Fin 4->K[X]:= ![0,0,0,1]
lemma minor(u v a:Fin 4->K[X]):
  μ u v mask a =
  a 0*(u 1*v 2-u 2*v 1)+a 1*(u 2*v 0-u 0*v 2)+a 2*(u 0*v 1-u 1*v 0):=by
 let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,mask j]
 change R.det=_
 rw[Matrix.det_succ_column R 3,Fin.sum_univ_four]
 have b:R 0 3=0:=rfl
 have c:R 1 3=0:=rfl
 have d:R 2 3=0:=rfl
 have e:R 3 3=1:=rfl
 rw[b,c,d,e]
 simp only[mul_zero,zero_mul,zero_add,mul_one]
 rw[Matrix.det_fin_three]
 change (-1:K[X])^(3+3:ℕ)*(a 0*u 1*v 2-a 0*v 1*u 2-u 0*a 1*v 2+u 0*v 1*a 2
  +v 0*a 1*u 2-v 0*u 1*a 2)=_
 ring
def weight(y z:K):=l.L y^2*l.L z^2*(C (z^q)^2-C (y^q)^2)
def Rz(z:K):=b.m z*p.BB z
end
end Pen
section
def ab7(z y:K):=b.A z*b.β y-b.A y*b.β z
lemma u0B{z w:K}(c:z∈b.W)(d:w∈b.W):
  loc (DF.ueZ (b.row z c).D)∣b.A w/\loc (DF.ueZ (b.row z c).D)∣b.β w:=by
 constructor
 ·apply utX i (Ox _)
  intro x _
  by_cases a:0<v4 i x (loc (DF.ueZ (b.row z c).D))
  ·exact(DF.ukH i x a).2.le.trans (b.cpg c d x a).2.1
  exact(le_of_not_gt a).trans (FM i x _)
 apply utX i (Ox _)
 intro x _
 by_cases a:0<v4 i x (loc (DF.ueZ (b.row z c).D))
 ·exact(DF.ukH i x a).2.le.trans (b.cpg c d x a).2.2
 exact(le_of_not_gt a).trans (FM i x _)
lemma fd0{z:K}(a:z∈b.W):
  g.t*loc (DF.ueZ (b.row z a).D)∣b.A z*p.dd g z+b.β z*p.FF z:=by
 rw[b.ae a,b.βe a]
 obtain⟨H,eH⟩:=(b.row z a).first.1
 obtain⟨D,eD⟩:=(b.row z a).first.2
 rw[eH]
 apply mul_dvd_mul (dvd_refl _)
 apply utX i (Ox _)
 intro x c
 have d:=(Pen.hRd a D H x eD eH).2.1 (pow_ne_zero 4 c)
 rw[Qg i x c] at d
 have e:=(b.uuz a x).2
 have f:=FM i x H
 have h:=ar3 i x
 have j:=(b.uuz a x).1
 omega
namespace Pen
variable {b:Batch g p i}(l:Pen b)
lemma umD{z y:K}(c:z∈l.V)(a:y∈l.V):
  b.ab7 z y=(C (y^q)-C (z^q))*(l.L z*l.L y)*(l.a0*l.c1+l.a1*l.c0):=by
 rw[ab7,l.ae z c,l.ae y a,l.ce y a,l.ce z c]
 rw[<-show l.a0*l.c1-l.a1*l.c0=l.a0*l.c1+l.a1*l.c0 by rw[sub_eq_add_neg,CharTwo.neg_eq]]
 ring
lemma a2g(d:q=1\/q=2)(e:l.a0*l.c1+l.a1*l.c0≠0)
  {z y:K}(c:z∈l.V)(a:y∈l.V)(n:y≠z):b.ab7 z y≠0:=by
 rw[l.umD c a]
 exact mul_ne_zero (mul_ne_zero (aU7.bmr d n).ne_zero
  (mul_ne_zero (l.ln c) (l.ln a))) e
namespace b5L
variable {m n T:K[X]}(o:b5L g p m n T)
include o
lemma shift(z y:K):
  T∣(n-C (y^q)*m)*p.dd g z-(n-C (z^q)*m)*p.dd g y /\
  (n-C (y^q)*m)*p.FF z=(n-C (z^q)*m)*p.FF y:=by
 have hh:T∣m*d g p 0+n*d g p 1:=by
  rw[show m*d g p 0+n*d g p 1=m*g.h 0+n*g.h 1+(m*p.B 0+n*p.B 1) by unfold d;ring,
   o.bb,add_zero]
  exact o.hh
 constructor
 ·convert dvd_mul_of_dvd_right hh (C (z^q)-C (y^q)) using 1
  rw[de,de];ring
 ·unfold age.FF part
  linear_combination (C (z^q)-C (y^q))*o.ff
lemma nuJ{z y:K}(a:y∈b.W)(c:T=g.t*loc (DF.ueZ (b.row y a).D)):
  T∣(n-C (y^q)*m)*(b.A y*p.dd g z+b.β y*p.FF z):=by
 obtain⟨ds,fs⟩:=o.shift z y
 rw[c] at ds ⊢
 convert dvd_add (dvd_mul_of_dvd_right ds (b.A y))
  (dvd_mul_of_dvd_right (b.fd0 a) (n-C (z^q)*m)) using 1
 linear_combination b.β y*fs
lemma carry{z y:K}(a:z∈b.W)(c:y∈b.W)(d:T=g.t*loc (DF.ueZ (b.row z a).D)):
  g.t*loc (DF.ueZ (b.row z a).D)^2∣(n+C (y^q)*m)*b.ab7 z y*p.FF z /\
  g.t*loc (DF.ueZ (b.row z a).D)^2∣(n+C (y^q)*m)*b.ab7 z y*p.dd g z:=by
 have h:=o.nuJ (z:=z) c (by rw[d];unfold DF.ueZ;rw[b.orders z a y c])
 rw[d,sub_eq_add_neg,CharTwo.neg_eq] at h
 rw[sq,<-mul_assoc]
 have e:=dvd_mul_of_dvd_right (b.fd0 a) (n+C (y^q)*m)
 constructor
 ·convert dvd_sub (mul_dvd_mul h (b.u0B a a).1) (mul_dvd_mul e (b.u0B a c).1) using 1
  unfold ab7;ring
 ·convert dvd_sub (mul_dvd_mul e (b.u0B a c).2) (mul_dvd_mul h (b.u0B a a).2) using 1
  unfold ab7;ring
end b5L
end Pen
end
end Batch
end adR
end TD
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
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
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}(f:ubr S q)
noncomputable section
namespace TD
variable {f}{s:f.TD}
namespace adR
open ucb
variable {r:f.abH}{F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]{i:K →+* F}
variable {g:s.adR}{p:age (s:=s) r}
namespace Batch
namespace Pen
variable {b:Batch g p i}(l:Pen b)
section
def aoN(z:K):=DF.akY (f.a z)
def uhC{z:K}(h:z∈l.V):=loc (DF.ueZ (b.row z (l.sub h)).D)
lemma btR{z y:K}(h:z∈l.V)(a:y∈l.V):l.uhC h=l.uhC a:=by
 unfold uhC DF.ueZ
 rw[b.orders z (l.sub h) y (l.sub a)]
lemma cpA{z:K}(h:z∈l.V)(x:F):
 let a:=v4 i x (f.a z)
 let c:=v4 i x (aoN (f:=f) z)
 a<=c+1/\c%2=0:=by
 intro a c
 have n:=ah5.cEn (f.an z (b.sub (l.sub h)))
 have g:GF i x (DF.akY (f.a z)) (a-1):=by
  obtain⟨u,v,j⟩:=ah5.hGN (f.a z)
  rw[j]
  exact(((a4 i x _).mul (PY i x _)).weaken (by unfold a;omega)).add
    (((a4 i x _).deriv.mul (PY i x _)).weaken (by omega))
 have d:=g n
 obtain⟨H,e⟩:=(uiP _).mp (DF.cpm (f.a z))
 have k:H≠0:=by intro t;rw[e,t,sq,zero_mul] at n;contradiction
 unfold c aoN
 rw[e] at d ⊢
 rw[Qg i x k] at d ⊢
 omega
lemma L60{z:K}(h:z∈l.V)(x:F):
 4*v4 i x (l.L z)<=v4 i x (f.a z)+v4 i x (b.row z (l.sub h)).E:=by
 let y:=b.row z (l.sub h)
 have u:IsUnit jF.derivative:=by rw[y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
 have c:l.L z∣y.A:=by unfold y;rw[<-b.ae (l.sub h),l.ae _ h];exact dvd_mul_right _ _
 have d:l.L z∣y.β:=by unfold y;rw[<-b.βe (l.sub h),l.ce _ h];exact dvd_mul_right _ _
 have g:l.L z^4∣f.a z*y.E:=by
  apply u.dvd_mul_left.mp
  rw[<-mul_assoc,y.aeq]
  exact dvd_add (pow_dvd_pow_of_dvd c _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd d _) _)
 have e:=agM i x (mul_ne_zero (f.an _ y.hz) y.en) g
 rw[Qg i x (l.ln h),Kh i x (f.an _ y.hz) y.en] at e
 exact e
lemma blp{z:K}(h:z∈l.V)(x:F):
 2*v4 i x (b.m z)=v4 i x (f.b z)+v4 i x r.l+v4 i x (b.row z (l.sub h)).E:=by
 rw[b.me (l.sub h)]
 exact(b.row z (l.sub h)).vmb i x
private lemma nTO(x:F)(P Q:K[X]){n:ℤ}
    (a:GF i x P n)(b:GF i x Q n):
    GF i x (EuclideanDomain.gcd P Q) n:=by
 rw[EuclideanDomain.gcd_eq_gcd_ab]
 exact((a.mul (PY i x _)).weaken (by omega)).add
    ((b.mul (PY i x _)).weaken (by omega))
lemma bNm{z:K}(e:z∈l.V)(x:F):
 let y:=b.row z (l.sub e)
 v4 i x (f.a z)+v4 i x y.E<=4*v4 i x (l.L z)+1:=by
 intro y
 let a:=f.a z
 let n:=v4 i x a+v4 i x y.E
 have q:y.β^4=(f.a z*y.E).derivative:=by
  rw[y.a,ah5.E,ah5.β,<-y.w.js,y.c.jj,<-pow_mul]
 have g:=((a4 i x (f.a z)).mul (a4 i x y.E)).deriv
 rw[<-q] at g
 have C:=g (pow_ne_zero _ y.bn)
 rw[Qg i x y.bn] at C
 have v:y.A^4=jF.derivative*f.a z*y.E+jF*y.β^4:=by
  rw[y.aeq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have o:GF i x (y.A^4) (n-1):=by
  rw[v]
  exact(((PY i x jF.derivative).mul (a4 i x (f.a z))).mul (a4 i x y.E)).weaken
   (by unfold n a;omega) |>.add (((PY i x jF).mul g).weaken (by unfold n a;omega))
 have p:=o (pow_ne_zero _ y.an)
 rw[Qg i x y.an] at p
 let H:=EuclideanDomain.gcd y.A y.β
 have h:H∣y.A:=EuclideanDomain.gcd_dvd_left _ _
 have j:H∣y.β:=EuclideanDomain.gcd_dvd_right _ _
 have t:=ne_zero_of_dvd_ne_zero y.an h
 have d:H∣l.L z:=by
  apply l.div71 z e H
  ·have r:b.u z=b.A z-b.k.m*b.β z:=by rw[b.au (l.sub e)];ring
   rw[r,b.ae (l.sub e),b.βe (l.sub e)]
   exact dvd_sub h (dvd_mul_of_dvd_right j _)
  rw[b.βe (l.sub e)];exact j
 have B:=agM i x (l.ln e) d
 have s:GF i x H ((n+2)/4):=nTO x y.A y.β (fun _=>by omega)
  (fun _=>by unfold n a;omega)
 have D:=s t
 unfold n a at *
 omega
lemma dsc{z w:K}(d:z∈l.V)(c:w∈l.V)(x:F)(f:0<v4 i x b.T):
 v4 i x (b.row z (l.sub d)).E-4*v4 i x (l.L z)=
 v4 i x (b.row w (l.sub c)).E-4*v4 i x (l.L w):=by
 have u:=l.bNm d x
 have v:=l.bNm c x
 dsimp only at u v
 have p:=l.L60 d x
 have r:=l.L60 c x
 have a:=b.sameA _ (l.sub d) _ (l.sub c) x f
 have e:=b.cMW (l.sub d) (l.sub c) x f
 omega
lemma gyW{z:K}(h:z∈l.V)(x:F)(t:v4 i x b.T=0):
 32*(2*v4 i x (l.L z)-v4 i x (b.m z))<=16*v4 i x (l.L z)+8*v4 i x (aoN (f:=f) z):=by
 let y:=b.row z (l.sub h)
 obtain⟨n,g0,_,_⟩:=b.u7I (l.sub h) x t
 have e:=l.blp h x
 have v:=y.va i x
 rw[<-b.me (l.sub h)] at v
 have j:=y.vj i x
 have d:=FM i x r.l
 have k:=FM i x (f.b z)
 obtain⟨a,c⟩:=l.cpA h x
 apply hD3.out _ _ _ _ _ (l.L60 h x) a c (FM ..) (FM ..) _ (FM ..) (FM ..)
 all_goals unfold y at *;omega
end
section
variable (w:Fin 4->K)(hw:∀j,w j∈l.V)
def aXa(a:Pen b)(w:Fin 4->K)(_:∀j,w j∈a.V)(x:F)(j:Fin 4):ℤ:=
 8*v4 i x (aoN (f:=f) (w j))
lemma hUY(x:F)(j:Fin 4):0<=l.aXa w hw x j:=by
 unfold aXa;exact mul_nonneg (by decide) (FM ..)
def uor(l:Pen b):Finset F:=
 ((g.t.map i).roots.toFinset).filter fun x=>v4 i x jF=0 /\ ∃z∈l.V,3<=v4 i x (f.a z)
def uj4(l:Pen b)(x:F):ℤ:=if x∈l.uor then 1 else 0
lemma cYV{z:K}(c:z∈l.V)(x:F):
  2*v4 i x (l.L z)<=v4 i x (b.row z (l.sub c)).E:=by
 let y:=b.row z (l.sub c)
 have h:=y.w.dr4 i x
 rw[<-y.a] at h
 have t:=l.L60 c x
 change _<=v4 i x y.E at h
 unfold y at *
 omega
lemma lXX{a b n L B f y e u A m h:ℤ}
 (C:0<=a)(v:0<=b)(k:0<=n)(o:n<=1)(w:0<=L)(z:L<=n)(x:0<=f)
 (g:0<f->f=1/\3<=a/\n=0)
 (D:0<=y)(s:0<y->y=1/\n=1/\L=0/\2<=b/\1<=A)
 (cap:b+2*y<=B)
 (E:0<=A)(q:4*A<=h)(G:4*u-e<=2*A)(j:4*u-e<=a)
 (p:2*m=b+L+e):
 16*(2*u-m)+16*(2*u-(e+n)/2)+112*y+24*L+64*f<=
 8*B+16*h+32*(2*(a/2)):=by
 by_cases r:0<y
 ·obtain⟨_,_,_,_,_⟩:=s r
  by_cases c:0<f
  ·obtain⟨_,_,_⟩:=g c;omega
  by_cases d:a<=1<;>omega
 by_cases c:0<f
 ·obtain⟨_,_,_⟩:=g c
  omega
 by_cases l:0<L
 ·by_cases t:b=0<;>omega
 omega
lemma ihR{a b n L B f y e u A m h:ℤ}
 (C:0<=a)(v:0<=b)(k:0<=n)(o:n<=1)(w:0<=L)(z:L<=n)(x:0<=f)
 (g:0<f->f=1/\3<=a/\n=0/\2<=A)
 (D:0<=y)(s:0<y->y=1/\n=1/\L=0/\2<=b/\1<=A)
 (cap:b+2*y<=B)
 (E:0<=A)(q:4*A<=h)(G:4*u-e<=2*A)(j:4*u-e<=a)
 (p:2*m=b+L+e):
 16*(2*u-m)+16*(2*u-(e+n)/2)+144*y+32*L+128*f<=
 16*B+16*h+32*(2*(a/2)):=by
 by_cases r:0<y
 ·obtain⟨_,_,_,_,_⟩:=s r
  by_cases c:0<f
  ·obtain⟨_,_,_,_⟩:=g c;omega
  by_cases d:a<=1<;>omega
 by_cases c:0<f
 ·obtain⟨_,_,_,_⟩:=g c
  omega
 by_cases l:0<L
 ·by_cases t:b=0<;>omega
 omega
lemma luq{k l v e c A:ℤ}
 (paid:904133*(k-l)+1155158*l+95867*c<=288991000000+1107443*v)
 (g:0<=v)(f:0<=l)(a:2*A<=c)(d:c+2097166+11*v<=7*k+l)
 (b:e+2097166+8*v<=7*k+l)
 (jS:870975*(k-l)+1068663*l+129025*c<=280613000000+1070781*v):
 6*k+l+e+4*A+176<2097156+8*v/\10*A+2*l+4*k+176<2097156:=by
 constructor<;>linarith
lemma jbK{k l v e c f B A d u:ℤ}
 (paid:904133*(k-l)+1155158*l+95867*c<=288991000000+1107443*v)
 (p:0<=v)(b:4*v<=B)
 (o:0<=f)(g:2*A<=c+2*f)(h:A<=u)
 (m:e+2097166+8*v<=7*k+l)
 (EV:2097156+B+8*v<=6*k+4*l+2*e+2*A+300)
 (a:4194310+28*v+16*f<12*k+2*l+4*e+8*c)
 (n:c+2097166+11*v<=7*k+l)
 (j:1000000*(k-l)+1155158*l-1107443*v-95867*d<288991000000):
 (k-l)+e+1+3000+c<2*(d+u):=by
 linarith
def a9p:=l.a0*l.c1+l.a1*l.c0
def b7h:=l.a0^4+jF*l.c0^4
def a0G:=l.a1^4+jF*l.c1^4
def aQl(z:K):=l.b7h+C (z^q)^4*l.a0G
lemma kkK{z:K}(c:z∈l.V):
 jF.derivative*f.a z*(b.row _ (l.sub c)).E=l.L z^4*l.aQl z:=by
 have ae:=(b.row _ (l.sub c)).aeq
 rw[<-b.ae (l.sub c),<-b.βe (l.sub c),l.ae z c,l.ce z c,mul_pow,mul_pow,
  show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char_pow _ _ 2 2] at ae
 simp only[mul_pow] at ae
 rw[ae]
 unfold aQl b7h a0G
 ring
lemma cVy{z:K}(hz:z∈l.V)(x:F):
 l.aQl z≠0/\(l.aQl z).natDegree<=541054/\
 v4 i x (f.a z)+v4 i x (b.row z (l.sub hz)).E=4*v4 i x (l.L z)+v4 i x (l.aQl z):=by
 let y:=b.row z (l.sub hz)
 have a:=f.an _ y.hz
 have an:=mul_ne_zero (C_ne_zero.mpr y.w.mn) a
 have d:=l.kkK hz
 rw[y.w.md] at d
 have e:=right_ne_zero_of_mul (d ▸ mul_ne_zero an y.en:l.L z^4*l.aQl z≠0)
 refine⟨e,?_,?_⟩
 ·have g:=congrArg natDegree d
  rw[natDegree_mul an y.en,natDegree_C_mul y.w.mn,natDegree_mul (pow_ne_zero 4 (l.ln hz)) e] at g
  have c:=y.bIW.1
  have h:=y.bIW.2.2.1
  unfold y at *
  omega
 have h:=congrArg (v4 i x) d
 rw[Kh i x an y.en,Kh i x (C_ne_zero.mpr y.w.mn) a,aUp,
   Kh i x (pow_ne_zero 4 (l.ln hz)) e,Qg i x (l.ln hz),zero_add] at h
 exact h
lemma f9V(a:l.a9p≠0){v:K}(g:v∈l.V){Emax:ℕ}
 (f:∀w∈l.V,∀hw:w∈l.V,(b.row w (l.sub hw)).E.natDegree<=Emax):
 l.b7h.natDegree<=541054/\l.a0G.natDegree<=541054/\
 2*(l.a9p.natDegree+2*(l.L v).natDegree)<=(b.κ-r.l.natDegree)+Emax+1:=by
 obtain⟨z,hz,w,hw,ne⟩:=Finset.one_lt_card.mp (show 1<l.V.card by have:=l.size;omega)
 have y:=l.a2g l.qual a hw hz ne
 have j:2*(b.ab7 w z).natDegree<=(b.κ-r.l.natDegree)+Emax+1:=by
  have h:b.ab7 w z=b.u w*b.β z-b.u z*b.β w:=by rw[ab7,b.au (l.sub hw),b.au (l.sub hz)];ring
  rw[h]
  have B:=b.cVn (l.sub hw) (l.sub hw)
  have D:=b.cVn (l.sub hz) (l.sub hz)
  have o:=b.cps (l.sub hz)
  have p:=b.cps (l.sub hw)
  have t:=f w hw hw
  have x:=f z hz hz
  have A:r.l.natDegree<=b.κ:=by have:=b.sameκ w (l.sub hw);omega
  have s:=(natDegree_sub_le (b.u w*b.β z) (b.u z*b.β w)).trans
    (max_le_max natDegree_mul_le natDegree_mul_le)
  omega
 have u:=(aU7.bmr l.qual ne).ne_zero
 unfold a9p at a
 rw[l.umD hw hz,natDegree_mul (mul_ne_zero u (mul_ne_zero (l.ln hw) (l.ln hz))) a,
  natDegree_mul u (mul_ne_zero (l.ln hw) (l.ln hz)),natDegree_mul (l.ln hw) (l.ln hz),
  l.common65 w hw v g,l.common65 z hz v g] at j
 have c:=(l.cVy hz 0).2.1
 have m:=(l.cVy hw 0).2.1
 have k:l.a0G.natDegree<=541054:=by
  have e:l.aQl z-l.aQl w=(C (z^q)-C (w^q))^4*l.a0G:=by
   rw[show (4:ℕ)=2^2 from rfl,sub_pow_char_pow _ _ 2]
   unfold aQl;ring
  have d:=(natDegree_sub_le (l.aQl z) (l.aQl w)).trans (max_le c m)
  rw[e] at d
  by_cases n:l.a0G=0
  ·rw[n,natDegree_zero];decide
  rw[natDegree_mul (pow_ne_zero 4 u) n] at d
  omega
 refine⟨?_,k,by unfold a9p at *;omega⟩
 have e:l.b7h=l.aQl z-C (z^q)^4*l.a0G:=by unfold aQl;ring
 rw[e]
 apply(natDegree_sub_le _ _).trans
 refine max_le c (natDegree_mul_le.trans ?_)
 rw[natDegree_pow,natDegree_C]
 omega
lemma u0I{a:K[X]}(b:a≠0)(x:F):
  0<v4 i x a↔eval₂RingHom i x a=0:=by
 change (0:ℤ)<↑(rootMultiplicity x (a.map i))↔eval₂ i x a=0
 rw[eval₂_eq_eval_map,Int.natCast_pos,rootMultiplicity_pos (map_ne_zero b)]
 rfl
def u8X(A:Polynomial K[X]):K[X]:=
 ∑ j∈Finset.range 85,(A.coeff j)^(4*q)*l.b7h^j*l.a0G^(84-j)
lemma mkm(d:l.a9p≠0){A:Polynomial K[X]}(h:ukr A 382597):
 (l.u8X A).natDegree<=48509312:=by
 obtain⟨z,hz⟩:=Finset.card_pos.mp (show 0<l.V.card by have:=l.size;omega)
 let e (v:K):=if hv:v∈l.V then (b.row v (l.sub hv)).E.natDegree else 0
 obtain⟨zm,hzm,hem⟩:=Finset.exists_max_image l.V e ⟨z,hz⟩
 obtain⟨a,c,_⟩:=l.f9V d hz (Emax:=e zm) (fun w k f=>by
  simpa only[e,dite_eq_left f] using hem w k)
 apply natDegree_sum_le_of_forall_le
 intro j g
 have m:=Finset.mem_range.mp g
 refine natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans ?_)
 rw[natDegree_pow,natDegree_pow,natDegree_pow]
 exact(Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (show 4*q<=8 by have:=l.qual;omega) (h j))
  (Nat.mul_le_mul_left j a)) (Nat.mul_le_mul_left (84-j) c)).trans (by omega)
lemma dh0(x:F)(z:K)(h:eval₂RingHom i x (l.aQl z)=0):
 eval₂RingHom i x l.b7h=i z^(4*q)*eval₂RingHom i x l.a0G:=by
 unfold aQl at h
 rw[map_add,map_mul,map_pow,show eval₂RingHom i x (C (z^q))=i (z^q) from eval₂_C _ _,map_pow] at h
 rw[Nat.mul_comm,pow_mul]
 exact(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
lemma hRa{A:Polynomial K[X]}(k:A.natDegree<=84)
 {z:K}(c:A.eval (C z)=f.a z)(x:F)(h:eval₂RingHom i x (l.aQl z)=0):
 eval₂RingHom i x (l.u8X A)=(eval₂RingHom i x (f.a z))^(4*q)*(eval₂RingHom i x l.a0G)^84:=by
 let e:=eval₂RingHom i x
 have r:=l.dh0 x z h
 obtain⟨d,dd⟩:∃d:ℕ,4*q=2^d:=by
  rcases l.qual with h|h
  ·exact⟨2,by rw[h];decide⟩
  ·exact⟨3,by rw[h];decide⟩
 have b:(e (f.a z))^(4*q)=∑ j∈Finset.range 85,(e (A.coeff j)*(i z)^j)^(4*q):=by
  rw[<-c,eval_eq_sum_range' (show A.natDegree<85 by omega),map_sum,dd]
  simp only[map_mul,map_pow,show e (C z)=i z from eval₂_C _ _]
  exact map_sum (iterateFrobenius F 2 d) _ _
 unfold u8X
 rw[map_sum,b,Finset.sum_mul]
 refine Finset.sum_congr rfl fun j g=>?_
 rw[map_mul,map_mul,map_pow,map_pow,map_pow,r,mul_pow,mul_pow,<-pow_mul,<-pow_mul,Nat.mul_comm j (4*q)]
 rw[show (eval₂RingHom i x l.a0G)^84=(eval₂RingHom i x l.a0G)^j*(eval₂RingHom i x l.a0G)^(84-j)
  from by rw[<-pow_add,Nat.add_sub_of_le (by have:=Finset.mem_range.mp g;omega:j<=84)]]
 unfold e
 ring
lemma ljm(x:F){z:K}(h:eval₂RingHom i x (l.aQl z)=0)
 (b:eval₂RingHom i x l.a0G=0):eval₂RingHom i x l.a9p=0:=by
 have c:l.a9p^4=l.b7h*l.c1^4+l.a0G*l.c0^4:=by
  unfold a9p b7h a0G
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,mul_pow,mul_pow]
  linear_combination -jF*(CharTwo.add_self_eq_zero (l.c0^(2^2)*l.c1^(2^2)))
 have r:=l.dh0 x z h
 rw[b,mul_zero] at r
 have a:=congrArg (eval₂RingHom i x) c
 rw[map_pow,map_add,map_mul,map_mul,b,r,zero_mul,zero_mul,add_zero] at a
 exact eq_zero_of_pow_eq_zero a
lemma m1p(x:F){z w:K}(h:eval₂RingHom i x (l.aQl z)=0)
 (g:eval₂RingHom i x (l.aQl w)=0)(b:eval₂RingHom i x l.a9p≠0):z=w:=by
 by_contra c
 apply b
 apply l.ljm x h
 have e:=(l.dh0 x z h).symm.trans (l.dh0 x w g)
 rw[<-sub_eq_zero,<-sub_mul] at e
 refine(mul_eq_zero.mp e).resolve_left ?_
 have u:=(aU7.bmr l.qual c).ne_zero
 have n:z^q-w^q≠0:=fun t=>u (by rw[<-map_sub,t,map_zero])
 have a:i z^q-i w^q≠0:=by rw[<-map_pow,<-map_pow,<-map_sub];exact fun h=>n (i.injective (h.trans (map_zero i).symm))
 rw[Nat.mul_comm,pow_mul,pow_mul,show (4:ℕ)=2^2 from rfl,<-sub_pow_char_pow]
 exact pow_ne_zero _ a
def b1O(z:K)(x:F):ℤ:=
 if eval₂RingHom i x (f.a z)=0/\eval₂RingHom i x (l.aQl z)=0/\eval₂RingHom i x l.a9p≠0 then 1 else 0
lemma ma7{z:K}(g:z∈l.V)(m:l.a9p≠0)(x:F):
 2*v4 i x (f.a z)<=3*v4 i x (aoN (f:=f) z)+2*v4 i x (l.L z)+2*v4 i x l.a9p+2*l.b1O z x:=by
 obtain⟨u,c⟩:=l.cpA g x
 have d:=FM i x (l.L z)
 have j:=FM i x l.a9p
 have t:=FM i x (aoN (f:=f) z)
 unfold b1O
 split
 ·omega
 rename_i k
 by_contra! o
 apply k
 obtain⟨n,_,h⟩:=l.cVy g x
 have e:=FM i x (b.row _ (l.sub g)).E
 exact⟨(u0I (f.an z (b.sub (l.sub g))) x).mp (by omega),
  (u0I n x).mp (by omega),fun q=>by have:=(u0I m x).mpr q;omega⟩
lemma mlC{z:K}(e:z∈l.V)(c:l.a9p≠0){Emax:ℕ}
 (j:∀w∈l.V,∀hw:w∈l.V,(b.row w (l.sub hw)).E.natDegree<=Emax)
 (g:(b.κ-r.l.natDegree)+Emax+1+3000+(aoN (f:=f) z).natDegree<2*((denominator (f.a z)).natDegree+(l.L z).natDegree))
 (G:Finset F)(k:((f.a z).map i).roots.toFinset⊆G):
 1500<=∑ x∈G,l.b1O z x:=by
 have h:=Finset.sum_le_sum (s:=G) fun x _=>l.ma7 e c x
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at h
 rw[am7 i _ G k] at h
 have a:=ajY i (aoN (f:=f) z) G
 have d:=ajY i (l.L z) G
 have r:=ajY i l.a9p G
 have u:=(l.f9V c e j).2.2
 have m:=DF.unP (f.a z) (f.an _ (b.sub (l.sub e)))
 unfold aoN at *
 omega
lemma lhj{A:Polynomial K[X]}(g:A.natDegree<=84)
 (k:∀z∈l.V,A.eval (C z)=f.a z)
 (m:l.u8X A≠0)(x:F):
 ∑ z∈l.V,l.b1O z x<=v4 i x (l.u8X A):=by
 by_cases b:∃z∈l.V,l.b1O z x≠0
 ·obtain⟨z,hz,h⟩:=b
  unfold b1O at h
  split at h
  ·rename_i o
   obtain⟨a,c,d⟩:=o
   have r:=l.hRa g (k z hz) x c
   rw[a,zero_pow (by have:=l.qual;omega:4*q≠0),zero_mul] at r
   have j:=(u0I m x).mpr r
   rw[Finset.sum_eq_single_of_mem z hz]
   ·unfold b1O;split<;>omega
   intro w p n
   unfold b1O
   split
   ·rename_i e
    exact(n (l.m1p x e.2.1 c d)).elim
   rfl
  contradiction
 push Not at b
 rw[Finset.sum_eq_zero b]
 exact FM ..
lemma lhl(j:l.a9p≠0){Emax:ℕ}
 (o:∀w∈l.V,∀c:w∈l.V,(b.row w (l.sub c)).E.natDegree<=Emax)
 (k:∀z∈l.V,(b.κ-r.l.natDegree)+Emax+1+3000+(aoN (f:=f) z).natDegree<2*((denominator (f.a z)).natDegree+(l.L z).natDegree)):
 ∀z∈l.V,∀x:F,eval₂RingHom i x (l.aQl z)=0->eval₂RingHom i x (f.a z)≠0->eval₂RingHom i x l.a0G=0:=by
 have sub:l.V⊆S:=l.sub.trans b.sub
 have q:ueG l.V 84 (fun z=>1*f.a z):=by
  intro n
  obtain⟨a,h,t⟩:=b.pa73 n
  exact⟨a,h,fun z g=>by simp only[one_mul];exact t z (sub g)⟩
 obtain⟨A,_,at0,hd,he⟩:=fus (show 85<=l.V.card by have:=l.size;omega)
  (a:=f.a) one_ne_zero q (fun z g=>f.ad z (sub g)) (fun z g=>f.an z (sub g))
 intro z g x h an
 by_contra n
 have u:l.u8X A≠0:=by
  intro e
  have r:=l.hRa hd (he z g) x h
  rw[e,map_zero] at r
  exact mul_ne_zero (pow_ne_zero _ an) (pow_ne_zero _ n) r.symm
 let G:=l.V.biUnion fun w=>((f.a w).map i).roots.toFinset
 have y (w:K)(c:w∈l.V):((f.a w).map i).roots.toFinset⊆G:=fun _ p=>Finset.mem_biUnion.mpr ⟨w,c,p⟩
 have m:=Finset.sum_le_sum (s:=l.V) fun w c=>l.mlC c j o (k w c) G (y w c)
 rw[Finset.sum_const,nsmul_eq_mul,Finset.sum_comm] at m
 have B:=Finset.sum_le_sum (s:=G) fun x _=>l.lhj hd he u x
 have v:=ajY i (l.u8X A) G
 have d:=l.mkm j at0
 have C:=l.size
 omega
include b in
lemma l9W{W:Finset K}(c:W⊆S)(a:85<=W.card)
 (x:F)(d:∀w∈W,eval₂RingHom i x (f.b w)=0)(z:K)(j:z∈S):
 eval₂RingHom i x (f.b z)=0:=by
 have h:=b.pb73.fuy c a z j
 have e:f.b z=∑w∈W,C ((Lagrange.basis W id w).eval z)*f.b w:=by
  apply mul_left_cancel₀ f.hn
  rw[Finset.mul_sum]
  refine h.trans ?_
  exact Finset.sum_congr rfl fun _ _=>by ring
 rw[e,map_sum]
 exact Finset.sum_eq_zero fun w g=>by rw[map_mul,d w g,mul_zero]
lemma lsp{Emax:ℕ}
 (C:∀w∈l.V,∀d:w∈l.V,(b.row w (l.sub d)).E.natDegree<=Emax)
 (k:∀z∈l.V,(b.κ-r.l.natDegree)+Emax+1+3000+(aoN (f:=f) z).natDegree<2*((denominator (f.a z)).natDegree+(l.L z).natDegree))
 {z:K}(g:z∈l.V)(x:F):
 v4 i x (b.row z (l.sub g)).E<=4*v4 i x (l.L z)+v4 i x b.B+v4 i x r.l:=by
 have G:=l.bNm g x
 dsimp only at G
 have P:=FM i x b.B
 have Q:=FM i x r.l
 have an:=FM i x (f.a z)
 by_contra! A
 have u:eval₂RingHom i x (f.a z)≠0:=fun h=>by
  have:=(u0I (f.an _ (b.sub (l.sub g))) x).mpr h
  omega
 obtain⟨n,_,val⟩:=l.cVy g x
 have h:eval₂RingHom i x (l.aQl z)=0:=(u0I n x).mp (by omega)
 have y:eval₂RingHom i x l.a0G=0:=by
  rcases l.kind with ⟨a,c⟩|q
  ·unfold a0G;rw[a,c,zero_pow (by decide:4≠0),mul_zero,add_zero,map_zero]
  exact l.lhl q C k z g x h u
 have v:=l.dh0 x z h
 rw[y,mul_zero] at v
 let W:=l.V.filter fun w=>¬eval₂RingHom i x (f.a w)=0
 have j:85<=W.card:=by
  have sz:=l.size
  have p:=Finset.card_filter_add_card_filter_not (s:=l.V) (fun w=>eval₂RingHom i x (f.a w)=0)
  by_contra! e
  let U:=l.V.filter fun w=>eval₂RingHom i x (f.a w)=0
  have m:84<U.card:=by unfold U;unfold W at e;omega
  have sub:U⊆S:=(Finset.filter_subset _ _).trans (l.sub.trans b.sub)
  have a:=b.pa73.fuy sub m z (b.sub (l.sub g))
  apply u
  rw[a,map_sum]
  exact Finset.sum_eq_zero fun w d=>by rw[map_mul,(Finset.mem_filter.mp d).2,mul_zero]
 have t (w:K)(d:w∈W):eval₂RingHom i x (f.b w)=0:=by
  obtain⟨d,aw⟩:=Finset.mem_filter.mp d
  have M:=not_lt.mp (mt (u0I (f.an _ (b.sub (l.sub d))) x).mp aw)
  have R:=l.blp d x
  have D:eval₂RingHom i x (l.aQl w)=0:=by unfold aQl;rw[map_add,map_mul,v,y,mul_zero,add_zero]
  obtain⟨nw,_,ow⟩:=l.cVy d x
  have T:=(u0I nw x).mpr D
  have H:=l.bNm d x
  dsimp only at H
  have O:=FM i x (f.b w)
  have N:=FM i x (f.a w)
  exact(u0I (b.row _ (l.sub d)).aDh x).mp (by omega)
 have sub:W⊆S:=(Finset.filter_subset _ _).trans (l.sub.trans b.sub)
 have o:=b.commonB73 x fun w d J=>(u0I J x).mpr (l9W (b:=b) sub j x t w d)
 omega
lemma lPq(j k:Fin 4)(x:F)(o:0<v4 i x b.T):
 let U:=fun j=>v4 i x (l.L (w j))
 let s:=fun j=>2*U j-v4 i x (b.m (w j))
 16*s j+16*(2*U k-(v4 i x (b.row (w k) (l.sub (hw k))).E+v4 i x jF)/2)+112*v4 i x (l.uhC (hw 0))+24*v4 i x r.l+64*l.uj4 x<=
 8*v4 i x b.B+16*(∑j,U j)+∑j,l.aXa w hw x j:=by
 intro U s
 let e:=fun j=>v4 i x (b.row (w j) (l.sub (hw j))).E
 let D:=v4 i x (l.uhC (hw 0))
 let a:=v4 i x (f.a (w 0))
 let B:=v4 i x (f.b (w 0))
 have C (d:Fin 4):v4 i x (f.a (w d))=a:=b.sameA _ (l.sub (hw d)) _ (l.sub (hw 0)) x o
 have M (d:Fin 4):v4 i x (f.b (w d))=B:=(b.abl _ (l.sub (hw d)) _ (l.sub (hw 0)) x o).1
 have v (d:Fin 4):2*v4 i x (b.m (w d))=B+v4 i x r.l+e d:=by
  rw[l.blp (hw d),M]
 have ua (d:Fin 4):4*U d<=a+e d:=by
  rw[<-C d];exact l.L60 (hw d) x
 have g:v4 i x r.l<=v4 i x jF:=by
  rw[(b.row _ (l.sub (hw 0))).lh]
  exact agM i x aat (HE.Iu.bEL _)
 have q:D<=v4 i x jF:=(b.uuz (l.sub (hw 0)) x).1
 have c:0<D->v4 i x r.l=0:=by
  intro N
  have Q:=DF.bxM i x N
  rwa[<-(b.row (w 0) (l.sub (hw 0))).lh] at Q
 let p:=2*(a/2)
 have y:32*p<=∑j,l.aXa w hw x j:=by
  have le (d:Fin 4)(_:d∈Finset.univ):8*p<=l.aXa w hw x d:=by
   obtain⟨h1,h2⟩:=l.cpA (hw d) x
   rw[C] at h1
   unfold p aXa
   omega
  have h:=Finset.sum_le_sum le
  simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  omega
 have H:B+2*D<=v4 i x b.B:=b.uig _ (l.sub (hw 0)) x o
 obtain⟨d,_,minD⟩:=Finset.exists_min_image Finset.univ U Finset.univ_nonempty
 have A:4*U d<=∑ j,U j:=by
  have h:=Finset.sum_le_sum minD
  simpa only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using h
 have W:4*U k-e k<=2*U d:=by
  have h:=l.dsc (hw k) (hw d) x o
  have t:=l.cYV (hw d) x
  unfold U e;omega
 have abl:s j=2*U k-v4 i x (b.m (w k)):=by
  have h:=l.dsc (hw j) (hw k) x o
  have R:=v j
  have mk:=v k
  unfold e at R mk
  unfold s U;omega
 have P:0<l.uj4 x->l.uj4 x=1/\3<=a/\v4 i x jF=0:=by
  unfold uj4
  split
  ·rename_i h
   obtain⟨n,z,hz,hv⟩:=(Finset.mem_filter.mp h).2
   rw[b.sameA _ (l.sub hz) _ (l.sub (hw 0)) x o] at hv
   exact fun _=>⟨rfl,hv,n⟩
  omega
 have V:0<D->D=1/\v4 i x jF=1/\v4 i x r.l=0/\2<=B/\1<=U d:=by
  intro h
  obtain⟨n,t⟩:=DF.ukH i x h
  have J:=(b.u9A (l.sub (hw 0)) x o h).1
  obtain⟨da,db⟩:=b.u0B (l.sub (hw d)) (l.sub (hw d))
  have O:l.uhC (hw d)∣l.L (w d):=l.div71 _ (hw d) _ (by
   rw[b.ua (l.sub (hw d))]
   exact dvd_add da (dvd_mul_of_dvd_right db _)) db
  have G:=agM i x (l.ln (hw d)) O
  rw[l.btR (hw d) (hw 0)] at G
  exact⟨t,n,c h,J,t.symm.le.trans G⟩
 have S:=lXX (a:=a) (b:=B) (u:=U k) (e:=e k) (FM ..) (FM ..) (FM ..)
  (ar3 i x) (FM ..) g (by unfold uj4;split<;>omega) P (FM ..) V H (FM ..)
  A W (by have:=ua k;omega) (v k)
 rw[abl]
 change _+16*(2*U k-(e k+v4 i x jF)/2)+112*D+24*v4 i x r.l+64*l.uj4 x<=_
 unfold p at y
 omega
lemma izb(j k:Fin 4)(x:F)(o:0<v4 i x b.T):
 let U:=fun j=>v4 i x (l.L (w j))
 let C:=fun j=>2*U j-v4 i x (b.m (w j))
 16*C j+16*(2*U k-(v4 i x (b.row (w k) (l.sub (hw k))).E+v4 i x jF)/2)+144*v4 i x (l.uhC (hw 0))+32*v4 i x r.l+128*l.uj4 x<=
 16*v4 i x b.B+16*(∑j,U j)+∑j,l.aXa w hw x j:=by
 intro U C
 let e:=fun j=>v4 i x (b.row (w j) (l.sub (hw j))).E
 let D:=v4 i x (l.uhC (hw 0))
 let a:=v4 i x (f.a (w 0))
 let B:=v4 i x (f.b (w 0))
 have A (d:Fin 4):v4 i x (f.a (w d))=a:=b.sameA _ (l.sub (hw d)) _ (l.sub (hw 0)) x o
 have S (d:Fin 4):v4 i x (f.b (w d))=B:=(b.abl _ (l.sub (hw d)) _ (l.sub (hw 0)) x o).1
 have G (d:Fin 4):2*v4 i x (b.m (w d))=B+v4 i x r.l+e d:=by rw[l.blp (hw d),S]
 have ua (d:Fin 4):4*U d<=a+e d:=by rw[<-A d];exact l.L60 (hw d) x
 have g:v4 i x r.l<=v4 i x jF:=by rw[(b.row _ (l.sub (hw 0))).lh];exact agM i x aat (HE.Iu.bEL _)
 have c:0<D->v4 i x r.l=0:=by intro V;have H:=DF.bxM i x V;rwa[<-(b.row (w 0) (l.sub (hw 0))).lh] at H
 let y:=2*(a/2)
 have low:32*y<=∑j,l.aXa w hw x j:=by
  have le (d:Fin 4)(_:d∈Finset.univ):8*y<=l.aXa w hw x d:=by
   obtain⟨h1,_⟩:=l.cpA (hw d) x;rw[A] at h1;unfold y aXa;omega
  have h:=Finset.sum_le_sum le
  simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h;omega
 have P:B+2*D<=v4 i x b.B:=b.uig _ (l.sub (hw 0)) x o
 obtain⟨d,_,minD⟩:=Finset.exists_min_image Finset.univ U Finset.univ_nonempty
 have M:4*U d<=∑ j,U j:=by
  have h:=Finset.sum_le_sum minD
  simpa only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using h
 have up:4*U k-e k<=2*U d:=by have h:=l.dsc (hw k) (hw d) x o;have t:=l.cYV (hw d) x;unfold U e;omega
 have abl:C j=2*U k-v4 i x (b.m (w k)):=by
  have h:=l.dsc (hw j) (hw k) x o;have mj:=G j;have mk:=G k;unfold e at mj mk;unfold C U;omega
 have fp:0<l.uj4 x->l.uj4 x=1/\3<=a/\v4 i x jF=0:=by
  unfold uj4;split
  ·rename_i h;obtain⟨n,z,hz,hv⟩:=(Finset.mem_filter.mp h).2;rw[b.sameA _ (l.sub hz) _ (l.sub (hw 0)) x o] at hv;exact fun _=>⟨rfl,hv,n⟩
  omega
 have q:0<l.uj4 x->l.uj4 x=1/\3<=a/\v4 i x jF=0/\2<=U d:=by
  intro f0
  obtain⟨ef,fa,fn⟩:=fp f0
  have v:=l.bNm (hw d) x
  dsimp only at v
  rw[A] at v
  let t:=b.row _ (l.sub (hw d))
  have s:2*v4 i x (f.a (w d))-2<=v4 i x t.E:=by
   have hs:=aCu i x t.σ
   have nl:=FM i x (loc (ub2.low t.D))
   have no:=FM i x (loc (off t.σ))
   have nz:=mul_ne_zero (pow_ne_zero 4 (Ox (ueL t.σ))) t.w.en
   have H:atw t.σ t.w.κ≠0:=t.w.oe ▸ nz
   let J:=jF*(t.D.gj 1*t.σ.R^2+t.D.gj 0*(t.σ.p.comp (X^2))^2)
   have N:2*v4 i x (t.D.gj 2)-2+v4 i x J<=v4 i x (atw t.σ t.w.κ):=vop i x (t.D.gj 2) t.w.κ J H
   have:=FM i x J
   rw[t.w.oe,Kh i x (pow_ne_zero _ (Ox _)) t.w.en,Qg i x (Ox _)] at N
   norm_num at N
   rw[t.a]
   change _<=v4 i x t.w.E
   omega
  rw[A] at s
  exact⟨ef,fa,fn,by unfold U t at *;omega⟩
 have ty:0<D->D=1/\v4 i x jF=1/\v4 i x r.l=0/\2<=B/\1<=U d:=by
  intro h;obtain⟨n,t⟩:=DF.ukH i x h;have Q:=(b.u9A (l.sub (hw 0)) x o h).1
  obtain⟨da,db⟩:=b.u0B (l.sub (hw d)) (l.sub (hw d))
  have W:l.uhC (hw d)∣l.L (w d):=l.div71 _ (hw d) _ (by rw[b.ua (l.sub (hw d))];exact dvd_add da (dvd_mul_of_dvd_right db _)) db
  have O:=agM i x (l.ln (hw d)) W;rw[l.btR (hw d) (hw 0)] at O;exact⟨t,n,c h,Q,t.symm.le.trans O⟩
 have wa:=ihR (a:=a) (b:=B) (u:=U k) (e:=e k) (FM ..) (FM ..) (FM ..)
  (ar3 i x) (FM ..) g (by unfold uj4;split<;>omega) q (FM ..) ty P (FM ..)
  M up (by have:=ua k;omega) (G k)
 rw[abl]
 change _+16*(2*U k-(e k+v4 i x jF)/2)+144*D+32*v4 i x r.l+128*l.uj4 x<=_
 unfold y at low
 omega
end
section
lemma ftZ(u v w a e:Fin 4->K[X])(r s:K[X]):
 μ u v w a*r+μ u v w e*s=μ u v w (fun j=>a j*r+e j*s):=by
 let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]
 have b (y:Fin 4->K[X]):(R.updateCol 0 y).det=μ u v w y:=by
  unfold μ
  congr 1;ext j k:1
  fin_cases k<;>simp[R]
 rw[<-b,<-b e,<-b,show (fun j=>a j*r+e j*s)=r • a+s • e by funext j;simp;ring,
   Matrix.det_updateCol_add,Matrix.det_updateCol_smul,Matrix.det_updateCol_smul];ring
lemma gaq(x:F)(u v w a:Fin 4->K[X])(L:Fin 4->ℤ)(d:ℤ)
 (g:∀j,GF i x (u j) (L j))(h:∀j,GF i x (v j) (L j))(l:∀j,GF i x (w j) (L j))
 (f:∀j,GF i x (a j) (L j+d)):
 GF i x (μ u v w a) ((∑j,L j)+d):=by
 let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]
 let c:Fin 4->ℤ:=![d,0,0,0]
 have e (j k:Fin 4):GF i x (R j k) (L j+c k):=by
  fin_cases k<;>simp[R,c]
  ·exact f _
  ·exact g _
  ·exact h _
  ·exact l _
 change GF i x R.det _
 rw[Matrix.det_apply']
 apply Batch.cqK
 intro σ _
 have b:=uzy.eki (i:=i) x (fun j=>R (σ j) j) Finset.univ (fun j=>L (σ j)+c j)
  (fun j _=>e (σ j) j)
 rw[Finset.sum_add_distrib,Equiv.sum_comp σ,show (∑j,c j)=d by simp[Fin.sum_univ_four,c]] at b
 simpa only[zero_add] using (PY i x (↑(↑(Equiv.Perm.sign σ):ℤ):K[X])).mul b
def aLV(w:Fin 4->K)(c:Fin 4->K[X])(j:Fin 4):=c j*(l.L (w j))^2
def aLW(w:Fin 4->K)(c:Fin 4->K[X]):=
 l.m0 w (l.aLV w c)*p.B 0+l.m1 w (l.aLV w c)*p.B 1
lemma drY(w:Fin 4->K)(c:Fin 4->K[X]):
 l.aLW w c=μ (l.X0 w) (l.X1 w) (l.aLV w c) (fun j=>Rz (b:=b) (w j)):=by
 unfold aLW m0 m1
 rw[ftZ]
 congr 1
 funext j
 unfold P0 P1 Rz age.BB part;ring
lemma jRz(w:Fin 4->K)(f:∀j,w j∈l.V)
 (c:Fin 4->K[X])(d:∀j,l.u2*l.X2 w j=l.u2*l.aLV w c j):
 ∃a:Fin 4->K[X],(∀j,∀x:F,GF i x (a j) ((v4 i x (b.row (w j) (l.sub (f j))).E+v4 i x jF)/2)) /\
 l.aLW w c=μ (l.X0 w) (l.X1 w) (l.aLV w c) (fun j=>b.m (w j)*p.dd g (w j))+
 g.t*μ (l.X0 w) (l.X1 w) (l.aLV w c) a:=by
 obtain⟨a,ah,h⟩:=μlinQ60 (l.X0 w) (l.X1 w) (l.aLV w c) (P0 (b:=b) w) (P1 (b:=b) w)
   l.u0 l.u1 l.u2 (g.h 0) (g.h 1) g.t g.tn (by
    intro j
    rw[<-d]
    exact l.second _ (f j))
 refine⟨a,?_,?_⟩
 ·intro j x
  have t:=l.fvC (f j) (a j) (by
   rw[show C ((w j)^q)^4*l.L (w j)^2=l.X2 w j by rfl,d]
   exact ah j) x
  by_cases e:1<=v4 i x jF
  ·exact(t.2 (.inr e)).weaken (by have:=ar3 i x;omega)
  exact t.1.weaken (by have:=FM i x jF;omega)
 rw[<-h,<-sub_eq_iff_eq_add,sub_eq_add_neg,CharTwo.neg_eq]
 unfold aLW m0 m1
 rw[show ∀A B x y u v:K[X],A*x+B*y+(A*u+B*v)=A*(x+u)+B*(y+v) by intros;ring,ftZ]
 congr 1
 funext j
 unfold P0 P1 age.dd adR.hz age.BB part
 ring
lemma gN2(g:s.adR)(p:age (s:=s) r)(i:K→+*F)(x:F)(z:K):
 GF i x (p.dd g z) ((v4 i x g.t+1)/2):=by
 intro n
 have d:g.t^2∣jF*(p.dd g z)^4:=by
  have t:g.t^2∣(p.FF z)^4:=by rw[show (4:ℕ)=2*2 from rfl,pow_mul];exact pow_dvd_pow_of_dvd (p.fd g z) _
  apply(dvd_add_right t).mp
  rw[<-p.LS g z];exact dvd_mul_right _ _
 have v:=agM i x (mul_ne_zero aat (pow_ne_zero _ n)) d
 rw[Qg i x g.tn,Kh i x aat (pow_ne_zero _ n),Qg i x n] at v
 have h:=ar3 i x
 omega
end
section
lemma eiU(w:Fin 4->K)(u:∀j,w j∈l.V)
 (c:Fin 4->K[X])(y:∀j,l.u2*l.X2 w j=l.u2*l.aLV w c j)
 (G:l.aLW w c≠0)(x:F):
 let U:=fun j=>v4 i x (l.L (w j))
 let q:=fun j=>2*U j-v4 i x (b.m (w j))
 let V:=v4 i x (l.aLW w c)
 ∃j k:Fin 4,2*(∑a,U a)<=V+q j /\
  4*v4 i x g.t+16*(∑a,U a)<=8*V+4*q j+4*(2*U k-(v4 i x (b.row (w k) (l.sub (u k))).E+v4 i x jF)/2):=by
 intro U q V
 let T:Fin 4->ℤ:=fun j=>2*U j
 obtain⟨j,_,ym⟩:=Finset.exists_max_image Finset.univ q Finset.univ_nonempty
 let e:Fin 4->ℤ:=fun j=>v4 i x (b.row (w j) (l.sub (u j))).E
 let n:Fin 4->ℤ:=fun j=>T j-(e j+v4 i x jF)/2
 obtain⟨k,_,um⟩:=Finset.exists_max_image Finset.univ n Finset.univ_nonempty
 have C (j':Fin 4):T j'-q j<=v4 i x (b.m (w j')):=by
  have e:=ym j' (Finset.mem_univ _)
  change 2*U j'-v4 i x (b.m (w j'))<=_ at e
  unfold T;omega
 have D (j':Fin 4):T j'-(e j'+v4 i x jF)/2<=n k:=um j' (Finset.mem_univ _)
 have v (j:Fin 4):GF i x (l.X0 w j) (T j):=(a4 i x _).pow 2
 have H (j:Fin 4):GF i x (l.X1 w j) (T j):=((PY i x _).mul (v j)).weaken (by omega)
 have J (j:Fin 4):GF i x (l.aLV w c j) (T j):=((PY i x _).mul (v j)).weaken (by omega)
 have A (d:ℤ)(z:Fin 4->K[X])(h:∀j,GF i x (z j) (T j+d)):
  GF i x (μ (l.X0 w) (l.X1 w) (l.aLV w c) z) (2*(∑a,U a)+d):=by
  rw[Finset.mul_sum];exact gaq x _ _ _ _ T d v H J h
 have o:2*(∑a,U a)<=V+q j:=by
  have f:GF i x (l.aLW w c) (2*(∑a,U a)+ -q j):=by
   rw[drY]
   apply A
   intro d
   have:=C d
   exact((a4 i x (b.m (w d))).mul (PY i x _)).weaken (by omega)
  have:=f G
  unfold V;omega
 obtain⟨a,ah,ea⟩:=l.jRz w u c y
 let τ:=v4 i x g.t
 have s:GF i x (l.aLW w c) (2*(∑a,U a)+min ((τ+1)/2-q j) (τ-n k)):=by
  rw[ea]
  apply GF.add
  ·apply A
   intro d
   have:=C d
   exact((a4 i x (b.m (w d))).mul (gN2 g p i x (w d))).weaken (by unfold τ;omega)
  have M:=A (-(n k)) a (fun d=>(ah d x).weaken (by have:=D d;unfold e at this;omega))
  exact((a4 i x _).mul M).weaken (by unfold τ;omega)
 refine⟨j,k,o,?_⟩
 have h:q j<=n k:=by
  have N:=D j
  have R:=l.blp (u j) x
  have O:=FM i x (f.b (w j))
  have Q:=FM i x r.l
  have P:=ar3 i x
  unfold T e at N
  unfold q;omega
 have B:=s G
 change _<=_+4*n k
 unfold τ at B
 unfold V at *
 clear*-B h o;omega
end
section
lemma meu(w:Fin 4->K)(d:∀j,w j∈l.V)
 (c:Fin 4->K[X])(e:∀j,l.u2*l.X2 w j=l.u2*l.aLV w c j)
 (y:l.aLW w c≠0)(x:F):
 16*v4 i x g.t+112*v4 i x (l.uhC (d 0))+24*v4 i x r.l+64*l.uj4 x+48*(∑j,v4 i x (l.L (w j)))<=
 32*v4 i x (l.aLW w c)+8*v4 i x b.B+∑j,l.aXa w d x j:=by
 obtain⟨j,k,lo,hi⟩:=l.eiU w d c e y x
 dsimp only at hi lo
 by_cases o:0<v4 i x b.T
 ·have p:=l.lPq w d j k x o
  dsimp only at p
  clear*-hi p
  omega
 have n:v4 i x b.T=0:=le_antisymm (not_lt.mp o) (FM ..)
 obtain⟨nm,t0,tr,_⟩:=b.u7I (l.sub (d 0)) x n
 change v4 i x (l.uhC (d 0))=0 at tr
 have s:=Finset.single_le_sum (f:=l.aXa w d x) (fun j _=>l.hUY w d x j) (Finset.mem_univ j)
 have u:=Finset.single_le_sum (f:=fun j=>v4 i x (l.L (w j))) (fun j _=>FM ..) (Finset.mem_univ j)
 have q:=FM i x b.B
 have a:=l.gyW (d j) x n
 unfold aXa at *
 have h:v4 i x r.l<=v4 i x jF:=by
  rw[(b.row _ (l.sub (d 0))).lh]
  exact agM i x aat (HE.Iu.bEL _)
 have C:l.uj4 x=0:=by
  unfold uj4
  apply if_neg
  intro m
  have z:=(Finset.mem_filter.mp m).1
  have v:=(Multiset.mem_toFinset.mp z)
  have D:=(mem_roots (aMI i g.tn)).mp v
  have A:=(aol i x g.tn).mpr D
  omega
 clear*-a u q s tr t0 lo h nm C;omega
lemma lsv(w:Fin 4->K)(h:∀j,w j∈l.V)
 {u:ℕ}(z:∀j,(l.L (w j)).natDegree=u)
 (c:Fin 4->K[X])(m:∀j,l.u2*l.X2 w j=l.u2*l.aLV w c j)
 (v:l.aLW w c≠0):
 16*g.t.natDegree+112*(l.uhC (h 0)).natDegree+24*r.l.natDegree+64*l.uor.card+192*u<=
 32*(l.aLW w c).natDegree+8*b.B.natDegree+
  (∑j:Fin 4,(8*(aoN (f:=f) (w j)).natDegree)):=by
 let R:K[X]->Finset F:=fun p=>(p.map i).roots.toFinset
 let G:Finset F:=((R g.t∪R r.l)∪R (l.uhC (h 0)))∪Finset.univ.biUnion fun j=>R (l.L (w j))
 have y:=Finset.sum_le_sum (s:=G) (fun x _=>l.meu w h c m v x)
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at y
 have D:=am7 i g.t G (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have C:=am7 i r.l G (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have n:l.uor⊆G:=(Finset.filter_subset _ _).trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have k:(∑ x∈G,l.uj4 x)=(l.uor.card:ℤ):=aLS.u0D l.uor G n
 have E:=am7 i (l.uhC (h 0)) G (Finset.subset_union_right.trans Finset.subset_union_left)
 have o (j:Fin 4)(_:j∈Finset.univ):∑x∈G,v4 i x (l.L (w j))=(u:ℤ):=by
  rw[am7,z]
  exact(Finset.subset_biUnion_of_mem (fun j=>R (l.L (w j))) (Finset.mem_univ j)).trans Finset.subset_union_right
 have a:=Finset.sum_congr (s₂:=Finset.univ) rfl o
 rw[Finset.sum_comm] at a
 simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a
 have d (j:Fin 4)(_:j∈Finset.univ):∑x∈G,l.aXa w h x j<=
   ((8*(aoN (f:=f) (w j)).natDegree:ℕ):ℤ):=by
  unfold aXa
  simp only[Finset.sum_add_distrib,<-Finset.mul_sum,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (ajY ..) (by decide)
 have e:=Finset.sum_le_sum d
 rw[Finset.sum_comm,<-Nat.cast_sum] at e
 have q:=ajY i (l.aLW w c) G
 have A:=ajY i b.B G
 omega
lemma iAC(w:Fin 4->K)(d:∀j,w j∈l.V)
 (c:Fin 4->K[X])(e:∀j,l.u2*l.X2 w j=l.u2*l.aLV w c j)
 (v:l.aLW w c≠0)(x:F):
 16*v4 i x g.t+144*v4 i x (l.uhC (d 0))+32*v4 i x r.l+128*l.uj4 x+48*(∑j,v4 i x (l.L (w j)))<=
 32*v4 i x (l.aLW w c)+16*v4 i x b.B+∑j,l.aXa w d x j:=by
 obtain⟨j,k,lo,hi⟩:=l.eiU w d c e v x
 dsimp only at hi lo
 by_cases o:0<v4 i x b.T
 ·have p:=l.izb w d j k x o
  dsimp only at p
  clear*-hi p
  omega
 have n:v4 i x b.T=0:=le_antisymm (not_lt.mp o) (FM ..)
 obtain⟨nm,t0,tr,_⟩:=b.u7I (l.sub (d 0)) x n
 change v4 i x (l.uhC (d 0))=0 at tr
 have s:=Finset.single_le_sum (f:=l.aXa w d x) (fun j _=>l.hUY w d x j) (Finset.mem_univ j)
 have u:=Finset.single_le_sum (f:=fun j=>v4 i x (l.L (w j))) (fun j _=>FM ..) (Finset.mem_univ j)
 have q:=FM i x b.B
 have a:=l.gyW (d j) x n
 unfold aXa at *
 have h:v4 i x r.l<=v4 i x jF:=by rw[(b.row _ (l.sub (d 0))).lh];exact agM i x aat (HE.Iu.bEL _)
 have A:l.uj4 x=0:=by
  unfold uj4;apply if_neg;intro m
  have z:=(Finset.mem_filter.mp m).1
  have y:=(aol i x g.tn).mpr ((mem_roots (aMI i g.tn)).mp (Multiset.mem_toFinset.mp z))
  omega
 clear*-a u q s tr t0 lo h nm A;omega
lemma iyC(w:Fin 4->K)(h:∀j,w j∈l.V)
 {u:ℕ}(z:∀j,(l.L (w j)).natDegree=u)
 (c:Fin 4->K[X])(m:∀j,l.u2*l.X2 w j=l.u2*l.aLV w c j)
 (v:l.aLW w c≠0):
 16*g.t.natDegree+144*(l.uhC (h 0)).natDegree+32*r.l.natDegree+128*l.uor.card+192*u<=
 32*(l.aLW w c).natDegree+16*b.B.natDegree+
  (∑j:Fin 4,(8*(aoN (f:=f) (w j)).natDegree)):=by
 let R:K[X]->Finset F:=fun p=>(p.map i).roots.toFinset
 let G:Finset F:=((R g.t∪R r.l)∪R (l.uhC (h 0)))∪Finset.univ.biUnion fun j=>R (l.L (w j))
 have y:=Finset.sum_le_sum (s:=G) (fun x _=>l.iAC w h c m v x)
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at y
 have D:=am7 i g.t G (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have C:=am7 i r.l G (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have n:l.uor⊆G:=(Finset.filter_subset _ _).trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have k:(∑ x∈G,l.uj4 x)=(l.uor.card:ℤ):=aLS.u0D l.uor G n
 have E:=am7 i (l.uhC (h 0)) G (Finset.subset_union_right.trans Finset.subset_union_left)
 have o (j:Fin 4)(_:j∈Finset.univ):∑x∈G,v4 i x (l.L (w j))=(u:ℤ):=by
  rw[am7,z]
  exact(Finset.subset_biUnion_of_mem (fun j=>R (l.L (w j))) (Finset.mem_univ j)).trans Finset.subset_union_right
 have a:=Finset.sum_congr (s₂:=Finset.univ) rfl o
 rw[Finset.sum_comm] at a
 simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a
 have d (j:Fin 4)(_:j∈Finset.univ):∑x∈G,l.aXa w h x j<=((8*(aoN (f:=f) (w j)).natDegree:ℕ):ℤ):=by
  unfold aXa
  simp only[Finset.sum_add_distrib,<-Finset.mul_sum,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (ajY ..) (by decide)
 have e:=Finset.sum_le_sum d
 rw[Finset.sum_comm,<-Nat.cast_sum] at e
 have q:=ajY i (l.aLW w c) G
 have A:=ajY i b.B G
 omega
end
section
open uzv
def ehs(z:K):=b.m z/l.L z
lemma eLv{z:K}(a:z∈l.V):l.L z*l.ehs z=b.m z:=by
 apply EuclideanDomain.mul_div_cancel' (l.ln a)
 apply utX i (l.ln a)
 intro x _
 have h:=l.cYV a x
 have v:=l.blp a x
 have c:=FM i x (f.b z)
 have d:=FM i x r.l
 omega
lemma hyt{z:K}(a:z∈l.V):l.ehs z≠0:=by
 exact right_ne_zero_of_mul (show l.L z*l.ehs z≠0 by rw[l.eLv a];exact b.mn (l.sub a))
lemma m00{z:K}(a:z∈l.V):4*(b.row z (l.sub a)).D.n3<=b.B.natDegree:=by
 let y:=b.row z (l.sub a)
 let T:=loc (DF.ueZ y.D)
 have j:T^4∣b.B:=by
  apply utX i (pow_ne_zero _ (Ox _))
  intro x _
  rw[Qg i x (show T≠0 from Ox _)]
  by_cases c:0<v4 i x T
  ·have d:0<v4 i x b.T:=by
    have f:=(b.uuz (l.sub a) x).1
    change v4 i x T<=_ at f
    rw[b.sp,Kh i x (mul_ne_zero aat g.tn) (p.fn g _ b.hy),Kh i x aat g.tn]
    have:=FM i x (p.FF b.y)
    have:=FM i x g.t
    omega
   have f:=(b.u9A (l.sub a) x d c).1
   have k:=b.uig z (l.sub a) x d
   change _+2*v4 i x T<=_ at k
   have e:v4 i x T=1:=(DF.ukH i x c).2
   omega
  have:=FM i x b.B
  omega
 have h:=natDegree_le_of_dvd j b.bn
 rw[natDegree_pow,show T.natDegree=y.D.n3 from DF.urk] at h
 exact h
lemma jaW{z:K}(d:z∈l.V):
  2*((l.ehs z).natDegree+(l.L z).natDegree)<=b.κ+r.l.natDegree+(b.row z (l.sub d)).E.natDegree:=by
 have e:=congrArg natDegree (l.eLv d)
 rw[natDegree_mul (l.ln d) (l.hyt d),Nat.add_comm] at e
 rw[e]
 let a:=b.row z (l.sub d)
 rw[b.me (l.sub d)]
 change 2*a.m.natDegree<=b.κ+r.l.natDegree+a.E.natDegree
 have f:=a.w.buD
 rw[<-a.lh] at f
 have me:=congrArg natDegree a.c.m2
 rw[natDegree_pow,natDegree_mul a.w.m0 a.w.en] at me
 rw[ah5.m,natDegree_mul a.w.γn a.c.nn,natDegree_C,zero_add]
 have g:ub2.cost a.D+r.l.natDegree=b.κ:=b.sameκ z (l.sub d)
 unfold ah5.E;omega
include l in
lemma hRu(j:Fin 2):g.t∣(g.h j+p.B j)^2:=by
 have b (z:K):g.t∣(p.dd g z)^2:=by
  apply utX i g.tn
  intro x n
  have d:p.dd g z≠0:=by intro e;apply n;rw[e,zero_pow (by decide:2≠0)]
  rw[Qg i x d]
  have:=gN2 g p i x z d
  omega
 have f:0<q:=by have:=l.qual;omega
 have a:=b 0
 rw[de,zero_pow f.ne',map_zero,zero_mul,add_zero] at a
 fin_cases j
 ·exact a
 have c:=b 1
 rw[de,one_pow,map_one,one_mul,add_pow_char _ _ 2] at c
 exact(dvd_add_right a).mp c
private lemma dtO(x:F)(P Q:K[X]){n:ℤ}
    (a:GF i x P n)(b:GF i x Q n):
    GF i x (EuclideanDomain.gcd P Q) n:=by
 rw[EuclideanDomain.gcd_eq_gcd_ab]
 exact((a.mul (PY i x _)).weaken (by omega)).add
    ((b.mul (PY i x _)).weaken (by omega))
private lemma nuh(P:K[X])(hn:P≠0)(x:F):v4 i x (DF.akY P)%2=0:=by
 have n:=ah5.cEn hn
 obtain⟨H,e⟩:=(uiP _).mp (DF.cpm P)
 have hn:H≠0:=by intro t;rw[e,t,sq,zero_mul] at n;contradiction
 rw[e,Qg i x hn];omega
lemma eLo{z:K}(j:z∈l.V):
 ∃R:K[X],R≠0/\∀w∈l.V,∀x:F,v4 i x R<=v4 i x r.l /\
   (0<v4 i x R↔0<v4 i x r.l/\v4 i x (f.a w)<=v4 i x (f.b w)%2):=by
 let Q:=denominator (f.b z)
 let B:=DF.akY (f.b z)
 have o:B≠0:=ah5.cEn (b.row _ (l.sub j)).aDh
 have k:B*Q=f.b z:=EuclideanDomain.mul_div_cancel' o (ah5.eKl _)
 have D:Q≠0:=right_ne_zero_of_mul (show B*Q≠0 by rw[k];exact(b.row _ (l.sub j)).aDh)
 let G:=EuclideanDomain.gcd (f.a z) Q
 obtain⟨A,eq⟩:G∣f.a z:=EuclideanDomain.gcd_dvd_left ..
 have m:G*A≠0:=by rw[<-eq];exact f.an _ (b.sub (l.sub j))
 have s:=left_ne_zero_of_mul m
 have an:=right_ne_zero_of_mul m
 let d:=EuclideanDomain.gcd r.l A
 obtain⟨R,hr⟩:d∣r.l:=EuclideanDomain.gcd_dvd_left ..
 have C:d*R≠0:=by rw[<-hr];exact ah5.low
 have E:=right_ne_zero_of_mul C
 have q:=left_ne_zero_of_mul C
 refine⟨R,E,?_⟩
 intro w v x
 have h:=congrArg (v4 i x) hr
 rw[Kh i x q E] at h
 have c:=FM i x d
 refine⟨by omega,?_⟩
 by_cases S:0<v4 i x r.l
 case neg=>omega
 have e:v4 i x r.l<=v4 i x jF:=by
  rw[(b.row _ (l.sub j)).lh]
  exact agM i x aat (HE.Iu.bEL _)
 have n:=ar3 i x
 have u:0<v4 i x b.T:=by
  rw[b.sp,Kh i x (mul_ne_zero aat g.tn) (p.fn g _ b.hy),Kh i x aat g.tn]
  have:=FM i x g.t
  have:=FM i x (p.FF b.y)
  omega
 rw[b.sameA _ (l.sub v) _ (l.sub j) x u,(b.abl _ (l.sub v) _ (l.sub j) x u).1]
 have U:=agM i x an (show d∣A from EuclideanDomain.gcd_dvd_right ..)
 have L:=dtO (i:=i) x r.l A ((a4 i x _).weaken (min_le_left _ (v4 i x A))) ((a4 i x _).weaken (min_le_right _ _)) q
 change _<=v4 i x d at L
 have M:=Kh i x s an
 rw[<-eq] at M
 have N:=Kh i x o D
 rw[k] at N
 have J:v4 i x Q<=1:=aLS.dsJ i x (f.b z) (b.row _ (l.sub j)).aDh
 have O:v4 i x B%2=0:=nuh (i:=i) (f.b z) (b.row _ (l.sub j)).aDh x
 have P:=agM i x D (show G∣Q from EuclideanDomain.gcd_dvd_right ..)
 have H:=dtO x (f.a z) Q ((a4 i x _).weaken (min_le_left _ (v4 i x Q))) ((a4 i x _).weaken (min_le_right _ _)) s
 change _<=v4 i x G at H
 have:=FM i x A
 have:=FM i x Q
 omega
lemma iMv{R:K[X]}(J:R≠0)
 (p:∀w∈l.V,∀x:F,v4 i x R<=v4 i x r.l /\
   (0<v4 i x R↔0<v4 i x r.l/\v4 i x (f.a w)<=v4 i x (f.b w)%2)):
 R∣l.u0/\R∣l.u1/\R∣l.u2:=by
 have A (z:K)(hz:z∈l.V):R∣l.u0+l.u1*Mt q z+l.u2*(Mt q z)^2:=by
  apply utX i J
  intro x E
  by_cases s:0<v4 i x R
  case neg=>exact le_trans (not_lt.mp s) (FM ..)
  obtain⟨ll,aa⟩:=(p z hz x).2.mp s
  have ln:v4 i x r.l<=v4 i x jF:=by
   rw[(b.row _ (l.sub hz)).lh]
   exact agM i x aat (HE.Iu.bEL _)
  have M:=(p z hz x).1
  have n:=ar3 i x
  obtain⟨D,eq⟩:=l.second z hz
  let k:=v4 i x R+2*v4 i x (l.L z)
  have m:=l.blp hz x
  have a:=l.L60 hz x
  have N:=FM i x (f.b z)
  have H:GF i x (b.m z) k:=(a4 i x _).weaken (by unfold k;omega)
  have G:=(l.dDj hz D eq x (by omega)).weaken (show k<=_ by unfold k;omega)
  let u:=l.u0+l.u1*Mt q z+l.u2*(Mt q z)^2
  have o:GF i x (u*l.L z^2) k:=by
   rw[show u*l.L z^2=g.t^2*D-(g.t*g.h 0+g.t*g.h 1*C (z^q))*b.m z by
    unfold u Mt;linear_combination eq]
   rw[sub_eq_add_neg,CharTwo.neg_eq]
   exact(((PY i x _).mul G).weaken (by omega)).add (((PY i x _).mul H).weaken (by omega))
  have v:=o (mul_ne_zero E (pow_ne_zero 2 (l.ln hz)))
  rw[Kh i x E (pow_ne_zero 2 (l.ln hz)),Qg i x (l.ln hz)] at v
  unfold k at v
  omega
 obtain⟨w⟩:=Function.Embedding.nonempty_of_card_le
  (show Fintype.card (Fin 3)<=Fintype.card ↥l.V by simp;have:=l.size;omega)
 let c (j:Fin 3):=Mt q (w j).val
 have e (j k:Fin 3)(h:j≠k):IsUnit (c j-c k):=uoh l.qual ((Subtype.val_injective.comp w.injective).ne h)
 have d (j k:Fin 3)(h:j≠k):R∣l.u1+l.u2*(c j+c k):=by
  apply(e j k h).dvd_mul_left.mp
  rw[show (c j-c k)*(l.u1+l.u2*(c j+c k))=(l.u0+l.u1*c j+l.u2*c j^2)-(l.u0+l.u1*c k+l.u2*c k^2) by ring]
  exact dvd_sub (A _ (w j).prop) (A _ (w k).prop)
 have y:R∣l.u2:=by
  apply(e 1 2 (by decide)).dvd_mul_left.mp
  rw[show (c 1-c 2)*l.u2=(l.u1+l.u2*(c 0+c 1))-(l.u1+l.u2*(c 0+c 2)) by ring]
  exact dvd_sub (d 0 1 (by decide)) (d 0 2 (by decide))
 have B:R∣l.u1:=(dvd_add_left (dvd_mul_of_dvd_left y _)).mp (d 0 1 (by decide))
 exact⟨(dvd_add_left (dvd_mul_of_dvd_left B _)).mp ((dvd_add_left (dvd_mul_of_dvd_left y _)).mp (A _ (w 0).prop)),B,y⟩
lemma iMf{z:K}(j:z∈l.V):
 ∃I₀:K[X],I₀≠0 /\ ∀w∈l.V,∀x:F,v4 i x I₀<=1 /\
   (0<v4 i x I₀↔0<v4 i x g.t/\3<=v4 i x (f.a w)/\v4 i x (f.a w)%2=1):=by
 let A:=f.a z
 let B:=DF.akY A
 let R:=denominator A
 let c:=EuclideanDomain.gcd B R
 let I₀:=EuclideanDomain.gcd g.t c
 have an:A≠0:=f.an z (b.sub (l.sub j))
 have e:B≠0:=ah5.cEn an
 have d:B*R=A:=EuclideanDomain.mul_div_cancel' e (ah5.eKl A)
 have q:R≠0:=right_ne_zero_of_mul (show B*R≠0 by rw[d];exact an)
 have n:I₀∣g.t:=EuclideanDomain.gcd_dvd_left _ _
 have m:I₀∣c:=EuclideanDomain.gcd_dvd_right _ _
 have r:I₀∣B:=m.trans (EuclideanDomain.gcd_dvd_left _ _)
 have s:I₀∣R:=m.trans (EuclideanDomain.gcd_dvd_right _ _)
 have o:=ne_zero_of_dvd_ne_zero g.tn n
 refine⟨I₀,o,?_⟩
 intro w C x
 have J:=agM i x g.tn n
 have H:=agM i x e r
 have D:=agM i x q s
 have k:v4 i x R<=1:=aLS.dsJ i x A an
 refine⟨D.trans k,?_⟩
 by_cases h:0<v4 i x g.t
 case neg=>omega
 have u:0<v4 i x b.T:=by
  rw[b.sp,Kh i x (mul_ne_zero aat g.tn) (p.fn g _ b.hy),Kh i x aat g.tn]
  have:=FM i x jF
  have:=FM i x (p.FF b.y)
  omega
 rw[b.sameA _ (l.sub C) _ (l.sub j) x u]
 have E:v4 i x B%2=0:=(l.cpA j x).2
 have v:=Kh i x e q
 rw[d] at v
 change 0<v4 i x I₀↔0<v4 i x g.t/\3<=v4 i x A/\v4 i x A%2=1
 constructor
 ·omega
 intro a
 have G:=FM i x R
 exact dtO x g.t c ((a4 i x _).weaken h)
  (dtO x B R ((a4 i x _).weaken (by omega)) ((a4 i x _).weaken (by omega))) o
private lemma nUM(u a c n e d f z:ℤ)
    (y:0<=u)(m:a<=c+1)(s:c%2=0)(p:0<=c)
    (o:4*u<=a+e)(x:2*u<=e)(v:e<=2*n)
    (base:e/2<=d)(b:e%4=3\/0<z->(e+1)/2<=d)
    (t:0<=f)(g:3<=a->a%2=1->1<=f\/(e+1)/2<=d\/min (2*u) n<=d)
    (A:0<=z)(zero:0<z->z=1/\1<=u/\2*u<e):
    let r:=max (u+z) (2*u-c/2-f)
    r<=2*u/\r<=n/\r<=d:=by
 intro r
 have w:u+z<=2*u/\u+z<=n/\u+z<=d:=by
  by_cases l:0<z
  ·have:=b (Or.inr l);omega
  omega
 have k:2*u-c/2-f<=d:=by
  by_cases h:3<=a
  ·by_cases j:a%2=1
   ·rcases g h j with q|q|q<;>omega
   omega
  by_cases h:e%4=3
  ·have:=b (Or.inl h);omega
  omega
 unfold r;omega
open uzv
set_option maxHeartbeats 4200000 in
lemma l6U{z:K}(k:z∈l.V){N E₀ W wa:K[X]}(zn:N≠0)
 {e:K[X]}(iz:e≠0)
 (U:∀w∈l.V,∀x:F,v4 i x e<=1 /\
   (0<v4 i x e↔0<v4 i x g.t/\3<=v4 i x (f.a w)/\v4 i x (f.a w)%2=1))
 (wc:∀w∈l.V,∀x:F,v4 i x N<=v4 i x r.l /\
   (0<v4 i x N↔0<v4 i x r.l/\v4 i x (f.a w)<=v4 i x (f.b w)%2))
 (z0:l.u0=N*E₀)(z1:l.u1=N*W)(z2:l.u2=N*wa){Emax:ℕ}
 (em:∀w∈l.V,∀hw:w∈l.V,(b.row w (l.sub hw)).E.natDegree<=Emax):
 ∃G A M:K[X],G*(e*A)=l.L z^2/\G*(N*M)=b.m z/\A≠0/\M≠0 /\
   A.natDegree+(b.row z (l.sub k)).D.n3+e.natDegree<=(l.L z).natDegree /\
   2*A.natDegree<=(aoN (f:=f) z).natDegree /\
   2*(M.natDegree+(l.L z).natDegree+(b.row z (l.sub k)).D.n3)<=b.κ+r.l.natDegree+(b.row z (l.sub k)).E.natDegree /\
   2*M.natDegree+2*(l.L z).natDegree+2*(b.row z (l.sub k)).D.n3+r.l.natDegree<=b.κ+(b.row z (l.sub k)).E.natDegree+2*e.natDegree /\
   ((∀w∈l.V,(b.κ-r.l.natDegree)+Emax+1+3000+(aoN (f:=f) w).natDegree<2*((denominator (f.a w)).natDegree+(l.L w).natDegree))->2*M.natDegree+4*(b.row z (l.sub k)).D.n3<=b.κ+b.B.natDegree) /\
   ∀c:K[X],l.u2*(C (z^q)^4*l.L z^2)=l.u2*(c*l.L z^2) ->
     cxU g.t (g.h 0) (g.h 1) (E₀*e) (W*e) (wa*e) (uzv.row M (C (z^q)) A c):=by
 obtain⟨D,eq⟩:=l.second z k
 have ld:e∣l.L z^2:=by
  apply utX i iz
  intro x _
  rw[Qg i x (l.ln k)]
  obtain⟨lim,pos⟩:=U z k x
  have ua:=l.bNm k x
  dsimp only at ua
  have ne:=FM i x (b.row z (l.sub k)).E
  have nn:=FM i x (l.L z)
  by_cases h:0<v4 i x e
  ·have:=pos.mp h;omega
  omega
 obtain⟨J,eJ⟩:=ld
 have jn:J≠0:=right_ne_zero_of_mul (show e*J≠0 by rw[<-eJ];exact pow_ne_zero _ (l.ln k))
 have wb (x:F):2*v4 i x (l.L z)=v4 i x e+v4 i x J:=by
  have t:=congrArg (v4 i x) eJ
  rw[Qg i x (l.ln k),Kh i x iz jn] at t
  exact t
 let G:=EuclideanDomain.gcd J (EuclideanDomain.gcd (b.m z) D)
 have ga:G∣J:=EuclideanDomain.gcd_dvd_left _ _
 have gm:G∣b.m z:=(EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_left _ _)
 have gd:G∣D:=(EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_right _ _)
 have gn:=ne_zero_of_dvd_ne_zero (b.mn (l.sub k)) gm
 obtain⟨A,ja⟩:=ga
 obtain⟨M,eM⟩:=gm
 obtain⟨R,eR⟩:=gd
 have eA:l.L z^2=G*(e*A):=by rw[eJ,ja];ring
 have an:A≠0:=right_ne_zero_of_mul (show G*A≠0 by rw[<-ja];exact jn)
 have mn:=right_ne_zero_of_mul (show G*M≠0 by rw[<-eM];exact b.mn (l.sub k))
 let T:=l.uhC k
 let E:=(b.row z (l.sub k)).E
 let O:=aoN (f:=f) z
 have v (x:F):
    v4 i x (l.L z)+v4 i x T<=v4 i x G /\
    4*v4 i x (l.L z)<=2*v4 i x G+v4 i x O+2*v4 i x e:=by
  obtain⟨ac,ev⟩:=l.cpA k x
  have ve:3*v4 i x T<=v4 i x E:=(b.uuz (l.sub k) x).2
  have vt:0<v4 i x T->v4 i x jF=1/\v4 i x T=1:=fun hv=>DF.ukH i x hv
  have vn:=FM i x T
  have vs:v4 i x T<=1:=by by_cases h:0<v4 i x T;exact(vt h).2.le;omega
  have nn:v4 i x E<=2*v4 i x (b.m z):=by
   have mv:=l.blp k x
   have:=FM i x (f.b z)
   have:=FM i x r.l
   unfold E;omega
  let u:=v4 i x (l.L z)
  let w:=max (u+v4 i x T) (2*u-v4 i x O/2-v4 i x e)
  have un:=FM i x (l.L z)
  have cn:0<=v4 i x e:=FM ..
  have we (ht:0<v4 i x T):v4 i x T=1/\1<=u/\2*u<v4 i x E:=by
   obtain⟨da,db⟩:=b.u0B (l.sub k) (l.sub k)
   have wl:T∣l.L z:=l.div71 z k T (by
    rw[b.ua (l.sub k)]
    exact dvd_add da (dvd_mul_of_dvd_right db _)) db
   have ul:=agM i x (l.ln k) wl
   have h:=(b.row z (l.sub k)).w.fk8 i x
   rw[<-(b.row z (l.sub k)).a] at h
   change v4 i x (f.a z)-v4 i x (f.a z)%2+3*v4 i x T<=v4 i x E at h
   have lu:=l.L60 k x
   change 4*u<=v4 i x (f.a z)+v4 i x E at lu
   have:=vt ht
   unfold u;unfold u at lu;omega
  have H (d:ℤ)(lo:v4 i x E/2<=d)
     (hi:v4 i x E%4=3\/0<v4 i x T->(v4 i x E+1)/2<=d)
     (common:3<=v4 i x (f.a z)->v4 i x (f.a z)%2=1->1<=v4 i x e\/(v4 i x E+1)/2<=d\/min (2*u) (v4 i x (b.m z))<=d):
     w<=2*u/\w<=v4 i x (b.m z)/\w<=d:=
   nUM u _ _ _ _ d (v4 i x e) _ un ac ev (FM ..) (l.L60 k x) (l.cYV k x) nn lo hi cn common vn we
  have ub:=H (v4 i x E) (by omega) (by omega) (by intro h _;right;left;omega)
  have hD:GF i x D w:=by
   intro dn
   obtain⟨q0,q1⟩:=l.fvC k D eq x
   apply(H (v4 i x D) (q0 dn) ?_ ?_).2.2
   ·intro h
    exact q1 (h.imp_right (fun t=>(vt t).1.symm.le)) dn
   intro he wo
   by_cases ht:0<v4 i x g.t
   ·by_cases wi:1<=v4 i x jF
    ·exact .inr (.inl (q1 (.inr wi) dn))
    left
    exact(U z k x).2.mpr ⟨ht,he,wo⟩
   right;right
   let j:=min (2*u) (v4 i x (b.m z))
   have us:GF i x (l.L z^2) j:=by intro _;rw[Qg i x (l.ln k)];unfold j u;omega
   have mv:GF i x (b.m z) j:=fun _=>min_le_right _ _
   have o (P Q:K[X])(h:GF i x Q j):GF i x (P*Q) j:=((PY _ _ P).mul h).weaken (by omega)
   have lim:GF i x (g.t^2*D) j:=by
    rw[<-eq]
    exact((((o _ _ us).add (o _ _ (o _ _ us))).add (o _ _ (o _ _ us))).add
      (o _ _ mv)).add (o _ _ (o _ _ mv))
   have q:=lim (mul_ne_zero (pow_ne_zero _ g.tn) dn)
   rw[Kh i x (pow_ne_zero _ g.tn) dn,Qg i x g.tn] at q
   change j<=_
   omega
  have sq:GF i x J w:=by
   intro _
   have wr:=wb x
   obtain⟨lim,pos⟩:=U z k x
   have hi:=ub.1
   by_cases h:0<v4 i x e
   case neg=>unfold u at hi;omega
   have pa:=(pos.mp h).2.1
   have uv:=l.bNm k x
   dsimp only at uv
   have ci:=FM i x O
   have ee:=FM i x E
   change v4 i x (f.a z)+v4 i x E<=4*u+1 at uv
   unfold u at *
   unfold w u
   by_cases t:0<v4 i x T<;>omega
  have gw:w<=v4 i x G:=dtO x _ _ sq (dtO x _ _ (fun _=>ub.2.1) hD) gn
  unfold w u at gw
  omega
 let n:=((l.L z).map i).roots.toFinset∪(T.map i).roots.toFinset
 have p0:=Finset.sum_le_sum (s:=n) (fun x _=>(v x).1)
 have p1:=Finset.sum_le_sum (s:=n) (fun x _=>(v x).2)
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at p1 p0
 have ll:=am7 i (l.L z) n Finset.subset_union_left
 have tt:=am7 i T n Finset.subset_union_right
 have cc:=ajY i O n
 have ee:=ajY i E n
 have wk:=ajY i e n
 have gg:=ajY i G n
 have ca:=congrArg natDegree eA
 rw[natDegree_pow,natDegree_mul gn (mul_ne_zero iz an),natDegree_mul iz an] at ca
 have cm:=congrArg natDegree eM
 rw[natDegree_mul gn mn,<-l.eLv k,natDegree_mul (l.ln k) (l.hyt k)] at cm
 have d:=l.jaW k
 have td:T.natDegree=(b.row z (l.sub k)).D.n3:=DF.urk
 have wd (x:F):v4 i x r.l<=v4 i x jF:=by
  rw[(b.row _ (l.sub k)).lh]
  exact agM i x aat (HE.Iu.bEL _)
 have wf (x:F)(pos:0<v4 i x N):v4 i x G+v4 i x N<=v4 i x (b.m z)/\GF i x D (v4 i x G+v4 i x N):=by
  obtain⟨ll,aa⟩:=(wc z k x).2.mp pos
  have h0:=(wc z k x).1
  have h1:=wd x
  have h2:=ar3 i x
  have mv:=l.blp k x
  have lu:=l.L60 k x
  have nb:=FM i x (f.b z)
  have wn:=agM i x (pow_ne_zero 2 (l.ln k)) (show G∣l.L z^2 from ⟨e*A,eA⟩)
  rw[Qg i x (l.ln k)] at wn
  exact⟨by omega,(l.dDj k D eq x (by omega)).weaken (by omega)⟩
 have mz:N∣M:=by
  apply utX i zn
  intro x _
  by_cases pos:0<v4 i x N
  ·have h:=(wf x pos).1
   rw[eM,Kh i x gn mn] at h
   omega
  exact(not_lt.mp pos).trans (FM ..)
 have rz:N∣R:=by
  apply utX i zn
  intro x nr
  by_cases pos:0<v4 i x N
  ·have h:=(wf x pos).2 (show D≠0 by rw[eR];exact mul_ne_zero gn nr)
   rw[eR,Kh i x gn nr] at h
   omega
  exact(not_lt.mp pos).trans (FM ..)
 obtain⟨M₀,mz⟩:=mz
 obtain⟨R₀,rz⟩:=rz
 have wh:=right_ne_zero_of_mul (show N*M₀≠0 by rw[<-mz];exact mn)
 have dm:=congrArg natDegree mz
 rw[natDegree_mul zn wh] at dm
 refine⟨G,A,M₀,eA.symm,by rw[<-mz,<-eM],an,wh,by omega,?_,by omega,?_,?_,?_⟩
 ·change _<=O.natDegree
  omega
 ·have H (x:F):2*v4 i x (l.L z)+2*v4 i x r.l+2*v4 i x T<=2*v4 i x G+2*v4 i x N+2*v4 i x e:=by
   have h:=(v x).1
   have nz:=FM i x N
   have nB:=FM i x b.B
   have ni:=FM i x e
   by_cases lo:0<v4 i x r.l
   case neg=>omega
   have ll:=wd x
   have nl:=ar3 i x
   have t0:v4 i x T=0:=by
    by_contra tt
    have nv:=FM i x T
    have lim:=DF.bxM i x (show 0<v4 i x T by omega)
    rw[<-(b.row _ (l.sub k)).lh] at lim
    omega
   by_cases wq:0<v4 i x e \/ 0<v4 i x N
   ·omega
   have lv:=l.L60 k x
   have aa:=l.bNm k x;dsimp only at aa
   have el:=l.cYV k x
   have mv:=l.blp k x
   have zc:=(wc z k x).2
   have nb:=FM i x (f.b z)
   have na:=FM i x (f.a z)
   have un:=FM i x (l.L z)
   have jd:=wb x
   let j:=v4 i x (l.L z)+1
   have us:GF i x J j:=by intro _;unfold j;omega
   have mm:GF i x (b.m z) j:=(a4 i x _).weaken (by unfold j;omega)
   have dd:GF i x D j:=(l.dDj k D eq x (by omega)).weaken (by unfold j;omega)
   have gj:j<=v4 i x G:=dtO x _ _ us (dtO x _ _ mm dd) gn
   unfold j at gj
   omega
  let S:=((l.L z).map i).roots.toFinset∪(r.l.map i).roots.toFinset∪(T.map i).roots.toFinset
  have eg:=Finset.sum_le_sum (s:=S) fun x _=>H x
  simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at eg
  rw[am7 i (l.L z) S (Finset.subset_union_left.trans Finset.subset_union_left),
     am7 i r.l S (Finset.subset_union_right.trans Finset.subset_union_left),
     am7 i T S Finset.subset_union_right] at eg
  have v1:=ajY i G S
  have v2:=ajY i b.B S
  have v3:=ajY i N S
  have wp:=ajY i e S
  clear*-eg v1 v2 v3 wp d cm dm td
  omega
 ·intro wj
  have H (x:F):v4 i x E+v4 i x r.l+4*v4 i x T<=2*v4 i x G+2*v4 i x N+v4 i x b.B:=by
   let j:=(v4 i x E+v4 i x r.l+4*v4 i x T-2*v4 i x N-v4 i x b.B+1)/2
   have ub:v4 i x E<=4*v4 i x (l.L z)+v4 i x b.B+v4 i x r.l:=l.lsp em wj k x
   have nn:=FM i x b.B
   have nl:=FM i x r.l
   have nb:=FM i x (f.b z)
   have nt:=FM i x T
   have nz:=FM i x N
   have mv:2*v4 i x (b.m z)=v4 i x (f.b z)+v4 i x r.l+v4 i x E:=l.blp k x
   have wg:j<=2*v4 i x (l.L z)/\j<=v4 i x (b.m z)/\GF i x D j:=by
    have h0:=wd x
    have h1:=ar3 i x
    have tv:=b.uuz (l.sub k) x
    change v4 i x T<=_/\_ at tv
    by_cases pos:0<v4 i x jF
    ·have ht:0<v4 i x b.T:=by
      rw[b.sp,Kh i x (mul_ne_zero aat g.tn) (p.fn g _ b.hy),Kh i x aat g.tn]
      have:=FM i x g.t
      have:=FM i x (p.FF b.y)
      omega
     have p0:=b.uig z (l.sub k) x ht
     change _+2*v4 i x T<=_ at p0
     have oa:=l.bNm k x
     dsimp only at oa
     have na:=FM i x (f.a z)
     have dv:=l.dDj k D eq x pos
     have ws:=FM i x r.l
     have tr:0<v4 i x T->v4 i x T=1/\v4 i x r.l=0/\1<=v4 i x (f.a z)/\2<=v4 i x (f.b z):=by
      intro y
      have ha:=((b.row _ (l.sub k)).w.u9E i x y).1
      rw[<-(b.row _ (l.sub k)).a] at ha
      have ll:=DF.bxM i x y
      rw[<-(b.row _ (l.sub k)).lh] at ll
      exact⟨(DF.ukH i x y).2,ll,ha,(b.u9A (l.sub k) x ht y).1⟩
     have zc:=(wc z k x).2
     change v4 i x (f.a z)+v4 i x E<=_ at oa
     have e1:j<=2*v4 i x (l.L z)/\j<=v4 i x (b.m z)/\j<=(v4 i x E+v4 i x r.l+1)/2:=by
      unfold j
      by_cases y:0<v4 i x T
      ·obtain⟨_,_,_,_⟩:=tr y;omega
      by_cases z0:0<v4 i x N<;>omega
     exact⟨e1.1,e1.2.1,dv.weaken e1.2.2⟩
    have us:GF i x (l.L z^2) j:=by intro _;rw[Qg i x (l.ln k)];unfold j;omega
    have mm:GF i x (b.m z) j:=by intro _;unfold j;omega
    refine⟨by unfold j;omega,mm (b.mn (l.sub k)),?_⟩
    intro dn
    by_cases ht:0<v4 i x b.T
    ·have h:=b.bv z (l.sub k) x ht
     have lo:v4 i x E/2<=v4 i x D:=(l.fvC k D eq x).1 dn
     unfold j;omega
    have t0:=(b.u7I (l.sub k) x (le_antisymm (not_lt.mp ht) (FM ..))).2.1
    have o (P Q:K[X])(h:GF i x Q j):GF i x (P*Q) j:=((PY _ _ P).mul h).weaken (by omega)
    have lim:GF i x (g.t^2*D) j:=by
     rw[<-eq]
     exact((((o _ _ us).add (o _ _ (o _ _ us))).add (o _ _ (o _ _ us))).add
       (o _ _ mm)).add (o _ _ (o _ _ mm))
    have q:=lim (mul_ne_zero (pow_ne_zero _ g.tn) dn)
    rw[Kh i x (pow_ne_zero _ g.tn) dn,Qg i x g.tn] at q
    change j<=_
    omega
   have us:GF i x J j:=by
    intro _
    have xj:=wb x
    have hg:=wg.1
    by_cases h:0<v4 i x e
    case neg=>omega
    obtain⟨lim,pos⟩:=U z k x
    have a3:=(pos.mp h).2.1
    have uv:=l.bNm k x
    dsimp only at uv
    change v4 i x (f.a z)+v4 i x E<=_ at uv
    have nv:=ar3 i x
    have ll:=wd x
    by_cases tr:0<v4 i x T
    ·have ht:0<v4 i x b.T:=by
      rw[b.sp,Kh i x (mul_ne_zero aat g.tn) (p.fn g _ b.hy),Kh i x aat g.tn]
      have:=(pos.mp h).1
      have:=FM i x (p.FF b.y)
      have h0:=FM i x jF
      omega
     have pp:=b.uig z (l.sub k) x ht
     change _+2*v4 i x T<=_ at pp
     have bv:=(b.u9A (l.sub k) x ht tr).1
     have th:v4 i x T=1:=(DF.ukH i x tr).2
     have v0:=DF.bxM i x tr
     rw[<-(b.row _ (l.sub k)).lh] at v0
     unfold j;omega
    by_cases tn:0<v4 i x jF
    ·have ht:0<v4 i x b.T:=by
      rw[b.sp,Kh i x (mul_ne_zero aat g.tn) (p.fn g _ b.hy),Kh i x aat g.tn]
      have h0:=FM i x g.t
      have:=FM i x (p.FF b.y)
      omega
     have pp:=b.uig z (l.sub k) x ht
     change _+2*v4 i x T<=_ at pp
     unfold j;omega
    unfold j;omega
   have mm:GF i x (b.m z) j:=fun _=>wg.2.1
   have dm:=wg.2.2
   have gj:j<=v4 i x G:=dtO x _ _ us (dtO x _ _ mm dm) gn
   unfold j at gj
   omega
  let S:=((E.map i).roots.toFinset∪(r.l.map i).roots.toFinset)∪(T.map i).roots.toFinset
  have eg:=Finset.sum_le_sum (s:=S) fun x _=>H x
  simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at eg
  rw[am7 i E S (Finset.subset_union_left.trans Finset.subset_union_left),
     am7 i r.l S (Finset.subset_union_right.trans Finset.subset_union_left),
     am7 i T S Finset.subset_union_right] at eg
  have v1:=ajY i G S
  have v2:=ajY i b.B S
  have v3:=ajY i N S
  clear*-eg v1 v2 v3 d cm dm td
  unfold E at eg;omega
 intro c wm
 rw[wm,eA,eM,eR,mz,rz,z0,z1,z2] at eq
 refine⟨R₀,?_⟩
 apply mul_left_cancel₀ (mul_ne_zero gn zn)
 change G*N*(g.t*g.h 0*M₀+g.t*g.h 1*(C (z^q)*M₀)+(E₀*e)*A+(W*e)*(C (z^q)^2*A)+(wa*e)*(c*A))=_
 linear_combination eq
lemma aCV{k L v e B u f t c d:ℕ}
 (o:4*v<=B)(l:u+v<=f)
 (g:4*c+2097156+B<=2*(t+L)+4*k)
 (j:4*d+2097156+B<=2*(t+L)+4*k)
 (cap:2*u+4*v+L<=k+e)
 (done:6*k+L+e+4*u+176<2097156+8*v/\10*u+2*L+4*k+176<2097156):
 let b:=(k+L+e)/2-f-v
 let m:=if 2097156+B+8*v<=6*k+4*L+2*e+2*u+300 then min (min b ((k+B-4*v)/2)) ((k+e-2*u-4*v-L)/2) else b
 m+3*u+max m u+2*max c d+88<t:=by
 intro b m
 have n:4*max c d+2097156+B<=2*(t+L)+4*k:=by omega
 by_cases a:m<=u
 ·rw[max_eq_right a]
  clear*-a n done;omega
 rw[max_eq_left (le_of_not_ge a)]
 unfold m
 split
 ·have r:=done.1
  clear*-r o cap n
  omega
 rename_i h
 have p:u<=b:=by unfold m at a;split at a<;>omega
 unfold b at *
 omega
open uzv
lemma mjT(w:Fin 4->K)(O:∀j,w j∈l.V)
 (ww:∀j k,(l.L (w j)).natDegree=(l.L (w k)).natDegree)
 (c:Fin 4->K[X])(cd:∀j,(c j).natDegree=0)
 (wq:∀j,l.u2*l.X2 w j=l.u2*l.aLV w c j)
 {z:K}(J:z∈l.V)
 (em:∀j∈l.V,∀h:j∈l.V,(b.row j (l.sub h)).E.natDegree<=(b.row z (l.sub J)).E.natDegree)
 {n:K}(o:n∈l.V)
 (cm:∀y∈l.V,(aoN (f:=f) y).natDegree<=(aoN (f:=f) n).natDegree)
 (wi:¬12*b.κ+2*r.l.natDegree+4*(b.row z (l.sub J)).E.natDegree+8*(aoN (f:=f) n).natDegree<=4194310+28*(b.row z (l.sub J)).D.n3+16*l.uor.card)
 (wn:¬12*b.κ+4*(b.row z (l.sub J)).E.natDegree+2*b.B.natDegree+8*(aoN (f:=f) n).natDegree<=4194310+36*(b.row z (l.sub J)).D.n3+32*l.uor.card):
 l.aLW w c=0:=by
 let y:=b.row z (l.sub J)
 let G:=(l.L z).natDegree
 obtain⟨ZZ,zn,low⟩:=l.eLo J
 obtain⟨⟨E₀,z0⟩,⟨E₁,z1⟩,⟨E₂,z2⟩⟩:=l.iMv zn low
 obtain⟨I₀,iz,site⟩:=l.iMf J
 choose Q N R qn qr nn rn ad kO md low80 stronger roweq using fun v (h:v∈l.V)=>l.l6U h zn iz site low z0 z1 z2 (Emax:=y.E.natDegree) em
 let u:=min (G-y.D.n3-I₀.natDegree) ((aoN (f:=f) n).natDegree/2)
 have uc:G<=64105:=l.ld _ J
 have s:u+y.D.n3+I₀.natDegree<=G:=by
  have h:=ad z J
  clear*-h
  unfold u G y
  omega
 have ut:u<=G:=by clear_value u;clear*-s;omega
 have W:(b.row n (l.sub o)).D.n3=y.D.n3:=by
  unfold y kA.n3
  rw[b.orders n (l.sub o) z (l.sub J)]
 let d:=b.row n (l.sub o)
 have S:904133*((b.κ:ℤ)-r.l.natDegree)+1155158*(r.l.natDegree:ℤ)+
    95867*((aoN (f:=f) n).natDegree:ℤ)<=288991000000+1107443*(y.D.n3:ℤ):=by
  have row:=d.tail63.2.2.2.2.1
  have wa:=(b.u6S (l.sub o)).1
  have st:ub2.cost d.D+r.l.natDegree=b.κ:=b.sameκ n (l.sub o)
  have ll:r.l.natDegree=d.D.n0+d.D.n1:=by rw[d.lh,ada,awS]
  have lo:=d.D.hWF_lo
  unfold ub2.cost at st
  norm_num[wY] at st lo
  change d.D.n3=y.D.n3 at W
  unfold aoN
  clear*-row wa st ll lo W
  unfold d at *
  omega
 let wg:=2097156+b.B.natDegree+8*y.D.n3<=6*b.κ+4*r.l.natDegree+2*y.E.natDegree+2*u+300
 let T:=(b.κ+r.l.natDegree+y.E.natDegree)/2-G-y.D.n3
 let m:=if wg then min (min T ((b.κ+b.B.natDegree-4*y.D.n3)/2)) ((b.κ+y.E.natDegree-2*u-4*y.D.n3-r.l.natDegree)/2) else T
 have ub:2*u<=(aoN (f:=f) n).natDegree:=by have h:=min_le_right (G-y.D.n3-I₀.natDegree) ((aoN (f:=f) n).natDegree/2);change u<=_ at h;clear_value u;clear*-h;omega
 have b4:4*y.D.n3<=b.B.natDegree:=l.m00 J
 have joint:=(b.bM1 z (l.sub J)).joint
 have wu:4194310+28*y.D.n3+16*l.uor.card<12*b.κ+2*r.l.natDegree+4*y.E.natDegree+8*(aoN (f:=f) n).natDegree:=lt_of_not_ge wi
 have wv:4194310+36*y.D.n3+32*l.uor.card<12*b.κ+4*y.E.natDegree+2*b.B.natDegree+8*(aoN (f:=f) n).natDegree:=lt_of_not_ge wn
 have wo (h:wg):∀w∈l.V,(b.κ-r.l.natDegree)+y.E.natDegree+1+3000+(aoN (f:=f) w).natDegree<2*((denominator (f.a w)).natDegree+(l.L w).natDegree):=by
  intro w O
  let t:=b.row w (l.sub O)
  have wp:t.D.n3=y.D.n3:=by
   unfold t y kA.n3
   rw[b.orders w (l.sub O) z (l.sub J)]
  have F:1000000*((b.κ:ℤ)-r.l.natDegree)+1155158*(r.l.natDegree:ℤ)-1107443*(t.D.n3:ℤ)-95867*((denominator (t.D.gj 2)).natDegree:ℤ)<288991000000:=by
   have row:=t.tail63.2.2.2.2.1
   have st:ub2.cost t.D+r.l.natDegree=b.κ:=b.sameκ w (l.sub O)
   have ll:r.l.natDegree=t.D.n0+t.D.n1:=by rw[t.lh,ada,awS]
   have lo:=t.D.hWF_lo
   unfold ub2.cost at st
   norm_num[wY] at st lo
   clear*-row st ll lo
   omega
  rw[wp,<-t.a] at F
  have le:=(l.common65 _ O _ J)
  have cc:=cm w O
  have rl:r.l.natDegree<=b.κ:=by have:=b.sameκ z (l.sub J);clear*-this;omega
  unfold wg at h
  have wb:((aoN (f:=f) n).natDegree:ℤ)+2097166+11*(y.D.n3:ℤ)<=7*(b.κ:ℤ)+r.l.natDegree:=by
   have he:=(b.dC0 (l.sub o)).1
   have hc:=(b.u6S (l.sub o)).1
   unfold aoN
   clear*-he hc W
   unfold y at *
   omega
  have hh:=jbK (B:=b.B.natDegree) (A:=u) (f:=l.uor.card) (u:=G) (e:=y.E.natDegree)
    S (by positivity) (by exact_mod_cast b4) (by positivity) (by clear_value u;clear*-ub;push_cast;omega) (by exact_mod_cast ut) joint (by exact_mod_cast h) (by exact_mod_cast wu) wb F
  unfold G at hh
  clear*-hh le cc rl;omega
 have done:6*b.κ+r.l.natDegree+y.E.natDegree+4*u+176<2097156+8*y.D.n3/\10*u+2*r.l.natDegree+4*b.κ+176<2097156:=by
  have we:870975*((b.κ:ℤ)-r.l.natDegree)+1068663*(r.l.natDegree:ℤ)+129025*((aoN (f:=f) n).natDegree:ℤ)<=280613000000+1070781*(y.D.n3:ℤ):=by
   have wa:=(b.u6S (l.sub o)).1
   have st:ub2.cost d.D+r.l.natDegree=b.κ:=b.sameκ n (l.sub o)
   have ll:r.l.natDegree=d.D.n0+d.D.n1:=by rw[d.lh,ada,awS]
   have lo:=d.D.hWF_lo
   unfold ub2.cost at st
   norm_num[wY] at st lo
   have row:=(show ¬ujH d.D from d.nop63)
   change d.D.n3=y.D.n3 at W
   unfold aoN
   by_contra h0
   apply row
   unfold ujH
   iterate 9 right
   left;right;right;left
   have ex:=Int.natCast_nonneg (Ef.HV d.D)
   clear*-wa st ll lo W h0 ex
   unfold d at *
   omega
  have wb:((aoN (f:=f) n).natDegree:ℤ)+2097166+11*(y.D.n3:ℤ)<=7*(b.κ:ℤ)+r.l.natDegree:=by
   have he:=(b.dC0 (l.sub o)).1
   have hc:=(b.u6S (l.sub o)).1
   unfold aoN
   clear*-he hc W
   unfold y at *
   omega
  have hh:=luq (A:=u) S (by positivity) (by positivity) (by exact_mod_cast ub) wb joint we
  exact_mod_cast hh
 have uq (v:K)(h:v∈l.V):(N v h).natDegree<=u:=by
  have W:(l.L v).natDegree=G:=l.common65 _ h _ J
  have e:(b.row v (l.sub h)).D.n3=y.D.n3:=by
   unfold y kA.n3
   rw[b.orders v (l.sub h) z (l.sub J)]
  have c1:=cm v h
  have e1:=(em v h h)
  have c2:=kO v h
  have d:=ad v h
  rw[e] at d
  clear*-W c1 c2 d;unfold u
  omega
 have qm (v:K)(h:v∈l.V):(R v h).natDegree<=m:=by
  have a:=md v h
  have e:(b.row v (l.sub h)).D.n3=y.D.n3:=by
   unfold y kA.n3
   rw[b.orders v (l.sub h) z (l.sub J)]
  rw[e] at a
  unfold y at a
  have W:(l.L v).natDegree=G:=l.common65 _ h _ J
  have hb:=em _ h h
  have first:(R v h).natDegree<=T:=by clear*-a W hb;unfold T y;omega
  unfold m;split
  ·rename_i wj
   refine le_min (le_min first (by have hh:=stronger v h (wo wj);clear*-hh e;unfold y at *;omega)) ?_
   have ws:=low80 v h
   clear_value u;clear*-ws e W hb s
   unfold y at *
   omega
  exact first
 have wf:m<=T:=by unfold m;split;exact(min_le_left ..).trans (min_le_left ..);exact le_rfl
 have mc:m<=280000:=by
  have h:=b.bM1 z (l.sub J)
  have j:=h.aKA
  have wt:=h.wid;clear_value m;clear*-j wf wt joint;unfold T y at wf;omega
 let r0:=max (p.B 0).natDegree (p.B 1).natDegree
 have dg (j:Fin 2):4*(p.B j).natDegree+2097156+b.B.natDegree<=
  2*(g.t.natDegree+r.l.natDegree)+4*b.κ:=by
  by_cases zn:p.B j=0
  ·have:=p.cEk g b.B b.κ b.bn b.vd y
   clear*-zn this;rw[zn,natDegree_zero];omega
  exact p.dhz g b.B b.κ b.bn b.vd j zn
 have wr:m+3*u+max m u+2*r0+88<g.t.natDegree:=by
  have cap:2*u+4*y.D.n3+r.l.natDegree<=b.κ+y.E.natDegree:=by
   have j:=(b.bM1 z (l.sub J)).aKA
   have he:=(b.dC0 (l.sub o)).1
   have hc:=(b.u6S (l.sub o)).1
   unfold aoN at ub S
   clear_value u;clear*-he hc W ub S j
   unfold y at *
   omega
  exact aCV b4 (by clear_value u;clear*-s;omega) (dg 0) (dg 1) cap done
 let x (j:Fin 4):=C ((w j)^q)
 let L (j:Fin 4):=N (w j) (O j)
 let H (j:Fin 4):=Q (w j) (O j)
 let M (j:Fin 4):=R (w j) (O j)
 let P (j:Fin 4):=x j*M j
 let U (j:Fin 4):=x j^2*L j
 let V (j:Fin 4):=c j*L j
 let a:cw4:=fun j=>uzv.row (M j) (x j) (L j) (c j)
 have wl (j:Fin 4):cxU g.t (g.h 0) (g.h 1) (E₀*I₀) (E₁*I₀) (E₂*I₀) (a j):=roweq _ (O j) _ (wq j)
 have e0:cof a 0=μ L U V P:=by
  have wh:(0:Fin 5).succAbove=(![1,2,3,4]:Fin 4->Fin 5):=by funext j;fin_cases j<;>decide
  unfold cof μ
  rw[wh]
  apply congrArg Matrix.det
  ext i j:1
  rw[Matrix.submatrix_apply]
  simp only[box,Matrix.of_apply,Fin.cons_succ]
  fin_cases j<;>simp[a,uzv.row,P,U,V,-map_pow]
 have e1:cof a 1=μ L U V M:=by
  have wh:(1:Fin 5).succAbove=(![0,2,3,4]:Fin 4->Fin 5):=by funext j;fin_cases j<;>decide
  unfold cof μ
  rw[wh]
  apply congrArg Matrix.det
  ext i j:1
  rw[Matrix.submatrix_apply]
  simp only[box,Matrix.of_apply,Fin.cons_succ]
  fin_cases j<;>simp[a,uzv.row,P,U,V,-map_pow]
 have hh:g.t∣cof a 1*g.h 0+cof a 0*g.h 1:=by
  rw[e0,e1]
  apply μlin L U V M P (E₀*I₀) (E₁*I₀) (E₂*I₀) _ _ _ _ g.tn
  intro j
  rw[<-sq,show E₀*I₀*L j+E₁*I₀*U j+E₂*I₀*V j+g.t*g.h 0*M j+g.t*g.h 1*P j=
    (g.t*g.h 0)*M j+(g.t*g.h 1)*P j+E₀*I₀*L j+E₁*I₀*U j+E₂*I₀*V j by ring]
  exact wl j
 have bd (i j):(a i j).natDegree<=uzv.cap m u j:=
  fQ5 (qm _ (O i)) (natDegree_C _) (uq _ (O i)) (cd i) _
 have wm (v:K)(hv:v∈l.V):∃A N:K[X],A≠0/\N≠0/\A.natDegree<=u/\N.natDegree<=m/\
   cxU g.t (g.h 0) (g.h 1) (E₀*I₀) (E₁*I₀) (E₂*I₀) (uzv.row N (C (v^q)) A (C (v^q)^4)):=
  ⟨_,_,nn _ hv,rn _ hv,uq _ hv,qm _ hv,roweq _ hv _ rfl⟩
 have we:=uzv.close a g.tn (l.hRu 0) (l.hRu 1) l.qual (by have:=l.size;clear*-this;omega) wl hh
  (w:=r0) (le_max_left ..) (le_max_right ..) bd wm mc (by clear_value u;clear*-uc ut;omega) wr
 have el (j:Fin 4):l.L (w j)^2=(H j*I₀)*L j:=by rw[<-qn _ (O j)];unfold H L;ring
 have wd (t a0:Fin 4->K[X])(e:∀j,t j=H j*a0 j):
   μ (l.X0 w) (l.X1 w) (l.aLV w c) t=(∏j,H j)*I₀^3*μ L U V a0:=by
  let wc:Fin 4->K[X]:=![1,I₀,I₀,I₀]
  have wk:(∏j,wc j)=I₀^3:=by simp[wc,Fin.prod_univ_succ];ring
  unfold μ
  rw[mul_assoc (∏j,H j),<-wk,<-Matrix.det_mul_row,<-Matrix.det_mul_column]
  apply congrArg Matrix.det;ext i j:1
  fin_cases j<;>simp[e,X0,X1,aLV,U,V,x,el,wc,-map_pow]<;>ring
 have f0 (j:Fin 4):P0 (b:=b) w j=H j*(ZZ*M j):=(qr _ (O j)).symm
 have f1 (j:Fin 4):P1 (b:=b) w j=H j*(ZZ*P j):=by
  unfold P1 P x
  unfold M H
  rw[<-qr _ (O j)]
  ring
 have sm (a:Fin 4->K[X]):μ L U V (fun j=>ZZ*a j)=ZZ*μ L U V a:=by
  let A:=Matrix.of fun j:Fin 4=> ![a j,L j,U j,V j]
  rw[show μ L U V (fun j=>ZZ*a j)=(A.updateCol 0 (ZZ • a)).det by
   unfold μ
   congr 1
   ext i j:1
   fin_cases j<;>simp[A,Matrix.updateCol_apply],
   Matrix.det_updateCol_smul]
  congr 1
 rw[e0,e1] at we
 unfold aLW m0 m1
 rw[wd _ _ f0,wd _ _ f1,sm M,sm P]
 linear_combination (∏j,H j)*I₀^3*ZZ*we
lemma bap{z w y:K}(g:y∈l.V)(e:w∈l.V)(q:(b.row y (l.sub g)).E.natDegree<=(b.row w (l.sub e)).E.natDegree)(k:z∈l.V)(p:(b.row z (l.sub k)).E.natDegree<=(b.row w (l.sub e)).E.natDegree)
 {d:K}(h:d∈l.V)
 (n:∀y∈l.V,(aoN (f:=f) y).natDegree<=(aoN (f:=f) d).natDegree)
 (j:12*b.κ+2*r.l.natDegree+4*(b.row w (l.sub e)).E.natDegree+8*(aoN (f:=f) d).natDegree<=4194310+28*(b.row w (l.sub e)).D.n3+16*l.uor.card):
 let v:=(b.row w (l.sub e)).D.n3
 8*(b.m y).natDegree+8*b.κ+8*(aoN (f:=f) z).natDegree<=
 4194310+28*v+2*r.l.natDegree+16*l.uor.card:=by
 intro v
 let a:=b.row y (l.sub g)
 have m:2*(b.m y).natDegree<=b.κ+r.l.natDegree+a.E.natDegree:=by
  rw[b.me (l.sub g)]
  change 2*a.m.natDegree<=_
  have o:=a.w.buD
  rw[<-a.lh] at o
  have me:=congrArg natDegree a.c.m2
  rw[natDegree_pow,natDegree_mul a.w.m0 a.w.en] at me
  rw[ah5.m,natDegree_mul a.w.γn a.c.nn,natDegree_C,zero_add]
  have s:ub2.cost a.D+r.l.natDegree=b.κ:=b.sameκ y (l.sub g)
  unfold ah5.E;omega
 have t:=n z k
 unfold a at *;omega
lemma ftH(w:Fin 4->K)(a:∀j,w j∈l.V)
 {u:ℕ}(A:∀j,(l.L (w j)).natDegree=u)
 (c:Fin 4->K[X])(H:∀j,(c j).natDegree=0)
 {z:K}(x:z∈l.V)
 (G:∀j∈l.V,∀h:j∈l.V,(b.row j (l.sub h)).E.natDegree<=(b.row z (l.sub x)).E.natDegree)
 {e:K}(o:e∈l.V)
 (J:∀y∈l.V,(aoN (f:=f) y).natDegree<=(aoN (f:=f) e).natDegree)
 (s:12*b.κ+2*r.l.natDegree+4*(b.row z (l.sub x)).E.natDegree+8*(aoN (f:=f) e).natDegree<=4194310+28*(b.row z (l.sub x)).D.n3+16*l.uor.card):
 32*(l.aLW w c).natDegree+8*b.B.natDegree+
  (∑j:Fin 4,(8*(aoN (f:=f) (w j)).natDegree))<
  16*g.t.natDegree+112*(l.uhC (a 0)).natDegree+24*r.l.natDegree+64*l.uor.card+192*u:=by
 obtain⟨k,_,mx⟩:=Finset.exists_max_image Finset.univ
  (fun j=>(Rz (b:=b) (w j)).natDegree) Finset.univ_nonempty
 let n:=(Rz (b:=b) (w k)).natDegree
 have M:(l.aLW w c).natDegree<=n+6*u:=by
  rw[drY]
  apply(a2b _ ![n,2*u,2*u,2*u] ?_).trans
  ·simp[Fin.sum_univ_four];omega
  intro j t
  have v:(l.X0 w j).natDegree=2*u:=by rw[X0,natDegree_pow,A]
  have d:(C ((w j)^q)^2).natDegree=0:=by rw[natDegree_pow,natDegree_C,mul_zero]
  fin_cases t<;>simp only[Matrix.of_apply]<;>simp[X1,X0,aLV,natDegree_pow,A,-map_pow]
  ·exact mx _ (Finset.mem_univ _)
  ·apply natDegree_mul_le.trans;rw[d,natDegree_pow,A,zero_add]
  ·apply natDegree_mul_le.trans;rw[H,natDegree_pow,A,zero_add]
 have P:(l.uhC (a 0)).natDegree=(b.row z (l.sub x)).D.n3:=by
  rw[l.btR (a 0) x,uhC,DF.urk]
 have O:=p.cEk g b.B b.κ b.bn b.vd (b.row _ (l.sub (a k)))
 have N:n<=(b.m (w k)).natDegree+(p.BB (w k)).natDegree:=natDegree_mul_le
 have h (j:Fin 4)(_:j∈Finset.univ):8*n+8*(aoN (f:=f) (w j)).natDegree+2*b.B.natDegree+1<=
  4*g.t.natDegree+28*(l.uhC (a 0)).natDegree+6*r.l.natDegree+16*l.uor.card:=by
  have q:=l.bap (a k) x (G _ (a k) (a k)) (a j) (G _ (a j) (a j)) o J s
  omega
 have d:=Finset.sum_le_sum h
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at d
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum]
 omega
lemma iNT{z w y:K}(g:y∈l.V)(e:w∈l.V)(q:(b.row y (l.sub g)).E.natDegree<=(b.row w (l.sub e)).E.natDegree)(k:z∈l.V)(p:(b.row z (l.sub k)).E.natDegree<=(b.row w (l.sub e)).E.natDegree)
 {d:K}(h:d∈l.V)
 (n:∀y∈l.V,(aoN (f:=f) y).natDegree<=(aoN (f:=f) d).natDegree)
 (j:12*b.κ+4*(b.row w (l.sub e)).E.natDegree+2*b.B.natDegree+8*(aoN (f:=f) d).natDegree<=4194310+36*(b.row w (l.sub e)).D.n3+32*l.uor.card):
 let v:=(b.row w (l.sub e)).D.n3
 8*(b.m y).natDegree+8*b.κ+2*b.B.natDegree+8*(aoN (f:=f) z).natDegree<=
 4194310+36*v+4*r.l.natDegree+32*l.uor.card:=by
 intro v
 let a:=b.row y (l.sub g)
 have m:2*(b.m y).natDegree<=b.κ+r.l.natDegree+a.E.natDegree:=by
  rw[b.me (l.sub g)];change 2*a.m.natDegree<=_
  have o:=a.w.buD;rw[<-a.lh] at o
  have me:=congrArg natDegree a.c.m2
  rw[natDegree_pow,natDegree_mul a.w.m0 a.w.en] at me
  rw[ah5.m,natDegree_mul a.w.γn a.c.nn,natDegree_C,zero_add]
  have s:ub2.cost a.D+r.l.natDegree=b.κ:=b.sameκ y (l.sub g)
  unfold ah5.E;omega
 have t:=n z k
 unfold a at *;omega
lemma izM(w:Fin 4->K)(a:∀j,w j∈l.V)
 {u:ℕ}(x:∀j,(l.L (w j)).natDegree=u)
 (c:Fin 4->K[X])(G:∀j,(c j).natDegree=0)
 {z:K}(v:z∈l.V)
 (A:∀j∈l.V,∀h:j∈l.V,(b.row j (l.sub h)).E.natDegree<=(b.row z (l.sub v)).E.natDegree)
 {e:K}(o:e∈l.V)
 (H:∀y∈l.V,(aoN (f:=f) y).natDegree<=(aoN (f:=f) e).natDegree)
 (s:12*b.κ+4*(b.row z (l.sub v)).E.natDegree+2*b.B.natDegree+8*(aoN (f:=f) e).natDegree<=4194310+36*(b.row z (l.sub v)).D.n3+32*l.uor.card):
 32*(l.aLW w c).natDegree+16*b.B.natDegree+
  (∑j:Fin 4,(8*(aoN (f:=f) (w j)).natDegree))<
  16*g.t.natDegree+144*(l.uhC (a 0)).natDegree+32*r.l.natDegree+128*l.uor.card+192*u:=by
 obtain⟨k,_,mx⟩:=Finset.exists_max_image Finset.univ (fun j=>(Rz (b:=b) (w j)).natDegree) Finset.univ_nonempty
 let n:=(Rz (b:=b) (w k)).natDegree
 have J:(l.aLW w c).natDegree<=n+6*u:=by
  rw[drY]
  apply(a2b _ ![n,2*u,2*u,2*u] ?_).trans
  ·simp[Fin.sum_univ_four];omega
  intro j t
  have d:(C ((w j)^q)^2).natDegree=0:=by rw[natDegree_pow,natDegree_C,mul_zero]
  fin_cases t<;>simp only[Matrix.of_apply]<;>simp[X1,X0,aLV,natDegree_pow,x,-map_pow]
  ·exact mx _ (Finset.mem_univ _)
  ·apply natDegree_mul_le.trans;rw[d,natDegree_pow,x,zero_add]
  ·apply natDegree_mul_le.trans;rw[G,natDegree_pow,x,zero_add]
 have O:(l.uhC (a 0)).natDegree=(b.row z (l.sub v)).D.n3:=by rw[l.btR (a 0) v,uhC,DF.urk]
 have N:=p.cEk g b.B b.κ b.bn b.vd (b.row _ (l.sub (a k)))
 have M:n<=(b.m (w k)).natDegree+(p.BB (w k)).natDegree:=natDegree_mul_le
 have h (j:Fin 4)(_:j∈Finset.univ):8*n+8*(aoN (f:=f) (w j)).natDegree+4*b.B.natDegree+1<=
  4*g.t.natDegree+36*(l.uhC (a 0)).natDegree+8*r.l.natDegree+32*l.uor.card:=by
  have q:=l.iNT (a k) v (A _ (a k) (a k)) (a j) (A _ (a j) (a j)) o H s
  omega
 have d:=Finset.sum_le_sum h
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at d
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum]
 omega
end
section
lemma hTA(w:Fin 4->K)(o:∀j,w j∈l.V)
 (a:∀j k,(l.L (w j)).natDegree=(l.L (w k)).natDegree)
 (c:Fin 4->K[X])(p:∀j,(c j).natDegree=0)
 (m:∀j,l.u2*l.X2 w j=l.u2*l.aLV w c j)
 (_consistent:(l.a1=0/\l.c1=0) \/ ∀j k,w j=w k->c j=c k):l.aLW w c=0:=by
 let e (z:K):=if h:z∈l.V then (b.row z (l.sub h)).E.natDegree else 0
 obtain⟨z,hz,he⟩:=Finset.exists_max_image l.V e ⟨_,o 0⟩
 have q (j:K)(hj:j∈l.V)(h:j∈l.V):(b.row j (l.sub h)).E.natDegree<=(b.row z (l.sub hz)).E.natDegree:=by
  simpa only[e,dite_eq_left hj,dite_eq_left hz] using he j hj
 obtain⟨z₀,hz₀,cm⟩:=Finset.exists_max_image l.V (fun v=>(aoN (f:=f) v).natDegree) ⟨_,o 0⟩
 by_cases d:12*b.κ+2*r.l.natDegree+4*(b.row z (l.sub hz)).E.natDegree+8*(aoN (f:=f) z₀).natDegree<=4194310+28*(b.row z (l.sub hz)).D.n3+16*l.uor.card
 ·by_contra n
  exact(not_lt_of_ge (l.lsv w o (fun j=>a j 0) c m n)) (l.ftH w o (fun j=>a j 0) c p hz q hz₀ cm d)
 by_cases g:12*b.κ+4*(b.row z (l.sub hz)).E.natDegree+2*b.B.natDegree+8*(aoN (f:=f) z₀).natDegree<=4194310+36*(b.row z (l.sub hz)).D.n3+32*l.uor.card
 ·by_contra n
  exact(not_lt_of_ge (l.iyC w o (fun j=>a j 0) c m n)) (l.izM w o (fun j=>a j 0) c p hz q hz₀ cm g)
 exact l.mjT w o a c p m hz q hz₀ cm d g
lemma fTB(w:Fin 4->K)(c:∀j,w j∈l.V)
 (a:∀j k,(l.L (w j)).natDegree=(l.L (w k)).natDegree):
 b5L g p (l.m0 w (l.X2 w)) (l.m1 w (l.X2 w)) g.t:=by
 have h:g.t∣l.m0 w (l.X2 w)*g.h 0+l.m1 w (l.X2 w)*g.h 1:=by
  refine μlin _ _ _ _ _ l.u0 l.u1 l.u2 _ _ _ _ g.tn ?_
  intro j;rw[<-sq];exact l.second _ (c j)
 have bb:l.m0 w (l.X2 w)*p.B 0+l.m1 w (l.X2 w)*p.B 1=0:=
  l.hTA w c a (fun j=>C ((w j)^q)^4) (by intro j;rw[natDegree_pow,natDegree_C,mul_zero]) (fun _=>rfl)
   (.inr (by intro j k d;rw[d]))
 refine⟨h,bb,?_⟩
 apply mul_right_cancel₀ (b.row _ (l.sub (c 0))).bb
 rw[zero_mul,age.BB,part]
 linear_combination (p.A 0+C ((w 0)^q)*p.A 1)*bb+
   (l.m0 w (l.X2 w)*C ((w 0)^q)-l.m1 w (l.X2 w))*p.dDq g 0 1
lemma ml3(w:Fin 4->K)(a:Fin 4->K[X]):
 μ (l.X0 w) (l.X1 w) (l.aLV w mask) a=l.L (w 3)^2*μ (l.X0 w) (l.X1 w) mask a:=by
 let R:=Matrix.of fun j:Fin 4=> ![a j,l.X0 w j,l.X1 w j,mask j]
 have b (c:Fin 4->K[X]):(R.updateCol 3 c).det=μ (l.X0 w) (l.X1 w) c a:=by
  unfold μ
  congr 1;ext j k:1
  fin_cases k<;>simp[R]
 rw[<-b,<-b,show l.aLV w mask=l.L (w 3)^2 • mask by funext j;fin_cases j<;>simp[aLV,mask],
   Matrix.det_updateCol_smul]
lemma lYv(k:l.a1=0/\l.c1=0)
 {z y v:K}(h:z∈l.V)(g:y∈l.V)(f:v∈l.V)
 (o:(l.L z).natDegree=(l.L y).natDegree)(n:(l.L z).natDegree=(l.L v).natDegree):
 Rz (b:=b) z*l.weight y v+Rz (b:=b) y*l.weight v z+Rz (b:=b) v*l.weight z y=0:=by
 let w:Fin 4->K:=![z,y,v,z]
 have c (j:Fin 4):w j∈l.V:=by fin_cases j<;>simp[w,h,g,f]
 have m (j:Fin 4):(mask j).natDegree=0:=by fin_cases j<;>simp[mask]
 have zero:l.u2=0:=by simp[u2,k.1,k.2]
 have d:∀j,(l.L (w j)).natDegree=(l.L z).natDegree:=by
  intro j;fin_cases j<;>simp[w,<-o,<-n]
 have a:=l.hTA w c (fun j t=>(d j).trans (d t).symm) mask m (by simp[zero]) (.inl k)
 rw[drY,ml3] at a
 have e:=(mul_eq_zero.mp a).resolve_left (pow_ne_zero _ (l.ln (c 3)))
 rw[minor] at e
 simp[X0,X1,w,Rz,weight,-map_pow] at e ⊢
 linear_combination e
lemma hTh:∃U⊆l.V,40100<=U.card/\∀z∈U,∀y∈U,(l.L z).natDegree=(l.L y).natDegree:=by
 exact⟨l.V,Finset.Subset.rfl,by have:=l.size;omega,l.common65⟩
lemma ikX(f:q=1\/q=2)(k:l.a1=0/\l.c1=0):
  ∃U⊆l.V,100<=U.card/\∃R X0p X1p:K[X],R≠0/\∀z∈U,R*(b.m z*p.BB z)=l.L z^2*(X0p+C (z^q)^2*X1p):=by
 obtain⟨U,sub,sz,abl⟩:=l.hTh
 refine⟨U,sub,by omega,?_⟩
 obtain⟨y,hy⟩:=Finset.card_pos.mp (by omega:0< U.card)
 have:=Finset.card_erase_of_mem hy
 obtain⟨v,hv⟩:=Finset.card_pos.mp (by omega:0<(U.erase y).card)
 obtain⟨ne,hv⟩:=Finset.mem_erase.mp hv
 have g:l.weight y v≠0:=by
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (l.ln (sub hy))) (pow_ne_zero _ (l.ln (sub hv)))) ?_
  exact(uoh f ne).ne_zero
 let d:=b.m y*p.BB y*l.L v^2
 let e:=b.m v*p.BB v*l.L y^2
 refine⟨l.weight y v,d*C (v^q)^2-e*C (y^q)^2,e-d,g,?_⟩
 intro z a
 have c:=l.lYv k (sub a) (sub hy) (sub hv) (abl _ a _ hy) (abl _ a _ hv)
 unfold d e weight
 unfold Rz weight at c
 linear_combination c
end
end Pen
end Batch
end adR
end TD
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitMuEnd60
section UnitPackOfFourthAbSix47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}(f:ubr S q)
noncomputable section
namespace TD
variable {f}(s:f.TD)
namespace bID
variable {n:ℕ}
lemma eit(x:Fin n->K[X])(a:∀i j,i≠j->IsUnit (x i-x j)):
  IsUnit (vandermonde x).det:=by
 rw[det_vandermonde]
 apply IsUnit.prod_univ_iff.mpr
 intro i
 apply IsUnit.prod_iff.mpr
 intro j b
 exact a j i (ne_of_gt (Finset.mem_Ioi.mp b))
lemma iCI{x:Fin n->K[X]}(a:∀i j,i≠j->IsUnit (x i-x j))
  (p:Fin n->K[X])(T G:K[X])
  (h:∀i,T∣G*((vandermonde x) i ⬝ᵥ p))(j:Fin n):T∣G*p j:=by
 choose b e using h
 let V (k:Fin n):=G*p k
 let M:=vandermonde x
 have v:M*ᵥ V=T • b:=by
  funext i
  change M i ⬝ᵥ V=T*b i
  rw[<-e i]
  unfold M V dotProduct
  rw[Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _=>by ring
 have w:=congrArg (fun t=>M.adjugate*ᵥ t) v
 rw[Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,
  Matrix.one_mulVec,Matrix.mulVec_smul] at w
 have c:T∣M.det*(G*p j):=⟨_,congrFun w j⟩
 exact(eit x a).dvd_mul_left.mp c
def pick(i:Fin 3):Fin 6:=⟨i.val,by omega⟩
def sq(x:Fin 6->K[X])(i:Fin 3):=x (pick i)^2
def mass(l:Fin 6->K[X]):= ∏i:Fin 3,l (pick i)^2
def pivot(x l:Fin 6->K[X]):=mass l*(vandermonde (sq x)).det
def vec(x l m:Fin 6->K[X])(i:Fin 6):Fin 4->K[X]:=
 ![m i,l i^2,x i^2*l i^2,x i^4*l i^2]
def table(x l m:Fin 6->K[X]):Matrix (Fin 4) (Fin 4) K[X]:=
 Matrix.of ![![1,0,0,0],vec x l m 0,vec x l m 1,vec x l m 2]
def co(x l m:Fin 6->K[X]):=(table x l m).transpose.adjugate 0
private lemma cam(A:Matrix (Fin 4) (Fin 4) K[X])(i:Fin 4)(r:Fin 4->K[X]):
  (A.updateRow i r).det=(A.transpose.adjugate i) ⬝ᵥ r:=by
 rw[<-cramer_transpose_apply,cramer_eq_adjugate_mulVec]
 rfl
lemma fTE(x l m:Fin 6->K[X]):co x l m 0=pivot x l:=by
 let A:=table x l m
 have a:A.det=co x l m 0:=by
  have e:=cam A 0 (A 0)
  rw[Matrix.updateRow_eq_self] at e
  change A.det=co x l m ⬝ᵥ ![1,0,0,0] at e
  simpa [dotProduct,Fin.sum_univ_four] using e
 rw[<-a]
 have s:A.submatrix Fin.succ ((0:Fin 4).succAbove) =
   diagonal (fun i:Fin 3=>l (pick i)^2)*vandermonde (sq x):=by
  ext i j:2
  rw[Matrix.diagonal_mul,vandermonde_apply]
  fin_cases i<;>fin_cases j<;>simp[A,table,vec,pick,sq,Matrix.submatrix_apply]<;>ring
 rw[Matrix.det_succ_row_zero,Fin.sum_univ_four]
 have b:A 0 0=1:=rfl
 have c:A 0 1=0:=rfl
 have d:A 0 2=0:=rfl
 have f:A 0 3=0:=rfl
 rw[b,c,d,f,s,Matrix.det_mul,Matrix.det_diagonal]
 simp[pivot,mass]
def aln(i:Fin 6):Fin 4->Fin 6:= ![i,0,1,2]
def cYW(c:Fin 4->K[X])(x:K[X]):=c 1+c 2*x^2+c 3*x^4
def value(x l m:Fin 6->K[X])(i:Fin 6):=
 pivot x l*m i+l i^2*cYW (co x l m) (x i)
lemma esV(x l m:Fin 6->K[X])(i:Fin 6):
  (Matrix.of fun k:Fin 4=>vec x l m (aln i k)).det=value x l m i:=by
 have a:(Matrix.of fun k:Fin 4=>vec x l m (aln i k))=
   (table x l m).updateRow 0 (vec x l m i):=by
  ext k j:2
  fin_cases k<;>simp[aln,table]
 rw[a,cam]
 change co x l m ⬝ᵥ vec x l m i=_
 simp[dotProduct,Fin.sum_univ_four,vec,value,cYW,fTE]
 ring
lemma ep6(x l m:Fin 6->K[X])(i:Fin 6)(h:i.val<3):
  value x l m i=0:=by
 rw[<-esV]
 fin_cases i<;>norm_num at h
 ·exact Matrix.det_zero_of_row_eq (i:=0) (j:=1) (by decide) rfl
 ·exact Matrix.det_zero_of_row_eq (i:=0) (j:=2) (by decide) rfl
 ·exact Matrix.det_zero_of_row_eq (i:=0) (j:=3) (by decide) rfl
end bID
namespace bID
def poly(x l m:Fin 6->K[X]):Fin 6->K[X]:=
 let a:=co x l m
 let b:=co x l (fun i=>x i*m i)
 ![-b 1,a 1,-b 2,a 2,-b 3,a 3]
lemma combine(x l m:Fin 6->K[X])(i:Fin 6):
  (l i)^2*((vandermonde x) i ⬝ᵥ poly x l m)=
   x i*value x l m i-value x l (fun k=>x k*m k) i:=by
 simp[poly,vandermonde_apply,dotProduct,Fin.sum_univ_succ,value,cYW]
 ring
lemma interpolate(x l m:Fin 6->K[X])(T G R:K[X])(p: ∀j,l j^2∣l 0^2*R)
  (a:∀i j,i≠j->IsUnit (x i-x j))(o:∀i,l i≠0)
  (h0:∀i,T∣G*value x l m i)
  (h1:∀i,T∣G*value x l (fun k=>x k*m k) i):
  T∣G*R*(pivot x l*m 0):=by
 have c: ∀i,T∣G*(l 0^2*R)*((vandermonde x) i ⬝ᵥ poly x l m):=by
  intro i
  by_cases h:i.val<3
  ·have e:=combine x l m i
   rw[ep6 x l m i h,ep6 x l (fun k=>x k*m k) i h,mul_zero,sub_zero] at e
   rw[(mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (o i)),mul_zero]
   exact dvd_zero _
  ·obtain⟨b,hb⟩:=p i
   rw[hb,show G*(l i^2*b)*((vandermonde x) i ⬝ᵥ poly x l m)=
    G*(l i^2*((vandermonde x) i ⬝ᵥ poly x l m))*b by ring,combine]
   apply dvd_mul_of_dvd_left
   rw[mul_sub,mul_left_comm G (x i)]
   exact dvd_sub (dvd_mul_of_dvd_right (h0 i) _) (h1 i)
 have d:=iCI a (poly x l m) T (G*(l 0^2*R)) c
 have f:T∣G*(l 0^2*R)*co x l m 1:=d 1
 have g:T∣G*(l 0^2*R)*co x l m 2:=d 3
 have n:T∣G*(l 0^2*R)*co x l m 3:=d 5
 have e:T∣G*(l 0^2*R)*cYW (co x l m) (x 0):=by
  rw[cYW,mul_add,mul_add,<-mul_assoc (G*(l 0^2*R)) (co x l m 2),
   <-mul_assoc (G*(l 0^2*R)) (co x l m 3)]
  exact dvd_add (dvd_add f (dvd_mul_of_dvd_left g _)) (dvd_mul_of_dvd_left n _)
 have z:=ep6 x l m 0 (by decide)
 unfold value at z
 rw[eq_neg_of_add_eq_zero_left z,mul_neg,dvd_neg]
 convert e using 1
 ring
end bID
open bID
lemma lf9(d:q=1\/q=2)(z:Fin 6->K)(c:Function.Injective z)
  (m l:Fin 6->K[X])(T G R:K[X])(o: ∀j,l j^2∣l 0^2*R)(n:∀j,l j≠0)
  (d0:∀w:Fin 4->Fin 6,T∣G*(Matrix.of fun i:Fin 4=>
   ![m (w i),l (w i)^2,C ((z (w i))^q)^2*l (w i)^2,C ((z (w i))^q)^4*l (w i)^2]).det)
  (d1:∀w:Fin 4->Fin 6,T∣G*(Matrix.of fun i:Fin 4=>
   ![C ((z (w i))^q)*m (w i),l (w i)^2,C ((z (w i))^q)^2*l (w i)^2,
   C ((z (w i))^q)^4*l (w i)^2]).det):
  T∣G*m 0*(mass l*R):=by
 let x (i:Fin 6):=C ((z i)^q)
 have b: ∀i j,i≠j->IsUnit (x i-x j):=by
  intro i j ne
  exact aU7.bmr d (c.ne ne)
 have a: ∀i j,i≠j->IsUnit (sq x i-sq x j):=by
  intro i j ne
  have h:pick i≠pick j:=fun e=>ne (Fin.ext (congrArg (fun z:Fin 6=>z.val) e))
  exact uoh d (c.ne h)
 have f: ∀i,T∣G*value x l m i:=by
  intro i
  rw[<-esV]
  exact d0 (aln i)
 have g: ∀i,T∣G*value x l (fun k=>x k*m k) i:=by
  intro i
  rw[<-esV]
  exact d1 (aln i)
 apply(eit (sq x) a).dvd_mul_left.mp
 rw[show (vandermonde (sq x)).det*(G*m 0*(mass l*R))=
  G*R*(pivot x l*m 0) by unfold pivot;ring]
 exact interpolate x l m T G R o b n f g
end TD
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitPackOfFourthAbSix47
section UnitFourthAbLift49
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
set_option maxHeartbeats 1300000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}{f:ubr S q}
noncomputable section
namespace TD
variable {s:f.TD}
namespace adR
variable (g:s.adR){r:f.abH}(p:age (s:=s) r)
open ucb
namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]{i:K →+* F}
variable {g:s.adR}{p:age (s:=s) r}(b:Batch g p i)
namespace Pen
variable {b:Batch g p i}(l:Pen b)
section
private lemma nUi(i:K→+*F)(x:F){U V:K[X]}(k:U≠0)(o:V≠0)
  (f:v4 i x U<=v4 i x V):
  ∃R:K[X],R≠0/\v4 i x R=0/\U^2∣V^2*R:=by
 obtain⟨g,a,b,gn,cp,he,hf⟩:=TD.bcR (A:=U) (B:=V) (Or.inl k)
 have d:=right_ne_zero_of_mul (he ▸ k:g*a≠0)
 have j:=right_ne_zero_of_mul (hf ▸ o:g*b≠0)
 rw[he,hf,Kh i x gn d,Kh i x gn j] at f
 have m:v4 i x a=0:=by
  by_contra h
  have:=FM i x a
  have l:=(aol i x d).mp (by omega)
  have n:=(aol i x j).mp (by omega)
  obtain⟨s,t,e⟩:=cp
  have c:=congrArg (fun p:K[X]=>(p.map i).eval x) e
  simp[l,n] at c
 refine⟨a^2,pow_ne_zero _ d,by rw[Qg i x d,m,mul_zero],b^2,?_⟩
 rw[he,hf]
 ring
lemma mlZ(i:K→+*F)(x:F)(L:Fin 6->K[X])
  (b:∀j,L j≠0)(c:∀j,v4 i x (L j)<=v4 i x (L 0)):
  ∃R:K[X],R≠0/\v4 i x R=0/\∀j,L j^2∣L 0^2*R:=by
 choose r rn rv rd using fun j=>nUi i x (b j) (b 0) (c j)
 let R:=∏j,r j
 have n:R≠0:=Finset.prod_ne_zero_iff.mpr (fun j _=>rn j)
 have h: ∀u:Finset (Fin 6),v4 i x (∏j∈u,r j)=0:=by
  intro u
  induction u using Finset.induction_on with
  | empty=>simp only[Finset.prod_empty];exact bJW i x (by simp)
  | @insert a u ha ih=>
   have d:(∏j∈u,r j)≠0:=Finset.prod_ne_zero_iff.mpr (fun j _=>rn j)
   rw[Finset.prod_insert ha,Kh i x (rn a) d,ih,rv,zero_add]
 refine⟨R,n,h Finset.univ,fun j=>(rd j).trans (mul_dvd_mul_left _ ?_)⟩
 exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
lemma lpA(U:Finset K)(card:U.card=40005)(b val:K->ℤ)(q:∀y,0<=b y):
  ∃w:Fin 6->K,Function.Injective w/\(∀j,w j∈U)/\(∀j,val (w j)<=val (w 0)) /\
   40000*b (w 0)<=∑y∈U,b y:=by
 let c:=∑y∈U,b y
 let A:=U.filter (fun y=>40000*b y<=c)
 have l:A⊆U:=Finset.filter_subset _ _
 have d:6<=A.card:=by
  by_contra! h
  have p:40000<=(U\A).card:=by rw[Finset.card_sdiff_of_subset l];omega
  have v:0<=c:=Finset.sum_nonneg fun y _=>q y
  have o:=mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr p) v
  have m:=Finset.sum_le_sum (s:=U\A) (f:=fun _=>c+1) (g:=fun y=>40000*b y) (by
   intro y t
   obtain⟨u,n⟩:=Finset.mem_sdiff.mp t
   have x: ¬40000*b y<=c:=fun g=>n (Finset.mem_filter.mpr ⟨u,g⟩)
   omega)
  have r:(∑y∈U\A,b y)<=c:=Finset.sum_le_sum_of_subset_of_nonneg
   Finset.sdiff_subset (fun y _ _=>q y)
  rw[<-Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_add,mul_one] at m
  norm_num at o
  omega
 have p:Fintype.card (Fin 6)<=Fintype.card ↥A:=by simpa using d
 obtain⟨j⟩:=Function.Embedding.nonempty_of_card_le p
 obtain⟨k,_,maxv⟩:=Finset.exists_max_image (Finset.univ:Finset (Fin 6))
  (fun z=>val (j z).val) Finset.univ_nonempty
 let w (a:Fin 6):=(j (Equiv.swap 0 k a)).val
 have e:w 0=(j k).val:=by simp[w]
 refine⟨w,Subtype.val_injective.comp (j.injective.comp (Equiv.swap (0:Fin 6) k).injective),
  fun a=>l (j (Equiv.swap 0 k a)).prop,?_,?_⟩
 ·intro a;rw[e];exact maxv _ (Finset.mem_univ _)
 ·rw[e];exact(Finset.mem_filter.mp (j k).prop).2
end
section
private lemma nUj(i:K→+*F)(x:F){U V:K[X]}(k:U≠0)(o:V≠0)
  (f:v4 i x U<=v4 i x V):
  ∃R:K[X],R≠0/\v4 i x R=0/\U∣V*R:=by
 obtain⟨g,a,b,gn,cp,he,hf⟩:=TD.bcR (A:=U) (B:=V) (Or.inl k)
 have d:=right_ne_zero_of_mul (he ▸ k:g*a≠0)
 have j:=right_ne_zero_of_mul (hf ▸ o:g*b≠0)
 rw[he,hf,Kh i x gn d,Kh i x gn j] at f
 have m:v4 i x a=0:=by
  by_contra h
  have:=FM i x a
  have l:=(aol i x d).mp (by omega)
  have n:=(aol i x j).mp (by omega)
  obtain⟨s,t,e⟩:=cp
  have c:=congrArg (fun p:K[X]=>(p.map i).eval x) e
  simp[l,n] at c
 refine⟨a,d,m,b,?_⟩
 rw[he,hf]
 ring
private lemma ni1(x:F)(P Q:K[X]){n:ℤ}
    (a:GF i x P n)(b:GF i x Q n):
    GF i x (EuclideanDomain.gcd P Q) n:=by
 rw[EuclideanDomain.gcd_eq_gcd_ab]
 exact((a.mul (PY i x _)).weaken (by omega)).add
    ((b.mul (PY i x _)).weaken (by omega))
lemma lu3{z:K}(c:z∈l.V)(x:F):
 ∃G:K[X],G≠0/\G∣b.A z/\G∣b.β z/\g.t*G∣b.A z*p.dd g z+b.β z*p.FF z /\
 ((v4 i x (b.row z (l.sub c)).E+2)/4)<=v4 i x G:=by
 let y:=b.row z (l.sub c)
 rw[b.ae (l.sub c),b.βe (l.sub c)]
 obtain⟨H,eq⟩:=y.first.1
 let G:=EuclideanDomain.gcd (EuclideanDomain.gcd y.A y.β) H
 have left:G∣y.A:=(EuclideanDomain.gcd_dvd_left _ _).trans (EuclideanDomain.gcd_dvd_left _ _)
 have right:G∣y.β:=(EuclideanDomain.gcd_dvd_left _ _).trans (EuclideanDomain.gcd_dvd_right _ _)
 have d:G≠0:=by intro e;exact y.an (zero_dvd_iff.mp (e ▸ left))
 refine⟨G,d,left,right,eq.symm ▸ mul_dvd_mul (dvd_refl g.t) (EuclideanDomain.gcd_dvd_right _ _),?_⟩
 have a:=y.uwi i x
 have h:GF i x H ((v4 i x y.E+2)/4):=by
  intro f
  have v:=y.fu3 i x
  rw[eq] at v
  have t:=v (mul_ne_zero g.tn f)
  rw[Kh i x g.tn f] at t
  omega
 exact ni1 x _ _ (ni1 x _ _ a.1 a.2) h d
lemma mlJ{z w:K}(d:z∈l.V)(a:w∈l.V):
 l.uhC d^2∣b.m w:=by
 rw[l.btR d a]
 apply utX i (pow_ne_zero _ (show l.uhC a≠0 from Ox _))
 intro x _
 rw[Qg i x (show l.uhC a≠0 from Ox _)]
 have v:=l.blp a x
 have h:=(b.uuz (l.sub a) x).2
 have:=FM i x (f.b w)
 have:=FM i x r.l
 have:=FM i x (b.m w)
 by_cases c:0<v4 i x (l.uhC a)
 ·have:=(DF.ukH i x c).2
  unfold uhC at *
  omega
 omega
lemma hGw(u v w a:Fin 4->K[X])(T:K[X])(d:∀j,T∣a j):
 T∣μ u v w a:=by
 choose c e using d
 rw[show a=T • c from funext e]
 let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]
 have b (y:Fin 4->K[X]):(R.updateCol 0 y).det=μ u v w y:=by
  unfold μ
  congr 1;ext j k:1
  fin_cases k<;>simp[R]
 rw[<-b,Matrix.det_updateCol_smul]
 exact dvd_mul_right _ _
lemma lqV(x:F)(u v w a:Fin 4->K[X])(d:ℤ)(A B b:K[X])
 (h:∀j,GF i x (a j+A*u j+B*v j+b*w j) d):
 GF i x (μ u v w a) d:=by
 let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]
 have c (y:Fin 4->K[X]):(R.updateCol 0 y).det=μ u v w y:=by
  unfold μ
  congr 1;ext j k:1
  fin_cases k<;>simp[R]
 let y:=a+A • (fun j=>R j 1)+B • (fun j=>R j 2)+b • (fun j=>R j 3)
 have e:μ u v w y=μ u v w a:=by
  rw[<-c,<-c a]
  unfold y
  simp only[Matrix.det_updateCol_add,Matrix.det_updateCol_smul,
    Matrix.det_updateCol_eq_zero (M:=R) (by decide:(1:Fin 4)≠0),
    Matrix.det_updateCol_eq_zero (M:=R) (by decide:(2:Fin 4)≠0),
    Matrix.det_updateCol_eq_zero (M:=R) (by decide:(3:Fin 4)≠0),mul_zero,add_zero]
 rw[<-e]
 have k:=gaq (i:=i) x u v w y (fun _=>0) d (fun _=>PY i x _) (fun _=>PY i x _) (fun _=>PY i x _)
   (fun j=>by rw[zero_add];exact h j)
 simpa using k
lemma irO{z:K}(y:ah5 g p z)(x:F)
 (e:0<v4 i x (loc (DF.ueZ y.D)))(J:v4 i x (f.a z)=1)
 (T:K[X])(A:f.a z*s.vz z+f.b z*(g.hz z)^2=g.t^2*T):GF i x T 2:=by
 have E:f.c z+f.a z*(f.msg z)^4+f.H*f.b z*(f.msg z)^2=f.H^3*T:=by
  have k:=(s.bQt z y.hz).1
  rw[s.dIb,s.eDv] at k
  rw[<-g.boy,<-g.dn] at A
  unfold vz uz Mt at A
  rw[<-pow_mul] at A
  apply mul_left_cancel₀ s.dn
  unfold msg
  linear_combination -k+f.H^3*A+
    s.D*(f.a z*(f.Y0+C (z^q)*f.Y1)^4+f.H*f.b z*(f.Y0+C (z^q)*f.Y1)^2)*CharTwo.two_eq_zero (R:=K[X])
 have M:v4 i x f.H=1:=by
  have l:=DF.bxM i x e
  rw[<-y.lh] at l
  have h:=congrArg (v4 i x) r.hl
  rw[Kh i x f.hn (ah5.low (r:=r))] at h
  have:=DF.ukH i x e
  omega
 obtain⟨j,hj,hx⟩:=ax7 i x e
 obtain⟨_,cost,bv,_⟩:=y.w.fyr i x j hx (Finset.mem_filter.mp hj).2
 rw[<-y.a,<-y.b,<-y.q0] at cost
 rw[<-y.b] at bv
 let d:=f.msg z+C (y.D.y j)
 have k:f.H^3*T=f.a z*d^4+f.H*f.b z*d^2+
   (f.a z*C (y.D.y j)^4+f.H*f.b z*C (y.D.y j)^2+f.c z):=by
  rw[<-E]
  unfold d
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  linear_combination -(f.a z*C (y.D.y j)^4+f.H*f.b z*C (y.D.y j)^2)*CharTwo.two_eq_zero (R:=K[X])
 have m:GF i x (f.H^3*T) 3:=((a4 i x f.H).pow 3).mul (PY i x T) |>.weaken (by norm_num;omega)
 have u:GF i x (f.H*f.b z) 3:=fun _=>bv
 have L:GF i x d 1:=by
  intro G
  have o:GF i x (f.a z*d^4) 3:=by
   rw[show f.a z*d^4=f.H^3*T+f.H*f.b z*d^2+
     (f.a z*C (y.D.y j)^4+f.H*f.b z*C (y.D.y j)^2+f.c z) by
      rw[k];linear_combination -(f.H*f.b z*d^2+(f.a z*C (y.D.y j)^4+f.H*f.b z*C (y.D.y j)^2+f.c z))*CharTwo.two_eq_zero (R:=K[X])]
   exact(m.add ((u.mul (PY i x _)).weaken (by omega))).add (cost.weaken (by omega))
  have v:=o (mul_ne_zero (f.an _ y.hz) (pow_ne_zero _ G))
  rw[Kh i x (f.an _ y.hz) (pow_ne_zero _ G),Qg i x G] at v
  norm_num at v
  omega
 have B:GF i x (f.H^3*T) 5:=by
  rw[k]
  exact((((a4 i x (f.a z)).mul (L.pow 4)).weaken (by norm_num;omega)).add
   ((u.mul (L.pow 2)).weaken (by norm_num))).add cost
 intro n
 have v:=B (mul_ne_zero (pow_ne_zero _ f.hn) n)
 rw[Kh i x (pow_ne_zero _ f.hn) n,Qg i x f.hn] at v
 norm_num at v
 omega
lemma mHj(x:F)(w:Fin 4->K)(o:∀j,w j∈l.V)(c:Fin 4->K[X])
 (P:K[X])(O:∀j,P=l.L (w j)^2*c j)
 (lI:ℤ)(e:lI=0\/lI=2/\∀j,0<v4 i x (l.uhC (o j))/\v4 i x (f.a (w j))=1)
 (d:ℤ)(pay:∀j,GF i x (c j^2*(b.row (w j) (l.sub (o j))).E) d):
 let u:=fun j=>C ((w j)^q)^2
 let v:=fun j=>C ((w j)^q)^4
 let a:=fun j=>c j*b.m (w j)
 GF i x (μ (fun _=>1) u v a*g.h 0+
    μ (fun _=>1) u v (fun j=>C ((w j)^q)*a j)*g.h 1) (v4 i x g.t+(d+1+lI)/2):=by
 intro u v a
 rw[ftZ]
 let y:=fun j=>a j*g.h 0+C ((w j)^q)*a j*g.h 1
 let φ:=frobenius K[X] 2
 have H:(μ (fun _=>1) u v y)^2=μ (fun _=>1) (fun j=>u j^2) (fun j=>v j^2) (fun j=>y j^2):=by
  change φ (μ ..)=_
  unfold μ
  rw[RingHom.map_det]
  apply congrArg Matrix.det
  ext j k:1
  fin_cases k<;>simp[φ,RingHom.mapMatrix_apply,frobenius_def]
 let R:=P^2*r.l
 let p:=l.a0^4+jF*l.c0^4
 let B:=l.a1^4+jF*l.c1^4
 have D:GF i x ((μ (fun _=>1) u v y)^2) (2*v4 i x g.t+d+lI):=by
  rw[H]
  apply lqV _ _ _ _ _ _ (R*p*s.v 0) (R*(p*s.v 1+B*s.v 0)) (R*B*s.v 1)
  intro j
  let z:=w j
  let n:=b.row z (l.sub (o j))
  have ae:=n.aeq
  have M:=n.beq
  change jF.derivative*f.a z*n.E=n.A^4+jF*n.β^4 at ae
  rw[<-b.ae (l.sub (o j)),<-b.βe (l.sub (o j)),l.ae _ (o j),l.ce _ (o j),
    mul_pow,mul_pow,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char_pow _ _ 2 2] at ae
  have G:=s.aXf z (b.sub (l.sub (o j)))
  rw[g.dn,g.boy] at G
  obtain⟨T,ht⟩:=G
  have N:y j^2+R*p*s.v 0*1+R*(p*s.v 1+B*s.v 0)*u j^2+R*B*s.v 1*v j^2=
    g.t^2*(c j^2*n.E)*(jF.derivative*r.l*T):=by
   have S:y j=c j*n.m*g.hz z:=by unfold y a adR.hz part;rw[b.me (l.sub (o j))];unfold z n;ring
   unfold R;rw[S,mul_pow,mul_pow,M,O j]
   unfold p B u v
   unfold TD.vz z Mt part at ht
   unfold z at ae ⊢
   linear_combination (c j^2*jF.derivative*r.l*n.E)*ht -
    c j^2*r.l*(s.v 0+C ((w j)^q)^4*s.v 1)*ae
  rw[N]
  have Q:GF i x T lI:=by
   rcases e with h | ⟨h,k⟩
   ·rw[h];exact PY i x T
   rw[h]
   exact irO n x (k j).1 (k j).2 T ht
  exact((((a4 i x g.t).pow 2).mul (pay j)).mul ((PY i x _).mul Q)).weaken (by omega)
 intro J
 have q:=D (pow_ne_zero 2 J)
 rw[Qg i x J] at q
 omega
lemma lOr(x:F){d:ℤ}(P:K[X])(h:P≠0)(f:d<=v4 i x P):
 ∃H:K[X],H≠0/\d<=v4 i x H /\ ∀a:K[X],GF i x a d->H∣a:=by
 let b (n:ℕ):Prop:=∃A:K[X],A≠0/\d<=v4 i x A/\A.natDegree=n
 have c:∃n,b n:=⟨_,P,h,f,rfl⟩
 obtain⟨H,hn,ho,he⟩:=Nat.find_spec c
 refine⟨H,hn,ho,?_⟩
 intro a j
 have r:GF i x (a%H) d:=by
  rw[EuclideanDomain.mod_eq_sub_mul_div,sub_eq_add_neg,CharTwo.neg_eq]
  exact j.add (((show GF i x H d from fun _=>ho).mul (PY i x _)).weaken (by omega))
 apply(EuclideanDomain.mod_eq_zero).mp
 by_contra e
 have k:(a%H).natDegree<H.natDegree:=by
  apply natDegree_lt_natDegree e
  exact degree_mod_lt _ hn
 have g:=Nat.find_min' c (show b (a%H).natDegree from ⟨_,e,r e,rfl⟩)
 omega
lemma lkJ{z y:K}(c:z∈l.V)(e:y∈l.V){m n:K[X]}
 {G:K[X]}(v:G∣b.A z)(w:G∣b.β z)
 (B:g.t*G∣b.A z*p.dd g z+b.β z*p.FF z)
 {H:K[X]}(o:b5L g p m n (g.t*H))(r:H∣m)(s:H∣n):
 g.t*H*l.uhC c*G∣(n+C (y^q)*m)*b.ab7 z y*p.FF z /\
 g.t*H*l.uhC c*G∣(n+C (y^q)*m)*b.ab7 z y*p.dd g z:=by
 let T:=l.uhC c
 have d (x:K):H∣n-C (x^q)*m:=dvd_sub s (dvd_mul_of_dvd_right r _)
 have u:g.t*T∣b.A y*p.dd g y+b.β y*p.FF y:=by
  unfold T
  rw[l.btR c e]
  exact b.fd0 (l.sub e)
 obtain⟨ds,fs⟩:=o.shift z y
 have h:g.t*H*T∣(n-C (y^q)*m)*(b.A y*p.dd g z+b.β y*p.FF z):=by
  have a:=mul_dvd_mul u (d z)
  rw[show g.t*T*H=g.t*H*T by ring] at a
  convert dvd_add (mul_dvd_mul ds (b.u0B (l.sub c) (l.sub e)).1) a using 1<;>try rfl
  linear_combination b.β y*fs
 have f:=mul_dvd_mul B (d y)
 rw[sub_eq_add_neg,CharTwo.neg_eq] at h f
 have j:=mul_dvd_mul f (b.u0B (l.sub c) (l.sub e)).1
 have k:=mul_dvd_mul f (b.u0B (l.sub c) (l.sub e)).2
 change g.t*G*H*T∣_ at j k
 rw[show g.t*G*H*T=g.t*H*T*G by ring] at j k
 rw[show g.t*H*l.uhC c*G=g.t*H*T*G by unfold T;ring]
 constructor
 ·convert dvd_sub (mul_dvd_mul h v) j using 1<;>try rfl
  unfold ab7;ring
 ·convert dvd_sub k (mul_dvd_mul h w) using 1<;>try rfl
  unfold ab7;ring
lemma jaF(f:q=1\/q=2){z y v:K}(a:z∈l.V)(k:y∈l.V)(j:v∈l.V)
  (J:y≠v)(M:v≠z)(d:K[X])(D:l.L v∣l.L y*d)(Q:K[X])(E:Q=p.FF z\/Q=p.dd g z)
  (m n:K[X])
 {G:K[X]}(u:G∣b.A z)(x:G∣b.β z)
 (B:g.t*G∣b.A z*p.dd g z+b.β z*p.FF z)
 {H:K[X]}(o:b5L g p m n (g.t*H))(r:H∣m)(s:H∣n):
  g.t*H*l.uhC a*G∣b.ab7 z y*d*Q*n/\g.t*H*l.uhC a*G∣b.ab7 z y*d*Q*m:=by
 have c (w:K)(h:w∈l.V):g.t*H*l.uhC a*G∣(n+C (w^q)*m)*b.ab7 z w*Q:=by
  have e:=l.lkJ a h u x B o r s
  rcases E with rfl|rfl
  ·exact e.1
  ·exact e.2
 apply aU7.ctV _ _ _ _ _ (aU7.bmr f J)
 ·convert dvd_mul_of_dvd_right (c _ k) d using 1
  ring
 ·apply(aU7.bmr f M).dvd_mul_left.mp
  obtain⟨e,eq⟩:=D
  convert dvd_mul_of_dvd_right (c _ j) ((C (y^q)-C (z^q))*e) using 1
  rw[l.umD a k,l.umD a j]
  linear_combination (C (v^q)-C (z^q))*(C (y^q)-C (z^q))*(n+C (v^q)*m)*l.L z*(l.a0*l.c1+l.a1*l.c0)*Q*eq
private lemma ni3(L u v a c:Fin 4->K[X])(P:K[X])(f:∀j,P=L j*c j):
  (∏j,L j)*μ (fun _=>1) u v (fun j=>c j*a j)=
   P*μ L (fun j=>u j*L j) (fun j=>v j*L j) a:=by
 let A:=Matrix.of fun j:Fin 4=> ![c j*a j,1,u j,v j]
 let B:=Matrix.of fun j:Fin 4=> ![a j,L j,u j*L j,v j*L j]
 let C:Fin 4->K[X]:=![P,1,1,1]
 have b: ∏j,C j=P:=by simp[C,Fin.prod_univ_succ]
 have e:(Matrix.of fun j k=>L j*A j k)=(Matrix.of fun j k=>C k*B j k):=by
  ext j k:1
  fin_cases k<;>simp[A,B,C,f j]<;>ring
 have d:=congrArg Matrix.det e
 rw[Matrix.det_mul_column,Matrix.det_mul_row,b] at d
 exact d
lemma l8n{z:K}(T:z∈l.V)(w:Fin 4->K)(s:∀j,w j∈l.V)(c:Fin 4->K[X])
  (P:K[X])(G:∀j,P=l.L (w j)^2*c j)
  (x:F)(lI:ℤ)(o:lI=0\/lI=2/\∀j,0<v4 i x (l.uhC (s j))/\v4 i x (f.a (w j))=1)(d:ℤ)(pay:∀j,GF i x (c j^2*(b.row (w j) (l.sub (s j))).E) d)
  {H:K[X]}(B:∀a:K[X],GF i x a ((d+1+lI)/2)->H∣a)
  (A:∀j k,(l.L (w j)).natDegree=(l.L (w k)).natDegree):
  let u:=fun j=>C ((w j)^q)^2
  let v:=fun j=>C ((w j)^q)^4
  let a:=fun j=>c j*b.m (w j)
  b5L g p (μ (fun _=>1) u v a) (μ (fun _=>1) u v (fun j=>C ((w j)^q)*a j)) (g.t*H):=by
 intro u v a
 let L:=fun j=>l.L (w j)^2
 let y:=fun j=>C ((w j)^q)*a j
 let m:=μ (fun _=>1) u v a
 let n:=μ (fun _=>1) u v y
 have S:g.t∣m*g.h 0+n*g.h 1:=by
  refine μlin _ _ _ a y (P*l.u0) (P*l.u1) (P*l.u2) _ _ _ _ g.tn ?_
  intro j
  rw[G j]
  have q:=dvd_mul_of_dvd_left (l.second _ (s j)) (c j)
  rw[sq] at q
  convert q using 1
  unfold y a u v
  ring
 have R:g.t*H∣m*g.h 0+n*g.h 1:=by
  obtain⟨D,eq⟩:=S
  rw[eq]
  apply mul_dvd_mul (dvd_refl _)
  apply B
  intro O
  have r:=l.mHj x w s c P G lI o d pay
  change GF i x (m*g.h 0+n*g.h 1) _ at r
  rw[eq] at r
  have k:=r (mul_ne_zero g.tn O)
  rw[Kh i x g.tn O] at k
  omega
 have e:=l.fTB w s A
 have J:(∏j,L j)*m=P*l.m0 w (l.X2 w):=
  ni3 L u v (P0 (b:=b) w) c P G
 have M:(∏j,L j)*n=P*l.m1 w (l.X2 w):=by
  have Q:y=(fun j=>c j*P1 (b:=b) w j):=by
   ext j:1
   unfold y a P1
   ring
  unfold n
  rw[Q]
  exact ni3 L u v (P1 (b:=b) w) c P G
 have N:(∏j,L j)≠0:=Finset.prod_ne_zero_iff.mpr fun j _=>pow_ne_zero _ (l.ln (s j))
 change b5L g p m n (g.t*H)
 refine⟨R,?_,?_⟩
 ·apply mul_left_cancel₀ N
  rw[mul_zero,mul_add,<-mul_assoc,<-mul_assoc _ n,J,M,mul_assoc,mul_assoc,<-mul_add,e.bb,mul_zero]
 ·apply mul_left_cancel₀ N
  rw[mul_zero,mul_add,<-mul_assoc,<-mul_assoc _ n,J,M,mul_assoc,mul_assoc,<-mul_add,e.ff,mul_zero]
lemma six(U:q=1\/q=2){z y v:K}(M:z∈l.V)(hy:y∈l.V)(hv:v∈l.V)
  (vy:y≠v)(vz:v≠z)(D:K[X])(ls:l.L v∣l.L y*D)(Q:K[X])(ok:Q=p.FF z\/Q=p.dd g z)
  (w:Fin 6->K)(o:∀j,w j∈l.V)(O:Function.Injective w)
  (C:∀j k,(l.L (w j)).natDegree=(l.L (w k)).natDegree)
 {G:K[X]}(ga:G∣b.A z)(gb:G∣b.β z)
 (gf:g.t*G∣b.A z*p.dd g z+b.β z*p.FF z)
  (x:F)(W:0<v4 i x b.T)(lI:ℤ)(n:lI=0\/lI=2/\∀j,0<v4 i x (l.uhC (o j))/\v4 i x (f.a (w j))=1){H:K[X]}
  (u:∀a:K[X],GF i x a ((v4 i x (b.row (w 0) (l.sub (o 0))).E+1+lI)/2)->H∣a)
  (R:K[X])(rn:R≠0)(wa:v4 i x R=0)(rv: ∀j,l.L (w j)^2∣l.L (w 0)^2*R):
  g.t*H*l.uhC M*G∣b.ab7 z y*D*b.m (w 0)*R*Q:=by
 let S:=b.ab7 z y*D*Q
 choose c hc using rv
 have h0:c 0=R:=mul_left_cancel₀ (pow_ne_zero _ (l.ln (o 0))) (hc 0).symm
 let d:=v4 i x (b.row (w 0) (l.sub (o 0))).E
 have J (j:Fin 6):c j≠0:=right_ne_zero_of_mul (show l.L (w j)^2*c j≠0 by
  rw[<-hc];exact mul_ne_zero (pow_ne_zero _ (l.ln (o 0))) rn)
 have st (j:Fin 6):2*v4 i x (c j)+v4 i x (b.row (w j) (l.sub (o j))).E=d:=by
  have v:=congrArg (v4 i x) (hc j)
  rw[Kh i x (pow_ne_zero _ (l.ln (o 0))) rn,Kh i x (pow_ne_zero _ (l.ln (o j))) (J j),
    Qg i x (l.ln (o 0)),Qg i x (l.ln (o j))] at v
  have uv:=l.dsc (o j) (o 0) x W
  unfold d;omega
 have P (j:Fin 6):GF i x (c j^2*(b.row (w j) (l.sub (o j))).E) d:=by
  intro _
  rw[Kh i x (pow_ne_zero _ (J j)) (b.row _ _).en,Qg i x (J j)]
  have:=st j;omega
 have B (j:Fin 6):H∣c j*b.m (w j):=by
  apply u
  intro _
  rw[Kh i x (J j) (b.mn (l.sub (o j)))]
  have a:=st j
  have m:=l.blp (o j) x
  have nn:=FM i x (f.b (w j))
  have ll:=FM i x r.l
  have N:lI<=v4 i x (f.b (w j)):=by
   rcases n with he|⟨he,el⟩
   ·omega
   have:=(b.u9A (l.sub (o j)) x W (el j).1).1
   omega
  unfold d at a;omega
 have e (k:Fin 4->Fin 6):=l.jaF U M hy hv vy vz D ls Q ok _ _ ga gb gf
  (l.l8n M (fun j=>w (k j)) (fun j=>o _) (fun j=>c (k j)) _ (fun j=>hc (k j))
   x lI (by rcases n with h|⟨h,f⟩;exact .inl h;exact .inr ⟨h,fun a=>f (k a)⟩) d (fun j=>P _) u (fun j h=>C _ _))
  (hGw _ _ _ _ _ (fun j=>B (k j)))
  (hGw _ _ _ _ _ (fun j=>dvd_mul_of_dvd_right (B (k j)) _))
 have s:=lf9 U w O (fun j=>c j*b.m (w j)) (fun _=>1) (g.t*H*l.uhC M*G) S 1 (by simp)
  (fun _=>one_ne_zero)
  (fun k=>by simpa only[one_pow,mul_one,μ] using (e k).2)
  (fun k=>by simpa only[one_pow,mul_one,μ] using (e k).1)
 simp only[bID.mass,one_pow,Finset.prod_const_one,mul_one,h0] at s
 convert s using 1
 unfold S
 ring
def e49(y:K):=if hy:y∈l.V then (b.row y (l.sub hy)).E else 0
def bQu(_l:Pen b)(x:F)(z w:K):ℤ:=4*v4 i x (b.ab7 z w)
lemma f2a(x:F)(z w:K):0<=l.bQu x z w:=by
 exact mul_nonneg (by decide) (FM ..)
private lemma fOY{z:K}(d:z∈l.V)(x:F)
 (h:0<v4 i x (l.uhC d))(g:v4 i x (f.a z)=1)
 (j:v4 i x (b.row z (l.sub d)).E%4=0):
 v4 i x (b.β z)+1<=v4 i x (b.A z):=by
 let y:=b.row z (l.sub d)
 have n:=(DF.ukH i x h).1
 have m:v4 i x (y.D.gj 2)=1:=by rw[<-y.a];exact g
 let p:=y.c
 have e:=a1B i x (pow_ne_zero 4 p.an)
  (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr y.w.mn) y.D.GV) y.w.en)
  (mul_ne_zero aat (pow_ne_zero _ p.bn)) p.a4
 rw[Qg i x p.an,Kh i x (mul_ne_zero (C_ne_zero.mpr y.w.mn) y.D.GV) y.w.en,
   Kh i x (C_ne_zero.mpr y.w.mn) y.D.GV,aUp,Kh i x aat (pow_ne_zero _ p.bn),Qg i x p.bn,m,n] at e
 norm_num at e
 rw[b.βe (l.sub d),b.ae (l.sub d)]
 change v4 i x y.w.E%4=0 at j
 change v4 i x p.β+1<=v4 i x p.α
 clear*-e j
 by_contra k
 have:=e.2 (by omega)
 omega
private lemma ioa{z w:K}(d:z∈l.V)(g:w∈l.V)(x:F)
 (k:0<v4 i x b.T)(e:0<v4 i x (l.uhC d))(h:v4 i x (f.a z)=1)
 (j:v4 i x (b.row z (l.sub d)).E%4=0){G:K[X]}(p:G∣b.β z)
 (n:b.ab7 z w≠0):v4 i x G+2<=v4 i x (b.ab7 z w):=by
 have u:=l.fOY d x e h j
 have q:0<v4 i x (l.uhC g):=by rw[l.btR g d];exact e
 have m:v4 i x (f.a w)=1:=(b.sameA _ (l.sub g) _ (l.sub d) x k).trans h
 have o:=(b.cMW (l.sub g) (l.sub d) x k).trans j
 have t:=l.fOY g x q m o
 have r:=(b.cpg (l.sub d) (l.sub g) x e).2.2
 have s:=agM i x (b.βn (l.sub d)) p
 have c:GF i x (b.ab7 z w) (v4 i x G+2):=by
  rw[ab7,sub_eq_add_neg,CharTwo.neg_eq]
  exact(((a4 i x (b.A z)).mul (a4 i x (b.β w))).weaken (by omega)).add
   (((a4 i x (b.A w)).mul (a4 i x (b.β z))).weaken (by omega))
 exact c n
lemma loT(hq:q=1\/q=2)(ok:l.a0*l.c1+l.a1*l.c0≠0)
 {z:K}(d:z∈l.V)(U:Finset K)(card:U.card=40005)(sub:U⊆l.V.erase z)
 (wd:∀j∈U,∀k∈U,(l.L j).natDegree=(l.L k).natDegree)(x:F)(O:0< v4 i x b.T)
 (lI:ℤ)(J:lI=0\/lI=2/\0<v4 i x (l.uhC d)/\v4 i x (f.a z)=1):
 ∃M:K[X],M≠0/\g.t∣M*p.FF z/\g.t∣M*p.dd g z/\
   (lI=0->v4 i x (l.uhC d)<=v4 i x M) /\
   (lI=2->v4 i x (b.row z (l.sub d)).E%4=0->v4 i x (l.uhC d)<=v4 i x M) /\
   ∃w:ℤ,0<=w/\3*v4 i x (l.uhC d)<=w/\w%4=v4 i x (b.row z (l.sub d)).E%4 /\
   40000*(4*v4 i x M+8*v4 i x (l.uhC d)+4*((v4 i x (b.row z (l.sub d)).E+2)/4)+4*((w+1+lI)/2)-2*w)<=
   40000*(2*v4 i x b.B+2*v4 i x r.l)+∑w∈U,l.bQu x z w:=by
 obtain⟨G,gn,ga,gb,gf,kg⟩:=l.lu3 d x
 obtain⟨w,inj,su,lim,pay⟩:=lpA U card (l.bQu x z) (fun y=>v4 i x (l.L y)) (l.f2a x z)
 have c (j:Fin 6):w j∈l.V:=Finset.mem_of_mem_erase (sub (su j))
 have wz (j:Fin 6):w j≠z:=(Finset.mem_erase.mp (sub (su j))).1
 let L:=fun j=>l.L (w j)
 have n (j:Fin 6):L j≠0:=l.ln (c j)
 obtain⟨R,rn,rv,rd⟩:=mlZ i x L n lim
 obtain⟨u,un,uv,ud⟩:=nUj i x (n 1) (n 0) (lim 1)
 have m0:=b.mn (l.sub (c 0))
 have dn:=l.a2g hq ok d (c 0) (wz 0)
 have a0:=mul_ne_zero (mul_ne_zero dn un) m0
 have co (j k:Fin 6):=(wd _ (su j) _ (su k))
 let T:=l.uhC d
 have tn:T≠0:=Ox _
 have C:G*T∣b.ab7 z (w 0):=by
  obtain⟨ca,cb⟩:=b.u0B (l.sub d) (l.sub (c 0))
  exact dvd_sub (mul_dvd_mul ga cb) (by rw[mul_comm G T];exact mul_dvd_mul ca gb)
 obtain⟨P,ep⟩:T∣b.m (w 0):=(dvd_pow_self T (by decide:2≠0)).trans (l.mlJ d (c 0))
 have pn:P≠0:=right_ne_zero_of_mul (show T*P≠0 by rw[<-ep];exact m0)
 let N:=v4 i x (b.row (w 0) (l.sub (c 0))).E
 have mv:=l.blp (c 0) x
 have pp:(N+1)/2<=v4 i x P:=by
  rw[ep,Kh i x tn pn] at mv
  have ll:=FM i x r.l
  have bb:=FM i x (f.b (w 0))
  by_cases A:0<v4 i x T
  ·have wh:v4 i x T=1:=(DF.ukH i x A).2
   have bv:=(b.u9A (l.sub (c 0)) x O (by
    change 0<v4 i x (l.uhC (c 0));rw[l.btR (c 0) d];exact A)).1
   unfold N;omega
  unfold N;omega
 have e:lI=0\/lI=2/\∀j,0<v4 i x (l.uhC (c j))/\v4 i x (f.a (w j))=1:=by
  rcases J with t|⟨t,h,v⟩
  ·exact .inl t
  right;refine⟨t,fun j=>?_⟩
  rw[l.btR (c j) d,b.sameA _ (l.sub (c j)) _ (l.sub d) x O]
  exact⟨h,v⟩
 have wb:(N+1+lI)/2<=v4 i x (b.m (w 0)):=by
  have bb:=FM i x (f.b (w 0))
  have ll:=FM i x r.l
  have wf:lI<=v4 i x (f.b (w 0)):=by
   rcases e with he|⟨he,el⟩
   ·omega
   have:=(b.u9A (l.sub (c 0)) x O (el 0).1).1
   omega
  unfold N;omega
 obtain⟨H,hn,ho,univ⟩:=lOr x _ m0 wb
 have hd:H∣b.m (w 0):=univ _ (fun _=>wb)
 have ph:=l.six hq d (c 0) (c 1) (inj.ne (by decide)) (wz 1) u ud
 obtain⟨M,eM⟩:G*H*T∣b.ab7 z (w 0)*u*b.m (w 0)*R:=by
  rw[show G*H*T=G*T*H by ring]
  exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_mul_of_dvd_left C _) hd) _
 have an:=mul_ne_zero a0 rn
 rw[eM] at an
 have mn:=right_ne_zero_of_mul an
 have s (Q:K[X])(ok:Q=p.FF z\/Q=p.dd g z):g.t∣M*Q:=by
  have wa:=ph Q ok w c inj co ga gb gf x O lI e univ R rn rv rd
  rw[eM,show g.t*H*l.uhC d*G=G*H*T*g.t by unfold T;ring,mul_assoc (G*H*T) M Q] at wa
  exact(mul_dvd_mul_iff_left (mul_ne_zero (mul_ne_zero gn hn) tn)).mp wa
 have o:=congrArg (v4 i x) eM
 rw[Kh i x a0 rn,Kh i x (mul_ne_zero dn un) m0,Kh i x dn un,rv,uv,
  Kh i x (mul_ne_zero (mul_ne_zero gn hn) tn) mn,Kh i x (mul_ne_zero gn hn) tn,Kh i x gn hn] at o
 refine⟨M,mn,s _ (Or.inl rfl),s _ (Or.inr rfl),?_,?_,?_⟩
 ·intro S
  obtain⟨D,ed⟩:=univ P (fun _=>by rw[S,add_zero];exact pp)
  have wg:H*T∣b.m (w 0):=by rw[ep,ed,mul_comm H T,<-mul_assoc];exact dvd_mul_right _ _
  have cv:=agM i x dn C
  rw[Kh i x gn tn] at cv
  have bv:=agM i x m0 wg
  rw[Kh i x hn tn] at bv
  unfold T at *;omega
 ·intro wi he
  rcases J with zero|⟨_,A,wc⟩
  ·omega
  have we:=l.ioa d (c 0) x O A wc he gb dn
  have bv:=agM i x m0 hd
  have W:v4 i x T=1:=(DF.ukH i x A).2
  clear*-we bv W o
  unfold T at *
  omega
 have et:=b.uuz (l.sub (c 0)) x
 change _/\3*v4 i x (l.uhC (c 0))<=_ at et
 rw[l.btR (c 0) d] at et
 refine⟨N,FM ..,et.2,b.cMW (l.sub (c 0)) (l.sub d) x O,?_⟩
 have c1:=b.uig (w 0) (l.sub (c 0)) x O
 change _+2*v4 i x (l.uhC (c 0))<=_ at c1
 rw[l.btR (c 0) d] at c1
 rw[bQu] at pay
 unfold T at o
 unfold N at *
 omega
end
end Pen
end Batch
end adR
end TD
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFourthAbLift49
section UnitGroupOfFourthLinearJet47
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
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}(f:ubr S q)
noncomputable section
namespace TD
variable {f}{s:f.TD}
namespace adR
open ucb
variable {r:f.abH}{F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]{i:K →+* F}
variable {g:s.adR}{p:age (s:=s) r}
namespace Batch
lemma ltH(b:Batch g p i){z y:K}(a:z∈b.W)(f:y∈b.W)
  (j:b.ab7 z y≠0)(x:F)(k:0<v4 i x b.T):
  2*v4 i x (b.row z a).Δ+13*v4 i x (loc (DF.ueZ (b.row z a).D))<=4*v4 i x (b.ab7 z y)+v4 i x b.B:=by
 let u:=v4 i x (loc (DF.ueZ (b.row z a).D))
 let n:ℤ:=(2*v4 i x (b.row z a).Δ+13*u-v4 i x b.B+3)/4
 have m:=FM i x r.l
 have c (w:K)(h:w∈b.W)(r:K)(hr:r∈b.W):GF i x (b.A w*b.β r) n:=by
  apply((a4 _ _ _).mul (a4 i x (b.β r))).weaken
  obtain⟨paid,ee⟩:=b.cpi a h x k
  have v:u<=v4 i x (b.β r):=by
   by_cases d:0<u
   ·exact(DF.ukH i x d).2.le.trans (b.cpg a hr x d).2.2
   exact(le_of_not_gt d).trans (FM ..)
  unfold n
  unfold u at *
  omega
 have e:GF i x (b.ab7 z y) n:=by
  rw[ab7,sub_eq_add_neg,CharTwo.neg_eq]
  exact(c _ a _ f).add (c _ f _ a)
 have:=e j
 unfold n u at this
 omega
lemma ltD(b:Batch g p i){z y:K}(a:z∈b.W)(c:y∈b.W)
  (j:b.ab7 z y≠0)(x:F)(d:0<v4 i x b.T):
  2*v4 i x (b.row z a).Δ+6*v4 i x (loc (DF.ueZ (b.row z a).D))+
    v4 i x r.l+v4 i x (b.row z a).E+v4 i x (b.row y c).E-1<=4*v4 i x (b.ab7 z y)+v4 i x b.B:=by
 let u:=v4 i x (loc (DF.ueZ (b.row z a).D))
 let n:ℤ:=(2*v4 i x (b.row z a).Δ+6*u+v4 i x r.l+v4 i x (b.row z a).E+v4 i x (b.row y c).E+2-v4 i x b.B)/4
 have o:=(b.cpi a a x d).1
 have m:=(b.cpi a c x d).1
 have f:=((b.row y c).uwi i x).2 (b.row y c).bn
 rw[<-b.βe c] at f
 have k:=FM i x (b.row y c).E
 have h:=((b.row z a).uwi i x).2 (b.row z a).bn
 rw[<-b.βe a] at h
 have e:GF i x (b.ab7 z y) n:=by
  rw[ab7,sub_eq_add_neg,CharTwo.neg_eq]
  apply GF.add
  ·apply((a4 i x (b.A z)).mul (a4 i x (b.β y))).weaken
   unfold n u;omega
  apply((a4 i x (b.A y)).mul (a4 i x (b.β z))).weaken
  unfold n u;omega
 have:=e j
 unfold n u at this
 omega
lemma ltF(b:Batch g p i){z y:K}(a:z∈b.W)(f:y∈b.W)
 (l:(b.β y).natDegree<=(b.β z).natDegree):
  4*(b.ab7 z y).natDegree+2097163+8*(b.row z a).D.n3<=8*b.κ+4*(b.β z).natDegree:=by
 have c (w:K)(hw:w∈b.W):
   4*(b.u w).natDegree+2097163+8*(b.row z a).D.n3<=8*b.κ:=by
  have h:=(b.row w hw).meT b.k
  have j:(b.row w hw).D.n3=(b.row z a).D.n3:=by
   unfold kA.n3
   rw[b.orders w hw z a]
  rw[j,b.sameκ w hw,<-b.ue hw] at h
  exact h
 have e:b.ab7 z y=b.u z*b.β y-b.u y*b.β z:=by
  rw[ab7,b.au a,b.au f];ring
 rw[e]
 have d:=(natDegree_sub_le (b.u z*b.β y) (b.u y*b.β z)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
 have u:=c z a
 have v:=c y f
 omega
namespace Pen
variable {b:Batch g p i}(l:Pen b)
section
variable {U:Finset K}
lemma hSw(a:6<=U.card):
  ∃w:Fin 6->K,Function.Injective w/\∀j,w j∈U:=by
 obtain⟨w⟩:=Function.Embedding.nonempty_of_card_le
  (show Fintype.card (Fin 6)<=Fintype.card ↥U by simpa using a)
 exact⟨_,Subtype.val_injective.comp w.injective,fun j=>(w j).prop⟩
open bID
lemma jaN(t:q=1\/q=2)(o:U⊆l.V)(E:6<=U.card)
 (g:∀z∈U,∀y∈U,(l.L z).natDegree=(l.L y).natDegree):
 ∃R u v k:K[X],R≠0/\∀z∈U,R*(b.m z*p.BB z)=l.L z^2*(u+v*C (z^q)^2+k*C (z^q)^4):=by
 obtain⟨w,inj,hw⟩:=hSw E
 let x (j:Fin 6):=C ((w j)^q)
 let d (j:Fin 6):=l.L (w j)
 let m (j:Fin 6):=b.m (w j)*p.BB (w j)
 let c:=co x d m
 have f:∀i j,i≠j->IsUnit (bID.sq x i-bID.sq x j):=by
  intro i j ne
  have B:pick i≠pick j:=fun e=>ne (Fin.ext (congrArg (fun z:Fin 6=>z.val) e))
  exact uoh t (inj.ne B)
 refine⟨pivot x d,c 1,c 2,c 3,mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _=>
  pow_ne_zero _ (l.ln (o (hw (pick j))))) (eit _ f).ne_zero,?_⟩
 intro z A
 let r:Fin 4->K:=![z,w 0,w 1,w 2]
 have n (j:Fin 4):r j∈U:=by fin_cases j<;>simp[r,A,hw]
 have s:=l.fTB r (fun j=>o (n j)) (fun j k=>g _ (n j) _ (n k))
 have a:l.aLW r (fun j=>C ((r j)^q)^4)=0:=s.bb
 rw[drY] at a
 let y:Fin 4->K[X]:=![b.m z*p.BB z,l.L z^2,C (z^q)^2*l.L z^2,C (z^q)^4*l.L z^2]
 have D:(table x d m).updateRow 0 y=Matrix.of fun j:Fin 4=>
   ![Rz (b:=b) (r j),l.X0 r j,l.X1 r j,l.aLV r (fun j=>C ((r j)^q)^4) j]:=by
  ext j h:2
  fin_cases j<;>simp[r,table,y,bID.vec,Rz,x,d,m,X0,X1,aLV,-map_pow]
 change (Matrix.of fun j:Fin 4=>
   ![Rz (b:=b) (r j),l.X0 r j,l.X1 r j,l.aLV r (fun j=>C ((r j)^q)^4) j]).det=0 at a
 rw[<-D,<-cramer_transpose_apply,cramer_eq_adjugate_mulVec] at a
 change c ⬝ᵥ y=0 at a
 have e:c 0=pivot x d:=fTE x d m
 simp[dotProduct,Fin.sum_univ_four,y,e,-map_pow] at a
 rw[<-sub_eq_zero,sub_eq_add_neg,CharTwo.neg_eq]
 linear_combination a
end
section
lemma mfa(x:F){n:ℤ}(z:Fin 6->K[X])(b:∀j k,j≠k->IsUnit (z j-z k))
 (c:Fin 6->K[X])(h:∀j,GF i x ((vandermonde z) j ⬝ᵥ c) n)(a:Fin 6):
 GF i x (c a) n:=by
 let M:=vandermonde z
 have g:IsUnit M.det:=bID.eit z b
 have e:=g.ne_zero
 have l:v4 i x M.det=0:=by
  have w:=agM i x (one_ne_zero:(1:K[X])≠0) (show M.det∣(1:K[X]) from g.dvd)
  rw[bJW i x (by simp:((1:K[X]).map i).eval x≠0)] at w
  exact le_antisymm w (FM ..)
 have f:GF i x ((M.adjugate*ᵥ (M*ᵥ c)) a) n:=by
  change GF i x (∑j,M.adjugate a j*(M*ᵥ c) j) n
  exact Batch.cqK x _ _ _ (fun j _=>((PY i x _).mul (h j)).weaken (by omega))
 rw[Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec] at f
 change GF i x (M.det*c a) n at f
 intro d
 have u:=f (mul_ne_zero e d)
 rwa [Kh i x e d,l,zero_add] at u
def fwK(a b c d e r t:K[X])(m:Fin 4->K[X]):Fin 6->K[X]:=
 ![a*r*m 0+c*m 2,a*t*m 0+c*m 3,a*r*m 1+b*r*m 0+d*m 2,a*t*m 1+b*t*m 0+d*m 3,
  b*r*m 1+e*m 2,b*t*m 1+e*m 3]
def G60(c d e w:K[X]):=c+d*w^2+e*w^4
def djy(a b c d e r t:K[X])(m:Fin 4->K[X])(w:K[X]):=
 (a+b*w^2)*(r+w*t)*(m 0+w^2*m 1)+G60 c d e w*(m 2+w*m 3)
lemma lOm(x:F){n:ℤ}(z:Fin 6->K[X])(f:∀j k,j≠k->IsUnit (z j-z k))
 (a b c d e r t:K[X])(m:Fin 4->K[X])
 (h:∀j,GF i x (djy a b c d e r t m (z j)) n)(w:K[X]):
 GF i x (G60 c d e w*(r*m 3+t*m 2)) n:=by
 let y:=fwK a b c d e r t m
 have g (j:Fin 6):GF i x (y j) n:=by
  apply mfa x z f y _ j
  intro k
  convert h k using 1
  simp[vandermonde_apply,dotProduct,Fin.sum_univ_succ,y,fwK,djy,G60]
  ring
 have q (j k:Fin 6)(u:K[X]):GF i x ((t*y j+r*y k)*u) n:=by
  have p (v:K[X])(j:Fin 6):GF i x (v*y j) n:=((PY i x v).mul (g j)).weaken (by omega)
  exact(((p _ j).add (p _ k)).mul (PY i x _)).weaken (by omega)
 convert ((q 0 1 1).add (q 2 3 (w^2))).add (q 4 5 (w^4)) using 1
 simp[y,fwK,G60]
 linear_combination -(a+b*w^2)*(m 0+w^2*m 1)*r*t*CharTwo.two_eq_zero (R:=K[X])
end
section
def h₀60:=l.a0^4+jF*l.c0^4
def h₁60:=l.a1^4+jF*l.c1^4
lemma eKH{z:K}(c:z∈l.V):
 f.a z*b.m z^2=f.b z*l.L z^4*(l.h₀60+C (z^q)^4*l.h₁60)*r.l:=by
 have ae:=(b.row _ (l.sub c)).aeq
 have d:=(b.row _ (l.sub c)).beq
 rw[<-b.ae (l.sub c),<-b.βe (l.sub c),l.ae z c,l.ce z c,mul_pow,mul_pow,
  show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char_pow _ _ 2 2] at ae
 rw[<-b.me (l.sub c)] at d
 simp only[mul_pow] at ae
 unfold h₀60 h₁60
 linear_combination f.b z*r.l*ae+f.a z*d
variable {U:Finset K}
lemma mjf(t:q=1\/q=2)(o:U⊆l.V)(w:6<=U.card)
 (j:∀z∈U,∀y∈U,(l.L z).natDegree=(l.L y).natDegree):
 ∃A B c d e:K[X],∀z∈U,G60 c d e (Mt q z)≠0 /\
  f.a z*G60 c d e (Mt q z)=f.b z*((A+B*Mt q z^2)*((p.B 0)^2+Mt q z*(p.B 1)^2)):=by
 obtain⟨R,u,v,k,rn,h⟩:=l.jaN t o w j
 refine⟨R^2*r.l*l.h₀60,R^2*r.l*l.h₁60,u^2,v^2,k^2,?_⟩
 intro z g
 have e:=congrArg (fun a:K[X]=>a^2) (h z g)
 change (R*(b.m z*p.BB z))^2=(l.L z^2*(u+v*C (z^q)^2+k*C (z^q)^4))^2 at e
 have d:(R*(b.m z*p.BB z))^2=l.L z^4*G60 (u^2) (v^2) (k^2) (Mt q z):=by
  rw[e,mul_pow,add_pow_char _ _ 2,add_pow_char _ _ 2]
  unfold Mt G60;ring
 constructor
 ·intro s
  have n:=pow_ne_zero 2 (mul_ne_zero rn (mul_ne_zero (b.mn (l.sub (o g))) (b.row z (l.sub (o g))).bb))
  apply n
  rw[d,s,mul_zero]
 apply mul_left_cancel₀ (pow_ne_zero 4 (l.ln (o g)))
 unfold age.BB part at d
 rw[mul_pow,mul_pow,add_pow_char _ _ 2] at d
 unfold Mt at *
 linear_combination -f.a z*d+R^2*((p.B 0)^2+C (z^q)^2*(p.B 1)^2)*l.eKH (o g)
end
section
variable {U:Finset K}
section
def u3P(p:age (s:=s) r):Fin 4->K[X]:=![0,0,(p.B 1)^2,(p.B 0)^2]
lemma eh6(W:q=1\/q=2)(E:U⊆l.V)(sz:6<=U.card)
 (D:∀z∈U,∀y∈U,(l.L z).natDegree=(l.L y).natDegree)
 (m:Fin 4->K[X])(J:∀z∈U,g.t^2*b.B∣m ⬝ᵥ f.row z)
 {u:K}(v:u∈l.V):
 g.t^2*l.uhC v^2∣m ⬝ᵥ u3P p:=by
 obtain⟨A,B,c,d,e,eq⟩:=l.mjf W E sz D
 obtain⟨w,inj,hw⟩:=hSw sz
 have s:∀j k:Fin 6,j≠k->IsUnit (Mt q (w j)-Mt q (w k)):=fun _ _ ne=>uoh W (inj.ne ne)
 have O:l.uhC v≠0:=Ox _
 apply utX i (mul_ne_zero (pow_ne_zero _ g.tn) (pow_ne_zero _ O))
 intro x nz
 rw[Kh i x (pow_ne_zero _ g.tn) (pow_ne_zero _ O),Qg i x g.tn,Qg i x O]
 let τ:=v4 i x g.t
 let G:=v4 i x (l.uhC v)
 by_cases h:0<v4 i x b.T
 case neg=>
  have y:=b.uuz (l.sub v) x
  rw[b.sp,Kh i x (mul_ne_zero aat g.tn) (p.fn g _ b.hy),Kh i x aat g.tn] at h
  have:=FM i x (p.FF b.y)
  have:=FM i x g.t
  have:=FM i x jF
  have:=FM i x (m ⬝ᵥ u3P p)
  unfold uhC;dsimp at y
  omega
 let P (z:K):=G60 c d e (Mt q z)
 obtain⟨a,ha,lo⟩:=Finset.exists_min_image U (fun z=>v4 i x (P z)) (Finset.card_pos.mp (by omega))
 let n:=2*τ+2*G+v4 i x (P a)
 have r (z:K)(hz:z∈U):GF i x (djy A B c d e ((p.B 0)^2) ((p.B 1)^2) m (Mt q z)) n:=by
  intro nn
  let M:=djy A B c d e ((p.B 0)^2) ((p.B 1)^2) m (Mt q z)
  have N:f.b z*M=(m ⬝ᵥ f.row z)*P z:=by
   simp[M,djy,dotProduct,Fin.sum_univ_four,ubr.row,P,-map_pow]
   unfold Mt
   have R:=(eq z hz).2
   unfold Mt at R
   linear_combination -(m 0+C (z^q)^4*m 1)*R
  have F:=l.sub (E hz)
  have bn:=(b.row z F).aDh
  have mn:m ⬝ᵥ f.row z≠0:=by
   intro zn
   rw[zn,zero_mul] at N
   exact mul_ne_zero bn nn N
  have q0:=congrArg (v4 i x) N
  have H:M≠0:=nn
  rw[Kh i x bn H,Kh i x mn (eq z hz).1] at q0
  have hd:=agM i x mn (J z hz)
  rw[Kh i x (pow_ne_zero _ g.tn) b.bn,Qg i x g.tn] at hd
  have S:=b.uig z F x h
  change _+2*v4 i x (l.uhC (E hz))<=_ at S
  rw[l.btR (E hz) v] at S
  have lb:=lo _ hz
  change n<=v4 i x M
  unfold n τ G P at *;omega
 have Q:=lOm x (fun j=>Mt q (w j)) s A B c d e ((p.B 0)^2) ((p.B 1)^2) m
  (fun j=>r _ (hw j)) (Mt q a)
 have fr:m ⬝ᵥ u3P p=(p.B 0)^2*m 3+(p.B 1)^2*m 2:=by
  simp[u3P,dotProduct,Fin.sum_univ_four];ring
 rw[<-fr] at Q
 have o:=Q (mul_ne_zero (eq a ha).1 nz)
 rw[Kh i x (eq a ha).1 nz] at o
 change n<=v4 i x (P a)+_ at o
 unfold n τ G at o
 omega
end
section
lemma mlD{z:K}(g:z∈b.W)(j:Fin 4):(f.row z j).natDegree<=b.κ:=by
 let y:=b.row z g
 have e:cost y.D+r.l.natDegree=b.κ:=b.sameκ z g
 have h:=congrArg natDegree r.hl
 rw[natDegree_mul f.hn ah5.low,UZ] at h
 have p:=congrArg natDegree y.b
 rw[natDegree_mul f.hn y.aDh] at p
 obtain⟨a,d,_⟩:=afM y.D
 rw[<-y.a] at a
 norm_num[wY,cost] at a d e
 have m:(f.a z).natDegree<=b.κ:=by omega
 have o:(f.b z).natDegree<=b.κ:=by omega
 have c (n:ℕ){u:K[X]}(k:u.natDegree<=b.κ):(C (z^q)^n*u).natDegree<=b.κ:=
  natDegree_mul_le.trans (by rw[<-map_pow,natDegree_C,zero_add];exact k)
 fin_cases j
 ·exact m
 ·exact c _ m
 ·exact o
 ·exact c _ o
lemma mfo(A:Matrix (Fin 4) (Fin 4) K[X])(a:A.det≠0){z:K}(h:z∈b.W):
 ∃j:Fin 4,(A.updateRow j (u3P p)).det≠0:=by
 by_contra! c
 have zero:A.transpose.adjugate*ᵥ (u3P p)=0:=by
  funext j
  have e:=c j
  rw[<-cramer_transpose_apply,cramer_eq_adjugate_mulVec] at e
  exact e
 have v:=congrArg (fun u=>A.transpose*ᵥ u) zero
 rw[Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec,
   Matrix.mulVec_zero,Matrix.det_transpose] at v
 have n (j:Fin 4):u3P p j=0:=(mul_eq_zero.mp (congrFun v j)).resolve_left a
 have d:p.B 0=0:=sq_eq_zero_iff.mp (n 3)
 have f:p.B 1=0:=sq_eq_zero_iff.mp (n 2)
 exact(b.row z h).bb (by simp[age.BB,part,d,f])
lemma mKu(A:Matrix (Fin 4) (Fin 4) K[X])(a:∀j,∃z∈b.W,A j=f.row z)
 (j:Fin 4):
 let w:=max (p.B 0).natDegree (p.B 1).natDegree
 (A.updateRow j (u3P p)).det.natDegree<=3*b.κ+2*w:=by
 intro w
 rw[<-Matrix.det_transpose]
 apply(a2b _ (fun m=>if m=j then 2*w else b.κ) ?_).trans
 ·fin_cases j<;>simp[Fin.sum_univ_four]<;>omega
 intro u m
 rw[Matrix.transpose_apply]
 by_cases h:m=j
 ·subst m
  rw[ite_eq_left rfl,Matrix.updateRow_self]
  fin_cases u<;>simp[u3P,w,natDegree_pow]
 rw[ite_eq_right h,Matrix.updateRow_ne h]
 obtain⟨z,hz,eq⟩:=a m
 rw[eq]
 exact mlD hz _
lemma hUg(A:Matrix (Fin 4) (Fin 4) K[X])(j:Fin 4)(v:Fin 4->K[X]):
 (A.updateRow j v).det=A.transpose.adjugate j ⬝ᵥ v:=by
 rw[<-cramer_transpose_apply,cramer_eq_adjugate_mulVec]
 rfl
end
section
lemma l3F(E:q=1\/q=2)(m:U⊆l.V)(H:6<=U.card)
 (c:∀z∈U,∀y∈U,(l.L z).natDegree=(l.L y).natDegree)
 (G:¬(f.restrict (m.trans (l.sub.trans b.sub))).aAR)
 {z:K}(n:z∈l.V):
 let y:=b.row z (l.sub n)
 4*(y.D.n3:ℤ)+2*((g.t.natDegree:ℤ)+r.l.natDegree)+2097156+b.B.natDegree<=
 10*(b.κ:ℤ)+4*r.l.natDegree:=by
 intro y
 obtain⟨A,an,rows⟩:=(f.restrict (m.trans (l.sub.trans b.sub))).cpd G
 have v (j:Fin 4):∃z∈b.W,A j=f.row z:=by
  obtain⟨w,hw,ew⟩:=rows j
  exact⟨w,l.sub (m hw),ew⟩
 obtain⟨j,mn⟩:=mfo A an (l.sub n)
 have e (w:K)(hw:w∈U):g.t^2*b.B∣A.transpose.adjugate j ⬝ᵥ f.row w:=by
  rw[<-hUg]
  apply b.det60
  intro k
  by_cases h:k=j
  ·subst k;exact⟨w,l.sub (m hw),Matrix.updateRow_self ..⟩
  obtain⟨u,hu,eq⟩:=v k
  exact⟨u,hu,(Matrix.updateRow_ne h).trans eq⟩
 have s:=l.eh6 E m H c _ e n
 rw[<-hUg] at s
 have d:=natDegree_le_of_dvd s mn
 rw[natDegree_mul (pow_ne_zero _ g.tn) (pow_ne_zero _ (show l.uhC n≠0 from Ox _)),
   natDegree_pow,natDegree_pow,uhC,DF.urk] at d
 have o:=mKu A v j
 dsimp only at o
 have a (j:Fin 2):4*(p.B j).natDegree+2097156+b.B.natDegree<=
  2*(g.t.natDegree+r.l.natDegree)+4*b.κ:=by
  by_cases C:p.B j=0
  ·have:=p.cEk g b.B b.κ b.bn b.vd y
   rw[C,natDegree_zero];omega
  exact p.dhz g b.B b.κ b.bn b.vd j C
 have x:=a 0
 have J:=a 1
 unfold y
 omega
lemma lue(o:q=1\/q=2)(n:U⊆l.V)(v:6<=U.card)
 (g:∀z∈U,∀y∈U,(l.L z).natDegree=(l.L y).natDegree)
 (t:¬(f.restrict (n.trans (l.sub.trans b.sub))).aAR)
 {z:K}(c:z∈l.V):
 let y:=b.row z (l.sub c)
 192*b.κ+96*(b.β z).natDegree+72*b.B.natDegree+120*r.l.natDegree+36*y.E.natDegree+38*(DF.akY (f.a z)).natDegree+
   96*(p.BB z).natDegree+4800<48*y.J.natDegree+48*y.Δ.natDegree+604*y.D.n3+50331912:=by
 intro y
 obtain⟨h,u⟩:=b.u6S (l.sub c)
 have d:1000000*((b.κ:ℤ)-r.l.natDegree)+1155158*(r.l.natDegree:ℤ)-1107443*(y.D.n3:ℤ)-95867*((denominator (y.D.gj 2)).natDegree:ℤ)<288991000000:=by
  have row:=y.tail63.2.2.2.2.1
  have j:ub2.cost y.D+r.l.natDegree=b.κ:=b.sameκ z (l.sub c)
  have s:r.l.natDegree=y.D.n0+y.D.n1:=by rw[y.lh,ada,awS]
  have k:=y.D.hWF_lo
  unfold ub2.cost at j
  norm_num[wY] at j k
  omega
 have e:1000000*((b.κ:ℤ)-r.l.natDegree)+1127000*(r.l.natDegree:ℤ)-1068800*(y.D.n3:ℤ)-95867*((denominator (y.D.gj 2)).natDegree:ℤ)<289366000000:=by
  have row:=y.tail63.2.2.2.2.2.1
  have j:ub2.cost y.D+r.l.natDegree=b.κ:=b.sameκ z (l.sub c)
  have s:r.l.natDegree=y.D.n0+y.D.n1:=by rw[y.lh,ada,awS]
  have k:=y.D.hWF_lo
  unfold ub2.cost at j
  norm_num[wY] at j k
  omega
 have m:=(b.bM1 z (l.sub c)).bQq h (by positivity) u d e (b.dC0 (l.sub c)).1 (b.uty _ (l.sub c)) (by have:=b.cps (l.sub c);omega) (l.l3F o n v g t c)
 unfold y;omega
end
end
section
lemma l0e{j d B b l e y w c m:ℤ}
 (v:j<=1+e)(f:j%2=0)(r:0<=b)(t:0<=l)(s:0<=y)(u:0<=w)(q:0<=e)
 (k:0<y->y=1/\3<=w/\2<=b/\3<=e)
 (p:w%4=e%4)(o:2*m=b+l+e)(cap:b+2*y<=B)
 (bound:2*d+13*y<=4*c+B)(g:2*d+6*y+l+e+w-1<=4*c+B):
 48*j+48*d+412*y<=72*B+120*l+36*e+24*(4*c):=by
 by_cases a:0<y
 ·obtain⟨_,_,_,_⟩:=k a
  by_cases h:6<=e
  ·omega
  interval_cases e<;>omega
 by_cases n:e%2=1<;>omega
lemma lXa{j d B b l e y M m W w C U:ℤ}
 (q:j%2=0)(H:0<=b)(J:0<=l)(x:0<=y)(G:0<=d)(t:0<=e)
 (n:2*m=b+l+e)(cap:b+2*y<=B)
 (p:2*j+4*d+(if U=2 then 0 else y)<=4*M+b+2*e+3*l)
 (a:e%4=0->2*j+4*d+y<=4*M+b+2*e+3*l)
 (v:0<y->y=1/\2<=b)(L:0<=w)(N:3*y<=w)(s:3*y<=e)(o:w%4=e%4)
 (E:0<=C)(z:U=0\/U=2/\y=1)(D:0<y->U=2\/2<=C)
 (pay:40000*(4*M+8*y+4*((e+2)/4)+4*((w+1+U)/2)-2*w)<=40000*(2*B+2*l)+W):
 40000*(48*j+48*d+412*y)<=40000*(72*B+120*l+36*e+38*C)+24*W:=by
 have k:12*e+48*y+48*w+24*(e%2)<=96*((e+2)/4)+96*((w+1)/2):=by
  clear*-x s o v t
  by_cases c:e%4=1<;>omega
 rcases z with rfl|⟨rfl,rfl⟩
 ·simp only[show ¬(0:ℤ)=2 by decide,if_false] at p
  simp only[add_zero] at pay
  by_cases f:0<y
  ·have:=D f
   obtain⟨hy,_⟩:=v f
   have h:2*j+4*d+2<=4*M+b+2*e+3*l+e%2:=by clear*-n p hy;omega
   omega
  omega
 simp only[if_true] at p
 by_cases r:e%4=0
 ·have:=a r;omega
 have A:2*j+4*d+e%2<=4*M+b+2*e+3*l:=by clear*-n p;omega
 have u:(w+1+2)/2=(w+1)/2+1:=by omega
 have g:12*e+76+48*w<=96*((e+2)/4)+96*((w+1)/2)+24*(e%2):=by
  clear*-s o r t
  by_cases c:e%4=1<;>omega
 omega
lemma l0b(o:q=1\/q=2)(t:l.a0*l.c1+l.a1*l.c0≠0)
 {z:K}(c:z∈l.V)(U:Finset K)(card:U.card=40005)(sub:U⊆l.V.erase z)
 (x:F)(k:0<v4 i x b.T)(j:v4 i x (b.row z (l.sub c)).J<=1+v4 i x (b.row z (l.sub c)).E):
 let a:=b.row z (l.sub c)
 40000*(48*v4 i x a.J+48*v4 i x a.Δ+412*v4 i x (l.uhC c))<=
   40000*(72*v4 i x b.B+120*v4 i x r.l+36*v4 i x a.E)+24*∑w∈U,l.bQu x z w:=by
 intro a
 let d:=48*v4 i x a.J+48*v4 i x a.Δ+412*v4 i x (l.uhC c)
 let e:=72*v4 i x b.B+120*v4 i x r.l+36*v4 i x a.E
 have h (w:K)(hw:w∈U):d<=e+24*l.bQu x z w:=by
  obtain⟨ne,hy⟩:=Finset.mem_erase.mp (sub hw)
  have m:=b.ltD (l.sub c) (l.sub hy) (l.a2g o t c hy ne) x k
  have g:=b.ltH (l.sub c) (l.sub hy) (l.a2g o t c hy ne) x k
  have v:=b.uig z (l.sub c) x k
  have y:=FM i x a.E
  have C:=a.vmb i x
  have D:=a.cxC i x
  have L:=FM i x (l.uhC c)
  have G:=FM i x r.l
  have p:=FM i x (f.b z)
  have n:=FM i x (l.e49 w)
  unfold d e a at *
  rw[bQu]
  have u:0<v4 i x (l.uhC c)->v4 i x (l.uhC c)=1/\3<=v4 i x (l.e49 w)/\2<=v4 i x (f.b z)/\3<=v4 i x (b.row z (l.sub c)).E:=by
   intro h
   rw[e49,dite_eq_left hy]
   exact⟨(DF.ukH i x h).2,(b.cpg (l.sub c) (l.sub hy) x h).1,
    (b.u9A (l.sub c) x k h).1,(b.cpg (l.sub c) (l.sub c) x h).1⟩
  have A:=b.cMW (l.sub hy) (l.sub c) x k
  rw[e49,dite_eq_left hy] at n u
  exact l0e j D p G L n y u A C v g m
 have H:(∑ _∈U,d)<=(∑ _∈U,e)+∑w∈U,24*l.bQu x z w:=by
  rw[<-Finset.sum_add_distrib];exact Finset.sum_le_sum h
 rw[<-Finset.mul_sum,Finset.sum_const,Finset.sum_const,card,nsmul_eq_mul,nsmul_eq_mul] at H
 have p:=Finset.sum_nonneg (s:=U) (fun w _=>l.f2a x z w)
 change 40000*d<=40000*e+_
 omega
lemma uCsD(P:q=1\/q=2)(Q:l.a0*l.c1+l.a1*l.c0≠0)
 {z:K}(c:z∈l.V)(U:Finset K)(card:U.card=40005)(sub:U⊆l.V.erase z)
 (G:∀j∈U,∀k∈U,(l.L j).natDegree=(l.L k).natDegree)(x:F):
 let a:=b.row z (l.sub c)
 40000*(48*v4 i x a.J+48*v4 i x a.Δ+412*v4 i x (l.uhC c))<=
   40000*(72*v4 i x b.B+120*v4 i x r.l+36*v4 i x a.E+38*v4 i x (DF.akY (f.a z))+96*v4 i x (p.BB z))+
   24*∑w∈U,(4*v4 i x (b.ab7 z w)):=by
 intro a
 have vc:=FM i x (DF.akY (f.a z))
 have C:=b.uuz (l.sub c) x
 dsimp only at C
 have e:=FM i x a.E
 have d:=FM i x a.Δ
 have w:=FM i x (p.BB z)
 have t:=FM i x b.T
 have ll:=FM i x r.l
 have bb:=FM i x b.B
 have n:=ar3 i x
 have j:=a.cxC i x
 by_cases h:0< v4 i x b.T
 ·change _<=_+24*∑w∈U,l.bQu x z w
  by_cases O:1+v4 i x a.E<v4 i x a.J
  ·have n0:=FM i x (l.uhC c)
   obtain⟨lI,good,pa,xx⟩:∃t:ℤ,(t=0\/t=2/\0<v4 i x (l.uhC c)/\v4 i x (f.a z)=1) /\
    (t=0\/t=2/\v4 i x (l.uhC c)=1) /\
    (0<v4 i x (l.uhC c)->t=2\/2<=v4 i x (DF.akY (f.a z))):=by
     by_cases o:0<v4 i x (l.uhC c)/\v4 i x (f.a z)=1
     ·exact⟨2,.inr ⟨rfl,o.1,o.2⟩,.inr ⟨rfl,(DF.ukH i x o.1).2⟩,fun _=>.inl rfl⟩
     refine⟨0,.inl rfl,.inl rfl,?_⟩
     intro R
     right
     have na:=(a.w.u9E i x R).1
     rw[<-a.a] at na
     have cr:=l.cpA c x
     dsimp only[aoN] at cr
     omega
   obtain⟨M,mn,fd,dd,rt,rt79,ew,wn,wy,epay,pay⟩:=l.loT P Q c U card sub G x h lI good
   have u:2*v4 i x a.J+4*v4 i x a.Δ+(if lI=2 then 0 else v4 i x (l.uhC c))<=
      4*v4 i x M+v4 i x (f.b z)+2*v4 i x a.E+3*v4 i x r.l:=by
    split
    ·have vv:=ar3 i x
     have:=a.high i x (by omega) mn fd dd
     omega
    exact a.f9X i x O mn fd dd (rt (by omega))
   have v:=b.uig z (l.sub c) x h
   change _+2*v4 i x (l.uhC c)<=_ at v
   have n0:=FM i x (l.uhC c)
   have m:=a.vmb i x
   have tr:0<v4 i x (l.uhC c)->v4 i x (l.uhC c)=1/\2<=v4 i x (f.b z):=by
    intro q
    exact⟨(DF.ukH i x q).2,(b.u9A (l.sub c) x h q).1⟩
   have s:v4 i x a.E%4=0->
     2*v4 i x a.J+4*v4 i x a.Δ+v4 i x (l.uhC c)<=
     4*v4 i x M+v4 i x (f.b z)+2*v4 i x a.E+3*v4 i x r.l:=by
    intro N
    apply a.f9X i x O mn fd dd
    rcases pa with z0|⟨z2,_⟩
    ·exact rt z0
    exact rt79 z2 N
   have D:=lXa j (FM i x (f.b z)) ll n0 d e m v u s tr wn wy C.2 epay vc pa xx pay
   omega
  have wa:3*v4 i x (l.uhC c)<=v4 i x a.E:=C.2
  have p0:=l.l0b P Q c U card sub x h (le_of_not_gt O)
  change 40000*(48*v4 i x a.J+48*v4 i x a.Δ+412*v4 i x (l.uhC c))<=
   40000*(72*v4 i x b.B+120*v4 i x r.l+36*v4 i x a.E)+_ at p0
  omega
 ·have sn:40005*((v4 i x a.E+2)/4)<=∑w∈U,v4 i x (b.ab7 z w):=by
   have H (w:K)(hw:w∈U):(v4 i x a.E+2)/4<=v4 i x (b.ab7 z w):=by
    obtain⟨ne,hy⟩:=Finset.mem_erase.mp (sub hw)
    have D:GF i x (b.ab7 z w) ((v4 i x a.E+2)/4):=by
     obtain⟨va,vb⟩:=a.uwi i x
     rw[ab7,sub_eq_add_neg,CharTwo.neg_eq,b.ae (l.sub c),b.βe (l.sub c)]
     exact(va.mul (PY i x (b.β w))).weaken (by omega) |>.add
       (((PY i x (b.A w)).mul vb).weaken (by omega))
    exact D (l.a2g P Q c hy ne)
   have q:=Finset.sum_le_sum H
   rw[Finset.sum_const,card,nsmul_eq_mul] at q
   exact q
  rw[<-Finset.mul_sum]
  have W:v4 i x b.T=0:=by omega
  have u:=b.outside (l.sub c) x W
  rw[b.sp,Kh i x (mul_ne_zero aat g.tn) (p.fn g _ b.hy),Kh i x aat g.tn] at W
  have g0:=FM i x (p.FF b.y)
  have g1:=FM i x g.t
  have v:=a.vj i x
  unfold a uhC at *
  by_cases S:v4 i x (b.row z (l.sub c)).E=1<;>omega
end
section
def umF(w:K):Finset F:=if h:w∈l.V then
 let a:=b.row w (l.sub h)
 ((a.J.map i).roots.toFinset∪(a.Δ.map i).roots.toFinset)∪((l.uhC h).map i).roots.toFinset
 else ∅
def biw:Finset F:=l.V.biUnion l.umF
lemma jUS{z:K}(e:z∈l.V)(U:Finset K)(card:U.card=40005)(sub:U⊆l.V.erase z)
 (f:∀w∈U,(b.β w).natDegree<=(b.β z).natDegree):
 (∑x∈l.biw,∑w∈U,(4*v4 i x (b.ab7 z w)))<=
 40000*(8*(b.κ:ℤ)-2097163-8*((b.row z (l.sub e)).D.n3:ℤ)+4*((b.β z).natDegree:ℤ)+200):=by
 rw[Finset.sum_comm]
 let d:ℤ:=8*(b.κ:ℤ)-2097163-8*((b.row z (l.sub e)).D.n3:ℤ)+4*((b.β z).natDegree:ℤ)
 have c (w:K)(hw:w∈U):
   (∑x∈l.biw,(4*v4 i x (b.ab7 z w)))<=d:=by
  rw[<-Finset.mul_sum]
  have h:=b.ltF (l.sub e) (l.sub (Finset.mem_of_mem_erase (sub hw))) (f w hw)
  have:=ajY i (b.ab7 z w) l.biw
  unfold d at *
  omega
 have q:=Finset.sum_le_sum c
 rw[Finset.sum_const,card,nsmul_eq_mul] at q
 have g:=b.βdg (l.sub e)
 have j:=(b.bM1 z (l.sub e)).aKA.1
 let a:=b.row z (l.sub e)
 unfold d at *
 omega
lemma mMn(m:q=1\/q=2)(o:l.a0*l.c1+l.a1*l.c0≠0)
 {z:K}(c:z∈l.V)(U:Finset K)(card:U.card=40005)(sub:U⊆l.V.erase z)
 (d:∀j∈U,∀k∈U,(l.L j).natDegree=(l.L k).natDegree)
 (n:∀w∈U,(b.β w).natDegree<=(b.β z).natDegree):
 let y:=b.row z (l.sub c)
 48*y.J.natDegree+48*y.Δ.natDegree+604*y.D.n3+50331912<=
  192*b.κ+96*(b.β z).natDegree+72*b.B.natDegree+120*r.l.natDegree+36*y.E.natDegree+38*(DF.akY (f.a z)).natDegree+
    96*(p.BB z).natDegree+4800:=by
 intro y
 have g:((y.J.map i).roots.toFinset∪(y.Δ.map i).roots.toFinset) ∪
   ((l.uhC c).map i).roots.toFinset⊆l.biw:=by
  have e:l.umF z⊆l.biw:=Finset.subset_biUnion_of_mem l.umF c
  rw[umF,dite_eq_left c] at e;exact e
 have A:=am7 i y.J l.biw (Finset.subset_union_left.trans (Finset.subset_union_left.trans g))
 have v:=am7 i y.Δ l.biw (Finset.subset_union_right.trans (Finset.subset_union_left.trans g))
 have t:=am7 i (l.uhC c) l.biw (Finset.subset_union_right.trans g)
 have u:(l.uhC c).natDegree=y.D.n3:=DF.urk
 rw[u] at t
 have h:=Finset.sum_le_sum (s:=l.biw) fun x _=>l.uCsD m o c U card sub d x
 have q:=l.jUS c U card sub n
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at h q
 have:=ajY i b.B l.biw
 have:=ajY i r.l l.biw
 have:=ajY i (DF.akY (f.a z)) l.biw
 have:=ajY i y.E l.biw
 have:=ajY i (p.BB z) l.biw
 unfold y at *
 omega
end
end Pen
end Batch
end adR
end TD
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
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
namespace ubr
open TD
variable {S:Finset K}{q:ℕ}(f:ubr S q)
lemma hJT{u v:K->K[X]}{i j:ℕ}(c:ueG S i u)(d:ueG S j v)
  {U:Finset K}(a:U⊆S)(g:i< U.card)(h:j< U.card)
  (e:∀z∈U,u z=v z): ∀z∈S,u z=v z:=by
 intro z b
 rw[c.interpolate a g z b,d.interpolate a h z b]
 exact Finset.sum_congr rfl fun y f=>by rw[e _ f]
lemma fqX(j:ueG S 84 f.a)(k:ueG S 84 (fun z=>f.H*f.b z))
  (l:q=1\/q=2){U:Finset K}(c:U⊆S)(m:100<=U.card)
  (d:(f.restrict c).aAR):f.aAR:=by
 obtain⟨A,B,C0,D0,n,e⟩:=d
 have x:=ueG.scalar (S:=S) q
 have u:=(ueG.const (S:=S) f.H).mul (j.mul ((ueG.const A).add
   ((x.pow 4).mul (ueG.const B))))
 have v:=k.mul ((ueG.const C0).add ((x.pow 2).mul (ueG.const D0)))
 refine⟨A,B,C0,D0,n,?_⟩
 have r:=hJT u v c (by omega) (by omega)
 intro z h
 apply mul_left_cancel₀ f.hn
 rw[<-mul_assoc f.H (f.b z)]
 apply r _ z h
 intro y g
 rw[mul_assoc f.H (f.b y)]
 exact congrArg (fun x:K[X]=>f.H*x) (e y g)
lemma lMX(j:ueG S 84 f.a)(k:ueG S 84 (fun z=>f.H*f.b z))
  (l:q=1\/q=2){U:Finset K}(c:U⊆S)(m:100<=U.card)
  (d:(f.restrict c).Linear):f.Linear:=by
 obtain⟨A,B,C0,n,e⟩:=d
 have x:=ueG.scalar (S:=S) q
 have u:=(ueG.const (S:=S) f.H).mul (j.mul ((ueG.const A).add
   ((x.pow 2).mul (ueG.const B))))
 have v:=k.mul (ueG.const C0)
 refine⟨A,B,C0,n,?_⟩
 have r:=hJT u v c (by omega) (by omega)
 intro z h
 apply mul_left_cancel₀ f.hn
 rw[<-mul_assoc f.H (f.b z)]
 apply r _ z h
 intro y g
 rw[mul_assoc f.H (f.b y)]
 exact congrArg (fun x:K[X]=>f.H*x) (e y g)
end ubr
section
attribute [local irreducible] jF
set_option maxHeartbeats 1300000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}{f:ubr S q}
noncomputable section
namespace TD
variable {s:f.TD}
namespace adR
variable (g:s.adR){r:f.abH}(p:age (s:=s) r)
open ucb
namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]{i:K →+* F}
variable {g:s.adR}{p:age (s:=s) r}(b:Batch g p i)
namespace Pen
variable {b:Batch g p i}(l:Pen b)
section
lemma isW(j:q=1\/q=2)(s:l.a0*l.c1+l.a1*l.c0≠0)
 (t:ueG S 84 f.a)(u:ueG S 84 (fun z=>f.H*f.b z)):f.aAR:=by
 obtain⟨U,su,sz,abl⟩:=l.hTh
 by_contra r
 have n:¬(f.restrict (su.trans (l.sub.trans b.sub))).aAR:=
  fun h=>r (f.fqX t u j _ (by omega) h)
 have v:ueG l.V (max 0 (q+0)) (fun z=>l.c0+C (z^q)*l.c1):=
  (ueG.const _).add ((ueG.scalar q).mul (ueG.const _))
 obtain⟨V,sv,EV,sc⟩:=v.fvG su (Finset.card_pos.mp (by omega))
 obtain⟨z,hz⟩:=Finset.card_pos.mp (show 0<V.card by omega)
 have d:=sv.trans su
 have x:=Finset.card_erase_of_mem hz
 obtain⟨A,sa,card⟩:=Finset.exists_subset_card_eq (show 40005<=(V.erase z).card by omega)
 have c:A⊆V:=sa.trans (Finset.erase_subset _ _)
 have sub:A⊆l.V.erase z:=by
  intro w e
  exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (sa e)).1,d (c e)⟩
 have k (w:K)(e:w∈A):(b.β w).natDegree<=(b.β z).natDegree:=by
  have ce (a:K)(g:a∈V):(b.β a).natDegree=(l.L a).natDegree+(l.c0+C (a^q)*l.c1).natDegree:=by
   have o:=b.βn (l.sub (d g))
   rw[l.ce a (d g)] at o ⊢
   exact natDegree_mul (l.ln (d g)) (right_ne_zero_of_mul o)
  rw[ce _ (c e),ce _ hz,abl _ (sv (c e)) _ (sv hz),sc _ (c e) _ hz]
 have m:=l.mMn j s (d hz) A card sub
  (fun _ g _ p=>abl _ (sv (c g)) _ (sv (c p))) k
 exact(not_lt_of_ge m) (l.lue j su (by omega) abl n (d hz))
end
section
def cost:=(l.a0^4+jF*l.c0^4)*r.l
lemma kO(k:l.a1=0/\l.c1=0){z:K}(c:z∈l.V):
  f.a z*b.m z^2=f.b z*l.L z^4*l.cost:=by
 have ae:=(b.row _ (l.sub c)).aeq
 have d:=(b.row _ (l.sub c)).beq
 rw[<-b.ae (l.sub c),<-b.βe (l.sub c),l.ae z c,l.ce z c,k.1,k.2,mul_zero,
  add_zero,add_zero] at ae
 rw[<-b.me (l.sub c)] at d
 unfold cost
 linear_combination f.b z*r.l*ae+f.a z*d
include l in
lemma iFz(d:q=1\/q=2)(h:ueG S 84 f.a)(j:ueG S 84 (fun z=>f.H*f.b z)):
 f.aAR:=by
 rcases l.kind with k|g
 case inr=>exact l.isW d g h j
 obtain⟨W,sub,sz,R,U,V,rn,eq⟩:=l.ikX d k
 apply f.fqX h j d (sub.trans (l.sub.trans b.sub)) sz
 refine⟨U^2,V^2,R^2*l.cost*(p.B 0)^2,R^2*l.cost*(p.B 1)^2,?_,?_⟩
 ·obtain⟨z,c⟩:=Finset.card_pos.mp (by omega:0< W.card)
  have o:=mul_ne_zero rn (mul_ne_zero (b.mn (l.sub (sub c))) (b.row z (l.sub (sub c))).bb)
  by_cases u:U=0
  ·have v:V≠0:=by
    intro e
    apply o
    rw[eq z c,e,u,mul_zero,add_zero,mul_zero]
   exact Or.inr (Or.inl (pow_ne_zero _ v))
  ·exact Or.inl (pow_ne_zero _ u)
 ·intro z c
  change f.a z*(U^2+C (z^q)^4*V^2)=f.b z*_
  have e:=congrArg (fun x:K[X]=>x^2) (eq z c)
  change (R*(b.m z*p.BB z))^2=(l.L z^2*(U+C (z^q)^2*V))^2 at e
  rw[mul_pow (l.L z^2),add_pow_char _ _ 2] at e
  have n:=l.kO k (sub c)
  apply mul_left_cancel₀ (pow_ne_zero 4 (l.ln (sub c)))
  unfold age.BB part at e
  rw[mul_pow,mul_pow,add_pow_char _ _ 2] at e
  linear_combination -f.a z*e+R^2*((p.B 0)^2+C (z^q)^2*(p.B 1)^2)*n
end
end Pen
end Batch
end adR
namespace adR
variable (g:s.adR){r:f.abH}(p:age (s:=s) r)
open ucb
end adR
lemma iuU(s:f.TD)(a:f.atD)(c:f.utM)
  (k:q=1\/q=2)(A:10000000000<=S.card)(d:∀j,s.T j=0):
  ∃U:Finset K,∃sub:U⊆S,500000000<=U.card/\(f.restrict sub).aAR:=by
 rcases s.id3 a c k A d with m|⟨t,g,U,sub,C,n⟩
 ·exact m
 by_cases e:(f.restrict sub).aAR
 ·exact⟨U,sub,by omega,e⟩
 obtain⟨r,wt,orders,h⟩:=g.lgV a.1 c
 obtain⟨x,hx,y,hy,ne⟩:=Finset.one_lt_card.mp (show 1< S.card by omega)
 obtain⟨aIp,_,_,rows⟩:=a
 have u (z:K)(o:z∈S):=(rows z o).1
 obtain⟨p⟩:=g.parts r (g.fRF r aIp k hx hy (u x hx) (u y hy) ne)
 choose data st kord using h p
 obtain⟨b⟩:=g.lhZ p (algebraMap K (AlgebraicClosure K)) U sub C n e c.1 c.2.1 data wt st
  (fun z o w B=>(kord z o).trans (kord w B).symm)
 by_cases v:(f.restrict b.sub).aAR
 ·exact⟨b.W,b.sub,by have:=b.card;omega,v⟩
 obtain⟨l⟩:=b.aJ1 v k
 exact⟨S,Finset.Subset.refl _,by omega,l.iFz k c.1 c.2.1⟩
end TD
end
end ubr
end
section
attribute [local irreducible] jF
section
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace ubr
variable {S:Finset K}{q:ℕ}(f:ubr S q)
lemma lgU(a:f.atD)(_wider:f.axo)(c:f.utM)
  (d:q=1\/q=2)(e:10000000000<=S.card):
  ∃U:Finset K,∃sub:U⊆S,100000000<=U.card/\(f.restrict sub).aAR:=by
 apply f.hSB a c.1 c.2.1 d e
 intro s b
 obtain⟨U,sub,sz,dep⟩:=s.iuU a c d e b
 exact⟨U,sub,by omega,dep⟩
end ubr
end
section
set_option maxHeartbeats 960000
namespace ubr
open V47
variable {S:Finset K}{q:ℕ}(f:ubr S q)
lemma lRY(l:f.atD)(m:f.axo)(c:f.urN\/f.utM)
  (n:q=1\/q=2)(p:10000000000<=S.card)
  (j: ∃den:ℕ,∀z∈S,(sY.denominator (f.a z)).natDegree=den):f.Linear:=by
 have e:TD.ueG S 84 f.a/\TD.ueG S 84 (fun z=>f.H*f.b z):=
  c.elim (fun h=>⟨h.1,h.2.1⟩) (fun h=>⟨h.1,h.2.1⟩)
 have o:=c.elim (fun g=>f.lSh l m g n p)
  (fun r=>f.lgU l m r n p)
 obtain⟨U,sub,sz,dep⟩:=o
 have d:=f.fqX e.1 e.2 n sub (by omega) dep
 obtain⟨J,k,s,_,_,_,lin⟩:=f.l2e n (by omega) d l m c j
 exact f.lMX e.1 e.2 n k (by omega) lin

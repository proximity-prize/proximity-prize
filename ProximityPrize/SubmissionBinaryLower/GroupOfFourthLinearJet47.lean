import ProximityPrize.SubmissionBinaryLower.MuFive65
import ProximityPrize.SubmissionBinaryLower.AbPencil60
set_option Elab.async false
set_option linter.all false
section UnitMuEnd60
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1300000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}{f:ubr S q}
noncomputable section
namespace udK
variable {s:f.udK}
namespace Square
variable (g:s.Square){r:f.Rich}(p:Parts (s:=s) r)
open ucb
namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]{i:K →+* F}
variable {g:s.Square}{p:Parts (s:=s) r}(b:Batch g p i)
namespace Pen
variable {b:Batch g p i}(l:Pen b)
section
theorem ln{z:K}(h:z∈l.V):l.L z≠0:=by
 intro e
 apply b.βn (l.sub h)
 rw[l.ce z h,e,zero_mul]
def d(g:s.Square)(p:Parts (s:=s) r)(j:Fin 2):=g.h j+p.B j
def u0:=l.a0^2*p.A 0^2+Ndom*l.c0^2*(d g p 0)^2
def u1:=l.a0^2*p.A 1^2+l.a1^2*p.A 0^2+
 Ndom*(l.c0^2*(d g p 1)^2+l.c1^2*(d g p 0)^2)
def u2:=l.a1^2*p.A 1^2+Ndom*l.c1^2*(d g p 1)^2
theorem de(z:K):p.dd g z=d g p 0+C (z^q)*d g p 1:=by
 unfold Parts.dd d hz Parts.BB part;ring
theorem second(z:K)(h:z∈l.V):
  g.t^2∣l.u0*(l.L z)^2+l.u1*(C (z^q)^2*l.L z^2)+l.u2*(C (z^q)^4*l.L z^2)+
   (g.t*g.h 0)*b.m z+(g.t*g.h 1)*(C (z^q)*b.m z):=by
 have hz:=l.sub h
 have e:=(b.row _ hz).first.2
 rw[<-b.ae hz,<-b.βe hz,<-b.me hz,l.ae z h,l.ce z h,de] at e
 convert e using 1
 unfold u0 u1 u2 Parts.FF Square.hz part
 simp only[mul_pow,add_pow_char _ _ 2]
 ring
def μ(u v w a:Fin 4->K[X]):=
 (Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]).det
theorem uASV(M D H E R:K[X])(x:F)
 (unit:IsUnit M.derivative)(eq:D^2+M*H^4=E*R):
 At4 i x D (v4 i x E/2)/\At4 i x (H^4) (v4 i x E-1) /\
    (v4 i x E%4=3\/1<=v4 i x M->At4 i x D ((v4 i x E+1)/2)):=by
 let n:=v4 i x E
 have z:At4 i x (E*R) n:=((a4 i x E).mul (a40 i x R)).weaken (by unfold n;omega)
 have e:=congrArg derivative eq
 rw[derivative_add,uc9,zero_add,derivative_mul,ufG,
  mul_zero,add_zero] at e
 have h:At4 i x (H^4) (n-1):=by
  obtain⟨Q,hQ⟩:=(unit.dvd:M.derivative∣(1:K[X]))
  have eq:H^4=(E*R).derivative*Q:=by rw[<-e,mul_right_comm,<-hQ,one_mul]
  rw[eq]
  exact(z.deriv.mul (a40 i x _)).weaken (by omega)
 have d:At4 i x (D^2) (n-1):=by
  rw[show D^2=E*R+M*H^4 by rw[<-eq,add_assoc,CharTwo.add_self_eq_zero,add_zero]]
  exact(z.weaken (by omega)).add (((a40 i x M).mul h).weaken (by omega))
 refine⟨?_,h,?_⟩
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
   exact((a40 i x M).mul four).weaken (by omega)
  exact((a4 i x M).mul h).weaken (by omega)
 have dt:At4 i x (D^2) n:=by
  rw[show D^2=E*R+M*H^4 by rw[<-eq,add_assoc,CharTwo.add_self_eq_zero,add_zero]]
  exact z.add hg
 have v:=dt (pow_ne_zero 2 dn)
 rw[vpow i x dn] at v
 unfold n at v
 omega
theorem uBEm{z:K}(hz:z∈b.W)(D H:K[X])(x:F)
 (ed:(b.row z hz).A^2*p.FF z^2+Ndom*(b.row z hz).β^2*(p.dd g z)^2+
    (b.row z hz).m*g.hz z*g.t=g.t^2*D)
 (eh:(b.row z hz).A*p.dd g z+(b.row z hz).β*p.FF z=g.t*H):
 At4 i x D (v4 i x (b.row z hz).E/2)/\At4 i x (H^4) (v4 i x (b.row z hz).E-1) /\
    (v4 i x (b.row z hz).E%4=3\/1<=v4 i x Ndom->At4 i x D ((v4 i x (b.row z hz).E+1)/2)):=by
 let y:=b.row z hz
 have md:IsUnit Ndom.derivative:=by rw[y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
 have ae:(C y.w.γ)^2*f.a z*y.E=y.A^4+Ndom*y.β^4:=by
  rw[<-map_pow,y.w.mg,<-y.w.md,y.aeq]
 have row:=s.vz_dvd z y.hz
 rw[g.dn,g.uz_sq] at row
 obtain⟨P,ep⟩:=row
 change y.A^2*p.FF z^2+Ndom*y.β^2*(p.dd g z)^2+C y.w.γ*y.c.n*g.hz z*g.t=g.t^2*D at ed
 change y.A*p.dd g z+y.β*p.FF z=g.t*H at eh
 apply uASV Ndom D H y.E ((C y.w.γ)^2*r.l*P) x md
 apply mul_left_cancel₀ (pow_ne_zero 4 g.tn)
 have w:=uAdt y.A y.β (p.FF z) (p.dd g z) Ndom (C y.w.γ) y.c.n (g.hz z) g.t
 rw[ed,eh,<-ae,<-p.jet g z,y.mm] at w
 linear_combination w+(C y.w.γ)^2*y.E*r.l*g.t^2*ep
theorem uAla{z:K}(h:z∈l.V)(D:K[X])
 (eq:l.u0*(l.L z)^2+l.u1*(C (z^q)^2*l.L z^2)+l.u2*(C (z^q)^4*l.L z^2)+
    (g.t*g.h 0)*b.m z+(g.t*g.h 1)*(C (z^q)*b.m z)=g.t^2*D)(x:F):
 At4 i x D (v4 i x (b.row z (l.sub h)).E/2) /\
 (v4 i x (b.row z (l.sub h)).E%4=3\/1<=v4 i x Ndom->At4 i x D ((v4 i x (b.row z (l.sub h)).E+1)/2)):=by
 have hz:=l.sub h
 let y:=b.row z hz
 obtain⟨H,eh⟩:=y.first.1
 have ed:y.A^2*p.FF z^2+Ndom*y.β^2*(p.dd g z)^2+C y.w.γ*y.c.n*g.hz z*g.t=g.t^2*D:=by
  change _+y.m*g.hz z*g.t=_
  unfold y
  rw[<-b.ae hz,<-b.βe hz,<-b.me hz,l.ae z h,l.ce z h,de]
  convert eq using 1
  unfold u0 u1 u2 Parts.FF Square.hz part
  simp only[mul_pow,add_pow_char _ _ 2]
  ring
 have j:=uBEm hz D H x ed eh
 exact⟨j.1,j.2.2⟩
theorem lowD80{z:K}(hz:z∈b.W)(D H:K[X])(x:F)
 (ed:(b.row z hz).A^2*p.FF z^2+Ndom*(b.row z hz).β^2*(p.dd g z)^2+
    (b.row z hz).m*g.hz z*g.t=g.t^2*D)
 (eh:(b.row z hz).A*p.dd g z+(b.row z hz).β*p.FF z=g.t*H):
 1<=v4 i x Ndom->At4 i x D ((v4 i x (b.row z hz).E+v4 i x r.l+1)/2):=by
 intro hx
 let y:=b.row z hz
 have md:IsUnit Ndom.derivative:=by rw[y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
 have ae:(C y.w.γ)^2*f.a z*y.E=y.A^4+Ndom*y.β^4:=by
  rw[<-map_pow,y.w.mg,<-y.w.md,y.aeq]
 have row:=s.vz_dvd z y.hz
 rw[g.dn,g.uz_sq] at row
 obtain⟨P,ep⟩:=row
 change y.A^2*p.FF z^2+Ndom*y.β^2*(p.dd g z)^2+C y.w.γ*y.c.n*g.hz z*g.t=g.t^2*D at ed
 change y.A*p.dd g z+y.β*p.FF z=g.t*H at eh
 rw[<-vmul i x (b.row z hz).en AbRow.low]
 refine(uASV Ndom D H (y.E*r.l) ((C y.w.γ)^2*P) x md ?_).2.2 (.inr hx)
 apply mul_left_cancel₀ (pow_ne_zero 4 g.tn)
 have w:=uAdt y.A y.β (p.FF z) (p.dd g z) Ndom (C y.w.γ) y.c.n (g.hz z) g.t
 rw[ed,eh,<-ae,<-p.jet g z,y.mm] at w
 linear_combination w+(C y.w.γ)^2*y.E*r.l*g.t^2*ep
theorem lowD80a{z:K}(h:z∈l.V)(D:K[X])
 (eq:l.u0*(l.L z)^2+l.u1*(C (z^q)^2*l.L z^2)+l.u2*(C (z^q)^4*l.L z^2)+
    (g.t*g.h 0)*b.m z+(g.t*g.h 1)*(C (z^q)*b.m z)=g.t^2*D)(x:F):
 1<=v4 i x Ndom->At4 i x D ((v4 i x (b.row z (l.sub h)).E+v4 i x r.l+1)/2):=by
 have hz:=l.sub h
 let y:=b.row z hz
 obtain⟨H,eh⟩:=y.first.1
 have ed:y.A^2*p.FF z^2+Ndom*y.β^2*(p.dd g z)^2+C y.w.γ*y.c.n*g.hz z*g.t=g.t^2*D:=by
  change _+y.m*g.hz z*g.t=_
  unfold y
  rw[<-b.ae hz,<-b.βe hz,<-b.me hz,l.ae z h,l.ce z h,de]
  convert eq using 1
  unfold u0 u1 u2 Parts.FF Square.hz part
  simp only[mul_pow,add_pow_char _ _ 2]
  ring
 have j:=lowD80 hz D H x ed eh
 exact j
theorem μlinQ60(u v w a a':Fin 4->K[X])(A B Cx E G t:K[X])
  (tn:t≠0)
  (e:∀j,t^2∣A*u j+B*v j+Cx*w j+(t*E)*a j+(t*G)*a' j):
  ∃h:Fin 4->K[X],(∀j,A*u j+B*v j+Cx*w j+(t*E)*a j+(t*G)*a' j=t^2*h j) /\
   μ u v w a*E+μ u v w a'*G=t*μ u v w h:=by
 choose h eq using e
 let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]
 have mm (y:Fin 4->K[X]):(R.updateCol 0 y).det=μ u v w y:=by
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
 refine⟨h,eq,?_⟩
 rw[<-mm h]
 apply mul_left_cancel₀ tn
 linear_combination q1
theorem μlin(u v w a a':Fin 4->K[X])(A B Cx E G t D:K[X])
  (tn:t≠0)
  (e:∀j,t*D∣A*u j+B*v j+Cx*w j+(t*E)*a j+(t*G)*a' j):
  D∣μ u v w a*E+μ u v w a'*G:=by
 choose h eq using e
 let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]
 have mm (y:Fin 4->K[X]):(R.updateCol 0 y).det=μ u v w y:=by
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
 refine⟨(R.updateCol 0 h).det,?_⟩
 apply mul_left_cancel₀ tn
 linear_combination q1
end
section
structure Orth (g:s.Square)(p:Parts (s:=s) r)(m n D:K[X]):Prop where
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
theorem minor(u v a:Fin 4->K[X]):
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
def weight(y z:K):=l.L y^2*l.L z^2*(C (z^q)^2-C (y^q)^2)
def Rz(z:K):=b.m z*p.BB z
end
end Pen
section
def cross(z y:K):=b.A z*b.β y-b.A y*b.β z
theorem u0B{z w:K}(hz:z∈b.W)(hw:w∈b.W):
  loc (Twin.ueZ (b.row z hz).D)∣b.A w/\loc (Twin.ueZ (b.row z hz).D)∣b.β w:=by
 constructor
 ·apply utX i (udS _)
  intro x _
  by_cases ht:0<v4 i x (loc (Twin.ueZ (b.row z hz).D))
  ·exact(Twin.ukH i x ht).2.le.trans (b.uACX hz hw x ht).2.1
  exact(le_of_not_gt ht).trans (vnn i x _)
 apply utX i (udS _)
 intro x _
 by_cases ht:0<v4 i x (loc (Twin.ueZ (b.row z hz).D))
 ·exact(Twin.ukH i x ht).2.le.trans (b.uACX hz hw x ht).2.2
 exact(le_of_not_gt ht).trans (vnn i x _)
theorem fd0{z:K}(hz:z∈b.W):
  g.t*loc (Twin.ueZ (b.row z hz).D)∣b.A z*p.dd g z+b.β z*p.FF z:=by
 rw[b.ae hz,b.βe hz]
 obtain⟨H,eH⟩:=(b.row z hz).first.1
 obtain⟨D,eD⟩:=(b.row z hz).first.2
 rw[eH]
 apply mul_dvd_mul (dvd_refl _)
 apply utX i (udS _)
 intro x hn
 have r0:=(Pen.uBEm hz D H x eD eH).2.1 (pow_ne_zero 4 hn)
 rw[vpow i x hn] at r0
 have h1:=(b.uuz hz x).2
 have h2:=vnn i x H
 have h3:=vnode i x
 have h4:=(b.uuz hz x).1
 omega
namespace Pen
variable {b:Batch g p i}(l:Pen b)
theorem umD{z y:K}(hz:z∈l.V)(hy:y∈l.V):
  b.cross z y=(C (y^q)-C (z^q))*(l.L z*l.L y)*(l.a0*l.c1+l.a1*l.c0):=by
 rw[cross,l.ae z hz,l.ae y hy,l.ce y hy,l.ce z hz]
 rw[<-show l.a0*l.c1-l.a1*l.c0=l.a0*l.c1+l.a1*l.c0 by rw[sub_eq_add_neg,CharTwo.neg_eq]]
 ring
theorem cross_ne(hq:q=1\/q=2)(ok:l.a0*l.c1+l.a1*l.c0≠0)
  {z y:K}(hz:z∈l.V)(hy:y∈l.V)(n:y≠z):b.cross z y≠0:=by
 rw[l.umD hz hy]
 exact mul_ne_zero (mul_ne_zero (Mob47.unit_diff hq n).ne_zero
  (mul_ne_zero (l.ln hz) (l.ln hy))) ok
namespace Orth
variable {m n T:K[X]}(o:Orth g p m n T)
include o
theorem shift(z y:K):
  T∣(n-C (y^q)*m)*p.dd g z-(n-C (z^q)*m)*p.dd g y /\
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
theorem apply_row{z y:K}(hy:y∈b.W)(eq:T=g.t*loc (Twin.ueZ (b.row y hy).D)):
  T∣(n-C (y^q)*m)*(b.A y*p.dd g z+b.β y*p.FF z):=by
 obtain⟨ds,fs⟩:=o.shift z y
 rw[eq] at ds ⊢
 convert dvd_add (dvd_mul_of_dvd_right ds (b.A y))
  (dvd_mul_of_dvd_right (b.fd0 hy) (n-C (z^q)*m)) using 1
 linear_combination b.β y*fs
theorem carry{z y:K}(hz:z∈b.W)(hy:y∈b.W)(eq:T=g.t*loc (Twin.ueZ (b.row z hz).D)):
  g.t*loc (Twin.ueZ (b.row z hz).D)^2∣(n+C (y^q)*m)*b.cross z y*p.FF z /\
  g.t*loc (Twin.ueZ (b.row z hz).D)^2∣(n+C (y^q)*m)*b.cross z y*p.dd g z:=by
 have h:=o.apply_row (z:=z) hy (by rw[eq];unfold Twin.ueZ;rw[b.orders z hz y hy])
 rw[eq,sub_eq_add_neg,CharTwo.neg_eq] at h
 rw[sq,<-mul_assoc]
 have r0:=dvd_mul_of_dvd_right (b.fd0 hz) (n+C (y^q)*m)
 constructor
 ·convert dvd_sub (mul_dvd_mul h (b.u0B hz hz).1) (mul_dvd_mul r0 (b.u0B hz hy).1) using 1
  unfold cross;ring
 ·convert dvd_sub (mul_dvd_mul r0 (b.u0B hz hy).2) (mul_dvd_mul h (b.u0B hz hz).2) using 1
  unfold cross;ring
end Orth
end Pen
end
end Batch
end Square
end udK
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}(f:ubr S q)
noncomputable section
namespace udK
variable {f}{s:f.udK}
namespace Square
open ucb
variable {r:f.Rich}{F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]{i:K →+* F}
variable {g:s.Square}{p:Parts (s:=s) r}
namespace Batch
namespace Pen
variable {b:Batch g p i}(l:Pen b)
section
def core60(z:K):=Twin.core47 (f.a z)
def uhC{z:K}(h:z∈l.V):=loc (Twin.ueZ (b.row z (l.sub h)).D)
theorem trip60{z y:K}(h:z∈l.V)(g0:y∈l.V):l.uhC h=l.uhC g0:=by
 unfold uhC Twin.ueZ
 rw[b.orders z (l.sub h) y (l.sub g0)]
theorem uASt{z:K}(h:z∈l.V)(x:F):
 let a:=v4 i x (f.a z)
 let c:=v4 i x (core60 (f:=f) z)
 a<=c+1/\c%2=0:=by
 intro a c
 have n:=AbRow.cgne (f.an z (b.sub (l.sub h)))
 have ac:At4 i x (Twin.core47 (f.a z)) (a-1):=by
  obtain⟨u,v,j⟩:=AbRow.uArN (f.a z)
  rw[j]
  exact(((a4 i x _).mul (a40 i x _)).weaken (by unfold a;omega)).add
    (((a4 i x _).deriv.mul (a40 i x _)).weaken (by omega))
 have le:=ac n
 obtain⟨H,e⟩:=(uiP _).mp (Twin.uAEU (f.a z))
 have hn:H≠0:=by intro t;rw[e,t,sq,zero_mul] at n;contradiction
 unfold c core60
 rw[e] at le ⊢
 rw[vpow i x hn] at le ⊢
 omega
theorem L60{z:K}(h:z∈l.V)(x:F):
 4*v4 i x (l.L z)<=v4 i x (f.a z)+v4 i x (b.row z (l.sub h)).E:=by
 let y:=b.row z (l.sub h)
 have u:IsUnit Ndom.derivative:=by rw[y.w.md,isUnit_C,isUnit_iff_ne_zero];exact y.w.mn
 have da:l.L z∣y.A:=by unfold y;rw[<-b.ae (l.sub h),l.ae _ h];exact dvd_mul_right _ _
 have db:l.L z∣y.β:=by unfold y;rw[<-b.βe (l.sub h),l.ce _ h];exact dvd_mul_right _ _
 have dv:l.L z^4∣f.a z*y.E:=by
  apply u.dvd_mul_left.mp
  rw[<-mul_assoc,y.aeq]
  exact dvd_add (pow_dvd_pow_of_dvd da _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd db _) _)
 have e:=vdvd i x (mul_ne_zero (f.an _ y.hz) y.en) dv
 rw[vpow i x (l.ln h),vmul i x (f.an _ y.hz) y.en] at e
 exact e
theorem mv60{z:K}(h:z∈l.V)(x:F):
 2*v4 i x (b.m z)=v4 i x (f.b z)+v4 i x r.l+v4 i x (b.row z (l.sub h)).E:=by
 rw[b.me (l.sub h)]
 exact(b.row z (l.sub h)).vmb i x
private theorem uCIB(x:F)(P Q:K[X]){n:ℤ}
    (a:At4 i x P n)(b:At4 i x Q n) :
    At4 i x (EuclideanDomain.gcd P Q) n:=by
 rw[EuclideanDomain.gcd_eq_gcd_ab]
 exact((a.mul (a40 i x _)).weaken (by omega)).add
    ((b.mul (a40 i x _)).weaken (by omega))
theorem uAW2{z:K}(hz:z∈l.V)(x:F):
 let y:=b.row z (l.sub hz)
 v4 i x (f.a z)+v4 i x y.E<=4*v4 i x (l.L z)+1:=by
 intro y
 let a:=f.a z
 let n:=v4 i x a+v4 i x y.E
 have bp:y.β^4=(f.a z*y.E).derivative:=by
  rw[y.a,AbRow.E,AbRow.β,<-y.w.js,y.c.jj,<-pow_mul]
 have vb0:=((a4 i x (f.a z)).mul (a4 i x y.E)).deriv
 rw[<-bp] at vb0
 have vb:=vb0 (pow_ne_zero _ y.bn)
 rw[vpow i x y.bn] at vb
 have ua:y.A^4=Ndom.derivative*f.a z*y.E+Ndom*y.β^4:=by
  rw[y.aeq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have aa:At4 i x (y.A^4) (n-1):=by
  rw[ua]
  exact(((a40 i x Ndom.derivative).mul (a4 i x (f.a z))).mul (a4 i x y.E)).weaken
   (by unfold n a;omega) |>.add (((a40 i x Ndom).mul vb0).weaken (by unfold n a;omega))
 have av:=aa (pow_ne_zero _ y.an)
 rw[vpow i x y.an] at av
 let H:=EuclideanDomain.gcd y.A y.β
 have h0:H∣y.A:=EuclideanDomain.gcd_dvd_left _ _
 have h1:H∣y.β:=EuclideanDomain.gcd_dvd_right _ _
 have hn:=ne_zero_of_dvd_ne_zero y.an h0
 have d:H∣l.L z:=by
  apply l.div71 z hz H
  ·have eq:b.u z=b.A z-b.k.m*b.β z:=by rw[b.au (l.sub hz)];ring
   rw[eq,b.ae (l.sub hz),b.βe (l.sub hz)]
   exact dvd_sub h0 (dvd_mul_of_dvd_right h1 _)
  rw[b.βe (l.sub hz)];exact h1
 have val:=vdvd i x (l.ln hz) d
 have hi:At4 i x H ((n+2)/4):=uCIB x y.A y.β (fun _=>by omega)
  (fun _=>by unfold n a;omega)
 have hh:=hi hn
 unfold n a at *
 omega
theorem uAbD{z w:K}(hz:z∈l.V)(hw:w∈l.V)(x:F)(ht:0<v4 i x b.T):
 v4 i x (b.row z (l.sub hz)).E-4*v4 i x (l.L z)=
 v4 i x (b.row w (l.sub hw)).E-4*v4 i x (l.L w):=by
 have u:=l.uAW2 hz x
 have v:=l.uAW2 hw x
 dsimp only at u v
 have p:=l.L60 hz x
 have r:=l.L60 hw x
 have a:=b.sameA _ (l.sub hz) _ (l.sub hw) x ht
 have e:=b.uAHu (l.sub hz) (l.sub hw) x ht
 omega
theorem out60{z:K}(h:z∈l.V)(x:F)(t:v4 i x b.T=0):
 32*(2*v4 i x (l.L z)-v4 i x (b.m z))<=16*v4 i x (l.L z)+8*v4 i x (core60 (f:=f) z):=by
 let y:=b.row z (l.sub h)
 obtain⟨n,g0,_,_⟩:=b.u7I (l.sub h) x t
 have e:=l.mv60 h x
 have v:=y.va i x
 rw[<-b.me (l.sub h)] at v
 have j:=y.vj i x
 have d:=vnn i x r.l
 have k:=vnn i x (f.b z)
 obtain⟨a,c⟩:=l.uASt h x
 apply uAoD.out _ _ _ _ _ (l.L60 h x) a c (vnn ..) (vnn ..) _ (vnn ..) (vnn ..)
 all_goals unfold y at *;omega
end
section
variable (w:Fin 4->K)(hw:∀j,w j∈l.V)
def cost60(pen:Pen b)(w:Fin 4->K)(_:∀j,w j∈pen.V)(x:F)(j:Fin 4):ℤ:=
 8*v4 i x (core60 (f:=f) (w j))
theorem uBh9(x:F)(j:Fin 4):0<=l.cost60 w hw x j:=by
 unfold cost60;exact mul_nonneg (by decide) (vnn ..)
def uor(l:Pen b):Finset F:=
 ((g.t.map i).roots.toFinset).filter fun x=>v4 i x Ndom=0 /\ ∃z∈l.V,3<=v4 i x (f.a z)
def uj4(l:Pen b)(x:F):ℤ:=if x∈l.uor then 1 else 0
theorem ell65{z:K}(hz:z∈l.V)(x:F):
  2*v4 i x (l.L z)<=v4 i x (b.row z (l.sub hz)).E:=by
 let y:=b.row z (l.sub hz)
 have h:=y.w.uAX1 i x
 rw[<-y.a] at h
 have t:=l.L60 hz x
 change _<=v4 i x y.E at h
 unfold y at *
 omega
theorem uCOZ{a b n L B f y e u A m h:ℤ}
 (nn:0<=a)(bb:0<=b)(nn0:0<=n)(nn1:n<=1)(ll:0<=L)(nl:L<=n)(nf:0<=f)
 (fp:0<f->f=1/\3<=a/\n=0)
 (ny:0<=y)(ty:0<y->y=1/\n=1/\L=0/\2<=b/\1<=A)
 (cap:b+2*y<=B)
 (un:0<=A)(sum:4*A<=h)(up:4*u-e<=2*A)(low:4*u-e<=a)
 (p:2*m=b+L+e):
 16*(2*u-m)+16*(2*u-(e+n)/2)+112*y+24*L+64*f<=
 8*B+16*h+32*(2*(a/2)):=by
 by_cases tr:0<y
 ·obtain⟨_,_,_,_,_⟩:=ty tr
  by_cases pos:0<f
  ·obtain⟨_,_,_⟩:=fp pos;omega
  by_cases small:a<=1<;>omega
 by_cases pos:0<f
 ·obtain⟨_,_,_⟩:=fp pos
  omega
 by_cases l:0<L
 ·by_cases b0:b=0<;>omega
 omega
theorem insidePay73_16{a b n L B f y e u A m h:ℤ}
 (nn:0<=a)(bb:0<=b)(nn0:0<=n)(nn1:n<=1)(ll:0<=L)(nl:L<=n)(nf:0<=f)
 (fp:0<f->f=1/\3<=a/\n=0/\2<=A)
 (ny:0<=y)(ty:0<y->y=1/\n=1/\L=0/\2<=b/\1<=A)
 (cap:b+2*y<=B)
 (un:0<=A)(sum:4*A<=h)(up:4*u-e<=2*A)(low:4*u-e<=a)
 (p:2*m=b+L+e):
 16*(2*u-m)+16*(2*u-(e+n)/2)+144*y+32*L+128*f<=
 16*B+16*h+32*(2*(a/2)):=by
 by_cases tr:0<y
 ·obtain⟨_,_,_,_,_⟩:=ty tr
  by_cases pos:0<f
  ·obtain⟨_,_,_,_⟩:=fp pos;omega
  by_cases small:a<=1<;>omega
 by_cases pos:0<f
 ·obtain⟨_,_,_,_⟩:=fp pos
  omega
 by_cases l:0<L
 ·by_cases b0:b=0<;>omega
 omega
theorem uBkK{k l v e c f B A:ℤ}
 (paid:904133*(k-l)+1155158*l+95867*c<=288494000000+1107443*v)
 (vn:0<=v)(Bv:4*v<=B)
 (ln:0<=l)(an:0<=A)(ac:2*A<=c)(fn:0<=f)(ev:c+2097166+11*v<=7*k+l)
 (el:e+2097166+8*v<=7*k+l)
 (big:2097156+B+8*v<=6*k+4*l+2*e+2*A+300)
 (big2:2097156<=6*k+2*l+B+6*A-8*v+300)
 (cut:890329*(k-l)+1122289*l+109671*c<=284690000000+1101832*v):
 6*k+B+2*e+2*A+300<2097156+8*v:=by
 linarith
theorem room73{k l v e c f B A d u:ℤ}
 (paid:904133*(k-l)+1155158*l+95867*c<=288494000000+1107443*v)
 (vn:0<=v)(Bv:4*v<=B)
 (fn:0<=f)(ac:2*A<=c+2*f)(au:A<=u)
 (el:e+2097166+8*v<=7*k+l)
 (big:2097156+B+8*v<=6*k+4*l+2*e+2*A+300)
 (miss:4194310+28*v+16*f<12*k+2*l+4*e+8*c)
 (ev:c+2097166+11*v<=7*k+l)
 (ch:1000000*(k-l)+1155158*l-1107443*v-95867*d<288494000000):
 (k-l)+e+1+3000+c<2*(d+u):=by
 linarith
def blob73:=l.a0*l.c1+l.a1*l.c0
def hr73:=l.a0^4+Ndom*l.c0^4
def hs73:=l.a1^4+Ndom*l.c1^4
def hz73(z:K):=l.hr73+C (z^q)^4*l.hs73
theorem hv73{z:K}(hz:z∈l.V):
 Ndom.derivative*f.a z*(b.row _ (l.sub hz)).E=l.L z^4*l.hz73 z:=by
 have ae:=(b.row _ (l.sub hz)).aeq
 rw[<-b.ae (l.sub hz),<-b.βe (l.sub hz),l.ae z hz,l.ce z hz,mul_pow,mul_pow,
  show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char_pow _ _ 2 2] at ae
 simp only[mul_pow] at ae
 rw[ae]
 unfold hz73 hr73 hs73
 ring
theorem ordH73{z:K}(hz:z∈l.V)(x:F):
 l.hz73 z≠0/\(l.hz73 z).natDegree<=534340/\
 v4 i x (f.a z)+v4 i x (b.row z (l.sub hz)).E=4*v4 i x (l.L z)+v4 i x (l.hz73 z):=by
 let y:=b.row z (l.sub hz)
 have a:=f.an _ y.hz
 have an:=mul_ne_zero (C_ne_zero.mpr y.w.mn) a
 have d:=l.hv73 hz
 rw[y.w.md] at d
 have hn:=right_ne_zero_of_mul (d ▸ mul_ne_zero an y.en:l.L z^4*l.hz73 z≠0)
 refine⟨hn,?_,?_⟩
 ·have de:=congrArg natDegree d
  rw[natDegree_mul an y.en,natDegree_C_mul y.w.mn,natDegree_mul (pow_ne_zero 4 (l.ln hz)) hn] at de
  have c:=y.acaps.1
  have h:=y.acaps.2.2.1
  unfold y at *
  omega
 have h:=congrArg (v4 i x) d
 rw[vmul i x an y.en,vmul i x (C_ne_zero.mpr y.w.mn) a,vconst,
   vmul i x (pow_ne_zero 4 (l.ln hz)) hn,vpow i x (l.ln hz),zero_add] at h
 exact h
theorem hdeg73(det:l.blob73≠0){v:K}(hv:v∈l.V){Emax:ℕ}
 (em:∀w∈l.V,∀hw:w∈l.V,(b.row w (l.sub hw)).E.natDegree<=Emax):
 l.hr73.natDegree<=534340/\l.hs73.natDegree<=534340/\
 2*(l.blob73.natDegree+2*(l.L v).natDegree)<=(b.κ-r.l.natDegree)+Emax+1:=by
 obtain⟨z,hz,w,hw,ne⟩:=Finset.one_lt_card.mp (show 1<l.V.card by have:=l.size;omega)
 have hh:=l.cross_ne l.qual det hw hz ne
 have bd:2*(b.cross w z).natDegree<=(b.κ-r.l.natDegree)+Emax+1:=by
  have h:b.cross w z=b.u w*b.β z-b.u z*b.β w:=by rw[cross,b.au (l.sub hw),b.au (l.sub hz)];ring
  rw[h]
  have u1:=b.flex69 (l.sub hw) (l.sub hw)
  have u2:=b.flex69 (l.sub hz) (l.sub hz)
  have b1:=b.uAGO (l.sub hz)
  have b2:=b.uAGO (l.sub hw)
  have e1:=em w hw hw
  have e2:=em z hz hz
  have rl:r.l.natDegree<=b.κ:=by have:=b.sameκ w (l.sub hw);omega
  have d0:=(natDegree_sub_le (b.u w*b.β z) (b.u z*b.β w)).trans
    (max_le_max natDegree_mul_le natDegree_mul_le)
  omega
 have u:=(Mob47.unit_diff l.qual ne).ne_zero
 unfold blob73 at det
 rw[l.umD hw hz,natDegree_mul (mul_ne_zero u (mul_ne_zero (l.ln hw) (l.ln hz))) det,
  natDegree_mul u (mul_ne_zero (l.ln hw) (l.ln hz)),natDegree_mul (l.ln hw) (l.ln hz),
  l.common65 w hw v hv,l.common65 z hz v hv] at bd
 have dz:=(l.ordH73 hz 0).2.1
 have dw:=(l.ordH73 hw 0).2.1
 have ds:l.hs73.natDegree<=534340:=by
  have e:l.hz73 z-l.hz73 w=(C (z^q)-C (w^q))^4*l.hs73:=by
   rw[show (4:ℕ)=2^2 from rfl,sub_pow_char_pow _ _ 2]
   unfold hz73;ring
  have d:=(natDegree_sub_le (l.hz73 z) (l.hz73 w)).trans (max_le dz dw)
  rw[e] at d
  by_cases n:l.hs73=0
  ·rw[n,natDegree_zero];decide
  rw[natDegree_mul (pow_ne_zero 4 u) n] at d
  omega
 refine⟨?_,ds,by unfold blob73 at *;omega⟩
 have e:l.hr73=l.hz73 z-C (z^q)^4*l.hs73:=by unfold hz73;ring
 rw[e]
 apply(natDegree_sub_le _ _).trans
 refine max_le dz (natDegree_mul_le.trans ?_)
 rw[natDegree_pow,natDegree_C]
 omega
theorem u0I{a:K[X]}(an:a≠0)(x:F):
  0<v4 i x a↔eval₂RingHom i x a=0:=by
 change (0:ℤ)<↑(rootMultiplicity x (a.map i))↔eval₂ i x a=0
 rw[eval₂_eq_eval_map,Int.natCast_pos,rootMultiplicity_pos (map_ne_zero an)]
 rfl
def u8X(A:Polynomial K[X]):K[X]:=
 ∑ j∈Finset.range 85,(A.coeff j)^(4*q)*l.hr73^j*l.hs73^(84-j)
theorem uDHT(det:l.blob73≠0){A:Polynomial K[X]}(h:ukr A 380289):
 (l.u8X A).natDegree<=47926872:=by
 obtain⟨z,hz⟩:=Finset.card_pos.mp (show 0<l.V.card by have:=l.size;omega)
 let e (v:K):=if hv:v∈l.V then (b.row v (l.sub hv)).E.natDegree else 0
 obtain⟨zm,hzm,hem⟩:=Finset.exists_max_image l.V e ⟨z,hz⟩
 obtain⟨a,c,_⟩:=l.hdeg73 det hz (Emax:=e zm) (fun w hw hw'=>by
  simpa only[e,dite_eq_left hw'] using hem w hw)
 apply natDegree_sum_le_of_forall_le
 intro j hj
 have jj:=Finset.mem_range.mp hj
 refine natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans ?_)
 rw[natDegree_pow,natDegree_pow,natDegree_pow]
 exact(Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (show 4*q<=8 by have:=l.qual;omega) (h j))
  (Nat.mul_le_mul_left j a)) (Nat.mul_le_mul_left (84-j) c)).trans (by omega)
theorem uAEp(x:F)(z:K)(h:eval₂RingHom i x (l.hz73 z)=0):
 eval₂RingHom i x l.hr73=i z^(4*q)*eval₂RingHom i x l.hs73:=by
 unfold hz73 at h
 rw[map_add,map_mul,map_pow,show eval₂RingHom i x (C (z^q))=i (z^q) from eval₂_C _ _,map_pow] at h
 rw[Nat.mul_comm,pow_mul]
 exact(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
theorem uBEj{A:Polynomial K[X]}(hd:A.natDegree<=84)
 {z:K}(he:A.eval (C z)=f.a z)(x:F)(h:eval₂RingHom i x (l.hz73 z)=0):
 eval₂RingHom i x (l.u8X A)=(eval₂RingHom i x (f.a z))^(4*q)*(eval₂RingHom i x l.hs73)^84:=by
 let e:=eval₂RingHom i x
 have r:=l.uAEp x z h
 obtain⟨d,dd⟩:∃d:ℕ,4*q=2^d:=by
  rcases l.qual with h|h
  ·exact⟨2,by rw[h];decide⟩
  ·exact⟨3,by rw[h];decide⟩
 have eq:(e (f.a z))^(4*q)=∑ j∈Finset.range 85,(e (A.coeff j)*(i z)^j)^(4*q):=by
  rw[<-he,eval_eq_sum_range' (show A.natDegree<85 by omega),map_sum,dd]
  simp only[map_mul,map_pow,show e (C z)=i z from eval₂_C _ _]
  exact map_sum (iterateFrobenius F 2 d) _ _
 unfold u8X
 rw[map_sum,eq,Finset.sum_mul]
 refine Finset.sum_congr rfl fun j hj=>?_
 rw[map_mul,map_mul,map_pow,map_pow,map_pow,r,mul_pow,mul_pow,<-pow_mul,<-pow_mul,Nat.mul_comm j (4*q)]
 rw[show (eval₂RingHom i x l.hs73)^84=(eval₂RingHom i x l.hs73)^j*(eval₂RingHom i x l.hs73)^(84-j)
  from by rw[<-pow_add,Nat.add_sub_of_le (by have:=Finset.mem_range.mp hj;omega:j<=84)]]
 unfold e
 ring
theorem uBVh(x:F){z:K}(h:eval₂RingHom i x (l.hz73 z)=0)
 (ns:eval₂RingHom i x l.hs73=0):eval₂RingHom i x l.blob73=0:=by
 have eq:l.blob73^4=l.hr73*l.c1^4+l.hs73*l.c0^4:=by
  unfold blob73 hr73 hs73
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,mul_pow,mul_pow]
  linear_combination -Ndom*(CharTwo.add_self_eq_zero (l.c0^(2^2)*l.c1^(2^2)))
 have r:=l.uAEp x z h
 rw[ns,mul_zero] at r
 have a:=congrArg (eval₂RingHom i x) eq
 rw[map_pow,map_add,map_mul,map_mul,ns,r,zero_mul,zero_mul,add_zero] at a
 exact eq_zero_of_pow_eq_zero a
theorem uDzT(x:F){z w:K}(h:eval₂RingHom i x (l.hz73 z)=0)
 (g:eval₂RingHom i x (l.hz73 w)=0)(nd:eval₂RingHom i x l.blob73≠0):z=w:=by
 by_contra ne
 apply nd
 apply l.uBVh x h
 have e:=(l.uAEp x z h).symm.trans (l.uAEp x w g)
 rw[<-sub_eq_zero,<-sub_mul] at e
 refine(mul_eq_zero.mp e).resolve_left ?_
 have u:=(Mob47.unit_diff l.qual ne).ne_zero
 have n:z^q-w^q≠0:=fun t=>u (by rw[<-map_sub,t,map_zero])
 have n':i z^q-i w^q≠0:=by rw[<-map_pow,<-map_pow,<-map_sub];exact fun h=>n (i.injective (h.trans (map_zero i).symm))
 rw[Nat.mul_comm,pow_mul,pow_mul,show (4:ℕ)=2^2 from rfl,<-sub_pow_char_pow]
 exact pow_ne_zero _ n'
def chip73(z:K)(x:F):ℤ:=
 if eval₂RingHom i x (f.a z)=0/\eval₂RingHom i x (l.hz73 z)=0/\eval₂RingHom i x l.blob73≠0 then 1 else 0
theorem uCn1{z:K}(hz:z∈l.V)(det:l.blob73≠0)(x:F):
 2*v4 i x (f.a z)<=3*v4 i x (core60 (f:=f) z)+2*v4 i x (l.L z)+2*v4 i x l.blob73+2*l.chip73 z x:=by
 obtain⟨u,c⟩:=l.uASt hz x
 have d:=vnn i x (l.L z)
 have j:=vnn i x l.blob73
 have t:=vnn i x (core60 (f:=f) z)
 unfold chip73
 split
 ·omega
 rename_i bad
 by_contra! fail
 apply bad
 obtain⟨n,_,h⟩:=l.ordH73 hz x
 have e:=vnn i x (b.row _ (l.sub hz)).E
 exact⟨(u0I (f.an z (b.sub (l.sub hz))) x).mp (by omega),
  (u0I n x).mp (by omega),fun q=>by have:=(u0I det x).mpr q;omega⟩
theorem uDJa{z:K}(hz:z∈l.V)(det:l.blob73≠0){Emax:ℕ}
 (em:∀w∈l.V,∀hw:w∈l.V,(b.row w (l.sub hw)).E.natDegree<=Emax)
 (wide:(b.κ-r.l.natDegree)+Emax+1+3000+(core60 (f:=f) z).natDegree<2*((denominator (f.a z)).natDegree+(l.L z).natDegree))
 (G:Finset F)(sg:((f.a z).map i).roots.toFinset⊆G):
 1500<=∑ x∈G,l.chip73 z x:=by
 have h:=Finset.sum_le_sum (s:=G) fun x _=>l.uCn1 hz det x
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at h
 rw[vFull i _ G sg] at h
 have a:=vSum i (core60 (f:=f) z) G
 have d:=vSum i (l.L z) G
 have r:=vSum i l.blob73 G
 have u:=(l.hdeg73 det hz em).2.2
 have b0:=Twin.unP (f.a z) (f.an _ (b.sub (l.sub hz)))
 unfold core60 at *
 omega
theorem uBTQ{A:Polynomial K[X]}(hd:A.natDegree<=84)
 (he:∀z∈l.V,A.eval (C z)=f.a z)
 (rn:l.u8X A≠0)(x:F):
 ∑ z∈l.V,l.chip73 z x<=v4 i x (l.u8X A):=by
 by_cases pt:∃z∈l.V,l.chip73 z x≠0
 ·obtain⟨z,hz,h⟩:=pt
  unfold chip73 at h
  split at h
  ·rename_i o
   obtain⟨a,c,d⟩:=o
   have r:=l.uBEj hd (he z hz) x c
   rw[a,zero_pow (by have:=l.qual;omega:4*q≠0),zero_mul] at r
   have j:=(u0I rn x).mpr r
   rw[Finset.sum_eq_single_of_mem z hz]
   ·unfold chip73;split<;>omega
   intro w hw n
   unfold chip73
   split
   ·rename_i b0
    exact(n (l.uDzT x b0.2.1 c d)).elim
   rfl
  contradiction
 push Not at pt
 rw[Finset.sum_eq_zero pt]
 exact vnn ..
theorem uBTS(det:l.blob73≠0){Emax:ℕ}
 (em:∀w∈l.V,∀hw:w∈l.V,(b.row w (l.sub hw)).E.natDegree<=Emax)
 (wide:∀z∈l.V,(b.κ-r.l.natDegree)+Emax+1+3000+(core60 (f:=f) z).natDegree<2*((denominator (f.a z)).natDegree+(l.L z).natDegree)):
 ∀z∈l.V,∀x:F,eval₂RingHom i x (l.hz73 z)=0->eval₂RingHom i x (f.a z)≠0->eval₂RingHom i x l.hs73=0:=by
 have sub:l.V⊆S:=l.sub.trans b.sub
 have pa:ueG l.V 84 (fun z=>1*f.a z):=by
  intro n
  obtain⟨a,h,t⟩:=b.pa73 n
  exact⟨a,h,fun z hz=>by simp only[one_mul];exact t z (sub hz)⟩
 obtain⟨A,_,at0,hd,he⟩:=uAjQ (show 85<=l.V.card by have:=l.size;omega)
  (a:=f.a) one_ne_zero pa (fun z hz=>f.ad z (sub hz)) (fun z hz=>f.an z (sub hz))
 intro z hz x h an
 by_contra n
 have rn:l.u8X A≠0:=by
  intro e
  have r:=l.uBEj hd (he z hz) x h
  rw[e,map_zero] at r
  exact mul_ne_zero (pow_ne_zero _ an) (pow_ne_zero _ n) r.symm
 let G:=l.V.biUnion fun w=>((f.a w).map i).roots.toFinset
 have sg (w:K)(hw:w∈l.V):((f.a w).map i).roots.toFinset⊆G:=fun _ hx=>Finset.mem_biUnion.mpr ⟨w,hw,hx⟩
 have low:=Finset.sum_le_sum (s:=l.V) fun w hw=>l.uDJa hw det em (wide w hw) G (sg w hw)
 rw[Finset.sum_const,nsmul_eq_mul,Finset.sum_comm] at low
 have hi:=Finset.sum_le_sum (s:=G) fun x _=>l.uBTQ hd he rn x
 have v:=vSum i (l.u8X A) G
 have d:=l.uDHT det at0
 have sz:=l.size
 omega
include b in
theorem uCgL{W:Finset K}(sub:W⊆S)(size:85<=W.card)
 (x:F)(van:∀w∈W,eval₂RingHom i x (f.b w)=0)(z:K)(hz:z∈S):
 eval₂RingHom i x (f.b z)=0:=by
 have h:=b.pb73.uAjW sub size z hz
 have e:f.b z=∑w∈W,C ((Lagrange.basis W id w).eval z)*f.b w:=by
  apply mul_left_cancel₀ f.hn
  rw[Finset.mul_sum]
  refine h.trans ?_
  exact Finset.sum_congr rfl fun _ _=>by ring
 rw[e,map_sum]
 exact Finset.sum_eq_zero fun w hw=>by rw[map_mul,van w hw,mul_zero]
theorem uBi6{Emax:ℕ}
 (em:∀w∈l.V,∀hw:w∈l.V,(b.row w (l.sub hw)).E.natDegree<=Emax)
 (wide:∀z∈l.V,(b.κ-r.l.natDegree)+Emax+1+3000+(core60 (f:=f) z).natDegree<2*((denominator (f.a z)).natDegree+(l.L z).natDegree))
 {z:K}(hz:z∈l.V)(x:F):
 v4 i x (b.row z (l.sub hz)).E<=4*v4 i x (l.L z)+v4 i x b.B+v4 i x r.l:=by
 have hn:=l.uAW2 hz x
 dsimp only at hn
 have bn:=vnn i x b.B
 have ln:=vnn i x r.l
 have an:=vnn i x (f.a z)
 by_contra! bad
 have u:eval₂RingHom i x (f.a z)≠0:=fun h=>by
  have:=(u0I (f.an _ (b.sub (l.sub hz))) x).mpr h
  omega
 obtain⟨n,_,val⟩:=l.ordH73 hz x
 have h:eval₂RingHom i x (l.hz73 z)=0:=(u0I n x).mp (by omega)
 have s0:eval₂RingHom i x l.hs73=0:=by
  rcases l.kind with ⟨a,c⟩|det
  ·unfold hs73;rw[a,c,zero_pow (by decide:4≠0),mul_zero,add_zero,map_zero]
  exact l.uBTS det em wide z hz x h u
 have r0:=l.uAEp x z h
 rw[s0,mul_zero] at r0
 let W:=l.V.filter fun w=>¬eval₂RingHom i x (f.a w)=0
 have many:85<=W.card:=by
  have sz:=l.size
  have count:=Finset.card_filter_add_card_filter_not (s:=l.V) (fun w=>eval₂RingHom i x (f.a w)=0)
  by_contra! small
  let U:=l.V.filter fun w=>eval₂RingHom i x (f.a w)=0
  have m:84<U.card:=by unfold U;unfold W at small;omega
  have sub:U⊆S:=(Finset.filter_subset _ _).trans (l.sub.trans b.sub)
  have a:=b.pa73.uAjW sub m z (b.sub (l.sub hz))
  apply u
  rw[a,map_sum]
  exact Finset.sum_eq_zero fun w hw=>by rw[map_mul,(Finset.mem_filter.mp hw).2,mul_zero]
 have van (w:K)(hw:w∈W):eval₂RingHom i x (f.b w)=0:=by
  obtain⟨hw,aw⟩:=Finset.mem_filter.mp hw
  have a0:=not_lt.mp (mt (u0I (f.an _ (b.sub (l.sub hw))) x).mp aw)
  have mw:=l.mv60 hw x
  have h0:eval₂RingHom i x (l.hz73 w)=0:=by unfold hz73;rw[map_add,map_mul,r0,s0,mul_zero,add_zero]
  obtain⟨nw,_,ow⟩:=l.ordH73 hw x
  have pw:=(u0I nw x).mpr h0
  have sw:=l.uAW2 hw x
  dsimp only at sw
  have b0:=vnn i x (f.b w)
  have a1:=vnn i x (f.a w)
  exact(u0I (b.row _ (l.sub hw)).b_ne x).mp (by omega)
 have sub:W⊆S:=(Finset.filter_subset _ _).trans (l.sub.trans b.sub)
 have global:=b.commonB73 x fun w hw wn=>(u0I wn x).mpr (uCgL (b:=b) sub many x van w hw)
 omega
theorem uCDu(j k:Fin 4)(x:F)(ht:0<v4 i x b.T):
 let U:=fun j=>v4 i x (l.L (w j))
 let y0:=fun j=>2*U j-v4 i x (b.m (w j))
 16*y0 j+16*(2*U k-(v4 i x (b.row (w k) (l.sub (hw k))).E+v4 i x Ndom)/2)+112*v4 i x (l.uhC (hw 0))+24*v4 i x r.l+64*l.uj4 x<=
 8*v4 i x b.B+16*(∑j,U j)+∑j,l.cost60 w hw x j:=by
 intro U y0
 let e:=fun j=>v4 i x (b.row (w j) (l.sub (hw j))).E
 let D:=v4 i x (l.uhC (hw 0))
 let a:=v4 i x (f.a (w 0))
 let B:=v4 i x (f.b (w 0))
 have av (d:Fin 4):v4 i x (f.a (w d))=a:=b.sameA _ (l.sub (hw d)) _ (l.sub (hw 0)) x ht
 have bv (d:Fin 4):v4 i x (f.b (w d))=B:=(b.same _ (l.sub (hw d)) _ (l.sub (hw 0)) x ht).1
 have eq (d:Fin 4):2*v4 i x (b.m (w d))=B+v4 i x r.l+e d:=by
  rw[l.mv60 (hw d),bv]
 have ua (d:Fin 4):4*U d<=a+e d:=by
  rw[<-av d];exact l.L60 (hw d) x
 have lowNode:v4 i x r.l<=v4 i x Ndom:=by
  rw[(b.row _ (l.sub (hw 0))).lh]
  exact vdvd i x ndomN (LinearJet.Pencil.uAB4 _)
 have triple:D<=v4 i x Ndom:=(b.uuz (l.sub (hw 0)) x).1
 have isolated:0<D->v4 i x r.l=0:=by
  intro dp
  have hd:=Twin.uAiL i x dp
  rwa[<-(b.row (w 0) (l.sub (hw 0))).lh] at hd
 let C0:=2*(a/2)
 have low:32*C0<=∑j,l.cost60 w hw x j:=by
  have le (d:Fin 4)(_:d∈Finset.univ):8*C0<=l.cost60 w hw x d:=by
   obtain⟨h1,h2⟩:=l.uASt (hw d) x
   rw[av] at h1
   unfold C0 cost60
   omega
  have h:=Finset.sum_le_sum le
  simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  omega
 have bb:B+2*D<=v4 i x b.B:=b.uig _ (l.sub (hw 0)) x ht
 obtain⟨d,_,minD⟩:=Finset.exists_min_image Finset.univ U Finset.univ_nonempty
 have sum:4*U d<=∑ j,U j:=by
  have h:=Finset.sum_le_sum minD
  simpa only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using h
 have up:4*U k-e k<=2*U d:=by
  have h:=l.uAbD (hw k) (hw d) x ht
  have t:=l.ell65 (hw d) x
  unfold U e;omega
 have same:y0 j=2*U k-v4 i x (b.m (w k)):=by
  have h:=l.uAbD (hw j) (hw k) x ht
  have mj:=eq j
  have mk:=eq k
  unfold e at mj mk
  unfold y0 U;omega
 have fp:0<l.uj4 x->l.uj4 x=1/\3<=a/\v4 i x Ndom=0:=by
  unfold uj4
  split
  ·rename_i h
   obtain⟨n,z,hz,hv⟩:=(Finset.mem_filter.mp h).2
   rw[b.sameA _ (l.sub hz) _ (l.sub (hw 0)) x ht] at hv
   exact fun _=>⟨rfl,hv,n⟩
  omega
 have ty:0<D->D=1/\v4 i x Ndom=1/\v4 i x r.l=0/\2<=B/\1<=U d:=by
  intro h
  obtain⟨n,t⟩:=Twin.ukH i x h
  have bi:=(b.u9A (l.sub (hw 0)) x ht h).1
  obtain⟨da,db⟩:=b.u0B (l.sub (hw d)) (l.sub (hw d))
  have dv:l.uhC (hw d)∣l.L (w d):=l.div71 _ (hw d) _ (by
   rw[b.ua (l.sub (hw d))]
   exact dvd_add da (dvd_mul_of_dvd_right db _)) db
  have ul:=vdvd i x (l.ln (hw d)) dv
  rw[l.trip60 (hw d) (hw 0)] at ul
  exact⟨t,n,isolated h,bi,t.symm.le.trans ul⟩
 have pay:=uCOZ (a:=a) (b:=B) (u:=U k) (e:=e k) (vnn ..) (vnn ..) (vnn ..)
  (vnode i x) (vnn ..) lowNode (by unfold uj4;split<;>omega) fp (vnn ..) ty bb (vnn ..)
  sum up (by have:=ua k;omega) (eq k)
 rw[same]
 change _+16*(2*U k-(e k+v4 i x Ndom)/2)+112*D+24*v4 i x r.l+64*l.uj4 x<=_
 unfold C0 at low
 omega
theorem fixed60_16(j k:Fin 4)(x:F)(ht:0<v4 i x b.T):
 let U:=fun j=>v4 i x (l.L (w j))
 let y0:=fun j=>2*U j-v4 i x (b.m (w j))
 16*y0 j+16*(2*U k-(v4 i x (b.row (w k) (l.sub (hw k))).E+v4 i x Ndom)/2)+144*v4 i x (l.uhC (hw 0))+32*v4 i x r.l+128*l.uj4 x<=
 16*v4 i x b.B+16*(∑j,U j)+∑j,l.cost60 w hw x j:=by
 intro U y0
 let e:=fun j=>v4 i x (b.row (w j) (l.sub (hw j))).E
 let D:=v4 i x (l.uhC (hw 0))
 let a:=v4 i x (f.a (w 0))
 let B:=v4 i x (f.b (w 0))
 have av (d:Fin 4):v4 i x (f.a (w d))=a:=b.sameA _ (l.sub (hw d)) _ (l.sub (hw 0)) x ht
 have bv (d:Fin 4):v4 i x (f.b (w d))=B:=(b.same _ (l.sub (hw d)) _ (l.sub (hw 0)) x ht).1
 have eq (d:Fin 4):2*v4 i x (b.m (w d))=B+v4 i x r.l+e d:=by rw[l.mv60 (hw d),bv]
 have ua (d:Fin 4):4*U d<=a+e d:=by rw[<-av d];exact l.L60 (hw d) x
 have lowNode:v4 i x r.l<=v4 i x Ndom:=by rw[(b.row _ (l.sub (hw 0))).lh];exact vdvd i x ndomN (LinearJet.Pencil.uAB4 _)
 have isolated:0<D->v4 i x r.l=0:=by intro dp;have hd:=Twin.uAiL i x dp;rwa[<-(b.row (w 0) (l.sub (hw 0))).lh] at hd
 let C0:=2*(a/2)
 have low:32*C0<=∑j,l.cost60 w hw x j:=by
  have le (d:Fin 4)(_:d∈Finset.univ):8*C0<=l.cost60 w hw x d:=by
   obtain⟨h1,_⟩:=l.uASt (hw d) x;rw[av] at h1;unfold C0 cost60;omega
  have h:=Finset.sum_le_sum le
  simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h;omega
 have bb:B+2*D<=v4 i x b.B:=b.uig _ (l.sub (hw 0)) x ht
 obtain⟨d,_,minD⟩:=Finset.exists_min_image Finset.univ U Finset.univ_nonempty
 have sum:4*U d<=∑ j,U j:=by
  have h:=Finset.sum_le_sum minD
  simpa only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using h
 have up:4*U k-e k<=2*U d:=by have h:=l.uAbD (hw k) (hw d) x ht;have t:=l.ell65 (hw d) x;unfold U e;omega
 have same:y0 j=2*U k-v4 i x (b.m (w k)):=by
  have h:=l.uAbD (hw j) (hw k) x ht;have mj:=eq j;have mk:=eq k;unfold e at mj mk;unfold y0 U;omega
 have fp:0<l.uj4 x->l.uj4 x=1/\3<=a/\v4 i x Ndom=0:=by
  unfold uj4;split
  ·rename_i h;obtain⟨n,z,hz,hv⟩:=(Finset.mem_filter.mp h).2;rw[b.sameA _ (l.sub hz) _ (l.sub (hw 0)) x ht] at hv;exact fun _=>⟨rfl,hv,n⟩
  omega
 have fp75:0<l.uj4 x->l.uj4 x=1/\3<=a/\v4 i x Ndom=0/\2<=U d:=by
  intro f0
  obtain⟨ef,fa,fn⟩:=fp f0
  have ord:=l.uAW2 (hw d) x
  dsimp only at ord
  rw[av] at ord
  let t:=b.row _ (l.sub (hw d))
  have high:2*v4 i x (f.a (w d))-2<=v4 i x t.E:=by
   have hs:=vsplit i x t.σ
   have nl:=vnn i x (loc (ub2.low t.D))
   have no:=vnn i x (loc (off t.σ))
   have nz:=mul_ne_zero (pow_ne_zero 4 (udS (ueL t.σ))) t.w.en
   have hd:OpSite t.σ t.w.κ≠0:=t.w.oe ▸ nz
   let J:=Ndom*(t.D.gj 1*t.σ.R^2+t.D.gj 0*(t.σ.p.comp (X^2))^2)
   have ho:2*v4 i x (t.D.gj 2)-2+v4 i x J<=v4 i x (OpSite t.σ t.w.κ):=vop i x (t.D.gj 2) t.w.κ J hd
   have:=vnn i x J
   rw[t.w.oe,vmul i x (pow_ne_zero _ (udS _)) t.w.en,vpow i x (udS _)] at ho
   norm_num at ho
   rw[t.a]
   change _<=v4 i x t.w.E
   omega
  rw[av] at high
  exact⟨ef,fa,fn,by unfold U t at *;omega⟩
 have ty:0<D->D=1/\v4 i x Ndom=1/\v4 i x r.l=0/\2<=B/\1<=U d:=by
  intro h;obtain⟨n,t⟩:=Twin.ukH i x h;have bi:=(b.u9A (l.sub (hw 0)) x ht h).1
  obtain⟨da,db⟩:=b.u0B (l.sub (hw d)) (l.sub (hw d))
  have dv:l.uhC (hw d)∣l.L (w d):=l.div71 _ (hw d) _ (by rw[b.ua (l.sub (hw d))];exact dvd_add da (dvd_mul_of_dvd_right db _)) db
  have ul:=vdvd i x (l.ln (hw d)) dv;rw[l.trip60 (hw d) (hw 0)] at ul;exact⟨t,n,isolated h,bi,t.symm.le.trans ul⟩
 have pay:=insidePay73_16 (a:=a) (b:=B) (u:=U k) (e:=e k) (vnn ..) (vnn ..) (vnn ..)
  (vnode i x) (vnn ..) lowNode (by unfold uj4;split<;>omega) fp75 (vnn ..) ty bb (vnn ..)
  sum up (by have:=ua k;omega) (eq k)
 rw[same]
 change _+16*(2*U k-(e k+v4 i x Ndom)/2)+144*D+32*v4 i x r.l+128*l.uj4 x<=_
 unfold C0 at low
 omega
end
section
theorem uAiZ(u v w a e:Fin 4->K[X])(r s:K[X]):
 μ u v w a*r+μ u v w e*s=μ u v w (fun j=>a j*r+e j*s):=by
 let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]
 have mm (y:Fin 4->K[X]):(R.updateCol 0 y).det=μ u v w y:=by
  unfold μ
  congr 1;ext j k:1
  fin_cases k<;>simp[R]
 rw[<-mm,<-mm e,<-mm,show (fun j=>a j*r+e j*s)=r • a+s • e by funext j;simp;ring,
   Matrix.det_updateCol_add,Matrix.det_updateCol_smul,Matrix.det_updateCol_smul];ring
theorem muAt60(x:F)(u v w a:Fin 4->K[X])(L:Fin 4→ℤ)(d:ℤ)
 (ul:∀j,At4 i x (u j) (L j))(vl:∀j,At4 i x (v j) (L j))(wl:∀j,At4 i x (w j) (L j))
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
 have b:=uzy.prodA (i:=i) x (fun j=>R (σ j) j) Finset.univ (fun j=>L (σ j)+c j)
  (fun j _=>e (σ j) j)
 rw[Finset.sum_add_distrib,Equiv.sum_comp σ,show (∑j,c j)=d by simp[Fin.sum_univ_four,c]] at b
 simpa only [zero_add] using (a40 i x (↑(↑(Equiv.Perm.sign σ):ℤ):K[X])).mul b
def col60(w:Fin 4->K)(c:Fin 4->K[X])(j:Fin 4):=c j*(l.L (w j))^2
def hit60(w:Fin 4->K)(c:Fin 4->K[X]):=
 l.m0 w (l.col60 w c)*p.B 0+l.m1 w (l.col60 w c)*p.B 1
theorem uAUM(w:Fin 4->K)(c:Fin 4->K[X]):
 l.hit60 w c=μ (l.X0 w) (l.X1 w) (l.col60 w c) (fun j=>Rz (b:=b) (w j)):=by
 unfold hit60 m0 m1
 rw[uAiZ]
 congr 1
 funext j
 unfold P0 P1 Rz Parts.BB part;ring
theorem muH60(w:Fin 4->K)(hw:∀j,w j∈l.V)
 (c:Fin 4->K[X])(fit:∀j,l.u2*l.X2 w j=l.u2*l.col60 w c j):
 ∃a:Fin 4->K[X],(∀j,∀x:F,At4 i x (a j) ((v4 i x (b.row (w j) (l.sub (hw j))).E+v4 i x Ndom)/2)) /\
 l.hit60 w c=μ (l.X0 w) (l.X1 w) (l.col60 w c) (fun j=>b.m (w j)*p.dd g (w j))+
 g.t*μ (l.X0 w) (l.X1 w) (l.col60 w c) a:=by
 obtain⟨a,ah,h⟩:=μlinQ60 (l.X0 w) (l.X1 w) (l.col60 w c) (P0 (b:=b) w) (P1 (b:=b) w)
   l.u0 l.u1 l.u2 (g.h 0) (g.h 1) g.t g.tn (by
    intro j
    rw[<-fit]
    exact l.second _ (hw j))
 refine⟨a,?_,?_⟩
 ·intro j x
  have t:=l.uAla (hw j) (a j) (by
   rw[show C ((w j)^q)^4*l.L (w j)^2=l.X2 w j by rfl,fit]
   exact ah j) x
  by_cases hit:1<=v4 i x Ndom
  ·exact(t.2 (.inr hit)).weaken (by have:=vnode i x;omega)
  exact t.1.weaken (by have:=vnn i x Ndom;omega)
 rw[<-h,<-sub_eq_iff_eq_add,sub_eq_add_neg,CharTwo.neg_eq]
 unfold hit60 m0 m1
 rw[show ∀A B x y u v:K[X],A*x+B*y+(A*u+B*v)=A*(x+u)+B*(y+v) by intros;ring,uAiZ]
 congr 1
 funext j
 unfold P0 P1 Parts.dd Square.hz Parts.BB part
 ring
theorem dd60(g:s.Square)(p:Parts (s:=s) r)(i:K→+*F)(x:F)(z:K):
 At4 i x (p.dd g z) ((v4 i x g.t+1)/2):=by
 intro n
 have d:g.t^2∣Ndom*(p.dd g z)^4:=by
  have t:g.t^2∣(p.FF z)^4:=by rw[show (4:ℕ)=2*2 from rfl,pow_mul];exact pow_dvd_pow_of_dvd (p.fd g z) _
  apply(dvd_add_right t).mp
  rw[<-p.jet g z];exact dvd_mul_right _ _
 have v:=vdvd i x (mul_ne_zero ndomN (pow_ne_zero _ n)) d
 rw[vpow i x g.tn,vmul i x ndomN (pow_ne_zero _ n),vpow i x n] at v
 have h:=vnode i x
 omega
end
section
theorem uAjJ(w:Fin 4->K)(hw:∀j,w j∈l.V)
 (c:Fin 4->K[X])(fit:∀j,l.u2*l.X2 w j=l.u2*l.col60 w c j)
 (ne:l.hit60 w c≠0)(x:F):
 let U:=fun j=>v4 i x (l.L (w j))
 let y0:=fun j=>2*U j-v4 i x (b.m (w j))
 let V:=v4 i x (l.hit60 w c)
 ∃j k:Fin 4,2*(∑a,U a)<=V+y0 j /\
  4*v4 i x g.t+16*(∑a,U a)<=8*V+4*y0 j+4*(2*U k-(v4 i x (b.row (w k) (l.sub (hw k))).E+v4 i x Ndom)/2):=by
 intro U y0 V
 let T:Fin 4→ℤ:=fun j=>2*U j
 obtain⟨j,_,ym⟩:=Finset.exists_max_image Finset.univ y0 Finset.univ_nonempty
 let e:Fin 4→ℤ:=fun j=>v4 i x (b.row (w j) (l.sub (hw j))).E
 let Qeff:Fin 4→ℤ:=fun j=>T j-(e j+v4 i x Ndom)/2
 obtain⟨k,_,um⟩:=Finset.exists_max_image Finset.univ Qeff Finset.univ_nonempty
 have jc (j':Fin 4):T j'-y0 j<=v4 i x (b.m (w j')):=by
  have e:=ym j' (Finset.mem_univ _)
  change 2*U j'-v4 i x (b.m (w j'))<=_ at e
  unfold T;omega
 have kc (j':Fin 4):T j'-(e j'+v4 i x Ndom)/2<=Qeff k:=um j' (Finset.mem_univ _)
 have a0 (j:Fin 4):At4 i x (l.X0 w j) (T j):=(a4 i x _).pow 2
 have a1 (j:Fin 4):At4 i x (l.X1 w j) (T j):=((a40 i x _).mul (a0 j)).weaken (by omega)
 have a2 (j:Fin 4):At4 i x (l.col60 w c j) (T j):=((a40 i x _).mul (a0 j)).weaken (by omega)
 have mu (d:ℤ)(z:Fin 4->K[X])(h:∀j,At4 i x (z j) (T j+d)):
  At4 i x (μ (l.X0 w) (l.X1 w) (l.col60 w c) z) (2*(∑a,U a)+d):=by
  rw[Finset.mul_sum];exact muAt60 x _ _ _ _ T d a0 a1 a2 h
 have small:2*(∑a,U a)<=V+y0 j:=by
  have f:At4 i x (l.hit60 w c) (2*(∑a,U a)+ -y0 j):=by
   rw[uAUM]
   apply mu
   intro d
   have:=jc d
   exact((a4 i x (b.m (w d))).mul (a40 i x _)).weaken (by omega)
  have:=f ne
  unfold V;omega
 obtain⟨a,ah,ea⟩:=l.muH60 w hw c fit
 let τ:=v4 i x g.t
 have fbound:At4 i x (l.hit60 w c) (2*(∑a,U a)+min ((τ+1)/2-y0 j) (τ-Qeff k)):=by
  rw[ea]
  apply At4.add
  ·apply mu
   intro d
   have:=jc d
   exact((a4 i x (b.m (w d))).mul (dd60 g p i x (w d))).weaken (by unfold τ;omega)
  have g0:=mu (-(Qeff k)) a (fun d=>(ah d x).weaken (by have:=kc d;unfold e at this;omega))
  exact((a4 i x _).mul g0).weaken (by unfold τ;omega)
 refine⟨j,k,small,?_⟩
 have h:y0 j<=Qeff k:=by
  have k0:=kc j
  have m0:=l.mv60 (hw j) x
  have fn:=vnn i x (f.b (w j))
  have ln:=vnn i x r.l
  have hx:=vnode i x
  unfold T e at k0
  unfold y0;omega
 have fd:=fbound ne
 change _<=_+4*Qeff k
 unfold τ at fd
 unfold V at *
 clear*-fd h small;omega
end
section
theorem uCsE(w:Fin 4->K)(hw:∀j,w j∈l.V)
 (c:Fin 4->K[X])(fit:∀j,l.u2*l.X2 w j=l.u2*l.col60 w c j)
 (ne:l.hit60 w c≠0)(x:F):
 16*v4 i x g.t+112*v4 i x (l.uhC (hw 0))+24*v4 i x r.l+64*l.uj4 x+48*(∑j,v4 i x (l.L (w j)))<=
 32*v4 i x (l.hit60 w c)+8*v4 i x b.B+∑j,l.cost60 w hw x j:=by
 obtain⟨j,k,lo,hi⟩:=l.uAjJ w hw c fit ne x
 dsimp only at hi lo
 by_cases ht:0<v4 i x b.T
 ·have p0:=l.uCDu w hw j k x ht
  dsimp only at p0
  clear*-hi p0
  omega
 have h0:v4 i x b.T=0:=le_antisymm (not_lt.mp ht) (vnn ..)
 obtain⟨nm,t0,tr,_⟩:=b.u7I (l.sub (hw 0)) x h0
 change v4 i x (l.uhC (hw 0))=0 at tr
 have c0:=Finset.single_le_sum (f:=l.cost60 w hw x) (fun j _=>l.uBh9 w hw x j) (Finset.mem_univ j)
 have u:=Finset.single_le_sum (f:=fun j=>v4 i x (l.L (w j))) (fun j _=>vnn ..) (Finset.mem_univ j)
 have bn:=vnn i x b.B
 have a:=l.out60 (hw j) x h0
 unfold cost60 at *
 have low:v4 i x r.l<=v4 i x Ndom:=by
  rw[(b.row _ (l.sub (hw 0))).lh]
  exact vdvd i x ndomN (LinearJet.Pencil.uAB4 _)
 have sp:l.uj4 x=0:=by
  unfold uj4
  apply if_neg
  intro mem
  have z:=(Finset.mem_filter.mp mem).1
  have eq:=(Multiset.mem_toFinset.mp z)
  have vz:=(mem_roots (mapN i g.tn)).mp eq
  have pos:=(vroot i x g.tn).mpr vz
  omega
 clear*-a u bn c0 tr t0 lo low nm sp;omega
theorem uBiB(w:Fin 4->K)(hw:∀j,w j∈l.V)
 {u:ℕ}(u0:∀j,(l.L (w j)).natDegree=u)
 (c:Fin 4->K[X])(fit:∀j,l.u2*l.X2 w j=l.u2*l.col60 w c j)
 (ne:l.hit60 w c≠0):
 16*g.t.natDegree+112*(l.uhC (hw 0)).natDegree+24*r.l.natDegree+64*l.uor.card+192*u<=
 32*(l.hit60 w c).natDegree+8*b.B.natDegree+
  (∑j:Fin 4,(8*(core60 (f:=f) (w j)).natDegree)):=by
 let R:K[X]->Finset F:=fun p=>(p.map i).roots.toFinset
 let G:Finset F:=((R g.t∪R r.l)∪R (l.uhC (hw 0)))∪Finset.univ.biUnion fun j=>R (l.L (w j))
 have p0:=Finset.sum_le_sum (s:=G) (fun x _=>l.uCsE w hw c fit ne x)
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at p0
 have tt:=vFull i g.t G (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have lt:=vFull i r.l G (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have sub:l.uor⊆G:=(Finset.filter_subset _ _).trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have rebate:(∑ x∈G,l.uj4 x)=(l.uor.card:ℤ):=Rank3.u0D l.uor G sub
 have uu:=vFull i (l.uhC (hw 0)) G (Finset.subset_union_right.trans Finset.subset_union_left)
 have a0 (j:Fin 4)(_:j∈Finset.univ):∑x∈G,v4 i x (l.L (w j))=(u:ℤ):=by
  rw[vFull,u0]
  exact(Finset.subset_biUnion_of_mem (fun j=>R (l.L (w j))) (Finset.mem_univ j)).trans Finset.subset_union_right
 have a:=Finset.sum_congr (s₂:=Finset.univ) rfl a0
 rw[Finset.sum_comm] at a
 simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a
 have d (j:Fin 4)(_:j∈Finset.univ):∑x∈G,l.cost60 w hw x j<=
   ((8*(core60 (f:=f) (w j)).natDegree:ℕ):ℤ):=by
  unfold cost60
  simp only[Finset.sum_add_distrib,<-Finset.mul_sum,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (vSum ..) (by decide)
 have cost:=Finset.sum_le_sum d
 rw[Finset.sum_comm,<-Nat.cast_sum] at cost
 have hit:=vSum i (l.hit60 w c) G
 have bb:=vSum i b.B G
 omega
theorem point60_16(w:Fin 4->K)(hw:∀j,w j∈l.V)
 (c:Fin 4->K[X])(fit:∀j,l.u2*l.X2 w j=l.u2*l.col60 w c j)
 (ne:l.hit60 w c≠0)(x:F):
 16*v4 i x g.t+144*v4 i x (l.uhC (hw 0))+32*v4 i x r.l+128*l.uj4 x+48*(∑j,v4 i x (l.L (w j)))<=
 32*v4 i x (l.hit60 w c)+16*v4 i x b.B+∑j,l.cost60 w hw x j:=by
 obtain⟨j,k,lo,hi⟩:=l.uAjJ w hw c fit ne x
 dsimp only at hi lo
 by_cases ht:0<v4 i x b.T
 ·have p0:=l.fixed60_16 w hw j k x ht
  dsimp only at p0
  clear*-hi p0
  omega
 have h0:v4 i x b.T=0:=le_antisymm (not_lt.mp ht) (vnn ..)
 obtain⟨nm,t0,tr,_⟩:=b.u7I (l.sub (hw 0)) x h0
 change v4 i x (l.uhC (hw 0))=0 at tr
 have c0:=Finset.single_le_sum (f:=l.cost60 w hw x) (fun j _=>l.uBh9 w hw x j) (Finset.mem_univ j)
 have u:=Finset.single_le_sum (f:=fun j=>v4 i x (l.L (w j))) (fun j _=>vnn ..) (Finset.mem_univ j)
 have bn:=vnn i x b.B
 have a:=l.out60 (hw j) x h0
 unfold cost60 at *
 have low:v4 i x r.l<=v4 i x Ndom:=by rw[(b.row _ (l.sub (hw 0))).lh];exact vdvd i x ndomN (LinearJet.Pencil.uAB4 _)
 have sp:l.uj4 x=0:=by
  unfold uj4;apply if_neg;intro mem
  have z:=(Finset.mem_filter.mp mem).1
  have pos:=(vroot i x g.tn).mpr ((mem_roots (mapN i g.tn)).mp (Multiset.mem_toFinset.mp z))
  omega
 clear*-a u bn c0 tr t0 lo low nm sp;omega
theorem count60_16(w:Fin 4->K)(hw:∀j,w j∈l.V)
 {u:ℕ}(u0:∀j,(l.L (w j)).natDegree=u)
 (c:Fin 4->K[X])(fit:∀j,l.u2*l.X2 w j=l.u2*l.col60 w c j)
 (ne:l.hit60 w c≠0):
 16*g.t.natDegree+144*(l.uhC (hw 0)).natDegree+32*r.l.natDegree+128*l.uor.card+192*u<=
 32*(l.hit60 w c).natDegree+16*b.B.natDegree+
  (∑j:Fin 4,(8*(core60 (f:=f) (w j)).natDegree)):=by
 let R:K[X]->Finset F:=fun p=>(p.map i).roots.toFinset
 let G:Finset F:=((R g.t∪R r.l)∪R (l.uhC (hw 0)))∪Finset.univ.biUnion fun j=>R (l.L (w j))
 have p0:=Finset.sum_le_sum (s:=G) (fun x _=>l.point60_16 w hw c fit ne x)
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at p0
 have tt:=vFull i g.t G (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have lt:=vFull i r.l G (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have sub:l.uor⊆G:=(Finset.filter_subset _ _).trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have rebate:(∑ x∈G,l.uj4 x)=(l.uor.card:ℤ):=Rank3.u0D l.uor G sub
 have uu:=vFull i (l.uhC (hw 0)) G (Finset.subset_union_right.trans Finset.subset_union_left)
 have a0 (j:Fin 4)(_:j∈Finset.univ):∑x∈G,v4 i x (l.L (w j))=(u:ℤ):=by
  rw[vFull,u0]
  exact(Finset.subset_biUnion_of_mem (fun j=>R (l.L (w j))) (Finset.mem_univ j)).trans Finset.subset_union_right
 have a:=Finset.sum_congr (s₂:=Finset.univ) rfl a0
 rw[Finset.sum_comm] at a
 simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a
 have d (j:Fin 4)(_:j∈Finset.univ):∑x∈G,l.cost60 w hw x j<=((8*(core60 (f:=f) (w j)).natDegree:ℕ):ℤ):=by
  unfold cost60
  simp only[Finset.sum_add_distrib,<-Finset.mul_sum,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (vSum ..) (by decide)
 have cost:=Finset.sum_le_sum d
 rw[Finset.sum_comm,<-Nat.cast_sum] at cost
 have hit:=vSum i (l.hit60 w c) G
 have bb:=vSum i b.B G
 omega
end
section
open uzv
def uAWc(z:K):=b.m z/l.L z
theorem mul65{z:K}(hz:z∈l.V):l.L z*l.uAWc z=b.m z:=by
 apply EuclideanDomain.mul_div_cancel' (l.ln hz)
 apply utX i (l.ln hz)
 intro x _
 have h:=l.ell65 hz x
 have v:=l.mv60 hz x
 have b0:=vnn i x (f.b z)
 have l0:=vnn i x r.l
 omega
theorem qn65{z:K}(hz:z∈l.V):l.uAWc z≠0:=by
 exact right_ne_zero_of_mul (show l.L z*l.uAWc z≠0 by rw[l.mul65 hz];exact b.mn (l.sub hz))
theorem uDys{z:K}(hz:z∈l.V):4*(b.row z (l.sub hz)).D.n3<=b.B.natDegree:=by
 let y:=b.row z (l.sub hz)
 let T:=loc (Twin.ueZ y.D)
 have dv:T^4∣b.B:=by
  apply utX i (pow_ne_zero _ (udS _))
  intro x _
  rw[vpow i x (show T≠0 from udS _)]
  by_cases gt:0<v4 i x T
  ·have ht:0<v4 i x b.T:=by
    have p0:=(b.uuz (l.sub hz) x).1
    change v4 i x T<=_ at p0
    rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) (p.fn g _ b.hy),vmul i x ndomN g.tn]
    have:=vnn i x (p.FF b.y)
    have:=vnn i x g.t
    omega
   have p0:=(b.u9A (l.sub hz) x ht gt).1
   have p1:=b.uig z (l.sub hz) x ht
   change _+2*v4 i x T<=_ at p1
   have e:v4 i x T=1:=(Twin.ukH i x gt).2
   omega
  have:=vnn i x b.B
  omega
 have h:=natDegree_le_of_dvd dv b.bn
 rw[natDegree_pow,show T.natDegree=y.D.n3 from Twin.urk] at h
 exact h
theorem qdeg65{z:K}(hz:z∈l.V):
  2*((l.uAWc z).natDegree+(l.L z).natDegree)<=b.κ+r.l.natDegree+(b.row z (l.sub hz)).E.natDegree:=by
 have e:=congrArg natDegree (l.mul65 hz)
 rw[natDegree_mul (l.ln hz) (l.qn65 hz),Nat.add_comm] at e
 rw[e]
 let a:=b.row z (l.sub hz)
 rw[b.me (l.sub hz)]
 change 2*a.m.natDegree<=b.κ+r.l.natDegree+a.E.natDegree
 have sm:=a.w.deg_m
 rw[<-a.lh] at sm
 have me:=congrArg natDegree a.c.m2
 rw[natDegree_pow,natDegree_mul a.w.m0 a.w.en] at me
 rw[AbRow.m,natDegree_mul a.w.γn a.c.nn,natDegree_C,zero_add]
 have st:ub2.cost a.D+r.l.natDegree=b.κ:=b.sameκ z (l.sub hz)
 unfold AbRow.E;omega
include l in
theorem uBF3(j:Fin 2):g.t∣(g.h j+p.B j)^2:=by
 have dv (z:K):g.t∣(p.dd g z)^2:=by
  apply utX i g.tn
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
 exact(dvd_add_right h0).mp h1
private theorem uARb(x:F)(P Q:K[X]){n:ℤ}
    (a:At4 i x P n)(b:At4 i x Q n) :
    At4 i x (EuclideanDomain.gcd P Q) n:=by
 rw[EuclideanDomain.gcd_eq_gcd_ab]
 exact((a.mul (a40 i x _)).weaken (by omega)).add
    ((b.mul (a40 i x _)).weaken (by omega))
private theorem coreEven80(P:K[X])(hn:P≠0)(x:F):v4 i x (Twin.core47 P)%2=0:=by
 have n:=AbRow.cgne hn
 obtain⟨H,e⟩:=(uiP _).mp (Twin.uAEU P)
 have hn:H≠0:=by intro t;rw[e,t,sq,zero_mul] at n;contradiction
 rw[e,vpow i x hn];omega
theorem low75{z:K}(hz:z∈l.V):
 ∃R:K[X],R≠0/\∀w∈l.V,∀x:F,v4 i x R<=v4 i x r.l /\
   (0<v4 i x R↔0<v4 i x r.l/\v4 i x (f.a w)<=v4 i x (f.b w)%2):=by
 let Q:=denominator (f.b z)
 let B:=Twin.core47 (f.b z)
 have bn:B≠0:=AbRow.cgne (b.row _ (l.sub hz)).b_ne
 have fac:B*Q=f.b z:=EuclideanDomain.mul_div_cancel' bn (AbRow.cgdvd _)
 have qn:Q≠0:=right_ne_zero_of_mul (show B*Q≠0 by rw[fac];exact(b.row _ (l.sub hz)).b_ne)
 let G:=EuclideanDomain.gcd (f.a z) Q
 obtain⟨A,eq⟩:G∣f.a z:=EuclideanDomain.gcd_dvd_left ..
 have nz0:G*A≠0:=by rw[<-eq];exact f.an _ (b.sub (l.sub hz))
 have gn:=left_ne_zero_of_mul nz0
 have an:=right_ne_zero_of_mul nz0
 let C₀:=EuclideanDomain.gcd r.l A
 obtain⟨R,hr⟩:C₀∣r.l:=EuclideanDomain.gcd_dvd_left ..
 have nz:C₀*R≠0:=by rw[<-hr];exact AbRow.low
 have rn:=right_ne_zero_of_mul nz
 have cn:=left_ne_zero_of_mul nz
 refine⟨R,rn,?_⟩
 intro w hw x
 have h:=congrArg (v4 i x) hr
 rw[vmul i x cn rn] at h
 have c:=vnn i x C₀
 refine⟨by omega,?_⟩
 by_cases hl:0<v4 i x r.l
 case neg=>omega
 have e:v4 i x r.l<=v4 i x Ndom:=by
  rw[(b.row _ (l.sub hz)).lh]
  exact vdvd i x ndomN (LinearJet.Pencil.uAB4 _)
 have n:=vnode i x
 have ht:0<v4 i x b.T:=by
  rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) (p.fn g _ b.hy),vmul i x ndomN g.tn]
  have:=vnn i x g.t
  have:=vnn i x (p.FF b.y)
  omega
 rw[b.sameA _ (l.sub hw) _ (l.sub hz) x ht,(b.same _ (l.sub hw) _ (l.sub hz) x ht).1]
 have ub:=vdvd i x an (show C₀∣A from EuclideanDomain.gcd_dvd_right ..)
 have lo:=uARb (i:=i) x r.l A ((a4 i x _).weaken (min_le_left _ (v4 i x A))) ((a4 i x _).weaken (min_le_right _ _)) cn
 change _<=v4 i x C₀ at lo
 have va:=vmul i x gn an
 rw[<-eq] at va
 have vb:=vmul i x bn qn
 rw[fac] at vb
 have lim:v4 i x Q<=1:=Rank3.uAs8 i x (f.b z) (b.row _ (l.sub hz)).b_ne
 have ev:v4 i x B%2=0:=coreEven80 (i:=i) (f.b z) (b.row _ (l.sub hz)).b_ne x
 have g1:=vdvd i x qn (show G∣Q from EuclideanDomain.gcd_dvd_right ..)
 have g2:=uARb x (f.a z) Q ((a4 i x _).weaken (min_le_left _ (v4 i x Q))) ((a4 i x _).weaken (min_le_right _ _)) gn
 change _<=v4 i x G at g2
 have:=vnn i x A
 have:=vnn i x Q
 omega
theorem divide75{R:K[X]}(rn:R≠0)
 (low:∀w∈l.V,∀x:F,v4 i x R<=v4 i x r.l /\
   (0<v4 i x R↔0<v4 i x r.l/\v4 i x (f.a w)<=v4 i x (f.b w)%2)):
 R∣l.u0/\R∣l.u1/\R∣l.u2:=by
 have dv (z:K)(hz:z∈l.V):R∣l.u0+l.u1*zc47 q z+l.u2*(zc47 q z)^2:=by
  apply utX i rn
  intro x nn
  by_cases pos:0<v4 i x R
  case neg=>exact le_trans (not_lt.mp pos) (vnn ..)
  obtain⟨ll,aa⟩:=(low z hz x).2.mp pos
  have ln:v4 i x r.l<=v4 i x Ndom:=by
   rw[(b.row _ (l.sub hz)).lh]
   exact vdvd i x ndomN (LinearJet.Pencil.uAB4 _)
  have lt:=(low z hz x).1
  have n:=vnode i x
  obtain⟨D,eq⟩:=l.second z hz
  let k:=v4 i x R+2*v4 i x (l.L z)
  have m:=l.mv60 hz x
  have a:=l.L60 hz x
  have nb:=vnn i x (f.b z)
  have m0:At4 i x (b.m z) k:=(a4 i x _).weaken (by unfold k;omega)
  have d0:=(l.lowD80a hz D eq x (by omega)).weaken (show k<=_ by unfold k;omega)
  let YY:=l.u0+l.u1*zc47 q z+l.u2*(zc47 q z)^2
  have cost:At4 i x (YY*l.L z^2) k:=by
   rw[show YY*l.L z^2=g.t^2*D-(g.t*g.h 0+g.t*g.h 1*C (z^q))*b.m z by
    unfold YY zc47;linear_combination eq]
   rw[sub_eq_add_neg,CharTwo.neg_eq]
   exact(((a40 i x _).mul d0).weaken (by omega)).add (((a40 i x _).mul m0).weaken (by omega))
  have v:=cost (mul_ne_zero nn (pow_ne_zero 2 (l.ln hz)))
  rw[vmul i x nn (pow_ne_zero 2 (l.ln hz)),vpow i x (l.ln hz)] at v
  unfold k at v
  omega
 obtain⟨w⟩:=Function.Embedding.nonempty_of_card_le
  (show Fintype.card (Fin 3)<=Fintype.card ↥l.V by simp;have:=l.size;omega)
 let XX (j:Fin 3):=zc47 q (w j).val
 have dist (j k:Fin 3)(h:j≠k):IsUnit (XX j-XX k):=uoh l.qual ((Subtype.val_injective.comp w.injective).ne h)
 have step (j k:Fin 3)(h:j≠k):R∣l.u1+l.u2*(XX j+XX k):=by
  apply(dist j k h).dvd_mul_left.mp
  rw[show (XX j-XX k)*(l.u1+l.u2*(XX j+XX k))=(l.u0+l.u1*XX j+l.u2*XX j^2)-(l.u0+l.u1*XX k+l.u2*XX k^2) by ring]
  exact dvd_sub (dv _ (w j).prop) (dv _ (w k).prop)
 have d2:R∣l.u2:=by
  apply(dist 1 2 (by decide)).dvd_mul_left.mp
  rw[show (XX 1-XX 2)*l.u2=(l.u1+l.u2*(XX 0+XX 1))-(l.u1+l.u2*(XX 0+XX 2)) by ring]
  exact dvd_sub (step 0 1 (by decide)) (step 0 2 (by decide))
 have d1:R∣l.u1:=(dvd_add_left (dvd_mul_of_dvd_left d2 _)).mp (step 0 1 (by decide))
 exact⟨(dvd_add_left (dvd_mul_of_dvd_left d1 _)).mp ((dvd_add_left (dvd_mul_of_dvd_left d2 _)).mp (dv _ (w 0).prop)),d1,d2⟩
theorem common77{z:K}(hz:z∈l.V):
 ∃I₀:K[X],I₀≠0 /\ ∀w∈l.V,∀x:F,v4 i x I₀<=1 /\
   (0<v4 i x I₀↔0<v4 i x g.t/\3<=v4 i x (f.a w)/\v4 i x (f.a w)%2=1):=by
 let A:=f.a z
 let B:=Twin.core47 A
 let R:=denominator A
 let G₀:=EuclideanDomain.gcd B R
 let I₀:=EuclideanDomain.gcd g.t G₀
 have an:A≠0:=f.an z (b.sub (l.sub hz))
 have bn:B≠0:=AbRow.cgne an
 have fac:B*R=A:=EuclideanDomain.mul_div_cancel' bn (AbRow.cgdvd A)
 have rn:R≠0:=right_ne_zero_of_mul (show B*R≠0 by rw[fac];exact an)
 have dt:I₀∣g.t:=EuclideanDomain.gcd_dvd_left _ _
 have di:I₀∣G₀:=EuclideanDomain.gcd_dvd_right _ _
 have db:I₀∣B:=di.trans (EuclideanDomain.gcd_dvd_left _ _)
 have dr:I₀∣R:=di.trans (EuclideanDomain.gcd_dvd_right _ _)
 have ni:=ne_zero_of_dvd_ne_zero g.tn dt
 refine⟨I₀,ni,?_⟩
 intro w hw x
 have vt:=vdvd i x g.tn dt
 have vb:=vdvd i x bn db
 have vr:=vdvd i x rn dr
 have lim:v4 i x R<=1:=Rank3.uAs8 i x A an
 refine⟨vr.trans lim,?_⟩
 by_cases h:0<v4 i x g.t
 case neg=>omega
 have ht:0<v4 i x b.T:=by
  rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) (p.fn g _ b.hy),vmul i x ndomN g.tn]
  have:=vnn i x Ndom
  have:=vnn i x (p.FF b.y)
  omega
 rw[b.sameA _ (l.sub hw) _ (l.sub hz) x ht]
 have ev:v4 i x B%2=0:=(l.uASt hz x).2
 have v:=vmul i x bn rn
 rw[fac] at v
 change 0<v4 i x I₀↔0<v4 i x g.t/\3<=v4 i x A/\v4 i x A%2=1
 constructor
 ·omega
 intro a
 have nr:=vnn i x R
 exact uARb x g.t G₀ ((a4 i x _).weaken h)
  (uARb x B R ((a4 i x _).weaken (by omega)) ((a4 i x _).weaken (by omega))) ni
private theorem uDI2(u a c n e d f z:ℤ)
    (un:0<=u)(ac:a<=c+1)(ev:c%2=0)(cn:0<=c)
    (au:4*u<=a+e)(ue:2*u<=e)(ne:e<=2*n)
    (base:e/2<=d)(sharp:e%4=3\/0<z->(e+1)/2<=d)
    (fn:0<=f)(common:3<=a->a%2=1->1<=f\/(e+1)/2<=d\/min (2*u) n<=d)
    (zn:0<=z)(zero:0<z->z=1/\1<=u/\2*u<e):
    let r:=max (u+z) (2*u-c/2-f)
    r<=2*u/\r<=n/\r<=d:=by
 intro r
 have ub:u+z<=2*u/\u+z<=n/\u+z<=d:=by
  by_cases hz:0<z
  ·have:=sharp (Or.inr hz);omega
  omega
 have hit:2*u-c/2-f<=d:=by
  by_cases h:3<=a
  ·by_cases odd:a%2=1
   ·rcases common h odd with q|q|q<;>omega
   omega
  by_cases h:e%4=3
  ·have:=sharp (Or.inl h);omega
  omega
 unfold r;omega
open uzv
set_option maxHeartbeats 4200000 in
theorem uCbn{z:K}(hz:z∈l.V){ZZ E₀ E₁ E₂:K[X]}(zn:ZZ≠0)
 {I₀:K[X]}(iz:I₀≠0)
 (site:∀w∈l.V,∀x:F,v4 i x I₀<=1 /\
   (0<v4 i x I₀↔0<v4 i x g.t/\3<=v4 i x (f.a w)/\v4 i x (f.a w)%2=1))
 (low:∀w∈l.V,∀x:F,v4 i x ZZ<=v4 i x r.l /\
   (0<v4 i x ZZ↔0<v4 i x r.l/\v4 i x (f.a w)<=v4 i x (f.b w)%2))
 (z0:l.u0=ZZ*E₀)(z1:l.u1=ZZ*E₁)(z2:l.u2=ZZ*E₂){Emax:ℕ}
 (em:∀w∈l.V,∀hw:w∈l.V,(b.row w (l.sub hw)).E.natDegree<=Emax) :
 ∃G A M:K[X],G*(I₀*A)=l.L z^2/\G*(ZZ*M)=b.m z/\A≠0/\M≠0 /\
   A.natDegree+(b.row z (l.sub hz)).D.n3+I₀.natDegree<=(l.L z).natDegree /\
   2*A.natDegree<=(core60 (f:=f) z).natDegree /\
   2*(M.natDegree+(l.L z).natDegree+(b.row z (l.sub hz)).D.n3)<=b.κ+r.l.natDegree+(b.row z (l.sub hz)).E.natDegree /\
   2*M.natDegree+2*(l.L z).natDegree+2*(b.row z (l.sub hz)).D.n3+r.l.natDegree<=b.κ+b.B.natDegree+(b.row z (l.sub hz)).E.natDegree+2*I₀.natDegree /\
   ((∀w∈l.V,(b.κ-r.l.natDegree)+Emax+1+3000+(core60 (f:=f) w).natDegree<2*((denominator (f.a w)).natDegree+(l.L w).natDegree))->2*M.natDegree+4*(b.row z (l.sub hz)).D.n3<=b.κ+b.B.natDegree) /\
   ∀c:K[X],l.u2*(C (z^q)^4*l.L z^2)=l.u2*(c*l.L z^2) ->
     rowrel g.t (g.h 0) (g.h 1) (E₀*I₀) (E₁*I₀) (E₂*I₀) (uzv.row M (C (z^q)) A c):=by
 obtain⟨D,eq⟩:=l.second z hz
 have ld:I₀∣l.L z^2:=by
  apply utX i iz
  intro x _
  rw[vpow i x (l.ln hz)]
  obtain⟨lim,pos⟩:=site z hz x
  have ua:=l.uAW2 hz x
  dsimp only at ua
  have ne:=vnn i x (b.row z (l.sub hz)).E
  have nn:=vnn i x (l.L z)
  by_cases h:0<v4 i x I₀
  ·have:=pos.mp h;omega
  omega
 obtain⟨J,eJ⟩:=ld
 have jn:J≠0:=right_ne_zero_of_mul (show I₀*J≠0 by rw[<-eJ];exact pow_ne_zero _ (l.ln hz))
 have divJ (x:F):2*v4 i x (l.L z)=v4 i x I₀+v4 i x J:=by
  have t:=congrArg (v4 i x) eJ
  rw[vpow i x (l.ln hz),vmul i x iz jn] at t
  exact t
 let G:=EuclideanDomain.gcd J (EuclideanDomain.gcd (b.m z) D)
 have ga:G∣J:=EuclideanDomain.gcd_dvd_left _ _
 have gm:G∣b.m z:=(EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_left _ _)
 have gd:G∣D:=(EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_right _ _)
 have gn:=ne_zero_of_dvd_ne_zero (b.mn (l.sub hz)) gm
 obtain⟨A,ja⟩:=ga
 obtain⟨M,eM⟩:=gm
 obtain⟨R,eR⟩:=gd
 have eA:l.L z^2=G*(I₀*A):=by rw[eJ,ja];ring
 have an:A≠0:=right_ne_zero_of_mul (show G*A≠0 by rw[<-ja];exact jn)
 have mn:=right_ne_zero_of_mul (show G*M≠0 by rw[<-eM];exact b.mn (l.sub hz))
 let T:=l.uhC hz
 let E:=(b.row z (l.sub hz)).E
 let C₀:=core60 (f:=f) z
 have localBound (x:F) :
    v4 i x (l.L z)+v4 i x T<=v4 i x G /\
    4*v4 i x (l.L z)<=2*v4 i x G+v4 i x C₀+2*v4 i x I₀:=by
  obtain⟨ac,ev⟩:=l.uASt hz x
  have ve:3*v4 i x T<=v4 i x E:=(b.uuz (l.sub hz) x).2
  have vt:0<v4 i x T->v4 i x Ndom=1/\v4 i x T=1:=fun hv=>Twin.ukH i x hv
  have vn:=vnn i x T
  have vs:v4 i x T<=1:=by by_cases h:0<v4 i x T;exact(vt h).2.le;omega
  have nn:v4 i x E<=2*v4 i x (b.m z):=by
   have mv:=l.mv60 hz x
   have:=vnn i x (f.b z)
   have:=vnn i x r.l
   unfold E;omega
  let u:=v4 i x (l.L z)
  let w:=max (u+v4 i x T) (2*u-v4 i x C₀/2-v4 i x I₀)
  have un:=vnn i x (l.L z)
  have cn:0<=v4 i x I₀:=vnn ..
  have triple (ht:0<v4 i x T):v4 i x T=1/\1<=u/\2*u<v4 i x E:=by
   obtain⟨da,db⟩:=b.u0B (l.sub hz) (l.sub hz)
   have div:T∣l.L z:=l.div71 z hz T (by
    rw[b.ua (l.sub hz)]
    exact dvd_add da (dvd_mul_of_dvd_right db _)) db
   have ul:=vdvd i x (l.ln hz) div
   have h:=(b.row z (l.sub hz)).w.uA2d i x
   rw[<-(b.row z (l.sub hz)).a] at h
   change v4 i x (f.a z)-v4 i x (f.a z)%2+3*v4 i x T<=v4 i x E at h
   have lu:=l.L60 hz x
   change 4*u<=v4 i x (f.a z)+v4 i x E at lu
   have:=vt ht
   unfold u;unfold u at lu;omega
  have bound (d:ℤ)(lo:v4 i x E/2<=d)
     (hi:v4 i x E%4=3\/0<v4 i x T->(v4 i x E+1)/2<=d)
     (common:3<=v4 i x (f.a z)->v4 i x (f.a z)%2=1->1<=v4 i x I₀\/(v4 i x E+1)/2<=d\/min (2*u) (v4 i x (b.m z))<=d):
     w<=2*u/\w<=v4 i x (b.m z)/\w<=d:=
   uDI2 u _ _ _ _ d (v4 i x I₀) _ un ac ev (vnn ..) (l.L60 hz x) (l.ell65 hz x) nn lo hi cn common vn triple
  have ub:=bound (v4 i x E) (by omega) (by omega) (by intro h _;right;left;omega)
  have hD:At4 i x D w:=by
   intro dn
   obtain⟨q0,q1⟩:=l.uAla hz D eq x
   apply(bound (v4 i x D) (q0 dn) ?_ ?_).2.2
   ·intro h
    exact q1 (h.imp_right (fun t=>(vt t).1.symm.le)) dn
   intro he odd
   by_cases ht:0<v4 i x g.t
   ·by_cases node:1<=v4 i x Ndom
    ·exact .inr (.inl (q1 (.inr node) dn))
    left
    exact(site z hz x).2.mpr ⟨ht,he,odd⟩
   right;right
   let j:=min (2*u) (v4 i x (b.m z))
   have us:At4 i x (l.L z^2) j:=by intro _;rw[vpow i x (l.ln hz)];unfold j u;omega
   have mv:At4 i x (b.m z) j:=fun _=>min_le_right _ _
   have fac (P Q:K[X])(h:At4 i x Q j):At4 i x (P*Q) j:=((a40 _ _ P).mul h).weaken (by omega)
   have lim:At4 i x (g.t^2*D) j:=by
    rw[<-eq]
    exact((((fac _ _ us).add (fac _ _ (fac _ _ us))).add (fac _ _ (fac _ _ us))).add
      (fac _ _ mv)).add (fac _ _ (fac _ _ mv))
   have q:=lim (mul_ne_zero (pow_ne_zero _ g.tn) dn)
   rw[vmul i x (pow_ne_zero _ g.tn) dn,vpow i x g.tn] at q
   change j<=_
   omega
  have sq:At4 i x J w:=by
   intro _
   have eqJ:=divJ x
   obtain⟨lim,pos⟩:=site z hz x
   have hi:=ub.1
   by_cases h:0<v4 i x I₀
   case neg=>unfold u at hi;omega
   have pa:=(pos.mp h).2.1
   have uv:=l.uAW2 hz x
   dsimp only at uv
   have ci:=vnn i x C₀
   have ee:=vnn i x E
   change v4 i x (f.a z)+v4 i x E<=4*u+1 at uv
   unfold u at *
   unfold w u
   by_cases t:0<v4 i x T<;>omega
  have gw:w<=v4 i x G:=uARb x _ _ sq (uARb x _ _ (fun _=>ub.2.1) hD) gn
  unfold w u at gw
  omega
 let Sites:=((l.L z).map i).roots.toFinset∪(T.map i).roots.toFinset
 have p0:=Finset.sum_le_sum (s:=Sites) (fun x _=>(localBound x).1)
 have p1:=Finset.sum_le_sum (s:=Sites) (fun x _=>(localBound x).2)
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at p1 p0
 have ll:=vFull i (l.L z) Sites Finset.subset_union_left
 have tt:=vFull i T Sites Finset.subset_union_right
 have cc:=vSum i C₀ Sites
 have ee:=vSum i E Sites
 have rebate:=vSum i I₀ Sites
 have gg:=vSum i G Sites
 have ca:=congrArg natDegree eA
 rw[natDegree_pow,natDegree_mul gn (mul_ne_zero iz an),natDegree_mul iz an] at ca
 have cm:=congrArg natDegree eM
 rw[natDegree_mul gn mn,<-l.mul65 hz,natDegree_mul (l.ln hz) (l.qn65 hz)] at cm
 have d:=l.qdeg65 hz
 have td:T.natDegree=(b.row z (l.sub hz)).D.n3:=Twin.urk
 have nod (x:F):v4 i x r.l<=v4 i x Ndom:=by
  rw[(b.row _ (l.sub hz)).lh]
  exact vdvd i x ndomN (LinearJet.Pencil.uAB4 _)
 have take (x:F)(pos:0<v4 i x ZZ):v4 i x G+v4 i x ZZ<=v4 i x (b.m z)/\At4 i x D (v4 i x G+v4 i x ZZ):=by
  obtain⟨ll,aa⟩:=(low z hz x).2.mp pos
  have h0:=(low z hz x).1
  have h1:=nod x
  have h2:=vnode i x
  have mv:=l.mv60 hz x
  have lu:=l.L60 hz x
  have nb:=vnn i x (f.b z)
  have gd0:=vdvd i x (pow_ne_zero 2 (l.ln hz)) (show G∣l.L z^2 from ⟨I₀*A,eA⟩)
  rw[vpow i x (l.ln hz)] at gd0
  exact⟨by omega,(l.lowD80a hz D eq x (by omega)).weaken (by omega)⟩
 have mz:ZZ∣M:=by
  apply utX i zn
  intro x _
  by_cases pos:0<v4 i x ZZ
  ·have h:=(take x pos).1
   rw[eM,vmul i x gn mn] at h
   omega
  exact(not_lt.mp pos).trans (vnn ..)
 have rz:ZZ∣R:=by
  apply utX i zn
  intro x nr
  by_cases pos:0<v4 i x ZZ
  ·have h:=(take x pos).2 (show D≠0 by rw[eR];exact mul_ne_zero gn nr)
   rw[eR,vmul i x gn nr] at h
   omega
  exact(not_lt.mp pos).trans (vnn ..)
 obtain⟨M₀,mz⟩:=mz
 obtain⟨R₀,rz⟩:=rz
 have mn0:=right_ne_zero_of_mul (show ZZ*M₀≠0 by rw[<-mz];exact mn)
 have dm:=congrArg natDegree mz
 rw[natDegree_mul zn mn0] at dm
 refine⟨G,A,M₀,eA.symm,by rw[<-mz,<-eM],an,mn0,by omega,?_,by omega,?_,?_,?_⟩
 ·change _<=C₀.natDegree
  omega
 ·have bound (x:F):2*v4 i x (l.L z)+2*v4 i x r.l+2*v4 i x T<=2*v4 i x G+2*v4 i x ZZ+v4 i x b.B+2*v4 i x I₀:=by
   have h:=(localBound x).1
   have nz:=vnn i x ZZ
   have nB:=vnn i x b.B
   have ni:=vnn i x I₀
   by_cases lo:0<v4 i x r.l
   case neg=>omega
   have ll:=nod x
   have nl:=vnode i x
   have t0:v4 i x T=0:=by
    by_contra tt
    have nv:=vnn i x T
    have lim:=Twin.uAiL i x (show 0<v4 i x T by omega)
    rw[<-(b.row _ (l.sub hz)).lh] at lim
    omega
   by_cases edge:0<v4 i x I₀ \/ 0<v4 i x ZZ
   ·omega
   have lv:=l.L60 hz x
   have aa:=l.uAW2 hz x;dsimp only at aa
   have el:=l.ell65 hz x
   have mv:=l.mv60 hz x
   have zc:=(low z hz x).2
   have nb:=vnn i x (f.b z)
   have na:=vnn i x (f.a z)
   have un:=vnn i x (l.L z)
   have jd:=divJ x
   let j:=v4 i x (l.L z)+1
   have us:At4 i x J j:=by intro _;unfold j;omega
   have mm:At4 i x (b.m z) j:=(a4 i x _).weaken (by unfold j;omega)
   have dd:At4 i x D j:=(l.lowD80a hz D eq x (by omega)).weaken (by unfold j;omega)
   have gj:j<=v4 i x G:=uARb x _ _ us (uARb x _ _ mm dd) gn
   unfold j at gj
   omega
  let S:=((l.L z).map i).roots.toFinset∪(r.l.map i).roots.toFinset∪(T.map i).roots.toFinset
  have eg:=Finset.sum_le_sum (s:=S) fun x _=>bound x
  simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at eg
  rw[vFull i (l.L z) S (Finset.subset_union_left.trans Finset.subset_union_left),
     vFull i r.l S (Finset.subset_union_right.trans Finset.subset_union_left),
     vFull i T S Finset.subset_union_right] at eg
  have v1:=vSum i G S
  have v2:=vSum i b.B S
  have v3:=vSum i ZZ S
  have v4':=vSum i I₀ S
  clear*-eg v1 v2 v3 v4' d cm dm td
  omega
 ·intro wide
  have bound (x:F):v4 i x E+v4 i x r.l+4*v4 i x T<=2*v4 i x G+2*v4 i x ZZ+v4 i x b.B:=by
   let j:=(v4 i x E+v4 i x r.l+4*v4 i x T-2*v4 i x ZZ-v4 i x b.B+1)/2
   have ub:v4 i x E<=4*v4 i x (l.L z)+v4 i x b.B+v4 i x r.l:=l.uBi6 em wide hz x
   have nn:=vnn i x b.B
   have nl:=vnn i x r.l
   have nb:=vnn i x (f.b z)
   have nt:=vnn i x T
   have nz:=vnn i x ZZ
   have mv:2*v4 i x (b.m z)=v4 i x (f.b z)+v4 i x r.l+v4 i x E:=l.mv60 hz x
   have get:j<=2*v4 i x (l.L z)/\j<=v4 i x (b.m z)/\At4 i x D j:=by
    have h0:=nod x
    have h1:=vnode i x
    have tv:=b.uuz (l.sub hz) x
    change v4 i x T<=_/\_ at tv
    by_cases pos:0<v4 i x Ndom
    ·have ht:0<v4 i x b.T:=by
      rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) (p.fn g _ b.hy),vmul i x ndomN g.tn]
      have:=vnn i x g.t
      have:=vnn i x (p.FF b.y)
      omega
     have p0:=b.uig z (l.sub hz) x ht
     change _+2*v4 i x T<=_ at p0
     have oa:=l.uAW2 hz x
     dsimp only at oa
     have na:=vnn i x (f.a z)
     have dv:=l.lowD80a hz D eq x pos
     have nl0:=vnn i x r.l
     have tr:0<v4 i x T->v4 i x T=1/\v4 i x r.l=0/\1<=v4 i x (f.a z)/\2<=v4 i x (f.b z):=by
      intro y
      have ha:=((b.row _ (l.sub hz)).w.u9E i x y).1
      rw[<-(b.row _ (l.sub hz)).a] at ha
      have ll:=Twin.uAiL i x y
      rw[<-(b.row _ (l.sub hz)).lh] at ll
      exact⟨(Twin.ukH i x y).2,ll,ha,(b.u9A (l.sub hz) x ht y).1⟩
     have zc:=(low z hz x).2
     change v4 i x (f.a z)+v4 i x E<=_ at oa
     have e1:j<=2*v4 i x (l.L z)/\j<=v4 i x (b.m z)/\j<=(v4 i x E+v4 i x r.l+1)/2:=by
      unfold j
      by_cases y:0<v4 i x T
      ·obtain⟨_,_,_,_⟩:=tr y;omega
      by_cases z0:0<v4 i x ZZ<;>omega
     exact⟨e1.1,e1.2.1,dv.weaken e1.2.2⟩
    have us:At4 i x (l.L z^2) j:=by intro _;rw[vpow i x (l.ln hz)];unfold j;omega
    have mm:At4 i x (b.m z) j:=by intro _;unfold j;omega
    refine⟨by unfold j;omega,mm (b.mn (l.sub hz)),?_⟩
    intro dn
    by_cases ht:0<v4 i x b.T
    ·have h:=b.bv z (l.sub hz) x ht
     have lo:v4 i x E/2<=v4 i x D:=(l.uAla hz D eq x).1 dn
     unfold j;omega
    have t0:=(b.u7I (l.sub hz) x (le_antisymm (not_lt.mp ht) (vnn ..))).2.1
    have fac (P Q:K[X])(h:At4 i x Q j):At4 i x (P*Q) j:=((a40 _ _ P).mul h).weaken (by omega)
    have lim:At4 i x (g.t^2*D) j:=by
     rw[<-eq]
     exact((((fac _ _ us).add (fac _ _ (fac _ _ us))).add (fac _ _ (fac _ _ us))).add
       (fac _ _ mm)).add (fac _ _ (fac _ _ mm))
    have q:=lim (mul_ne_zero (pow_ne_zero _ g.tn) dn)
    rw[vmul i x (pow_ne_zero _ g.tn) dn,vpow i x g.tn] at q
    change j<=_
    omega
   have us:At4 i x J j:=by
    intro _
    have xj:=divJ x
    have hg:=get.1
    by_cases h:0<v4 i x I₀
    case neg=>omega
    obtain⟨lim,pos⟩:=site z hz x
    have a3:=(pos.mp h).2.1
    have uv:=l.uAW2 hz x
    dsimp only at uv
    change v4 i x (f.a z)+v4 i x E<=_ at uv
    have nv:=vnode i x
    have ll:=nod x
    by_cases tr:0<v4 i x T
    ·have ht:0<v4 i x b.T:=by
      rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) (p.fn g _ b.hy),vmul i x ndomN g.tn]
      have:=(pos.mp h).1
      have:=vnn i x (p.FF b.y)
      have h0:=vnn i x Ndom
      omega
     have pp:=b.uig z (l.sub hz) x ht
     change _+2*v4 i x T<=_ at pp
     have bv:=(b.u9A (l.sub hz) x ht tr).1
     have th:v4 i x T=1:=(Twin.ukH i x tr).2
     have v0:=Twin.uAiL i x tr
     rw[<-(b.row _ (l.sub hz)).lh] at v0
     unfold j;omega
    by_cases tn:0<v4 i x Ndom
    ·have ht:0<v4 i x b.T:=by
      rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) (p.fn g _ b.hy),vmul i x ndomN g.tn]
      have h0:=vnn i x g.t
      have:=vnn i x (p.FF b.y)
      omega
     have pp:=b.uig z (l.sub hz) x ht
     change _+2*v4 i x T<=_ at pp
     unfold j;omega
    unfold j;omega
   have mm:At4 i x (b.m z) j:=fun _=>get.2.1
   have dm:=get.2.2
   have gj:j<=v4 i x G:=uARb x _ _ us (uARb x _ _ mm dm) gn
   unfold j at gj
   omega
  let S:=((E.map i).roots.toFinset∪(r.l.map i).roots.toFinset)∪(T.map i).roots.toFinset
  have eg:=Finset.sum_le_sum (s:=S) fun x _=>bound x
  simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at eg
  rw[vFull i E S (Finset.subset_union_left.trans Finset.subset_union_left),
     vFull i r.l S (Finset.subset_union_right.trans Finset.subset_union_left),
     vFull i T S Finset.subset_union_right] at eg
  have v1:=vSum i G S
  have v2:=vSum i b.B S
  have v3:=vSum i ZZ S
  clear*-eg v1 v2 v3 d cm dm td
  unfold E at eg;omega
 intro c fit
 rw[fit,eA,eM,eR,mz,rz,z0,z1,z2] at eq
 refine⟨R₀,?_⟩
 apply mul_left_cancel₀ (mul_ne_zero gn zn)
 change G*ZZ*(g.t*g.h 0*M₀+g.t*g.h 1*(C (z^q)*M₀)+(E₀*I₀)*A+(E₁*I₀)*(C (z^q)^2*A)+(E₂*I₀)*(c*A))=_
 linear_combination eq
theorem gap73{k L v e B u u₀ t x₀ x₁:ℕ}
 (tv:4*v<=B)(u_le:u+v<=u₀)(uc:u₀<=64105)(lo:3*v<=e)(joint:e+2097166+8*v<=7*k+L)
 (h₀:4*x₀+2097156+B<=2*(t+L)+4*k)
 (h₁:4*x₁+2097156+B<=2*(t+L)+4*k)
 (cap:4*u+4*v+L<=k+B+e)
 (done:2097156+B+8*v<=6*k+4*L+2*e+2*u+300->2097156+8*v<=6*k+2*L+B+6*u+300->6*k+B+2*e+2*u+300<2097156+8*v):
 let old:=(k+L+e)/2-u₀-v
 let m:=if 2097156+B+8*v<=6*k+4*L+2*e+2*u+300 then min (min old ((k+B-4*v)/2)) ((k+B+e-2*u-4*v-L)/2) else old
 m+3*u+max m u+2*max x₀ x₁+150<t:=by
 intro old m
 have low:u<=old:=by unfold old;omega
 have up:2*old+2*u₀+2*v<=k+L+e:=by unfold old;omega
 have a:u<=(k+B-4*v)/2:=by omega
 unfold m
 split
 ·rename_i h
  have b:=done h
  have c:u<=(k+B+e-2*u-4*v-L)/2:=by omega
  have aux (n:ℕ)(un:u<=n)(na:n<=(k+B-4*v)/2)(nc:n<=(k+B+e-2*u-4*v-L)/2):
   n+3*u+max n u+2*max x₀ x₁+150<t:=by
   rw[max_eq_left un]
   by_cases h2:2097156+8*v<=6*k+2*L+B+6*u+300
   ·have bh:=b h2
    clear*-bh h₀ h₁ nc cap
    omega
   clear*-h2 h₀ h₁ na tv
   omega
  exact aux _ (le_min (le_min low a) c) ((min_le_left ..).trans (min_le_right ..)) (min_le_right ..)
 rename_i h
 clear*-low up u_le h h₀ h₁
 rw[max_eq_left low]
 omega
open uzv
theorem uDGr(w:Fin 4->K)(hw:∀j,w j∈l.V)
 (same:∀j k,(l.L (w j)).natDegree=(l.L (w k)).natDegree)
 (c:Fin 4->K[X])(cd:∀j,(c j).natDegree=0)
 (fit:∀j,l.u2*l.X2 w j=l.u2*l.col60 w c j)
 {z:K}(hz:z∈l.V)
 (em:∀j∈l.V,∀h:j∈l.V,(b.row j (l.sub h)).E.natDegree<=(b.row z (l.sub hz)).E.natDegree)
 {z₀:K}(hz₀:z₀∈l.V)
 (cm:∀y∈l.V,(core60 (f:=f) y).natDegree<=(core60 (f:=f) z₀).natDegree)
 (large:¬12*b.κ+2*r.l.natDegree+4*(b.row z (l.sub hz)).E.natDegree+8*(core60 (f:=f) z₀).natDegree<=4194310+28*(b.row z (l.sub hz)).D.n3+16*l.uor.card)
 (uCR2:¬12*b.κ+4*(b.row z (l.sub hz)).E.natDegree+2*b.B.natDegree+8*(core60 (f:=f) z₀).natDegree<=4194310+36*(b.row z (l.sub hz)).D.n3+32*l.uor.card):
 l.hit60 w c=0:=by
 let y:=b.row z (l.sub hz)
 let u₀:=(l.L z).natDegree
 obtain⟨ZZ,zn,low⟩:=l.low75 hz
 obtain⟨⟨E₀,z0⟩,⟨E₁,z1⟩,⟨E₂,z2⟩⟩:=l.divide75 zn low
 obtain⟨I₀,iz,site⟩:=l.common77 hz
 choose Q N R qn qr nn rn ad fee md low80 stronger roweq using fun v (h:v∈l.V)=>l.uCbn h zn iz site low z0 z1 z2 (Emax:=y.E.natDegree) em
 let u:=min (u₀-y.D.n3-I₀.natDegree) ((core60 (f:=f) z₀).natDegree/2)
 have uc:u₀<=64105:=l.ld _ hz
 have firstTriple78:u+y.D.n3+I₀.natDegree<=u₀:=by
  have h:=ad z hz
  clear*-h
  unfold u u₀ y
  omega
 have ut:u<=u₀:=by clear_value u;clear*-firstTriple78;omega
 have eq:(b.row z₀ (l.sub hz₀)).D.n3=y.D.n3:=by
  unfold y ubN.n3
  rw[b.orders z₀ (l.sub hz₀) z (l.sub hz)]
 let d:=b.row z₀ (l.sub hz₀)
 have tail:904133*((b.κ:ℤ)-r.l.natDegree)+1155158*(r.l.natDegree:ℤ)+
    95867*((core60 (f:=f) z₀).natDegree:ℤ)<=288494000000+1107443*(y.D.n3:ℤ):=by
  have row:=d.tail63.2.2.2.2.1
  have core:=(b.u6S (l.sub hz₀)).1
  have st:ub2.cost d.D+r.l.natDegree=b.κ:=b.sameκ z₀ (l.sub hz₀)
  have ll:r.l.natDegree=d.D.n0+d.D.n1:=by rw[d.lh,loc_deg,low_card]
  have lo:=d.D.hWF_lo
  unfold ub2.cost at st
  norm_num[wY] at st lo
  change d.D.n3=y.D.n3 at eq
  unfold core60
  clear*-row core st ll lo eq
  unfold d at *
  omega
 let big:=2097156+b.B.natDegree+8*y.D.n3<=6*b.κ+4*r.l.natDegree+2*y.E.natDegree+2*u+300
 let old:=(b.κ+r.l.natDegree+y.E.natDegree)/2-u₀-y.D.n3
 let m:=if big then min (min old ((b.κ+b.B.natDegree-4*y.D.n3)/2)) ((b.κ+b.B.natDegree+y.E.natDegree-2*u-4*y.D.n3-r.l.natDegree)/2) else old
 have ub:2*u<=(core60 (f:=f) z₀).natDegree:=by have h:=min_le_right (u₀-y.D.n3-I₀.natDegree) ((core60 (f:=f) z₀).natDegree/2);change u<=_ at h;clear_value u;clear*-h;omega
 have b4:4*y.D.n3<=b.B.natDegree:=l.uDys hz
 have joint:=(b.meas z (l.sub hz)).joint
 have too:4194310+28*y.D.n3+16*l.uor.card<12*b.κ+2*r.l.natDegree+4*y.E.natDegree+8*(core60 (f:=f) z₀).natDegree:=lt_of_not_ge large
 have too16:4194310+36*y.D.n3+32*l.uor.card<12*b.κ+4*y.E.natDegree+2*b.B.natDegree+8*(core60 (f:=f) z₀).natDegree:=lt_of_not_ge uCR2
 have wide (h:big):∀w∈l.V,(b.κ-r.l.natDegree)+y.E.natDegree+1+3000+(core60 (f:=f) w).natDegree<2*((denominator (f.a w)).natDegree+(l.L w).natDegree):=by
  intro w hw
  let t:=b.row w (l.sub hw)
  have eq1:t.D.n3=y.D.n3:=by
   unfold t y ubN.n3
   rw[b.orders w (l.sub hw) z (l.sub hz)]
  have cheap:1000000*((b.κ:ℤ)-r.l.natDegree)+1155158*(r.l.natDegree:ℤ)-1107443*(t.D.n3:ℤ)-95867*((denominator (t.D.gj 2)).natDegree:ℤ)<288494000000:=by
   have row:=t.tail63.2.2.2.2.1
   have st:ub2.cost t.D+r.l.natDegree=b.κ:=b.sameκ w (l.sub hw)
   have ll:r.l.natDegree=t.D.n0+t.D.n1:=by rw[t.lh,loc_deg,low_card]
   have lo:=t.D.hWF_lo
   unfold ub2.cost at st
   norm_num[wY] at st lo
   clear*-row st ll lo
   omega
  rw[eq1,<-t.a] at cheap
  have le:=(l.common65 _ hw _ hz)
  have cc:=cm w hw
  have rl:r.l.natDegree<=b.κ:=by have:=b.sameκ z (l.sub hz);clear*-this;omega
  unfold big at h
  have ev75:((core60 (f:=f) z₀).natDegree:ℤ)+2097166+11*(y.D.n3:ℤ)<=7*(b.κ:ℤ)+r.l.natDegree:=by
   have he:=(b.cheap70 (l.sub hz₀)).1
   have hc:=(b.u6S (l.sub hz₀)).1
   unfold core60
   clear*-he hc eq
   unfold y at *
   omega
  have hh:=room73 (B:=b.B.natDegree) (A:=u) (f:=l.uor.card) (u:=u₀) (e:=y.E.natDegree)
    tail (by positivity) (by exact_mod_cast b4) (by positivity) (by clear_value u;clear*-ub;push_cast;omega) (by exact_mod_cast ut) joint (by exact_mod_cast h) (by exact_mod_cast too) ev75 cheap
  unfold u₀ at hh
  clear*-hh le cc rl;omega
 have done (h:big)(h2:2097156+8*y.D.n3<=6*b.κ+2*r.l.natDegree+b.B.natDegree+6*u+300):6*b.κ+b.B.natDegree+2*y.E.natDegree+2*u+300<2097156+8*y.D.n3:=by
  have cut:890329*((b.κ:ℤ)-r.l.natDegree)+1122289*(r.l.natDegree:ℤ)+109671*((core60 (f:=f) z₀).natDegree:ℤ)<=284690000000+1101832*(y.D.n3:ℤ):=by
   have core:=(b.u6S (l.sub hz₀)).1
   have st:ub2.cost d.D+r.l.natDegree=b.κ:=b.sameκ z₀ (l.sub hz₀)
   have ll:r.l.natDegree=d.D.n0+d.D.n1:=by rw[d.lh,loc_deg,low_card]
   have lo:=d.D.hWF_lo
   unfold ub2.cost at st
   norm_num[wY] at st lo
   have row:=(show ¬ujH d.D from d.nop63)
   change d.D.n3=y.D.n3 at eq
   unfold core60
   by_contra h0
   apply row
   unfold ujH
   right;right;right;left
   have ex:=Int.natCast_nonneg (ucu.nativeExceptional d.D)
   clear*-core st ll lo eq h0 ex
   unfold d at *
   omega
  unfold big at h
  have ev75:((core60 (f:=f) z₀).natDegree:ℤ)+2097166+11*(y.D.n3:ℤ)<=7*(b.κ:ℤ)+r.l.natDegree:=by
   have he:=(b.cheap70 (l.sub hz₀)).1
   have hc:=(b.u6S (l.sub hz₀)).1
   unfold core60
   clear*-he hc eq
   unfold y at *
   omega
  have hh:=uBkK (B:=b.B.natDegree) (A:=u) (f:=l.uor.card) (e:=y.E.natDegree)
   tail (by positivity) (by exact_mod_cast b4) (by positivity) (by positivity) (by exact_mod_cast ub) (by positivity) ev75 joint (by exact_mod_cast h) (by clear_value u;clear*-h2;push_cast;omega)
   cut
  exact_mod_cast hh
 have uq (v:K)(h:v∈l.V):(N v h).natDegree<=u:=by
  have eq:(l.L v).natDegree=u₀:=l.common65 _ h _ hz
  have e:(b.row v (l.sub h)).D.n3=y.D.n3:=by
   unfold y ubN.n3
   rw[b.orders v (l.sub h) z (l.sub hz)]
  have c1:=cm v h
  have e1:=(em v h h)
  have c2:=fee v h
  have d:=ad v h
  rw[e] at d
  clear*-eq c1 c2 d;unfold u
  omega
 have qm (v:K)(h:v∈l.V):(R v h).natDegree<=m:=by
  have a:=md v h
  have e:(b.row v (l.sub h)).D.n3=y.D.n3:=by
   unfold y ubN.n3
   rw[b.orders v (l.sub h) z (l.sub hz)]
  rw[e] at a
  unfold y at a
  have eq:(l.L v).natDegree=u₀:=l.common65 _ h _ hz
  have hb:=em _ h h
  have first:(R v h).natDegree<=old:=by clear*-a eq hb;unfold old y;omega
  unfold m;split
  ·rename_i cond
   refine le_min (le_min first (by have hh:=stronger v h (wide cond);clear*-hh e;unfold y at *;omega)) ?_
   have lim:=low80 v h
   clear_value u;clear*-lim e eq hb firstTriple78
   unfold y at *
   omega
  exact first
 have m_le:m<=old:=by unfold m;split;exact(min_le_left ..).trans (min_le_left ..);exact le_rfl
 have mc:m<=280000:=by
  have h:=b.meas z (l.sub hz)
  have j:=h.caps
  have wt:=h.wid;clear_value m;clear*-j m_le wt joint;unfold old y at m_le;omega
 let r0:=max (p.B 0).natDegree (p.B 1).natDegree
 have dg (j:Fin 2):4*(p.B j).natDegree+2097156+b.B.natDegree<=
  2*(g.t.natDegree+r.l.natDegree)+4*b.κ:=by
  by_cases zn:p.B j=0
  ·have:=p.bz48 g b.B b.κ b.bn b.vd y
   clear*-zn this;rw[zn,natDegree_zero];omega
  exact p.uADs g b.B b.κ b.bn b.vd j zn
 have gap:m+3*u+max m u+2*r0+150<g.t.natDegree:=by
  have h0:y.E.natDegree+2097166+8*y.D.n3<=7*b.κ+r.l.natDegree:=by exact_mod_cast joint
  have h1:3*y.D.n3<=y.E.natDegree:=by exact_mod_cast (b.meas z (l.sub hz)).caps.2.2.2
  have cap:4*u+4*y.D.n3+r.l.natDegree<=b.κ+b.B.natDegree+y.E.natDegree:=by
   have j:=(b.meas z (l.sub hz)).caps
   have he:=(b.cheap70 (l.sub hz₀)).1
   have hc:=(b.u6S (l.sub hz₀)).1
   unfold core60 at ub tail
   clear_value u;clear*-he hc eq b4 ub tail j
   unfold y at *
   omega
  exact gap73 b4 (by clear_value u;clear*-firstTriple78;omega) uc h1 h0 (dg 0) (dg 1) cap done
 let x (j:Fin 4):=C ((w j)^q)
 let L (j:Fin 4):=N (w j) (hw j)
 let H (j:Fin 4):=Q (w j) (hw j)
 let M (j:Fin 4):=R (w j) (hw j)
 let P (j:Fin 4):=x j*M j
 let U (j:Fin 4):=x j^2*L j
 let V (j:Fin 4):=c j*L j
 let a:Rows65:=fun j=>uzv.row (M j) (x j) (L j) (c j)
 have rel (j:Fin 4):rowrel g.t (g.h 0) (g.h 1) (E₀*I₀) (E₁*I₀) (E₂*I₀) (a j):=roweq _ (hw j) _ (fit j)
 have e0:cof a 0=μ L U V P:=by
  have col:(0:Fin 5).succAbove=(![1,2,3,4]:Fin 4->Fin 5):=by funext j;fin_cases j<;>decide
  unfold cof μ
  rw[col]
  apply congrArg Matrix.det
  ext i j:1
  rw[Matrix.submatrix_apply]
  simp only[box,Matrix.of_apply,Fin.cons_succ]
  fin_cases j<;>simp [a,uzv.row,P,U,V,-map_pow]
 have e1:cof a 1=μ L U V M:=by
  have col:(1:Fin 5).succAbove=(![0,2,3,4]:Fin 4->Fin 5):=by funext j;fin_cases j<;>decide
  unfold cof μ
  rw[col]
  apply congrArg Matrix.det
  ext i j:1
  rw[Matrix.submatrix_apply]
  simp only[box,Matrix.of_apply,Fin.cons_succ]
  fin_cases j<;>simp [a,uzv.row,P,U,V,-map_pow]
 have hh:g.t∣cof a 1*g.h 0+cof a 0*g.h 1:=by
  rw[e0,e1]
  apply μlin L U V M P (E₀*I₀) (E₁*I₀) (E₂*I₀) _ _ _ _ g.tn
  intro j
  rw[<-sq,show E₀*I₀*L j+E₁*I₀*U j+E₂*I₀*V j+g.t*g.h 0*M j+g.t*g.h 1*P j=
    (g.t*g.h 0)*M j+(g.t*g.h 1)*P j+E₀*I₀*L j+E₁*I₀*U j+E₂*I₀*V j by ring]
  exact rel j
 have bd (i j):(a i j).natDegree<=uzv.cap m u j:=
  row_bound (qm _ (hw i)) (natDegree_C _) (uq _ (hw i)) (cd i) _
 have test (v:K)(hv:v∈l.V):∃A N:K[X],A≠0/\N≠0/\A.natDegree<=u/\N.natDegree<=m/\
   rowrel g.t (g.h 0) (g.h 1) (E₀*I₀) (E₁*I₀) (E₂*I₀) (uzv.row N (C (v^q)) A (C (v^q)^4)):=
  ⟨_,_,nn _ hv,rn _ hv,uq _ hv,qm _ hv,roweq _ hv _ rfl⟩
 have cut:=uzv.close a g.tn (l.uBF3 0) (l.uBF3 1) l.qual (by have:=l.size;clear*-this;omega) rel hh
  (w:=r0) (le_max_left ..) (le_max_right ..) bd test mc (by clear_value u;clear*-uc ut;omega) gap
 have el (j:Fin 4):l.L (w j)^2=(H j*I₀)*L j:=by rw[<-qn _ (hw j)];unfold H L;ring
 have scale (t a0:Fin 4->K[X])(e:∀j,t j=H j*a0 j):
   μ (l.X0 w) (l.X1 w) (l.col60 w c) t=(∏j,H j)*I₀^3*μ L U V a0:=by
  let mult:Fin 4->K[X]:=![1,I₀,I₀,I₀]
  have prod:(∏j,mult j)=I₀^3:=by simp [mult,Fin.prod_univ_succ];ring
  unfold μ
  rw[mul_assoc (∏j,H j),<-prod,<-Matrix.det_mul_row,<-Matrix.det_mul_column]
  apply congrArg Matrix.det;ext i j:1
  fin_cases j<;>simp [e,X0,X1,col60,U,V,x,el,mult,-map_pow]<;>ring
 have f0 (j:Fin 4):P0 (b:=b) w j=H j*(ZZ*M j):=(qr _ (hw j)).symm
 have f1 (j:Fin 4):P1 (b:=b) w j=H j*(ZZ*P j):=by
  unfold P1 P x
  unfold M H
  rw[<-qr _ (hw j)]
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
 rw[e0,e1] at cut
 unfold hit60 m0 m1
 rw[scale _ _ f0,scale _ _ f1,sm M,sm P]
 linear_combination (∏j,H j)*I₀^3*ZZ*cut
theorem pay60{z w y:K}(hy:y∈l.V)(hw:w∈l.V)(mm:(b.row y (l.sub hy)).E.natDegree<=(b.row w (l.sub hw)).E.natDegree)(hz:z∈l.V)(em:(b.row z (l.sub hz)).E.natDegree<=(b.row w (l.sub hw)).E.natDegree)
 {z₀:K}(hz₀:z₀∈l.V)
 (cm:∀y∈l.V,(core60 (f:=f) y).natDegree<=(core60 (f:=f) z₀).natDegree)
 (large:12*b.κ+2*r.l.natDegree+4*(b.row w (l.sub hw)).E.natDegree+8*(core60 (f:=f) z₀).natDegree<=4194310+28*(b.row w (l.sub hw)).D.n3+16*l.uor.card):
 let v:=(b.row w (l.sub hw)).D.n3
 8*(b.m y).natDegree+8*b.κ+8*(core60 (f:=f) z).natDegree<=
 4194310+28*v+2*r.l.natDegree+16*l.uor.card:=by
 intro v
 let a:=b.row y (l.sub hy)
 have m:2*(b.m y).natDegree<=b.κ+r.l.natDegree+a.E.natDegree:=by
  rw[b.me (l.sub hy)]
  change 2*a.m.natDegree<=_
  have sm:=a.w.deg_m
  rw[<-a.lh] at sm
  have me:=congrArg natDegree a.c.m2
  rw[natDegree_pow,natDegree_mul a.w.m0 a.w.en] at me
  rw[AbRow.m,natDegree_mul a.w.γn a.c.nn,natDegree_C,zero_add]
  have st:ub2.cost a.D+r.l.natDegree=b.κ:=b.sameκ y (l.sub hy)
  unfold AbRow.E;omega
 have tc:=cm z hz
 unfold a at *;omega
theorem uAhy(w:Fin 4->K)(hw:∀j,w j∈l.V)
 {u:ℕ}(u0:∀j,(l.L (w j)).natDegree=u)
 (c:Fin 4->K[X])(cd:∀j,(c j).natDegree=0)
 {z:K}(hz:z∈l.V)
 (em:∀j∈l.V,∀h:j∈l.V,(b.row j (l.sub h)).E.natDegree<=(b.row z (l.sub hz)).E.natDegree)
 {z₀:K}(hz₀:z₀∈l.V)
 (cm:∀y∈l.V,(core60 (f:=f) y).natDegree<=(core60 (f:=f) z₀).natDegree)
 (large:12*b.κ+2*r.l.natDegree+4*(b.row z (l.sub hz)).E.natDegree+8*(core60 (f:=f) z₀).natDegree<=4194310+28*(b.row z (l.sub hz)).D.n3+16*l.uor.card):
 32*(l.hit60 w c).natDegree+8*b.B.natDegree+
  (∑j:Fin 4,(8*(core60 (f:=f) (w j)).natDegree))<
  16*g.t.natDegree+112*(l.uhC (hw 0)).natDegree+24*r.l.natDegree+64*l.uor.card+192*u:=by
 obtain⟨k,_,mx⟩:=Finset.exists_max_image Finset.univ
  (fun j=>(Rz (b:=b) (w j)).natDegree) Finset.univ_nonempty
 let n:=(Rz (b:=b) (w k)).natDegree
 have deg:(l.hit60 w c).natDegree<=n+6*u:=by
  rw[uAUM]
  apply(det_degree _ ![n,2*u,2*u,2*u] ?_).trans
  ·simp[Fin.sum_univ_four];omega
  intro j t
  have v:(l.X0 w j).natDegree=2*u:=by rw[X0,natDegree_pow,u0]
  have d:(C ((w j)^q)^2).natDegree=0:=by rw[natDegree_pow,natDegree_C,mul_zero]
  fin_cases t<;>simp only[Matrix.of_apply]<;>simp[X1,X0,col60,natDegree_pow,u0,-map_pow]
  ·exact mx _ (Finset.mem_univ _)
  ·apply natDegree_mul_le.trans;rw[d,natDegree_pow,u0,zero_add]
  ·apply natDegree_mul_le.trans;rw[cd,natDegree_pow,u0,zero_add]
 have eq:(l.uhC (hw 0)).natDegree=(b.row z (l.sub hz)).D.n3:=by
  rw[l.trip60 (hw 0) hz,uhC,Twin.urk]
 have bz:=p.bz48 g b.B b.κ b.bn b.vd (b.row _ (l.sub (hw k)))
 have bd:n<=(b.m (w k)).natDegree+(p.BB (w k)).natDegree:=natDegree_mul_le
 have h (j:Fin 4)(_:j∈Finset.univ):8*n+8*(core60 (f:=f) (w j)).natDegree+2*b.B.natDegree+1<=
  4*g.t.natDegree+28*(l.uhC (hw 0)).natDegree+6*r.l.natDegree+16*l.uor.card:=by
  have q:=l.pay60 (hw k) hz (em _ (hw k) (hw k)) (hw j) (em _ (hw j) (hw j)) hz₀ cm large
  omega
 have d:=Finset.sum_le_sum h
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at d
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum]
 omega
theorem pay60_16{z w y:K}(hy:y∈l.V)(hw:w∈l.V)(mm:(b.row y (l.sub hy)).E.natDegree<=(b.row w (l.sub hw)).E.natDegree)(hz:z∈l.V)(em:(b.row z (l.sub hz)).E.natDegree<=(b.row w (l.sub hw)).E.natDegree)
 {z₀:K}(hz₀:z₀∈l.V)
 (cm:∀y∈l.V,(core60 (f:=f) y).natDegree<=(core60 (f:=f) z₀).natDegree)
 (large:12*b.κ+4*(b.row w (l.sub hw)).E.natDegree+2*b.B.natDegree+8*(core60 (f:=f) z₀).natDegree<=4194310+36*(b.row w (l.sub hw)).D.n3+32*l.uor.card):
 let v:=(b.row w (l.sub hw)).D.n3
 8*(b.m y).natDegree+8*b.κ+2*b.B.natDegree+8*(core60 (f:=f) z).natDegree<=
 4194310+36*v+4*r.l.natDegree+32*l.uor.card:=by
 intro v
 let a:=b.row y (l.sub hy)
 have m:2*(b.m y).natDegree<=b.κ+r.l.natDegree+a.E.natDegree:=by
  rw[b.me (l.sub hy)];change 2*a.m.natDegree<=_
  have sm:=a.w.deg_m;rw[<-a.lh] at sm
  have me:=congrArg natDegree a.c.m2
  rw[natDegree_pow,natDegree_mul a.w.m0 a.w.en] at me
  rw[AbRow.m,natDegree_mul a.w.γn a.c.nn,natDegree_C,zero_add]
  have st:ub2.cost a.D+r.l.natDegree=b.κ:=b.sameκ y (l.sub hy)
  unfold AbRow.E;omega
 have tc:=cm z hz
 unfold a at *;omega
theorem limit60_16(w:Fin 4->K)(hw:∀j,w j∈l.V)
 {u:ℕ}(u0:∀j,(l.L (w j)).natDegree=u)
 (c:Fin 4->K[X])(cd:∀j,(c j).natDegree=0)
 {z:K}(hz:z∈l.V)
 (em:∀j∈l.V,∀h:j∈l.V,(b.row j (l.sub h)).E.natDegree<=(b.row z (l.sub hz)).E.natDegree)
 {z₀:K}(hz₀:z₀∈l.V)
 (cm:∀y∈l.V,(core60 (f:=f) y).natDegree<=(core60 (f:=f) z₀).natDegree)
 (large:12*b.κ+4*(b.row z (l.sub hz)).E.natDegree+2*b.B.natDegree+8*(core60 (f:=f) z₀).natDegree<=4194310+36*(b.row z (l.sub hz)).D.n3+32*l.uor.card):
 32*(l.hit60 w c).natDegree+16*b.B.natDegree+
  (∑j:Fin 4,(8*(core60 (f:=f) (w j)).natDegree))<
  16*g.t.natDegree+144*(l.uhC (hw 0)).natDegree+32*r.l.natDegree+128*l.uor.card+192*u:=by
 obtain⟨k,_,mx⟩:=Finset.exists_max_image Finset.univ (fun j=>(Rz (b:=b) (w j)).natDegree) Finset.univ_nonempty
 let n:=(Rz (b:=b) (w k)).natDegree
 have deg:(l.hit60 w c).natDegree<=n+6*u:=by
  rw[uAUM]
  apply(det_degree _ ![n,2*u,2*u,2*u] ?_).trans
  ·simp[Fin.sum_univ_four];omega
  intro j t
  have d:(C ((w j)^q)^2).natDegree=0:=by rw[natDegree_pow,natDegree_C,mul_zero]
  fin_cases t<;>simp only[Matrix.of_apply]<;>simp[X1,X0,col60,natDegree_pow,u0,-map_pow]
  ·exact mx _ (Finset.mem_univ _)
  ·apply natDegree_mul_le.trans;rw[d,natDegree_pow,u0,zero_add]
  ·apply natDegree_mul_le.trans;rw[cd,natDegree_pow,u0,zero_add]
 have eq:(l.uhC (hw 0)).natDegree=(b.row z (l.sub hz)).D.n3:=by rw[l.trip60 (hw 0) hz,uhC,Twin.urk]
 have bz:=p.bz48 g b.B b.κ b.bn b.vd (b.row _ (l.sub (hw k)))
 have bd:n<=(b.m (w k)).natDegree+(p.BB (w k)).natDegree:=natDegree_mul_le
 have h (j:Fin 4)(_:j∈Finset.univ):8*n+8*(core60 (f:=f) (w j)).natDegree+4*b.B.natDegree+1<=
  4*g.t.natDegree+36*(l.uhC (hw 0)).natDegree+8*r.l.natDegree+32*l.uor.card:=by
  have q:=l.pay60_16 (hw k) hz (em _ (hw k) (hw k)) (hw j) (em _ (hw j) (hw j)) hz₀ cm large
  omega
 have d:=Finset.sum_le_sum h
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at d
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum]
 omega
end
section
theorem uBP3(w:Fin 4->K)(hw:∀j,w j∈l.V)
 (same:∀j k,(l.L (w j)).natDegree=(l.L (w k)).natDegree)
 (c:Fin 4->K[X])(cd:∀j,(c j).natDegree=0)
 (fit:∀j,l.u2*l.X2 w j=l.u2*l.col60 w c j)
 (_consistent:(l.a1=0/\l.c1=0) \/ ∀j k,w j=w k->c j=c k):l.hit60 w c=0:=by
 let e (z:K):=if h:z∈l.V then (b.row z (l.sub h)).E.natDegree else 0
 obtain⟨z,hz,he⟩:=Finset.exists_max_image l.V e ⟨_,hw 0⟩
 have em (j:K)(hj:j∈l.V)(h:j∈l.V):(b.row j (l.sub h)).E.natDegree<=(b.row z (l.sub hz)).E.natDegree:=by
  simpa only[e,dite_eq_left hj,dite_eq_left hz] using he j hj
 obtain⟨z₀,hz₀,cm⟩:=Finset.exists_max_image l.V (fun v=>(core60 (f:=f) v).natDegree) ⟨_,hw 0⟩
 by_cases large:12*b.κ+2*r.l.natDegree+4*(b.row z (l.sub hz)).E.natDegree+8*(core60 (f:=f) z₀).natDegree<=4194310+28*(b.row z (l.sub hz)).D.n3+16*l.uor.card
 ·by_contra n
  exact(not_lt_of_ge (l.uBiB w hw (fun j=>same j 0) c fit n)) (l.uAhy w hw (fun j=>same j 0) c cd hz em hz₀ cm large)
 by_cases uCR2:12*b.κ+4*(b.row z (l.sub hz)).E.natDegree+2*b.B.natDegree+8*(core60 (f:=f) z₀).natDegree<=4194310+36*(b.row z (l.sub hz)).D.n3+32*l.uor.card
 ·by_contra n
  exact(not_lt_of_ge (l.count60_16 w hw (fun j=>same j 0) c fit n)) (l.limit60_16 w hw (fun j=>same j 0) c cd hz em hz₀ cm uCR2)
 exact l.uDGr w hw same c cd fit hz em hz₀ cm large uCR2
theorem orth_std(w:Fin 4->K)(hw:∀j,w j∈l.V)
 (same:∀j k,(l.L (w j)).natDegree=(l.L (w k)).natDegree):
 Orth g p (l.m0 w (l.X2 w)) (l.m1 w (l.X2 w)) g.t:=by
 have h:g.t∣l.m0 w (l.X2 w)*g.h 0+l.m1 w (l.X2 w)*g.h 1:=by
  refine μlin _ _ _ _ _ l.u0 l.u1 l.u2 _ _ _ _ g.tn ?_
  intro j;rw[<-sq];exact l.second _ (hw j)
 have bb:l.m0 w (l.X2 w)*p.B 0+l.m1 w (l.X2 w)*p.B 1=0:=
  l.uBP3 w hw same (fun j=>C ((w j)^q)^4) (by intro j;rw[natDegree_pow,natDegree_C,mul_zero]) (fun _=>rfl)
   (.inr (by intro j k eq;rw[eq]))
 refine⟨h,bb,?_⟩
 apply mul_right_cancel₀ (b.row _ (l.sub (hw 0))).bb
 rw[zero_mul,Parts.BB,part]
 linear_combination (p.A 0+C ((w 0)^q)*p.A 1)*bb+
   (l.m0 w (l.X2 w)*C ((w 0)^q)-l.m1 w (l.X2 w))*p.pair_AB g 0 1
theorem uDKR(w:Fin 4->K)(a:Fin 4->K[X]):
 μ (l.X0 w) (l.X1 w) (l.col60 w mask) a=l.L (w 3)^2*μ (l.X0 w) (l.X1 w) mask a:=by
 let R:=Matrix.of fun j:Fin 4=> ![a j,l.X0 w j,l.X1 w j,mask j]
 have eq (c:Fin 4->K[X]):(R.updateCol 3 c).det=μ (l.X0 w) (l.X1 w) c a:=by
  unfold μ
  congr 1;ext j k:1
  fin_cases k<;>simp[R]
 rw[<-eq,<-eq,show l.col60 w mask=l.L (w 3)^2 • mask by funext j;fin_cases j<;>simp[col60,mask],
   Matrix.det_updateCol_smul]
theorem uCPI(k:l.a1=0/\l.c1=0)
 {z y v:K}(hz:z∈l.V)(hy:y∈l.V)(hv:v∈l.V)
 (sy:(l.L z).natDegree=(l.L y).natDegree)(sv:(l.L z).natDegree=(l.L v).natDegree):
 Rz (b:=b) z*l.weight y v+Rz (b:=b) y*l.weight v z+Rz (b:=b) v*l.weight z y=0:=by
 let w:Fin 4->K:=![z,y,v,z]
 have hw (j:Fin 4):w j∈l.V:=by fin_cases j<;>simp[w,hz,hy,hv]
 have md (j:Fin 4):(mask j).natDegree=0:=by fin_cases j<;>simp[mask]
 have zero:l.u2=0:=by simp[u2,k.1,k.2]
 have si:∀j,(l.L (w j)).natDegree=(l.L z).natDegree:=by
  intro j;fin_cases j<;>simp[w,<-sy,<-sv]
 have eq:=l.uBP3 w hw (fun j t=>(si j).trans (si t).symm) mask md (by simp[zero]) (.inl k)
 rw[uAUM,uDKR] at eq
 have e:=(mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ (l.ln (hw 3)))
 rw[minor] at e
 simp[X0,X1,w,Rz,weight,-map_pow] at e ⊢
 linear_combination e
theorem uBOh:∃U⊆l.V,40100<=U.card/\∀z∈U,∀y∈U,(l.L z).natDegree=(l.L y).natDegree:=by
 exact⟨l.V,Finset.Subset.rfl,by have:=l.size;omega,l.common65⟩
theorem interpolation(hq:q=1\/q=2)(k:l.a1=0/\l.c1=0):
  ∃U⊆l.V,100<=U.card/\∃R X0p X1p:K[X],R≠0/\∀z∈U,R*(b.m z*p.BB z)=l.L z^2*(X0p+C (z^q)^2*X1p):=by
 obtain⟨U,sub,sz,same⟩:=l.uBOh
 refine⟨U,sub,by omega,?_⟩
 obtain⟨y,hy⟩:=Finset.card_pos.mp (by omega:0< U.card)
 have:=Finset.card_erase_of_mem hy
 obtain⟨v,hv⟩:=Finset.card_pos.mp (by omega:0<(U.erase y).card)
 obtain⟨ne,hv⟩:=Finset.mem_erase.mp hv
 have nz:l.weight y v≠0:=by
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (l.ln (sub hy))) (pow_ne_zero _ (l.ln (sub hv)))) ?_
  exact(uoh hq ne).ne_zero
 let d:=b.m y*p.BB y*l.L v^2
 let e:=b.m v*p.BB v*l.L y^2
 refine⟨l.weight y v,d*C (v^q)^2-e*C (y^q)^2,e-d,nz,?_⟩
 intro z hz
 have q0:=l.uCPI k (sub hz) (sub hy) (sub hv) (same _ hz _ hy) (same _ hz _ hv)
 unfold d e weight
 unfold Rz weight at q0
 linear_combination q0
end
end Pen
end Batch
end Square
end udK
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitMuEnd60
section UnitPackOfFourthAbSix47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}(f:ubr S q)
noncomputable section
namespace udK
variable {f}(s:f.udK)
namespace Six47
variable {n:ℕ}
theorem uAXy(x:Fin n->K[X])(dist:∀i j,i≠j->IsUnit (x i-x j)):
  IsUnit (vandermonde x).det:=by
 rw[det_vandermonde]
 apply IsUnit.prod_univ_iff.mpr
 intro i
 apply IsUnit.prod_iff.mpr
 intro j hj
 exact dist j i (ne_of_gt (Finset.mem_Ioi.mp hj))
theorem vander_dvd{x:Fin n->K[X]}(dist:∀i j,i≠j->IsUnit (x i-x j))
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
 have dvd:T∣M.det*(G*p j):=⟨_,congrFun w j⟩
 exact(uAXy x dist).dvd_mul_left.mp dvd
def pick(i:Fin 3):Fin 6:=⟨i.val,by omega⟩
def sq(x:Fin 6->K[X])(i:Fin 3):=x (pick i)^2
def mass(l:Fin 6->K[X]):= ∏i:Fin 3,l (pick i)^2
def pivot(x l:Fin 6->K[X]):=mass l*(vandermonde (sq x)).det
def vec(x l m:Fin 6->K[X])(i:Fin 6):Fin 4->K[X]:=
 ![m i,l i^2,x i^2*l i^2,x i^4*l i^2]
def table(x l m:Fin 6->K[X]):Matrix (Fin 4) (Fin 4) K[X]:=
 Matrix.of ![![1,0,0,0],vec x l m 0,vec x l m 1,vec x l m 2]
def co(x l m:Fin 6->K[X]):=(table x l m).transpose.adjugate 0
private theorem update_eq(A:Matrix (Fin 4) (Fin 4) K[X])(i:Fin 4)(r:Fin 4->K[X]):
  (A.updateRow i r).det=(A.transpose.adjugate i) ⬝ᵥ r:=by
 rw[<-cramer_transpose_apply,cramer_eq_adjugate_mulVec]
 rfl
theorem pivot_eq(x l m:Fin 6->K[X]):co x l m 0=pivot x l:=by
 let A:=table x l m
 have a:A.det=co x l m 0:=by
  have e:=update_eq A 0 (A 0)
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
 have e0:A 0 0=1:=rfl
 have e1:A 0 1=0:=rfl
 have e2:A 0 2=0:=rfl
 have e3:A 0 3=0:=rfl
 rw[e0,e1,e2,e3,s,Matrix.det_mul,Matrix.det_diagonal]
 simp[pivot,mass]
def trial(i:Fin 6):Fin 4->Fin 6:= ![i,0,1,2]
def eval3(c:Fin 4->K[X])(x:K[X]):=c 1+c 2*x^2+c 3*x^4
def value(x l m:Fin 6->K[X])(i:Fin 6):=
 pivot x l*m i+l i^2*eval3 (co x l m) (x i)
theorem value_eq(x l m:Fin 6->K[X])(i:Fin 6):
  (Matrix.of fun k:Fin 4=>vec x l m (trial i k)).det=value x l m i:=by
 have eq:(Matrix.of fun k:Fin 4=>vec x l m (trial i k))=
   (table x l m).updateRow 0 (vec x l m i):=by
  ext k j:2
  fin_cases k<;>simp[trial,table]
 rw[eq,update_eq]
 change co x l m ⬝ᵥ vec x l m i=_
 simp[dotProduct,Fin.sum_univ_four,vec,value,eval3,pivot_eq]
 ring
theorem value_zero(x l m:Fin 6->K[X])(i:Fin 6)(h:i.val<3):
  value x l m i=0:=by
 rw[<-value_eq]
 fin_cases i<;>norm_num at h
 ·exact Matrix.det_zero_of_row_eq (i:=0) (j:=1) (by decide) rfl
 ·exact Matrix.det_zero_of_row_eq (i:=0) (j:=2) (by decide) rfl
 ·exact Matrix.det_zero_of_row_eq (i:=0) (j:=3) (by decide) rfl
end Six47
namespace Six47
def poly(x l m:Fin 6->K[X]):Fin 6->K[X]:=
 let a:=co x l m
 let b:=co x l (fun i=>x i*m i)
 ![-b 1,a 1,-b 2,a 2,-b 3,a 3]
theorem combine(x l m:Fin 6->K[X])(i:Fin 6):
  (l i)^2*((vandermonde x) i ⬝ᵥ poly x l m)=
   x i*value x l m i-value x l (fun k=>x k*m k) i:=by
 simp[poly,vandermonde_apply,dotProduct,Fin.sum_univ_succ,value,eval3]
 ring
theorem interpolate(x l m:Fin 6->K[X])(T G R:K[X])(rv: ∀j,l j^2∣l 0^2*R)
  (dist:∀i j,i≠j->IsUnit (x i-x j))(ln:∀i,l i≠0)
  (h0:∀i,T∣G*value x l m i)
  (h1:∀i,T∣G*value x l (fun k=>x k*m k) i):
  T∣G*R*(pivot x l*m 0):=by
 have pay: ∀i,T∣G*(l 0^2*R)*((vandermonde x) i ⬝ᵥ poly x l m):=by
  intro i
  by_cases h:i.val<3
  ·have e:=combine x l m i
   rw[value_zero x l m i h,value_zero x l (fun k=>x k*m k) i h,mul_zero,sub_zero] at e
   rw[(mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (ln i)),mul_zero]
   exact dvd_zero _
  ·obtain⟨b,hb⟩:=rv i
   rw[hb,show G*(l i^2*b)*((vandermonde x) i ⬝ᵥ poly x l m)=
    G*(l i^2*((vandermonde x) i ⬝ᵥ poly x l m))*b by ring,combine]
   apply dvd_mul_of_dvd_left
   rw[mul_sub,mul_left_comm G (x i)]
   exact dvd_sub (dvd_mul_of_dvd_right (h0 i) _) (h1 i)
 have d:=vander_dvd dist (poly x l m) T (G*(l 0^2*R)) pay
 have d1:T∣G*(l 0^2*R)*co x l m 1:=d 1
 have d2:T∣G*(l 0^2*R)*co x l m 2:=d 3
 have d3:T∣G*(l 0^2*R)*co x l m 3:=d 5
 have e:T∣G*(l 0^2*R)*eval3 (co x l m) (x 0):=by
  rw[eval3,mul_add,mul_add,<-mul_assoc (G*(l 0^2*R)) (co x l m 2),
   <-mul_assoc (G*(l 0^2*R)) (co x l m 3)]
  exact dvd_add (dvd_add d1 (dvd_mul_of_dvd_left d2 _)) (dvd_mul_of_dvd_left d3 _)
 have z:=value_zero x l m 0 (by decide)
 unfold value at z
 rw[eq_neg_of_add_eq_zero_left z,mul_neg,dvd_neg]
 convert e using 1
 ring
end Six47
open Six47
theorem uBS3(hq:q=1\/q=2)(z:Fin 6->K)(inj:Function.Injective z)
  (m l:Fin 6->K[X])(T G R:K[X])(rv: ∀j,l j^2∣l 0^2*R)(ln:∀j,l j≠0)
  (d0:∀w:Fin 4->Fin 6,T∣G*(Matrix.of fun i:Fin 4=>
   ![m (w i),l (w i)^2,C ((z (w i))^q)^2*l (w i)^2,C ((z (w i))^q)^4*l (w i)^2]).det)
  (d1:∀w:Fin 4->Fin 6,T∣G*(Matrix.of fun i:Fin 4=>
   ![C ((z (w i))^q)*m (w i),l (w i)^2,C ((z (w i))^q)^2*l (w i)^2,
   C ((z (w i))^q)^4*l (w i)^2]).det):
  T∣G*m 0*(mass l*R):=by
 let x (i:Fin 6):=C ((z i)^q)
 have dist: ∀i j,i≠j->IsUnit (x i-x j):=by
  intro i j ne
  exact Mob47.unit_diff hq (inj.ne ne)
 have dists: ∀i j,i≠j->IsUnit (sq x i-sq x j):=by
  intro i j ne
  have ij:pick i≠pick j:=fun e=>ne (Fin.ext (congrArg (fun z:Fin 6=>z.val) e))
  exact uoh hq (inj.ne ij)
 have h0: ∀i,T∣G*value x l m i:=by
  intro i
  rw[<-value_eq]
  exact d0 (trial i)
 have h1: ∀i,T∣G*value x l (fun k=>x k*m k) i:=by
  intro i
  rw[<-value_eq]
  exact d1 (trial i)
 apply(uAXy (sq x) dists).dvd_mul_left.mp
 rw[show (vandermonde (sq x)).det*(G*m 0*(mass l*R))=
  G*R*(pivot x l*m 0) by unfold pivot;ring]
 exact interpolate x l m T G R rv dist ln h0 h1
end udK
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitPackOfFourthAbSix47
section UnitFourthAbLift49
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1300000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}{f:ubr S q}
noncomputable section
namespace udK
variable {s:f.udK}
namespace Square
variable (g:s.Square){r:f.Rich}(p:Parts (s:=s) r)
open ucb
namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]{i:K →+* F}
variable {g:s.Square}{p:Parts (s:=s) r}(b:Batch g p i)
namespace Pen
variable {b:Batch g p i}(l:Pen b)
section
private theorem uCce(i:K→+*F)(x:F){U V:K[X]}(un:U≠0)(vn:V≠0)
  (low:v4 i x U<=v4 i x V):
  ∃R:K[X],R≠0/\v4 i x R=0/\U^2∣V^2*R:=by
 obtain⟨g,a,b,gn,cp,he,hf⟩:=udK.split_pair (A:=U) (B:=V) (Or.inl un)
 have an:=right_ne_zero_of_mul (he ▸ un:g*a≠0)
 have bn:=right_ne_zero_of_mul (hf ▸ vn:g*b≠0)
 rw[he,hf,vmul i x gn an,vmul i x gn bn] at low
 have au:v4 i x a=0:=by
  by_contra h
  have:=vnn i x a
  have ar:=(vroot i x an).mp (by omega)
  have br:=(vroot i x bn).mp (by omega)
  obtain⟨s,t,e⟩:=cp
  have c:=congrArg (fun p:K[X]=>(p.map i).eval x) e
  simp[ar,br] at c
 refine⟨a^2,pow_ne_zero _ an,by rw[vpow i x an,au,mul_zero],b^2,?_⟩
 rw[he,hf]
 ring
theorem uDKO(i:K→+*F)(x:F)(L:Fin 6->K[X])
  (ln:∀j,L j≠0)(le:∀j,v4 i x (L j)<=v4 i x (L 0)):
  ∃R:K[X],R≠0/\v4 i x R=0/\∀j,L j^2∣L 0^2*R:=by
 choose r rn rv rd using fun j=>uCce i x (ln j) (ln 0) (le j)
 let R:=∏j,r j
 have n:R≠0:=Finset.prod_ne_zero_iff.mpr (fun j _=>rn j)
 have h: ∀u:Finset (Fin 6),v4 i x (∏j∈u,r j)=0:=by
  intro u
  induction u using Finset.induction_on with
  | empty=>simp only[Finset.prod_empty];exact vunit i x (by simp)
  | @insert a u ha ih=>
   have u0:(∏j∈u,r j)≠0:=Finset.prod_ne_zero_iff.mpr (fun j _=>rn j)
   rw[Finset.prod_insert ha,vmul i x (rn a) u0,ih,rv,zero_add]
 refine⟨R,n,h Finset.univ,fun j=>(rd j).trans (mul_dvd_mul_left _ ?_)⟩
 exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
theorem uBdW(U:Finset K)(card:U.card=40005)(cost val:K→ℤ)(nn:∀y,0<=cost y):
  ∃w:Fin 6->K,Function.Injective w/\(∀j,w j∈U)/\(∀j,val (w j)<=val (w 0)) /\
   40000*cost (w 0)<=∑y∈U,cost y:=by
 let total:=∑y∈U,cost y
 let A:=U.filter (fun y=>40000*cost y<=total)
 have sub:A⊆U:=Finset.filter_subset _ _
 have bound:6<=A.card:=by
  by_contra! h
  have sz:40000<=(U\A).card:=by rw[Finset.card_sdiff_of_subset sub];omega
  have zn:0<=total:=Finset.sum_nonneg fun y _=>nn y
  have pos:=mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr sz) zn
  have add:=Finset.sum_le_sum (s:=U\A) (f:=fun _=>total+1) (g:=fun y=>40000*cost y) (by
   intro y hy
   obtain⟨u,n⟩:=Finset.mem_sdiff.mp hy
   have ne: ¬40000*cost y<=total:=fun g=>n (Finset.mem_filter.mpr ⟨u,g⟩)
   omega)
  have rest:(∑y∈U\A,cost y)<=total:=Finset.sum_le_sum_of_subset_of_nonneg
   Finset.sdiff_subset (fun y _ _=>nn y)
  rw[<-Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_add,mul_one] at add
  norm_num at pos
  omega
 have sz:Fintype.card (Fin 6)<=Fintype.card ↥A:=by simpa using bound
 obtain⟨j⟩:=Function.Embedding.nonempty_of_card_le sz
 obtain⟨k,_,maxv⟩:=Finset.exists_max_image (Finset.univ:Finset (Fin 6))
  (fun z=>val (j z).val) Finset.univ_nonempty
 let w (a:Fin 6):=(j (Equiv.swap 0 k a)).val
 have e:w 0=(j k).val:=by simp[w]
 refine⟨w,Subtype.val_injective.comp (j.injective.comp (Equiv.swap (0:Fin 6) k).injective),
  fun a=>sub (j (Equiv.swap 0 k a)).prop,?_,?_⟩
 ·intro a;rw[e];exact maxv _ (Finset.mem_univ _)
 ·rw[e];exact(Finset.mem_filter.mp (j k).prop).2
end
section
private theorem uCcf(i:K→+*F)(x:F){U V:K[X]}(un:U≠0)(vn:V≠0)
  (low:v4 i x U<=v4 i x V):
  ∃R:K[X],R≠0/\v4 i x R=0/\U∣V*R:=by
 obtain⟨g,a,b,gn,cp,he,hf⟩:=udK.split_pair (A:=U) (B:=V) (Or.inl un)
 have an:=right_ne_zero_of_mul (he ▸ un:g*a≠0)
 have bn:=right_ne_zero_of_mul (hf ▸ vn:g*b≠0)
 rw[he,hf,vmul i x gn an,vmul i x gn bn] at low
 have au:v4 i x a=0:=by
  by_contra h
  have:=vnn i x a
  have ar:=(vroot i x an).mp (by omega)
  have br:=(vroot i x bn).mp (by omega)
  obtain⟨s,t,e⟩:=cp
  have c:=congrArg (fun p:K[X]=>(p.map i).eval x) e
  simp[ar,br] at c
 refine⟨a,an,au,b,?_⟩
 rw[he,hf]
 ring
private theorem uBFJ(x:F)(P Q:K[X]){n:ℤ}
    (a:At4 i x P n)(b:At4 i x Q n) :
    At4 i x (EuclideanDomain.gcd P Q) n:=by
 rw[EuclideanDomain.gcd_eq_gcd_ab]
 exact((a.mul (a40 i x _)).weaken (by omega)).add
    ((b.mul (a40 i x _)).weaken (by omega))
theorem uBl1{z:K}(hz:z∈l.V)(x:F):
 ∃G:K[X],G≠0/\G∣b.A z/\G∣b.β z/\g.t*G∣b.A z*p.dd g z+b.β z*p.FF z /\
 ((v4 i x (b.row z (l.sub hz)).E+2)/4)<=v4 i x G:=by
 let y:=b.row z (l.sub hz)
 rw[b.ae (l.sub hz),b.βe (l.sub hz)]
 obtain⟨H,eq⟩:=y.first.1
 let G:=EuclideanDomain.gcd (EuclideanDomain.gcd y.A y.β) H
 have left:G∣y.A:=(EuclideanDomain.gcd_dvd_left _ _).trans (EuclideanDomain.gcd_dvd_left _ _)
 have right:G∣y.β:=(EuclideanDomain.gcd_dvd_left _ _).trans (EuclideanDomain.gcd_dvd_right _ _)
 have gn:G≠0:=by intro e;exact y.an (zero_dvd_iff.mp (e ▸ left))
 refine⟨G,gn,left,right,eq.symm ▸ mul_dvd_mul (dvd_refl g.t) (EuclideanDomain.gcd_dvd_right _ _),?_⟩
 have coord:=y.uwi i x
 have ph:At4 i x H ((v4 i x y.E+2)/4):=by
  intro hn
  have v:=y.uAkk i x
  rw[eq] at v
  have t:=v (mul_ne_zero g.tn hn)
  rw[vmul i x g.tn hn] at t
  omega
 exact uBFJ x _ _ (uBFJ x _ _ coord.1 coord.2) ph gn
theorem uDJx{z w:K}(hz:z∈l.V)(hw:w∈l.V):
 l.uhC hz^2∣b.m w:=by
 rw[l.trip60 hz hw]
 apply utX i (pow_ne_zero _ (show l.uhC hw≠0 from udS _))
 intro x _
 rw[vpow i x (show l.uhC hw≠0 from udS _)]
 have v:=l.mv60 hw x
 have h:=(b.uuz (l.sub hw) x).2
 have:=vnn i x (f.b w)
 have:=vnn i x r.l
 have:=vnn i x (b.m w)
 by_cases pos:0<v4 i x (l.uhC hw)
 ·have:=(Twin.ukH i x pos).2
  unfold uhC at *
  omega
 omega
theorem uAr6(u v w a:Fin 4->K[X])(T:K[X])(d:∀j,T∣a j):
 T∣μ u v w a:=by
 choose c e using d
 rw[show a=T • c from funext e]
 let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]
 have mm (y:Fin 4->K[X]):(R.updateCol 0 y).det=μ u v w y:=by
  unfold μ
  congr 1;ext j k:1
  fin_cases k<;>simp[R]
 rw[<-mm,Matrix.det_updateCol_smul]
 exact dvd_mul_right _ _
theorem uBgR(x:F)(u v w a:Fin 4->K[X])(d:ℤ)(A B C₁:K[X])
 (h:∀j,At4 i x (a j+A*u j+B*v j+C₁*w j) d):
 At4 i x (μ u v w a) d:=by
 let R:=Matrix.of fun j:Fin 4=> ![a j,u j,v j,w j]
 have mm (y:Fin 4->K[X]):(R.updateCol 0 y).det=μ u v w y:=by
  unfold μ
  congr 1;ext j k:1
  fin_cases k<;>simp[R]
 let y:=a+A • (fun j=>R j 1)+B • (fun j=>R j 2)+C₁ • (fun j=>R j 3)
 have eq:μ u v w y=μ u v w a:=by
  rw[<-mm,<-mm a]
  unfold y
  simp only[Matrix.det_updateCol_add,Matrix.det_updateCol_smul,
    Matrix.det_updateCol_eq_zero (M:=R) (by decide:(1:Fin 4)≠0),
    Matrix.det_updateCol_eq_zero (M:=R) (by decide:(2:Fin 4)≠0),
    Matrix.det_updateCol_eq_zero (M:=R) (by decide:(3:Fin 4)≠0),mul_zero,add_zero]
 rw[<-eq]
 have k:=muAt60 (i:=i) x u v w y (fun _=>0) d (fun _=>a40 i x _) (fun _=>a40 i x _) (fun _=>a40 i x _)
   (fun j=>by rw[zero_add];exact h j)
 simpa using k
theorem divTriple76{z:K}(y:AbRow g p z)(x:F)
 (pos:0<v4 i x (loc (Twin.ueZ y.D)))(thin:v4 i x (f.a z)=1)
 (T:K[X])(ht:f.a z*s.vz z+f.b z*(g.hz z)^2=g.t^2*T):At4 i x T 2:=by
 have fit:f.c z+f.a z*(f.msg z)^4+f.H*f.b z*(f.msg z)^2=f.H^3*T:=by
  have eq:=(s.eq_row z y.hz).1
  rw[s.u_part,s.v_part] at eq
  rw[<-g.uz_sq,<-g.dn] at ht
  unfold vz uz zc47 at ht
  rw[<-pow_mul] at ht
  apply mul_left_cancel₀ s.dn
  unfold msg
  linear_combination -eq+f.H^3*ht+
    s.D*(f.a z*(f.Y0+C (z^q)*f.Y1)^4+f.H*f.b z*(f.Y0+C (z^q)*f.Y1)^2)*CharTwo.two_eq_zero (R:=K[X])
 have hh:v4 i x f.H=1:=by
  have l:=Twin.uAiL i x pos
  rw[<-y.lh] at l
  have h:=congrArg (v4 i x) r.hl
  rw[vmul i x f.hn (AbRow.low (r:=r))] at h
  have:=Twin.ukH i x pos
  omega
 obtain⟨j,hj,hx⟩:=vloc i x pos
 obtain⟨_,cost,bv,_⟩:=y.w.uD0e i x j hx (Finset.mem_filter.mp hj).2
 rw[<-y.a,<-y.b,<-y.q0] at cost
 rw[<-y.b] at bv
 let siteDiff:=f.msg z+C (y.D.y j)
 have eq:f.H^3*T=f.a z*siteDiff^4+f.H*f.b z*siteDiff^2+
   (f.a z*C (y.D.y j)^4+f.H*f.b z*C (y.D.y j)^2+f.c z):=by
  rw[<-fit]
  unfold siteDiff
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  linear_combination -(f.a z*C (y.D.y j)^4+f.H*f.b z*C (y.D.y j)^2)*CharTwo.two_eq_zero (R:=K[X])
 have high:At4 i x (f.H^3*T) 3:=((a4 i x f.H).pow 3).mul (a40 i x T) |>.weaken (by norm_num;omega)
 have mid:At4 i x (f.H*f.b z) 3:=fun _=>bv
 have wz:At4 i x siteDiff 1:=by
  intro zn
  have lead:At4 i x (f.a z*siteDiff^4) 3:=by
   rw[show f.a z*siteDiff^4=f.H^3*T+f.H*f.b z*siteDiff^2+
     (f.a z*C (y.D.y j)^4+f.H*f.b z*C (y.D.y j)^2+f.c z) by
      rw[eq];linear_combination -(f.H*f.b z*siteDiff^2+(f.a z*C (y.D.y j)^4+f.H*f.b z*C (y.D.y j)^2+f.c z))*CharTwo.two_eq_zero (R:=K[X])]
   exact(high.add ((mid.mul (a40 i x _)).weaken (by omega))).add (cost.weaken (by omega))
  have v:=lead (mul_ne_zero (f.an _ y.hz) (pow_ne_zero _ zn))
  rw[vmul i x (f.an _ y.hz) (pow_ne_zero _ zn),vpow i x zn] at v
  norm_num at v
  omega
 have due:At4 i x (f.H^3*T) 5:=by
  rw[eq]
  exact((((a4 i x (f.a z)).mul (wz.pow 4)).weaken (by norm_num;omega)).add
   ((mid.mul (wz.pow 2)).weaken (by norm_num))).add cost
 intro n
 have v:=due (mul_ne_zero (pow_ne_zero _ f.hn) n)
 rw[vmul i x (pow_ne_zero _ f.hn) n,vpow i x f.hn] at v
 norm_num at v
 omega
theorem uDdh(x:F)(w:Fin 4->K)(hw:∀j,w j∈l.V)(c:Fin 4->K[X])
 (P:K[X])(pc:∀j,P=l.L (w j)^2*c j)
 (boost:ℤ)(eligible:boost=0\/boost=2/\∀j,0<v4 i x (l.uhC (hw j))/\v4 i x (f.a (w j))=1)
 (d:ℤ)(pay:∀j,At4 i x (c j^2*(b.row (w j) (l.sub (hw j))).E) d):
 let u:=fun j=>C ((w j)^q)^2
 let v:=fun j=>C ((w j)^q)^4
 let a:=fun j=>c j*b.m (w j)
 At4 i x (μ (fun _=>1) u v a*g.h 0+
    μ (fun _=>1) u v (fun j=>C ((w j)^q)*a j)*g.h 1) (v4 i x g.t+(d+1+boost)/2):=by
 intro u v a
 rw[uAiZ]
 let y:=fun j=>a j*g.h 0+C ((w j)^q)*a j*g.h 1
 let φ:=frobenius K[X] 2
 have sqμ:(μ (fun _=>1) u v y)^2=μ (fun _=>1) (fun j=>u j^2) (fun j=>v j^2) (fun j=>y j^2):=by
  change φ (μ ..)=_
  unfold μ
  rw[RingHom.map_det]
  apply congrArg Matrix.det
  ext j k:1
  fin_cases k<;>simp [φ,RingHom.mapMatrix_apply,frobenius_def]
 let R:=P^2*r.l
 let H0:=l.a0^4+Ndom*l.c0^4
 let H1:=l.a1^4+Ndom*l.c1^4
 have cost:At4 i x ((μ (fun _=>1) u v y)^2) (2*v4 i x g.t+d+boost):=by
  rw[sqμ]
  apply uBgR _ _ _ _ _ _ (R*H0*s.v 0) (R*(H0*s.v 1+H1*s.v 0)) (R*H1*s.v 1)
  intro j
  let z:=w j
  let yy:=b.row z (l.sub (hw j))
  have ae:=yy.aeq
  have be:=yy.beq
  change Ndom.derivative*f.a z*yy.E=yy.A^4+Ndom*yy.β^4 at ae
  rw[<-b.ae (l.sub (hw j)),<-b.βe (l.sub (hw j)),l.ae _ (hw j),l.ce _ (hw j),
    mul_pow,mul_pow,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char_pow _ _ 2 2] at ae
  have rel:=s.vz_dvd z (b.sub (l.sub (hw j)))
  rw[g.dn,g.uz_sq] at rel
  obtain⟨T,ht⟩:=rel
  have eq:y j^2+R*H0*s.v 0*1+R*(H0*s.v 1+H1*s.v 0)*u j^2+R*H1*s.v 1*v j^2=
    g.t^2*(c j^2*yy.E)*(Ndom.derivative*r.l*T):=by
   have yj:y j=c j*yy.m*g.hz z:=by unfold y a Square.hz part;rw[b.me (l.sub (hw j))];unfold z yy;ring
   unfold R;rw[yj,mul_pow,mul_pow,be,pc j]
   unfold H0 H1 u v
   unfold udK.vz z zc47 part at ht
   unfold z at ae ⊢
   linear_combination (c j^2*Ndom.derivative*r.l*yy.E)*ht -
    c j^2*r.l*(s.v 0+C ((w j)^q)^4*s.v 1)*ae
  rw[eq]
  have vt:At4 i x T boost:=by
   rcases eligible with h | ⟨h,k⟩
   ·rw[h];exact a40 i x T
   rw[h]
   exact divTriple76 yy x (k j).1 (k j).2 T ht
  exact((((a4 i x g.t).pow 2).mul (pay j)).mul ((a40 i x _).mul vt)).weaken (by omega)
 intro ne
 have q:=cost (pow_ne_zero 2 ne)
 rw[vpow i x ne] at q
 omega
theorem uCCn(x:F){d:ℤ}(P:K[X])(pn:P≠0)(ord:d<=v4 i x P):
 ∃H:K[X],H≠0/\d<=v4 i x H /\ ∀a:K[X],At4 i x a d->H∣a:=by
 let cut (n:ℕ):Prop:=∃A:K[X],A≠0/\d<=v4 i x A/\A.natDegree=n
 have yes:∃n,cut n:=⟨_,P,pn,ord,rfl⟩
 obtain⟨H,hn,ho,he⟩:=Nat.find_spec yes
 refine⟨H,hn,ho,?_⟩
 intro a va
 have r:At4 i x (a%H) d:=by
  rw[EuclideanDomain.mod_eq_sub_mul_div,sub_eq_add_neg,CharTwo.neg_eq]
  exact va.add (((show At4 i x H d from fun _=>ho).mul (a40 i x _)).weaken (by omega))
 apply(EuclideanDomain.mod_eq_zero).mp
 by_contra nz
 have lt:(a%H).natDegree<H.natDegree:=by
  apply natDegree_lt_natDegree nz
  exact degree_mod_lt _ hn
 have low:=Nat.find_min' yes (show cut (a%H).natDegree from ⟨_,nz,r nz,rfl⟩)
 omega
theorem uBXd{z y:K}(hz:z∈l.V)(hy:y∈l.V){m n:K[X]}
 {G:K[X]}(ga:G∣b.A z)(gb:G∣b.β z)
 (gf:g.t*G∣b.A z*p.dd g z+b.β z*p.FF z)
 {H:K[X]}(o:Orth g p m n (g.t*H))(dm:H∣m)(dn:H∣n):
 g.t*H*l.uhC hz*G∣(n+C (y^q)*m)*b.cross z y*p.FF z /\
 g.t*H*l.uhC hz*G∣(n+C (y^q)*m)*b.cross z y*p.dd g z:=by
 let T:=l.uhC hz
 have d (x:K):H∣n-C (x^q)*m:=dvd_sub dn (dvd_mul_of_dvd_right dm _)
 have fy:g.t*T∣b.A y*p.dd g y+b.β y*p.FF y:=by
  unfold T
  rw[l.trip60 hz hy]
  exact b.fd0 (l.sub hy)
 obtain⟨ds,fs⟩:=o.shift z y
 have h:g.t*H*T∣(n-C (y^q)*m)*(b.A y*p.dd g z+b.β y*p.FF z):=by
  have other:=mul_dvd_mul fy (d z)
  rw[show g.t*T*H=g.t*H*T by ring] at other
  convert dvd_add (mul_dvd_mul ds (b.u0B (l.sub hz) (l.sub hy)).1) other using 1<;>try rfl
  linear_combination b.β y*fs
 have r0:=mul_dvd_mul gf (d y)
 rw[sub_eq_add_neg,CharTwo.neg_eq] at h r0
 have ra:=mul_dvd_mul r0 (b.u0B (l.sub hz) (l.sub hy)).1
 have rb:=mul_dvd_mul r0 (b.u0B (l.sub hz) (l.sub hy)).2
 change g.t*G*H*T∣_ at ra rb
 rw[show g.t*G*H*T=g.t*H*T*G by ring] at ra rb
 rw[show g.t*H*l.uhC hz*G=g.t*H*T*G by unfold T;ring]
 constructor
 ·convert dvd_sub (mul_dvd_mul h ga) ra using 1<;>try rfl
  unfold cross;ring
 ·convert dvd_sub rb (mul_dvd_mul h gb) using 1<;>try rfl
  unfold cross;ring
theorem pierce(hq:q=1\/q=2){z y v:K}(hz:z∈l.V)(hy:y∈l.V)(hv:v∈l.V)
  (vy:y≠v)(vz:v≠z)(S0:K[X])(ls:l.L v∣l.L y*S0)(Q:K[X])(ok:Q=p.FF z\/Q=p.dd g z)
  (m n:K[X])
 {G:K[X]}(ga:G∣b.A z)(gb:G∣b.β z)
 (gf:g.t*G∣b.A z*p.dd g z+b.β z*p.FF z)
 {H:K[X]}(o:Orth g p m n (g.t*H))(dm:H∣m)(dn:H∣n):
  g.t*H*l.uhC hz*G∣b.cross z y*S0*Q*n/\g.t*H*l.uhC hz*G∣b.cross z y*S0*Q*m:=by
 have c (w:K)(h:w∈l.V):g.t*H*l.uhC hz*G∣(n+C (w^q)*m)*b.cross z w*Q:=by
  have e:=l.uBXd hz h ga gb gf o dm dn
  rcases ok with rfl|rfl
  ·exact e.1
  ·exact e.2
 apply Mob47.two_points _ _ _ _ _ (Mob47.unit_diff hq vy)
 ·convert dvd_mul_of_dvd_right (c _ hy) S0 using 1
  ring
 ·apply(Mob47.unit_diff hq vz).dvd_mul_left.mp
  obtain⟨e,eq⟩:=ls
  convert dvd_mul_of_dvd_right (c _ hv) ((C (y^q)-C (z^q))*e) using 1
  rw[l.umD hz hy,l.umD hz hv]
  linear_combination (C (v^q)-C (z^q))*(C (y^q)-C (z^q))*(n+C (v^q)*m)*l.L z*(l.a0*l.c1+l.a1*l.c0)*Q*eq
private theorem uBFW(L u v a c:Fin 4->K[X])(P:K[X])(pc:∀j,P=L j*c j):
  (∏j,L j)*μ (fun _=>1) u v (fun j=>c j*a j)=
   P*μ L (fun j=>u j*L j) (fun j=>v j*L j) a:=by
 let A:=Matrix.of fun j:Fin 4=> ![c j*a j,1,u j,v j]
 let B:=Matrix.of fun j:Fin 4=> ![a j,L j,u j*L j,v j*L j]
 let C:Fin 4->K[X]:=![P,1,1,1]
 have prod : ∏j,C j=P:=by simp[C,Fin.prod_univ_succ]
 have e:(Matrix.of fun j k=>L j*A j k)=(Matrix.of fun j k=>C k*B j k):=by
  ext j k:1
  fin_cases k<;>simp[A,B,C,pc j]<;>ring
 have d:=congrArg Matrix.det e
 rw[Matrix.det_mul_column,Matrix.det_mul_row,prod] at d
 exact d
theorem uCdM{z:K}(hz:z∈l.V)(w:Fin 4->K)(hw:∀j,w j∈l.V)(c:Fin 4->K[X])
  (P:K[X])(pc:∀j,P=l.L (w j)^2*c j)
  (x:F)(boost:ℤ)(eligible:boost=0\/boost=2/\∀j,0<v4 i x (l.uhC (hw j))/\v4 i x (f.a (w j))=1)(d:ℤ)(pay:∀j,At4 i x (c j^2*(b.row (w j) (l.sub (hw j))).E) d)
  {H:K[X]}(univ:∀a:K[X],At4 i x a ((d+1+boost)/2)->H∣a)
  (same:∀j k,(l.L (w j)).natDegree=(l.L (w k)).natDegree):
  let u:=fun j=>C ((w j)^q)^2
  let v:=fun j=>C ((w j)^q)^4
  let a:=fun j=>c j*b.m (w j)
  Orth g p (μ (fun _=>1) u v a) (μ (fun _=>1) u v (fun j=>C ((w j)^q)*a j)) (g.t*H):=by
 intro u v a
 let L:=fun j=>l.L (w j)^2
 let a':=fun j=>C ((w j)^q)*a j
 let m:=μ (fun _=>1) u v a
 let n:=μ (fun _=>1) u v a'
 have ht:g.t∣m*g.h 0+n*g.h 1:=by
  refine μlin _ _ _ a a' (P*l.u0) (P*l.u1) (P*l.u2) _ _ _ _ g.tn ?_
  intro j
  rw[pc j]
  have q:=dvd_mul_of_dvd_left (l.second _ (hw j)) (c j)
  rw[sq] at q
  convert q using 1
  unfold a' a u v
  ring
 have hh:g.t*H∣m*g.h 0+n*g.h 1:=by
  obtain⟨D,eq⟩:=ht
  rw[eq]
  apply mul_dvd_mul (dvd_refl _)
  apply univ
  intro nz
  have more:=l.uDdh x w hw c P pc boost eligible d pay
  change At4 i x (m*g.h 0+n*g.h 1) _ at more
  rw[eq] at more
  have k:=more (mul_ne_zero g.tn nz)
  rw[vmul i x g.tn nz] at k
  omega
 have e:=l.orth_std w hw same
 have dm:(∏j,L j)*m=P*l.m0 w (l.X2 w):=
  uBFW L u v (P0 (b:=b) w) c P pc
 have dn:(∏j,L j)*n=P*l.m1 w (l.X2 w):=by
  have ea:a'=(fun j=>c j*P1 (b:=b) w j):=by
   ext j:1
   unfold a' a P1
   ring
  unfold n
  rw[ea]
  exact uBFW L u v (P1 (b:=b) w) c P pc
 have ne:(∏j,L j)≠0:=Finset.prod_ne_zero_iff.mpr fun j _=>pow_ne_zero _ (l.ln (hw j))
 change Orth g p m n (g.t*H)
 refine⟨hh,?_,?_⟩
 ·apply mul_left_cancel₀ ne
  rw[mul_zero,mul_add,<-mul_assoc,<-mul_assoc _ n,dm,dn,mul_assoc,mul_assoc,<-mul_add,e.bb,mul_zero]
 ·apply mul_left_cancel₀ ne
  rw[mul_zero,mul_add,<-mul_assoc,<-mul_assoc _ n,dm,dn,mul_assoc,mul_assoc,<-mul_add,e.ff,mul_zero]
theorem six(hq:q=1\/q=2){z y v:K}(hz:z∈l.V)(hy:y∈l.V)(hv:v∈l.V)
  (vy:y≠v)(vz:v≠z)(S0:K[X])(ls:l.L v∣l.L y*S0)(Q:K[X])(ok:Q=p.FF z\/Q=p.dd g z)
  (w:Fin 6->K)(hw:∀j,w j∈l.V)(inj:Function.Injective w)
  (same:∀j k,(l.L (w j)).natDegree=(l.L (w k)).natDegree)
 {G:K[X]}(ga:G∣b.A z)(gb:G∣b.β z)
 (gf:g.t*G∣b.A z*p.dd g z+b.β z*p.FF z)
  (x:F)(ht:0<v4 i x b.T)(boost:ℤ)(eligible:boost=0\/boost=2/\∀j,0<v4 i x (l.uhC (hw j))/\v4 i x (f.a (w j))=1){H:K[X]}
  (univ:∀a:K[X],At4 i x a ((v4 i x (b.row (w 0) (l.sub (hw 0))).E+1+boost)/2)->H∣a)
  (R:K[X])(rn:R≠0)(rev:v4 i x R=0)(rv: ∀j,l.L (w j)^2∣l.L (w 0)^2*R):
  g.t*H*l.uhC hz*G∣b.cross z y*S0*b.m (w 0)*R*Q:=by
 let GG:=b.cross z y*S0*Q
 choose c hc using rv
 have h0:c 0=R:=mul_left_cancel₀ (pow_ne_zero _ (l.ln (hw 0))) (hc 0).symm
 let d:=v4 i x (b.row (w 0) (l.sub (hw 0))).E
 have cn (j:Fin 6):c j≠0:=right_ne_zero_of_mul (show l.L (w j)^2*c j≠0 by
  rw[<-hc];exact mul_ne_zero (pow_ne_zero _ (l.ln (hw 0))) rn)
 have st (j:Fin 6):2*v4 i x (c j)+v4 i x (b.row (w j) (l.sub (hw j))).E=d:=by
  have v:=congrArg (v4 i x) (hc j)
  rw[vmul i x (pow_ne_zero _ (l.ln (hw 0))) rn,vmul i x (pow_ne_zero _ (l.ln (hw j))) (cn j),
    vpow i x (l.ln (hw 0)),vpow i x (l.ln (hw j))] at v
  have uv:=l.uAbD (hw j) (hw 0) x ht
  unfold d;omega
 have pay (j:Fin 6):At4 i x (c j^2*(b.row (w j) (l.sub (hw j))).E) d:=by
  intro _
  rw[vmul i x (pow_ne_zero _ (cn j)) (b.row _ _).en,vpow i x (cn j)]
  have:=st j;omega
 have col (j:Fin 6):H∣c j*b.m (w j):=by
  apply univ
  intro _
  rw[vmul i x (cn j) (b.mn (l.sub (hw j)))]
  have a:=st j
  have m:=l.mv60 (hw j) x
  have nn:=vnn i x (f.b (w j))
  have ll:=vnn i x r.l
  have extra:boost<=v4 i x (f.b (w j)):=by
   rcases eligible with he|⟨he,el⟩
   ·omega
   have:=(b.u9A (l.sub (hw j)) x ht (el j).1).1
   omega
  unfold d at a;omega
 have e (k:Fin 4->Fin 6):=l.pierce hq hz hy hv vy vz S0 ls Q ok _ _ ga gb gf
  (l.uCdM hz (fun j=>w (k j)) (fun j=>hw _) (fun j=>c (k j)) _ (fun j=>hc (k j))
   x boost (by rcases eligible with h|⟨h,f⟩;exact .inl h;exact .inr ⟨h,fun a=>f (k a)⟩) d (fun j=>pay _) univ (fun j h=>same _ _))
  (uAr6 _ _ _ _ _ (fun j=>col (k j)))
  (uAr6 _ _ _ _ _ (fun j=>dvd_mul_of_dvd_right (col (k j)) _))
 have s:=uBS3 hq w inj (fun j=>c j*b.m (w j)) (fun _=>1) (g.t*H*l.uhC hz*G) GG 1 (by simp)
  (fun _=>one_ne_zero)
  (fun k=>by simpa only [one_pow,mul_one,μ] using (e k).2)
  (fun k=>by simpa only [one_pow,mul_one,μ] using (e k).1)
 simp only[Six47.mass,one_pow,Finset.prod_const_one,mul_one,h0] at s
 convert s using 1
 unfold GG
 ring
def e49(y:K):=if hy:y∈l.V then (b.row y (l.sub hy)).E else 0
def flux60(_l:Pen b)(x:F)(z w:K):ℤ:=4*v4 i x (b.cross z w)
theorem flux_nn(x:F)(z w:K):0<=l.flux60 x z w:=by
 exact mul_nonneg (by decide) (vnn ..)
private theorem rowExtra79{z:K}(hz:z∈l.V)(x:F)
 (pos:0<v4 i x (l.uhC hz))(ord:v4 i x (f.a z)=1)
 (he:v4 i x (b.row z (l.sub hz)).E%4=0):
 v4 i x (b.β z)+1<=v4 i x (b.A z):=by
 let y:=b.row z (l.sub hz)
 have vn:=(Twin.ukH i x pos).1
 have va:v4 i x (y.D.gj 2)=1:=by rw[<-y.a];exact ord
 let p:=y.c
 have ta:=vtri i x (pow_ne_zero 4 p.an)
  (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr y.w.mn) y.D.ucc) y.w.en)
  (mul_ne_zero ndomN (pow_ne_zero _ p.bn)) p.a4
 rw[vpow i x p.an,vmul i x (mul_ne_zero (C_ne_zero.mpr y.w.mn) y.D.ucc) y.w.en,
   vmul i x (C_ne_zero.mpr y.w.mn) y.D.ucc,vconst,vmul i x ndomN (pow_ne_zero _ p.bn),vpow i x p.bn,va,vn] at ta
 norm_num at ta
 rw[b.βe (l.sub hz),b.ae (l.sub hz)]
 change v4 i x y.w.E%4=0 at he
 change v4 i x p.β+1<=v4 i x p.α
 clear*-ta he
 by_contra bad
 have:=ta.2 (by omega)
 omega
private theorem crossExtra79{z w:K}(hz:z∈l.V)(hw:w∈l.V)(x:F)
 (ht:0<v4 i x b.T)(pos:0<v4 i x (l.uhC hz))(ord:v4 i x (f.a z)=1)
 (he:v4 i x (b.row z (l.sub hz)).E%4=0){G:K[X]}(gb:G∣b.β z)
 (dn:b.cross z w≠0):v4 i x G+2<=v4 i x (b.cross z w):=by
 have zp:=l.rowExtra79 hz x pos ord he
 have pw:0<v4 i x (l.uhC hw):=by rw[l.trip60 hw hz];exact pos
 have aw:v4 i x (f.a w)=1:=(b.sameA _ (l.sub hw) _ (l.sub hz) x ht).trans ord
 have ew:=(b.uAHu (l.sub hw) (l.sub hz) x ht).trans he
 have wp:=l.rowExtra79 hw x pw aw ew
 have bw:=(b.uACX (l.sub hz) (l.sub hw) x pos).2.2
 have gz:=vdvd i x (b.βn (l.sub hz)) gb
 have crossbound:At4 i x (b.cross z w) (v4 i x G+2):=by
  rw[cross,sub_eq_add_neg,CharTwo.neg_eq]
  exact(((a4 i x (b.A z)).mul (a4 i x (b.β w))).weaken (by omega)).add
   (((a4 i x (b.A w)).mul (a4 i x (b.β z))).weaken (by omega))
 exact crossbound dn
theorem uBco(hq:q=1\/q=2)(ok:l.a0*l.c1+l.a1*l.c0≠0)
 {z:K}(hz:z∈l.V)(U:Finset K)(card:U.card=40005)(sub:U⊆l.V.erase z)
 (same:∀j∈U,∀k∈U,(l.L j).natDegree=(l.L k).natDegree)(x:F)(ht:0< v4 i x b.T)
 (boost:ℤ)(good:boost=0\/boost=2/\0<v4 i x (l.uhC hz)/\v4 i x (f.a z)=1):
 ∃M:K[X],M≠0/\g.t∣M*p.FF z/\g.t∣M*p.dd g z/\
   (boost=0->v4 i x (l.uhC hz)<=v4 i x M) /\
   (boost=2->v4 i x (b.row z (l.sub hz)).E%4=0->v4 i x (l.uhC hz)<=v4 i x M) /\
   ∃w:ℤ,0<=w/\3*v4 i x (l.uhC hz)<=w/\w%4=v4 i x (b.row z (l.sub hz)).E%4 /\
   40000*(4*v4 i x M+8*v4 i x (l.uhC hz)+4*((v4 i x (b.row z (l.sub hz)).E+2)/4)+4*((w+1+boost)/2)-2*w)<=
   40000*(2*v4 i x b.B+2*v4 i x r.l)+∑w∈U,l.flux60 x z w:=by
 obtain⟨G,gn,ga,gb,gf,kg⟩:=l.uBl1 hz x
 obtain⟨w,inj,su,lim,pay⟩:=uBdW U card (l.flux60 x z) (fun y=>v4 i x (l.L y)) (l.flux_nn x z)
 have hw (j:Fin 6):w j∈l.V:=Finset.mem_of_mem_erase (sub (su j))
 have wz (j:Fin 6):w j≠z:=(Finset.mem_erase.mp (sub (su j))).1
 let L:=fun j=>l.L (w j)
 have n (j:Fin 6):L j≠0:=l.ln (hw j)
 obtain⟨R,rn,rv,rd⟩:=uDKO i x L n lim
 obtain⟨u,un,uv,ud⟩:=uCcf i x (n 1) (n 0) (lim 1)
 have m0:=b.mn (l.sub (hw 0))
 have dn:=l.cross_ne hq ok hz (hw 0) (wz 0)
 have a0:=mul_ne_zero (mul_ne_zero dn un) m0
 have co (j k:Fin 6):=(same _ (su j) _ (su k))
 let T:=l.uhC hz
 have tn:T≠0:=udS _
 have fact:G*T∣b.cross z (w 0):=by
  obtain⟨ca,cb⟩:=b.u0B (l.sub hz) (l.sub (hw 0))
  exact dvd_sub (mul_dvd_mul ga cb) (by rw[mul_comm G T];exact mul_dvd_mul ca gb)
 obtain⟨P,ep⟩:T∣b.m (w 0):=(dvd_pow_self T (by decide:2≠0)).trans (l.uDJx hz (hw 0))
 have pn:P≠0:=right_ne_zero_of_mul (show T*P≠0 by rw[<-ep];exact m0)
 let e0:=v4 i x (b.row (w 0) (l.sub (hw 0))).E
 have mv:=l.mv60 (hw 0) x
 have pp:(e0+1)/2<=v4 i x P:=by
  rw[ep,vmul i x tn pn] at mv
  have ll:=vnn i x r.l
  have bb:=vnn i x (f.b (w 0))
  by_cases pos:0<v4 i x T
  ·have one:v4 i x T=1:=(Twin.ukH i x pos).2
   have bv:=(b.u9A (l.sub (hw 0)) x ht (by
    change 0<v4 i x (l.uhC (hw 0));rw[l.trip60 (hw 0) hz];exact pos)).1
   unfold e0;omega
  unfold e0;omega
 have eligible:boost=0\/boost=2/\∀j,0<v4 i x (l.uhC (hw j))/\v4 i x (f.a (w j))=1:=by
  rcases good with t|⟨t,h,v⟩
  ·exact .inl t
  right;refine⟨t,fun j=>?_⟩
  rw[l.trip60 (hw j) hz,b.sameA _ (l.sub (hw j)) _ (l.sub hz) x ht]
  exact⟨h,v⟩
 have ord:(e0+1+boost)/2<=v4 i x (b.m (w 0)):=by
  have bb:=vnn i x (f.b (w 0))
  have ll:=vnn i x r.l
  have extra:boost<=v4 i x (f.b (w 0)):=by
   rcases eligible with he|⟨he,el⟩
   ·omega
   have:=(b.u9A (l.sub (hw 0)) x ht (el 0).1).1
   omega
  unfold e0;omega
 obtain⟨H,hn,ho,univ⟩:=uCCn x _ m0 ord
 have hd:H∣b.m (w 0):=univ _ (fun _=>ord)
 have ph:=l.six hq hz (hw 0) (hw 1) (inj.ne (by decide)) (wz 1) u ud
 obtain⟨M,eM⟩:G*H*T∣b.cross z (w 0)*u*b.m (w 0)*R:=by
  rw[show G*H*T=G*T*H by ring]
  exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_mul_of_dvd_left fact _) hd) _
 have an:=mul_ne_zero a0 rn
 rw[eM] at an
 have mn:=right_ne_zero_of_mul an
 have reduce (Q:K[X])(ok:Q=p.FF z\/Q=p.dd g z):g.t∣M*Q:=by
  have div:=ph Q ok w hw inj co ga gb gf x ht boost eligible univ R rn rv rd
  rw[eM,show g.t*H*l.uhC hz*G=G*H*T*g.t by unfold T;ring,mul_assoc (G*H*T) M Q] at div
  exact(mul_dvd_mul_iff_left (mul_ne_zero (mul_ne_zero gn hn) tn)).mp div
 have value:=congrArg (v4 i x) eM
 rw[vmul i x a0 rn,vmul i x (mul_ne_zero dn un) m0,vmul i x dn un,rv,uv,
  vmul i x (mul_ne_zero (mul_ne_zero gn hn) tn) mn,vmul i x (mul_ne_zero gn hn) tn,vmul i x gn hn] at value
 refine⟨M,mn,reduce _ (Or.inl rfl),reduce _ (Or.inr rfl),?_,?_,?_⟩
 ·intro hzero
  obtain⟨D,ed⟩:=univ P (fun _=>by rw[hzero,add_zero];exact pp)
  have hth:H*T∣b.m (w 0):=by rw[ep,ed,mul_comm H T,<-mul_assoc];exact dvd_mul_right _ _
  have cv:=vdvd i x dn fact
  rw[vmul i x gn tn] at cv
  have bv:=vdvd i x m0 hth
  rw[vmul i x hn tn] at bv
  unfold T at *;omega
 ·intro two he
  rcases good with zero|⟨_,pos,ordA⟩
  ·omega
  have c79:=l.crossExtra79 hz (hw 0) x ht pos ordA he gb dn
  have bv:=vdvd i x m0 hd
  have one79:v4 i x T=1:=(Twin.ukH i x pos).2
  clear*-c79 bv one79 value
  unfold T at *
  omega
 have et:=b.uuz (l.sub (hw 0)) x
 change _/\3*v4 i x (l.uhC (hw 0))<=_ at et
 rw[l.trip60 (hw 0) hz] at et
 refine⟨e0,vnn ..,et.2,b.uAHu (l.sub (hw 0)) (l.sub hz) x ht,?_⟩
 have c1:=b.uig (w 0) (l.sub (hw 0)) x ht
 change _+2*v4 i x (l.uhC (hw 0))<=_ at c1
 rw[l.trip60 (hw 0) hz] at c1
 rw[flux60] at pay
 unfold T at value
 unfold e0 at *
 omega
end
end Pen
end Batch
end Square
end udK
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitFourthAbLift49
section UnitGroupOfFourthLinearJet47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}(f:ubr S q)
noncomputable section
namespace udK
variable {f}{s:f.udK}
namespace Square
open ucb
variable {r:f.Rich}{F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]{i:K →+* F}
variable {g:s.Square}{p:Parts (s:=s) r}
namespace Batch
theorem uBjS(b:Batch g p i){z y:K}(hz:z∈b.W)(hy:y∈b.W)
  (dn:b.cross z y≠0)(x:F)(ht:0<v4 i x b.T):
  2*v4 i x (b.row z hz).Δ+13*v4 i x (loc (Twin.ueZ (b.row z hz).D))<=4*v4 i x (b.cross z y)+v4 i x b.B:=by
 let u:=v4 i x (loc (Twin.ueZ (b.row z hz).D))
 let n:ℤ:=(2*v4 i x (b.row z hz).Δ+13*u-v4 i x b.B+3)/4
 have ll:=vnn i x r.l
 have c (w:K)(h:w∈b.W)(r:K)(hr:r∈b.W):At4 i x (b.A w*b.β r) n:=by
  apply((a4 _ _ _).mul (a4 i x (b.β r))).weaken
  obtain⟨paid,ee⟩:=b.uADi hz h x ht
  have v:u<=v4 i x (b.β r):=by
   by_cases pos:0<u
   ·exact(Twin.ukH i x pos).2.le.trans (b.uACX hz hr x pos).2.2
   exact(le_of_not_gt pos).trans (vnn ..)
  unfold n
  unfold u at *
  omega
 have e:At4 i x (b.cross z y) n:=by
  rw[cross,sub_eq_add_neg,CharTwo.neg_eq]
  exact(c _ hz _ hy).add (c _ hy _ hz)
 have:=e dn
 unfold n u at this
 omega
theorem uBjO(b:Batch g p i){z y:K}(hz:z∈b.W)(hy:y∈b.W)
  (dn:b.cross z y≠0)(x:F)(ht:0<v4 i x b.T):
  2*v4 i x (b.row z hz).Δ+6*v4 i x (loc (Twin.ueZ (b.row z hz).D))+
    v4 i x r.l+v4 i x (b.row z hz).E+v4 i x (b.row y hy).E-1<=4*v4 i x (b.cross z y)+v4 i x b.B:=by
 let u:=v4 i x (loc (Twin.ueZ (b.row z hz).D))
 let n:ℤ:=(2*v4 i x (b.row z hz).Δ+6*u+v4 i x r.l+v4 i x (b.row z hz).E+v4 i x (b.row y hy).E+2-v4 i x b.B)/4
 have za:=(b.uADi hz hz x ht).1
 have ya:=(b.uADi hz hy x ht).1
 have bb:=((b.row y hy).uwi i x).2 (b.row y hy).bn
 rw[<-b.βe hy] at bb
 have ey:=vnn i x (b.row y hy).E
 have bz:=((b.row z hz).uwi i x).2 (b.row z hz).bn
 rw[<-b.βe hz] at bz
 have e:At4 i x (b.cross z y) n:=by
  rw[cross,sub_eq_add_neg,CharTwo.neg_eq]
  apply At4.add
  ·apply((a4 i x (b.A z)).mul (a4 i x (b.β y))).weaken
   unfold n u;omega
  apply((a4 i x (b.A y)).mul (a4 i x (b.β z))).weaken
  unfold n u;omega
 have:=e dn
 unfold n u at this
 omega
theorem uBjQ(b:Batch g p i){z y:K}(hz:z∈b.W)(hy:y∈b.W)
 (le:(b.β y).natDegree<=(b.β z).natDegree):
  4*(b.cross z y).natDegree+2097163+8*(b.row z hz).D.n3<=8*b.κ+4*(b.β z).natDegree:=by
 have cap (w:K)(hw:w∈b.W):
   4*(b.u w).natDegree+2097163+8*(b.row z hz).D.n3<=8*b.κ:=by
  have h:=(b.row w hw).uD0a b.k
  have eq:(b.row w hw).D.n3=(b.row z hz).D.n3:=by
   unfold ubN.n3
   rw[b.orders w hw z hz]
  rw[eq,b.sameκ w hw,<-b.ue hw] at h
  exact h
 have e:b.cross z y=b.u z*b.β y-b.u y*b.β z:=by
  rw[cross,b.au hz,b.au hy];ring
 rw[e]
 have d:=(natDegree_sub_le (b.u z*b.β y) (b.u y*b.β z)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
 have u:=cap z hz
 have v:=cap y hy
 omega
namespace Pen
variable {b:Batch g p i}(l:Pen b)
section
variable {U:Finset K}
theorem uBGP(sz:6<=U.card):
  ∃w:Fin 6->K,Function.Injective w/\∀j,w j∈U:=by
 obtain⟨w⟩:=Function.Embedding.nonempty_of_card_le
  (show Fintype.card (Fin 6)<=Fintype.card ↥U by simpa using sz)
 exact⟨_,Subtype.val_injective.comp w.injective,fun j=>(w j).prop⟩
open Six47
theorem poly60(hq:q=1\/q=2)(su:U⊆l.V)(sz:6<=U.card)
 (same:∀z∈U,∀y∈U,(l.L z).natDegree=(l.L y).natDegree):
 ∃R u v k:K[X],R≠0/\∀z∈U,R*(b.m z*p.BB z)=l.L z^2*(u+v*C (z^q)^2+k*C (z^q)^4):=by
 obtain⟨w,inj,hw⟩:=uBGP sz
 let x (j:Fin 6):=C ((w j)^q)
 let d (j:Fin 6):=l.L (w j)
 let m (j:Fin 6):=b.m (w j)*p.BB (w j)
 let c:=co x d m
 have dist:∀i j,i≠j->IsUnit (Six47.sq x i-Six47.sq x j):=by
  intro i j ne
  have ij:pick i≠pick j:=fun e=>ne (Fin.ext (congrArg (fun z:Fin 6=>z.val) e))
  exact uoh hq (inj.ne ij)
 refine⟨pivot x d,c 1,c 2,c 3,mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _=>
  pow_ne_zero _ (l.ln (su (hw (pick j))))) (uAXy _ dist).ne_zero,?_⟩
 intro z hz
 let r:Fin 4->K:=![z,w 0,w 1,w 2]
 have hr (j:Fin 4):r j∈U:=by fin_cases j<;>simp[r,hz,hw]
 have eq:=l.orth_std r (fun j=>su (hr j)) (fun j k=>same _ (hr j) _ (hr k))
 have a:l.hit60 r (fun j=>C ((r j)^q)^4)=0:=eq.bb
 rw[uAUM] at a
 let y:Fin 4->K[X]:=![b.m z*p.BB z,l.L z^2,C (z^q)^2*l.L z^2,C (z^q)^4*l.L z^2]
 have ma:(table x d m).updateRow 0 y=Matrix.of fun j:Fin 4=>
   ![Rz (b:=b) (r j),l.X0 r j,l.X1 r j,l.col60 r (fun j=>C ((r j)^q)^4) j]:=by
  ext j h:2
  fin_cases j<;>simp[r,table,y,Six47.vec,Rz,x,d,m,X0,X1,col60,-map_pow]
 change (Matrix.of fun j:Fin 4=>
   ![Rz (b:=b) (r j),l.X0 r j,l.X1 r j,l.col60 r (fun j=>C ((r j)^q)^4) j]).det=0 at a
 rw[<-ma,<-cramer_transpose_apply,cramer_eq_adjugate_mulVec] at a
 change c ⬝ᵥ y=0 at a
 have e:c 0=pivot x d:=pivot_eq x d m
 simp[dotProduct,Fin.sum_univ_four,y,e,-map_pow] at a
 rw[<-sub_eq_zero,sub_eq_add_neg,CharTwo.neg_eq]
 linear_combination a
end
section
theorem uD0s(x:F){n:ℤ}(z:Fin 6->K[X])(dist:∀j k,j≠k->IsUnit (z j-z k))
 (c:Fin 6->K[X])(h:∀j,At4 i x ((vandermonde z) j ⬝ᵥ c) n)(a:Fin 6):
 At4 i x (c a) n:=by
 let M:=vandermonde z
 have hu:IsUnit M.det:=Six47.uAXy z dist
 have hn:=hu.ne_zero
 have hv:v4 i x M.det=0:=by
  have w:=vdvd i x (one_ne_zero:(1:K[X])≠0) (show M.det∣(1:K[X]) from hu.dvd)
  rw[vunit i x (by simp:((1:K[X]).map i).eval x≠0)] at w
  exact le_antisymm w (vnn ..)
 have f:At4 i x ((M.adjugate*ᵥ (M*ᵥ c)) a) n:=by
  change At4 i x (∑j,M.adjugate a j*(M*ᵥ c) j) n
  exact Batch.sumA x _ _ _ (fun j _=>((a40 i x _).mul (h j)).weaken (by omega))
 rw[Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec] at f
 change At4 i x (M.det*c a) n at f
 intro ca
 have u:=f (mul_ne_zero hn ca)
 rwa [vmul i x hn ca,hv,zero_add] at u
def uAnO(a b c d e r t:K[X])(m:Fin 4->K[X]):Fin 6->K[X]:=
 ![a*r*m 0+c*m 2,a*t*m 0+c*m 3,a*r*m 1+b*r*m 0+d*m 2,a*t*m 1+b*t*m 0+d*m 3,
  b*r*m 1+e*m 2,b*t*m 1+e*m 3]
def G60(c d e w:K[X]):=c+d*w^2+e*w^4
def uAHT(a b c d e r t:K[X])(m:Fin 4->K[X])(w:K[X]):=
 (a+b*w^2)*(r+w*t)*(m 0+w^2*m 1)+G60 c d e w*(m 2+w*m 3)
theorem uCCi(x:F){n:ℤ}(z:Fin 6->K[X])(dist:∀j k,j≠k->IsUnit (z j-z k))
 (a b c d e r t:K[X])(m:Fin 4->K[X])
 (h:∀j,At4 i x (uAHT a b c d e r t m (z j)) n)(w:K[X]):
 At4 i x (G60 c d e w*(r*m 3+t*m 2)) n:=by
 let y:=uAnO a b c d e r t m
 have g (j:Fin 6):At4 i x (y j) n:=by
  apply uD0s x z dist y _ j
  intro k
  convert h k using 1
  simp[vandermonde_apply,dotProduct,Fin.sum_univ_succ,y,uAnO,uAHT,G60]
  ring
 have q (j k:Fin 6)(u:K[X]):At4 i x ((t*y j+r*y k)*u) n:=by
  have p (v:K[X])(j:Fin 6):At4 i x (v*y j) n:=((a40 i x v).mul (g j)).weaken (by omega)
  exact(((p _ j).add (p _ k)).mul (a40 i x _)).weaken (by omega)
 convert ((q 0 1 1).add (q 2 3 (w^2))).add (q 4 5 (w^4)) using 1
 simp[y,uAnO,G60]
 linear_combination -(a+b*w^2)*(m 0+w^2*m 1)*r*t*CharTwo.two_eq_zero (R:=K[X])
end
section
def h₀60:=l.a0^4+Ndom*l.c0^4
def h₁60:=l.a1^4+Ndom*l.c1^4
theorem fee60{z:K}(hz:z∈l.V):
 f.a z*b.m z^2=f.b z*l.L z^4*(l.h₀60+C (z^q)^4*l.h₁60)*r.l:=by
 have ae:=(b.row _ (l.sub hz)).aeq
 have be:=(b.row _ (l.sub hz)).beq
 rw[<-b.ae (l.sub hz),<-b.βe (l.sub hz),l.ae z hz,l.ce z hz,mul_pow,mul_pow,
  show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char_pow _ _ 2 2] at ae
 rw[<-b.me (l.sub hz)] at be
 simp only[mul_pow] at ae
 unfold h₀60 h₁60
 linear_combination f.b z*r.l*ae+f.a z*be
variable {U:Finset K}
theorem uDFv(hq:q=1\/q=2)(su:U⊆l.V)(sz:6<=U.card)
 (same:∀z∈U,∀y∈U,(l.L z).natDegree=(l.L y).natDegree):
 ∃A B c d e:K[X],∀z∈U,G60 c d e (zc47 q z)≠0 /\
  f.a z*G60 c d e (zc47 q z)=f.b z*((A+B*zc47 q z^2)*((p.B 0)^2+zc47 q z*(p.B 1)^2)):=by
 obtain⟨R,u,v,k,rn,h⟩:=l.poly60 hq su sz same
 refine⟨R^2*r.l*l.h₀60,R^2*r.l*l.h₁60,u^2,v^2,k^2,?_⟩
 intro z hz
 have e:=congrArg (fun a:K[X]=>a^2) (h z hz)
 change (R*(b.m z*p.BB z))^2=(l.L z^2*(u+v*C (z^q)^2+k*C (z^q)^4))^2 at e
 have d:(R*(b.m z*p.BB z))^2=l.L z^4*G60 (u^2) (v^2) (k^2) (zc47 q z):=by
  rw[e,mul_pow,add_pow_char _ _ 2,add_pow_char _ _ 2]
  unfold zc47 G60;ring
 constructor
 ·intro eq
  have n:=pow_ne_zero 2 (mul_ne_zero rn (mul_ne_zero (b.mn (l.sub (su hz))) (b.row z (l.sub (su hz))).bb))
  apply n
  rw[d,eq,mul_zero]
 apply mul_left_cancel₀ (pow_ne_zero 4 (l.ln (su hz)))
 unfold Parts.BB part at d
 rw[mul_pow,mul_pow,add_pow_char _ _ 2] at d
 unfold zc47 at *
 linear_combination -f.a z*d+R^2*((p.B 0)^2+C (z^q)^2*(p.B 1)^2)*l.fee60 (su hz)
end
section
variable {U:Finset K}
section
def u3P(p:Parts (s:=s) r):Fin 4->K[X]:=![0,0,(p.B 1)^2,(p.B 0)^2]
theorem uAXS(hq:q=1\/q=2)(su:U⊆l.V)(sz:6<=U.card)
 (same:∀z∈U,∀y∈U,(l.L z).natDegree=(l.L y).natDegree)
 (m:Fin 4->K[X])(det:∀z∈U,g.t^2*b.B∣m ⬝ᵥ f.row z)
 {u:K}(hu:u∈l.V):
 g.t^2*l.uhC hu^2∣m ⬝ᵥ u3P p:=by
 obtain⟨A,B,c,d,e,eq⟩:=l.uDFv hq su sz same
 obtain⟨w,inj,hw⟩:=uBGP sz
 have dist:∀j k:Fin 6,j≠k->IsUnit (zc47 q (w j)-zc47 q (w k)):=fun _ _ ne=>uoh hq (inj.ne ne)
 have yn:l.uhC hu≠0:=udS _
 apply utX i (mul_ne_zero (pow_ne_zero _ g.tn) (pow_ne_zero _ yn))
 intro x nz
 rw[vmul i x (pow_ne_zero _ g.tn) (pow_ne_zero _ yn),vpow i x g.tn,vpow i x yn]
 let τ:=v4 i x g.t
 let Yt:=v4 i x (l.uhC hu)
 by_cases h:0<v4 i x b.T
 case neg=>
  have y:=b.uuz (l.sub hu) x
  rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) (p.fn g _ b.hy),vmul i x ndomN g.tn] at h
  have:=vnn i x (p.FF b.y)
  have:=vnn i x g.t
  have:=vnn i x Ndom
  have:=vnn i x (m ⬝ᵥ u3P p)
  unfold uhC;dsimp at y
  omega
 let P (z:K):=G60 c d e (zc47 q z)
 obtain⟨a,ha,lo⟩:=Finset.exists_min_image U (fun z=>v4 i x (P z)) (Finset.card_pos.mp (by omega))
 let n:=2*τ+2*Yt+v4 i x (P a)
 have cost (z:K)(hz:z∈U):At4 i x (uAHT A B c d e ((p.B 0)^2) ((p.B 1)^2) m (zc47 q z)) n:=by
  intro nn
  let M:=uAHT A B c d e ((p.B 0)^2) ((p.B 1)^2) m (zc47 q z)
  have id:f.b z*M=(m ⬝ᵥ f.row z)*P z:=by
   simp[M,uAHT,dotProduct,Fin.sum_univ_four,ubr.row,P,-map_pow]
   unfold zc47
   have fz:=(eq z hz).2
   unfold zc47 at fz
   linear_combination -(m 0+C (z^q)^4*m 1)*fz
  have hs:=l.sub (su hz)
  have bn:=(b.row z hs).b_ne
  have mn:m ⬝ᵥ f.row z≠0:=by
   intro zn
   rw[zn,zero_mul] at id
   exact mul_ne_zero bn nn id
  have q0:=congrArg (v4 i x) id
  have bnz:M≠0:=nn
  rw[vmul i x bn bnz,vmul i x mn (eq z hz).1] at q0
  have hd:=vdvd i x mn (det z hz)
  rw[vmul i x (pow_ne_zero _ g.tn) b.bn,vpow i x g.tn] at hd
  have h0:=b.uig z hs x h
  change _+2*v4 i x (l.uhC (su hz))<=_ at h0
  rw[l.trip60 (su hz) hu] at h0
  have lb:=lo _ hz
  change n<=v4 i x M
  unfold n τ Yt P at *;omega
 have e0:=uCCi x (fun j=>zc47 q (w j)) dist A B c d e ((p.B 0)^2) ((p.B 1)^2) m
  (fun j=>cost _ (hw j)) (zc47 q a)
 have fr:m ⬝ᵥ u3P p=(p.B 0)^2*m 3+(p.B 1)^2*m 2:=by
  simp[u3P,dotProduct,Fin.sum_univ_four];ring
 rw[<-fr] at e0
 have pay:=e0 (mul_ne_zero (eq a ha).1 nz)
 rw[vmul i x (eq a ha).1 nz] at pay
 change n<=v4 i x (P a)+_ at pay
 unfold n τ Yt at pay
 omega
end
section
theorem uDJl{z:K}(hz:z∈b.W)(j:Fin 4):(f.row z j).natDegree<=b.κ:=by
 let y:=b.row z hz
 have same:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
 have h:=congrArg natDegree r.hl
 rw[natDegree_mul f.hn AbRow.low,udu] at h
 have bg:=congrArg natDegree y.b
 rw[natDegree_mul f.hn y.b_ne] at bg
 obtain⟨a,d,_⟩:=degABC y.D
 rw[<-y.a] at a
 norm_num[wY,cost] at a d same
 have ta:(f.a z).natDegree<=b.κ:=by omega
 have tb:(f.b z).natDegree<=b.κ:=by omega
 have aux (n:ℕ){u:K[X]}(k:u.natDegree<=b.κ):(C (z^q)^n*u).natDegree<=b.κ:=
  natDegree_mul_le.trans (by rw[<-map_pow,natDegree_C,zero_add];exact k)
 fin_cases j
 ·exact ta
 ·exact aux _ ta
 ·exact tb
 ·exact aux _ tb
theorem uD1C(A:Matrix (Fin 4) (Fin 4) K[X])(an:A.det≠0){z:K}(h:z∈b.W):
 ∃j:Fin 4,(A.updateRow j (u3P p)).det≠0:=by
 by_contra! eq
 have zero:A.transpose.adjugate*ᵥ (u3P p)=0:=by
  funext j
  have e:=eq j
  rw[<-cramer_transpose_apply,cramer_eq_adjugate_mulVec] at e
  exact e
 have v:=congrArg (fun u=>A.transpose*ᵥ u) zero
 rw[Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec,
   Matrix.mulVec_zero,Matrix.det_transpose] at v
 have n (j:Fin 4):u3P p j=0:=(mul_eq_zero.mp (congrFun v j)).resolve_left an
 have n0:p.B 0=0:=sq_eq_zero_iff.mp (n 3)
 have n1:p.B 1=0:=sq_eq_zero_iff.mp (n 2)
 exact(b.row z h).bb (by simp[Parts.BB,part,n0,n1])
theorem uDhG(A:Matrix (Fin 4) (Fin 4) K[X])(ha:∀j,∃z∈b.W,A j=f.row z)
 (j:Fin 4):
 let w:=max (p.B 0).natDegree (p.B 1).natDegree
 (A.updateRow j (u3P p)).det.natDegree<=3*b.κ+2*w:=by
 intro w
 rw[<-Matrix.det_transpose]
 apply(det_degree _ (fun m=>if m=j then 2*w else b.κ) ?_).trans
 ·fin_cases j<;>simp[Fin.sum_univ_four]<;>omega
 intro u m
 rw[Matrix.transpose_apply]
 by_cases h:m=j
 ·subst m
  rw[ite_eq_left rfl,Matrix.updateRow_self]
  fin_cases u<;>simp[u3P,w,natDegree_pow]
 rw[ite_eq_right h,Matrix.updateRow_ne h]
 obtain⟨z,hz,eq⟩:=ha m
 rw[eq]
 exact uDJl hz _
theorem uBPu(A:Matrix (Fin 4) (Fin 4) K[X])(j:Fin 4)(v:Fin 4->K[X]):
 (A.updateRow j v).det=A.transpose.adjugate j ⬝ᵥ v:=by
 rw[<-cramer_transpose_apply,cramer_eq_adjugate_mulVec]
 rfl
end
section
theorem uCY7(hq:q=1\/q=2)(su:U⊆l.V)(sz:6<=U.card)
 (same:∀z∈U,∀y∈U,(l.L z).natDegree=(l.L y).natDegree)
 (nf:¬(f.restrict (su.trans (l.sub.trans b.sub))).Dependent)
 {z:K}(hz:z∈l.V):
 let y:=b.row z (l.sub hz)
 4*(y.D.n3:ℤ)+2*((g.t.natDegree:ℤ)+r.l.natDegree)+2097156+b.B.natDegree<=
 10*(b.κ:ℤ)+4*r.l.natDegree:=by
 intro y
 obtain⟨A,an,rows⟩:=(f.restrict (su.trans (l.sub.trans b.sub))).uABw nf
 have hr (j:Fin 4):∃z∈b.W,A j=f.row z:=by
  obtain⟨w,hw,ew⟩:=rows j
  exact⟨w,l.sub (su hw),ew⟩
 obtain⟨j,mn⟩:=uD1C A an (l.sub hz)
 have e (w:K)(hw:w∈U):g.t^2*b.B∣A.transpose.adjugate j ⬝ᵥ f.row w:=by
  rw[<-uBPu]
  apply b.det60
  intro k
  by_cases h:k=j
  ·subst k;exact⟨w,l.sub (su hw),Matrix.updateRow_self ..⟩
  obtain⟨u,hu,eq⟩:=hr k
  exact⟨u,hu,(Matrix.updateRow_ne h).trans eq⟩
 have dv:=l.uAXS hq su sz same _ e hz
 rw[<-uBPu] at dv
 have d:=natDegree_le_of_dvd dv mn
 rw[natDegree_mul (pow_ne_zero _ g.tn) (pow_ne_zero _ (show l.uhC hz≠0 from udS _)),
   natDegree_pow,natDegree_pow,uhC,Twin.urk] at d
 have cap:=uDhG A hr j
 dsimp only at cap
 have all (j:Fin 2):4*(p.B j).natDegree+2097156+b.B.natDegree<=
  2*(g.t.natDegree+r.l.natDegree)+4*b.κ:=by
  by_cases zn:p.B j=0
  ·have:=p.bz48 g b.B b.κ b.bn b.vd y
   rw[zn,natDegree_zero];omega
  exact p.uADs g b.B b.κ b.bn b.vd j zn
 have x:=all 0
 have x1:=all 1
 unfold y
 omega
theorem uBk1(hq:q=1\/q=2)(su:U⊆l.V)(sz:6<=U.card)
 (same:∀z∈U,∀y∈U,(l.L z).natDegree=(l.L y).natDegree)
 (nf:¬(f.restrict (su.trans (l.sub.trans b.sub))).Dependent)
 {z:K}(hz:z∈l.V):
 let y:=b.row z (l.sub hz)
 192*b.κ+96*(b.β z).natDegree+72*b.B.natDegree+120*r.l.natDegree+38*y.E.natDegree+34*(Twin.core47 (f.a z)).natDegree+
   96*(p.BB z).natDegree+4800<48*y.J.natDegree+48*y.Δ.natDegree+604*y.D.n3+50331912:=by
 intro y
 obtain⟨h,u⟩:=b.u6S (l.sub hz)
 have mu74:1000000*((b.κ:ℤ)-r.l.natDegree)+1155158*(r.l.natDegree:ℤ)-1107443*(y.D.n3:ℤ)-95867*((denominator (y.D.gj 2)).natDegree:ℤ)<288494000000:=by
  have row:=y.tail63.2.2.2.2.1
  have st:ub2.cost y.D+r.l.natDegree=b.κ:=b.sameκ z (l.sub hz)
  have ll:r.l.natDegree=y.D.n0+y.D.n1:=by rw[y.lh,loc_deg,low_card]
  have lo:=y.D.hWF_lo
  unfold ub2.cost at st
  norm_num[wY] at st lo
  omega
 have mu75:1000000*((b.κ:ℤ)-r.l.natDegree)+1127000*(r.l.natDegree:ℤ)-1068800*(y.D.n3:ℤ)-95867*((denominator (y.D.gj 2)).natDegree:ℤ)<288880000000:=by
  have row:=y.tail63.2.2.2.2.2.1
  have st:ub2.cost y.D+r.l.natDegree=b.κ:=b.sameκ z (l.sub hz)
  have ll:r.l.natDegree=y.D.n0+y.D.n1:=by rw[y.lh,loc_deg,low_card]
  have lo:=y.D.hWF_lo
  unfold ub2.cost at st
  norm_num[wY] at st lo
  omega
 have bill:=(b.meas z (l.sub hz)).bill60 h (by positivity) u mu74 mu75 (b.cheap70 (l.sub hz)).1 (b.uty _ (l.sub hz)) (by have:=b.uAGO (l.sub hz);omega) (l.uCY7 hq su sz same nf hz)
 unfold y;omega
end
end
section
theorem uCSU{j d B b l e y w c m:ℤ}
 (sm:j<=1+e)(even:j%2=0)(nn:0<=b)(nv:0<=l)(nt:0<=y)(ny:0<=w)(ne:0<=e)
 (tr:0<y->y=1/\3<=w/\2<=b/\3<=e)
 (eq:w%4=e%4)(em:2*m=b+l+e)(cap:b+2*y<=B)
 (bound:2*d+13*y<=4*c+B)(more:2*d+6*y+l+e+w-1<=4*c+B):
 48*j+48*d+412*y<=72*B+120*l+38*e+24*(4*c):=by
 by_cases pos:0<y
 ·obtain⟨_,_,_,_⟩:=tr pos
  by_cases h:6<=e
  ·omega
  interval_cases e<;>omega
 by_cases e0:e%2=1<;>omega
theorem uCNe{j d B b l e y M m W w C U:ℤ}
 (even:j%2=0)(nn:0<=b)(nv:0<=l)(nt:0<=y)(nd:0<=d)(ne:0<=e)
 (em:2*m=b+l+e)(cap:b+2*y<=B)
 (p:2*j+4*d+(if U=2 then 0 else y)<=4*M+b+2*e+3*l)
 (reserve79:e%4=0->2*j+4*d+y<=4*M+b+2*e+3*l)
 (tr:0<y->y=1/\2<=b)(wn:0<=w)(wy:3*y<=w)(ey:3*y<=e)(eq:w%4=e%4)
 (cn:0<=C)(pa:U=0\/U=2/\y=1)(xx:0<y->U=2\/2<=C)
 (pay:40000*(4*M+8*y+4*((e+2)/4)+4*((w+1+U)/2)-2*w)<=40000*(2*B+2*l)+W):
 40000*(48*j+48*d+412*y)<=40000*(72*B+120*l+38*e+34*C)+24*W:=by
 have share:10*e+56*y+48*w+24*(e%2)<=96*((e+2)/4)+96*((w+1)/2):=by
  clear*-nt ey eq tr ne
  by_cases edge:e%4=1<;>omega
 rcases pa with rfl|⟨rfl,rfl⟩
 ·simp only[show ¬(0:ℤ)=2 by decide,if_false] at p
  simp only[add_zero] at pay
  by_cases pos:0<y
  ·have:=xx pos
   obtain⟨hy,_⟩:=tr pos
   have parity:2*j+4*d+2<=4*M+b+2*e+3*l+e%2:=by clear*-em p hy;omega
   omega
  omega
 simp only[if_true] at p
 by_cases r:e%4=0
 ·have:=reserve79 r;omega
 have par:2*j+4*d+e%2<=4*M+b+2*e+3*l:=by clear*-em p;omega
 have step:(w+1+2)/2=(w+1)/2+1:=by omega
 have better:10*e+76+48*w<=96*((e+2)/4)+96*((w+1)/2)+24*(e%2):=by
  clear*-ey eq r ne
  by_cases edge:e%4=1<;>omega
 omega
theorem uCSR(hq:q=1\/q=2)(ok:l.a0*l.c1+l.a1*l.c0≠0)
 {z:K}(hz:z∈l.V)(U:Finset K)(card:U.card=40005)(sub:U⊆l.V.erase z)
 (x:F)(ht:0<v4 i x b.T)(small:v4 i x (b.row z (l.sub hz)).J<=1+v4 i x (b.row z (l.sub hz)).E):
 let a:=b.row z (l.sub hz)
 40000*(48*v4 i x a.J+48*v4 i x a.Δ+412*v4 i x (l.uhC hz))<=
   40000*(72*v4 i x b.B+120*v4 i x r.l+38*v4 i x a.E)+24*∑w∈U,l.flux60 x z w:=by
 intro a
 let lhs:=48*v4 i x a.J+48*v4 i x a.Δ+412*v4 i x (l.uhC hz)
 let rhs:=72*v4 i x b.B+120*v4 i x r.l+38*v4 i x a.E
 have h (w:K)(hw:w∈U):lhs<=rhs+24*l.flux60 x z w:=by
  obtain⟨ne,hy⟩:=Finset.mem_erase.mp (sub hw)
  have more:=b.uBjO (l.sub hz) (l.sub hy) (l.cross_ne hq ok hz hy ne) x ht
  have bound:=b.uBjS (l.sub hz) (l.sub hy) (l.cross_ne hq ok hz hy ne) x ht
  have v:=b.uig z (l.sub hz) x ht
  have en:=vnn i x a.E
  have ev:=a.vmb i x
  have je:=a.j_even i x
  have yt:=vnn i x (l.uhC hz)
  have ll:=vnn i x r.l
  have nn:=vnn i x (f.b z)
  have ee:=vnn i x (l.e49 w)
  unfold lhs rhs a at *
  rw[flux60]
  have tr:0<v4 i x (l.uhC hz)->v4 i x (l.uhC hz)=1/\3<=v4 i x (l.e49 w)/\2<=v4 i x (f.b z)/\3<=v4 i x (b.row z (l.sub hz)).E:=by
   intro h
   rw[e49,dite_eq_left hy]
   exact⟨(Twin.ukH i x h).2,(b.uACX (l.sub hz) (l.sub hy) x h).1,
    (b.u9A (l.sub hz) x ht h).1,(b.uACX (l.sub hz) (l.sub hz) x h).1⟩
  have eq:=b.uAHu (l.sub hy) (l.sub hz) x ht
  rw[e49,dite_eq_left hy] at ee tr
  exact uCSU small je nn ll yt ee en tr eq ev v bound more
 have q0:(∑ _∈U,lhs)<=(∑ _∈U,rhs)+∑w∈U,24*l.flux60 x z w:=by
  rw[<-Finset.sum_add_distrib];exact Finset.sum_le_sum h
 rw[<-Finset.mul_sum,Finset.sum_const,Finset.sum_const,card,nsmul_eq_mul,nsmul_eq_mul] at q0
 have nn:=Finset.sum_nonneg (s:=U) (fun w _=>l.flux_nn x z w)
 change 40000*lhs<=40000*rhs+_
 omega
theorem uCsD(hq:q=1\/q=2)(ok:l.a0*l.c1+l.a1*l.c0≠0)
 {z:K}(hz:z∈l.V)(U:Finset K)(card:U.card=40005)(sub:U⊆l.V.erase z)
 (same:∀j∈U,∀k∈U,(l.L j).natDegree=(l.L k).natDegree)(x:F):
 let a:=b.row z (l.sub hz)
 40000*(48*v4 i x a.J+48*v4 i x a.Δ+412*v4 i x (l.uhC hz))<=
   40000*(72*v4 i x b.B+120*v4 i x r.l+38*v4 i x a.E+34*v4 i x (Twin.core47 (f.a z))+96*v4 i x (p.BB z))+
   24*∑w∈U,(4*v4 i x (b.cross z w)):=by
 intro a
 have vc:=vnn i x (Twin.core47 (f.a z))
 have vtr:=b.uuz (l.sub hz) x
 dsimp only at vtr
 have e:=vnn i x a.E
 have d:=vnn i x a.Δ
 have w:=vnn i x (p.BB z)
 have t:=vnn i x b.T
 have ll:=vnn i x r.l
 have bb:=vnn i x b.B
 have n:=vnode i x
 have j:=a.j_even i x
 by_cases h:0< v4 i x b.T
 ·change _<=_+24*∑w∈U,l.flux60 x z w
  by_cases hi:1+v4 i x a.E<v4 i x a.J
  ·have n0:=vnn i x (l.uhC hz)
   obtain⟨boost,good,pa,xx⟩:∃t:ℤ,(t=0\/t=2/\0<v4 i x (l.uhC hz)/\v4 i x (f.a z)=1) /\
    (t=0\/t=2/\v4 i x (l.uhC hz)=1) /\
    (0<v4 i x (l.uhC hz)->t=2\/2<=v4 i x (Twin.core47 (f.a z))):=by
     by_cases hot:0<v4 i x (l.uhC hz)/\v4 i x (f.a z)=1
     ·exact⟨2,.inr ⟨rfl,hot.1,hot.2⟩,.inr ⟨rfl,(Twin.ukH i x hot.1).2⟩,fun _=>.inl rfl⟩
     refine⟨0,.inl rfl,.inl rfl,?_⟩
     intro pos
     right
     have na:=(a.w.u9E i x pos).1
     rw[<-a.a] at na
     have cr:=l.uASt hz x
     dsimp only[core60] at cr
     omega
   obtain⟨M,mn,fd,dd,rt,rt79,ew,wn,wy,epay,pay⟩:=l.uBco hq ok hz U card sub same x h boost good
   have u:2*v4 i x a.J+4*v4 i x a.Δ+(if boost=2 then 0 else v4 i x (l.uhC hz))<=
      4*v4 i x M+v4 i x (f.b z)+2*v4 i x a.E+3*v4 i x r.l:=by
    split
    ·have vv:=vnode i x
     have:=a.high i x (by omega) mn fd dd
     omega
    exact a.high64 i x hi mn fd dd (rt (by omega))
   have v:=b.uig z (l.sub hz) x h
   change _+2*v4 i x (l.uhC hz)<=_ at v
   have n0:=vnn i x (l.uhC hz)
   have m:=a.vmb i x
   have tr:0<v4 i x (l.uhC hz)->v4 i x (l.uhC hz)=1/\2<=v4 i x (f.b z):=by
    intro q
    exact⟨(Twin.ukH i x q).2,(b.u9A (l.sub hz) x h q).1⟩
   have res79:v4 i x a.E%4=0->
     2*v4 i x a.J+4*v4 i x a.Δ+v4 i x (l.uhC hz)<=
     4*v4 i x M+v4 i x (f.b z)+2*v4 i x a.E+3*v4 i x r.l:=by
    intro e79
    apply a.high64 i x hi mn fd dd
    rcases pa with z0|⟨z2,_⟩
    ·exact rt z0
    exact rt79 z2 e79
   have fee:=uCNe j (vnn i x (f.b z)) ll n0 d e m v u res79 tr wn wy vtr.2 epay vc pa xx pay
   omega
  have ht75:3*v4 i x (l.uhC hz)<=v4 i x a.E:=vtr.2
  have p0:=l.uCSR hq ok hz U card sub x h (le_of_not_gt hi)
  change 40000*(48*v4 i x a.J+48*v4 i x a.Δ+412*v4 i x (l.uhC hz))<=
   40000*(72*v4 i x b.B+120*v4 i x r.l+38*v4 i x a.E)+_ at p0
  omega
 ·have sn:40005*((v4 i x a.E+2)/4)<=∑w∈U,v4 i x (b.cross z w):=by
   have atw (w:K)(hw:w∈U):(v4 i x a.E+2)/4<=v4 i x (b.cross z w):=by
    obtain⟨ne,hy⟩:=Finset.mem_erase.mp (sub hw)
    have fee:At4 i x (b.cross z w) ((v4 i x a.E+2)/4):=by
     obtain⟨va,vb⟩:=a.uwi i x
     rw[cross,sub_eq_add_neg,CharTwo.neg_eq,b.ae (l.sub hz),b.βe (l.sub hz)]
     exact(va.mul (a40 i x (b.β w))).weaken (by omega) |>.add
       (((a40 i x (b.A w)).mul vb).weaken (by omega))
    exact fee (l.cross_ne hq ok hz hy ne)
   have q:=Finset.sum_le_sum atw
   rw[Finset.sum_const,card,nsmul_eq_mul] at q
   exact q
  rw[<-Finset.mul_sum]
  have h0:v4 i x b.T=0:=by omega
  have u:=b.outside (l.sub hz) x h0
  rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) (p.fn g _ b.hy),vmul i x ndomN g.tn] at h0
  have g0:=vnn i x (p.FF b.y)
  have g1:=vnn i x g.t
  have v:=a.vj i x
  unfold a uhC at *
  by_cases edge:v4 i x (b.row z (l.sub hz)).E=1<;>omega
end
section
def umF(w:K):Finset F:=if h:w∈l.V then
 let a:=b.row w (l.sub h)
 ((a.J.map i).roots.toFinset∪(a.Δ.map i).roots.toFinset)∪((l.uhC h).map i).roots.toFinset
 else ∅
def mesh60:Finset F:=l.V.biUnion l.umF
theorem sum60{z:K}(hz:z∈l.V)(U:Finset K)(card:U.card=40005)(sub:U⊆l.V.erase z)
 (le:∀w∈U,(b.β w).natDegree<=(b.β z).natDegree):
 (∑x∈l.mesh60,∑w∈U,(4*v4 i x (b.cross z w)))<=
 40000*(8*(b.κ:ℤ)-2097163-8*((b.row z (l.sub hz)).D.n3:ℤ)+4*((b.β z).natDegree:ℤ)+200):=by
 rw[Finset.sum_comm]
 let d:ℤ:=8*(b.κ:ℤ)-2097163-8*((b.row z (l.sub hz)).D.n3:ℤ)+4*((b.β z).natDegree:ℤ)
 have bound (w:K)(hw:w∈U):
   (∑x∈l.mesh60,(4*v4 i x (b.cross z w)))<=d:=by
  rw[<-Finset.mul_sum]
  have h:=b.uBjQ (l.sub hz) (l.sub (Finset.mem_of_mem_erase (sub hw))) (le w hw)
  have:=vSum i (b.cross z w) l.mesh60
  unfold d at *
  omega
 have q:=Finset.sum_le_sum bound
 rw[Finset.sum_const,card,nsmul_eq_mul] at q
 have cb:=b.βdg (l.sub hz)
 have kc:=(b.meas z (l.sub hz)).caps.1
 let a:=b.row z (l.sub hz)
 unfold d at *
 omega
theorem uDjQ(hq:q=1\/q=2)(ok:l.a0*l.c1+l.a1*l.c0≠0)
 {z:K}(hz:z∈l.V)(U:Finset K)(card:U.card=40005)(sub:U⊆l.V.erase z)
 (same:∀j∈U,∀k∈U,(l.L j).natDegree=(l.L k).natDegree)
 (le:∀w∈U,(b.β w).natDegree<=(b.β z).natDegree):
 let y:=b.row z (l.sub hz)
 48*y.J.natDegree+48*y.Δ.natDegree+604*y.D.n3+50331912<=
  192*b.κ+96*(b.β z).natDegree+72*b.B.natDegree+120*r.l.natDegree+38*y.E.natDegree+34*(Twin.core47 (f.a z)).natDegree+
    96*(p.BB z).natDegree+4800:=by
 intro y
 have ss:((y.J.map i).roots.toFinset∪(y.Δ.map i).roots.toFinset) ∪
   ((l.uhC hz).map i).roots.toFinset⊆l.mesh60:=by
  have e:l.umF z⊆l.mesh60:=Finset.subset_biUnion_of_mem l.umF hz
  rw[umF,dite_eq_left hz] at e;exact e
 have jj:=vFull i y.J l.mesh60 (Finset.subset_union_left.trans (Finset.subset_union_left.trans ss))
 have dd:=vFull i y.Δ l.mesh60 (Finset.subset_union_right.trans (Finset.subset_union_left.trans ss))
 have tv:=vFull i (l.uhC hz) l.mesh60 (Finset.subset_union_right.trans ss)
 have ty:(l.uhC hz).natDegree=y.D.n3:=Twin.urk
 rw[ty] at tv
 have h:=Finset.sum_le_sum (s:=l.mesh60) fun x _=>l.uCsD hq ok hz U card sub same x
 have q:=l.sum60 hz U card sub le
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at h q
 have:=vSum i b.B l.mesh60
 have:=vSum i r.l l.mesh60
 have:=vSum i (Twin.core47 (f.a z)) l.mesh60
 have:=vSum i y.E l.mesh60
 have:=vSum i (p.BB z) l.mesh60
 unfold y at *
 omega
end
end Pen
end Batch
end Square
end udK
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:ubN}
namespace ubr
open udK
variable {S:Finset K}{q:ℕ}(f:ubr S q)
theorem uAui{u v:K->K[X]}{i j:ℕ}(hu:ueG S i u)(hv:ueG S j v)
  {U:Finset K}(sub:U⊆S)(su:i< U.card)(sv:j< U.card)
  (e:∀z∈U,u z=v z): ∀z∈S,u z=v z:=by
 intro z hz
 rw[hu.interpolate sub su z hz,hv.interpolate sub sv z hz]
 exact Finset.sum_congr rfl fun y hy=>by rw[e _ hy]
theorem uAeE(pa:ueG S 84 f.a)(pb:ueG S 84 (fun z=>f.H*f.b z))
  (hq:q=1\/q=2){U:Finset K}(sub:U⊆S)(hs:100<=U.card)
  (dep:(f.restrict sub).Dependent):f.Dependent:=by
 obtain⟨A,B,C0,D0,n,e⟩:=dep
 have x:=ueG.scalar (S:=S) q
 have u:=(ueG.const (S:=S) f.H).mul (pa.mul ((ueG.const A).add
   ((x.pow 4).mul (ueG.const B))))
 have v:=pb.mul ((ueG.const C0).add ((x.pow 2).mul (ueG.const D0)))
 refine⟨A,B,C0,D0,n,?_⟩
 have r:=uAui u v sub (by omega) (by omega)
 intro z hz
 apply mul_left_cancel₀ f.hn
 rw[<-mul_assoc f.H (f.b z)]
 apply r _ z hz
 intro y hy
 rw[mul_assoc f.H (f.b y)]
 exact congrArg (fun x:K[X]=>f.H*x) (e y hy)
theorem uCB9(pa:ueG S 84 f.a)(pb:ueG S 84 (fun z=>f.H*f.b z))
  (hq:q=1\/q=2){U:Finset K}(sub:U⊆S)(hs:100<=U.card)
  (lin:(f.restrict sub).Linear):f.Linear:=by
 obtain⟨A,B,C0,n,e⟩:=lin
 have x:=ueG.scalar (S:=S) q
 have u:=(ueG.const (S:=S) f.H).mul (pa.mul ((ueG.const A).add
   ((x.pow 2).mul (ueG.const B))))
 have v:=pb.mul (ueG.const C0)
 refine⟨A,B,C0,n,?_⟩
 have r:=uAui u v sub (by omega) (by omega)
 intro z hz
 apply mul_left_cancel₀ f.hn
 rw[<-mul_assoc f.H (f.b z)]
 apply r _ z hz
 intro y hy
 rw[mul_assoc f.H (f.b y)]
 exact congrArg (fun x:K[X]=>f.H*x) (e y hy)
end ubr
section
attribute [local irreducible] Ndom
set_option maxHeartbeats 1300000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}{f:ubr S q}
noncomputable section
namespace udK
variable {s:f.udK}
namespace Square
variable (g:s.Square){r:f.Rich}(p:Parts (s:=s) r)
open ucb
namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]{i:K →+* F}
variable {g:s.Square}{p:Parts (s:=s) r}(b:Batch g p i)
namespace Pen
variable {b:Batch g p i}(l:Pen b)
section
theorem nonconstant(hq:q=1\/q=2)(ok:l.a0*l.c1+l.a1*l.c0≠0)
 (pa:ueG S 84 f.a)(pb:ueG S 84 (fun z=>f.H*f.b z)):f.Dependent:=by
 obtain⟨U,su,sz,same⟩:=l.uBOh
 by_contra nf
 have n:¬(f.restrict (su.trans (l.sub.trans b.sub))).Dependent:=
  fun h=>nf (f.uAeE pa pb hq _ (by omega) h)
 have pc:ueG l.V (max 0 (q+0)) (fun z=>l.c0+C (z^q)*l.c1):=
  (ueG.const _).add ((ueG.scalar q).mul (ueG.const _))
 obtain⟨V,sv,big,sc⟩:=pc.uAlf su (Finset.card_pos.mp (by omega))
 obtain⟨z,hz⟩:=Finset.card_pos.mp (show 0<V.card by omega)
 have hv:=sv.trans su
 have hc:=Finset.card_erase_of_mem hz
 obtain⟨A,sa,card⟩:=Finset.exists_subset_card_eq (show 40005<=(V.erase z).card by omega)
 have av:A⊆V:=sa.trans (Finset.erase_subset _ _)
 have sub:A⊆l.V.erase z:=by
  intro w hw
  exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (sa hw)).1,hv (av hw)⟩
 have low (w:K)(hw:w∈A):(b.β w).natDegree<=(b.β z).natDegree:=by
  have ce (a:K)(ha:a∈V):(b.β a).natDegree=(l.L a).natDegree+(l.c0+C (a^q)*l.c1).natDegree:=by
   have nn:=b.βn (l.sub (hv ha))
   rw[l.ce a (hv ha)] at nn ⊢
   exact natDegree_mul (l.ln (hv ha)) (right_ne_zero_of_mul nn)
  rw[ce _ (av hw),ce _ hz,same _ (sv (av hw)) _ (sv hz),sc _ (av hw) _ hz]
 have pay:=l.uDjQ hq ok (hv hz) A card sub
  (fun _ ha _ hb=>same _ (sv (av ha)) _ (sv (av hb))) low
 exact(not_lt_of_ge pay) (l.uBk1 hq su (by omega) same n (hv hz))
end
section
def cost:=(l.a0^4+Ndom*l.c0^4)*r.l
theorem fee(k:l.a1=0/\l.c1=0){z:K}(hz:z∈l.V):
  f.a z*b.m z^2=f.b z*l.L z^4*l.cost:=by
 have ae:=(b.row _ (l.sub hz)).aeq
 have be:=(b.row _ (l.sub hz)).beq
 rw[<-b.ae (l.sub hz),<-b.βe (l.sub hz),l.ae z hz,l.ce z hz,k.1,k.2,mul_zero,
  add_zero,add_zero] at ae
 rw[<-b.me (l.sub hz)] at be
 unfold cost
 linear_combination f.b z*r.l*ae+f.a z*be
include l in
theorem dependent(hq:q=1\/q=2)(pa:ueG S 84 f.a)(pb:ueG S 84 (fun z=>f.H*f.b z)):
 f.Dependent:=by
 rcases l.kind with k|non
 case inr=>exact l.nonconstant hq non pa pb
 obtain⟨W,sub,sz,R,U,V,rn,eq⟩:=l.interpolation hq k
 apply f.uAeE pa pb hq (sub.trans (l.sub.trans b.sub)) sz
 refine⟨U^2,V^2,R^2*l.cost*(p.B 0)^2,R^2*l.cost*(p.B 1)^2,?_,?_⟩
 ·obtain⟨z,hz⟩:=Finset.card_pos.mp (by omega:0< W.card)
  have nz:=mul_ne_zero rn (mul_ne_zero (b.mn (l.sub (sub hz))) (b.row z (l.sub (sub hz))).bb)
  by_cases u:U=0
  ·have v:V≠0:=by
    intro e
    apply nz
    rw[eq z hz,e,u,mul_zero,add_zero,mul_zero]
   exact Or.inr (Or.inl (pow_ne_zero _ v))
  ·exact Or.inl (pow_ne_zero _ u)
 ·intro z hz
  change f.a z*(U^2+C (z^q)^4*V^2)=f.b z*_
  have e:=congrArg (fun x:K[X]=>x^2) (eq z hz)
  change (R*(b.m z*p.BB z))^2=(l.L z^2*(U+C (z^q)^2*V))^2 at e
  rw[mul_pow (l.L z^2),add_pow_char _ _ 2] at e
  have dd:=l.fee k (sub hz)
  apply mul_left_cancel₀ (pow_ne_zero 4 (l.ln (sub hz)))
  unfold Parts.BB part at e
  rw[mul_pow,mul_pow,add_pow_char _ _ 2] at e
  linear_combination -f.a z*e+R^2*((p.B 0)^2+C (z^q)^2*(p.B 1)^2)*dd
end
end Pen
end Batch
end Square
namespace Square
variable (g:s.Square){r:f.Rich}(p:Parts (s:=s) r)
open ucb
end Square
theorem abBothFlat(s:f.udK)(hard:f.Hard)(ab:f.utM)
  (hq:q=1\/q=2)(hs:10000000000<=S.card)(flat:∀j,s.T j=0):
  ∃U:Finset K,∃sub:U⊆S,500000000<=U.card/\(f.restrict sub).Dependent:=by
 rcases s.primitiveSquare hard ab hq hs flat with dep|⟨t,g,U,sub,sz,det⟩
 ·exact dep
 by_cases e:(f.restrict sub).Dependent
 ·exact⟨U,sub,by omega,e⟩
 obtain⟨r,wt,orders,h⟩:=g.uBSx hard.1 ab
 obtain⟨x,hx,y,hy,ne⟩:=Finset.one_lt_card.mp (show 1< S.card by omega)
 obtain⟨wide,_,_,rows⟩:=hard
 have bn (z:K)(hz:z∈S):=(rows z hz).1
 obtain⟨p⟩:=g.parts r (g.zero_both r wide hq hx hy (bn x hx) (bn y hy) ne)
 choose data st kord using h p
 obtain⟨b⟩:=g.uBU4 p (algebraMap K (AlgebraicClosure K)) U sub sz det e ab.1 ab.2.1 data wt st
  (fun z hz w hw=>(kord z hz).trans (kord w hw).symm)
 by_cases nf:(f.restrict b.sub).Dependent
 ·exact⟨b.W,b.sub,by have:=b.card;omega,nf⟩
 obtain⟨l⟩:=b.pencil nf hq
 exact⟨S,Finset.Subset.refl _,by omega,l.dependent hq ab.1 ab.2.1⟩
end udK
end
end ubr
end
section
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace ubr
variable {S:Finset K}{q:ℕ}(f:ubr S q)
theorem uBSw(hard:f.Hard)(_wider:f.Wider)(ab:f.utM)
  (hq:q=1\/q=2)(hs:10000000000<=S.card):
  ∃U:Finset K,∃sub:U⊆S,100000000<=U.card/\(f.restrict sub).Dependent:=by
 apply f.uBN5 hard ab.1 ab.2.1 hq hs
 intro s flat
 obtain⟨U,sub,sz,dep⟩:=s.abBothFlat hard ab hq hs flat
 exact⟨U,sub,by omega,dep⟩
end ubr
end
section
set_option maxHeartbeats 960000
namespace ubr
open V47
variable {S:Finset K}{q:ℕ}(f:ubr S q)
theorem uCHO(hard:f.Hard)(wide:f.Wider)(ready:f.urN\/f.utM)
  (hq:q=1\/q=2)(hs:10000000000<=S.card)
  (stable49: ∃den:ℕ,∀z∈S,(uby.denominator (f.a z)).natDegree=den):f.Linear:=by
 have data:udK.ueG S 84 f.a/\udK.ueG S 84 (fun z=>f.H*f.b z):=
  ready.elim (fun h=>⟨h.1,h.2.1⟩) (fun h=>⟨h.1,h.2.1⟩)
 have part:=ready.elim (fun g=>f.uCHi hard wide g hq hs)
  (fun ab=>f.uBSw hard wide ab hq hs)
 obtain⟨U,sub,sz,dep⟩:=part
 have d:=f.uAeE data.1 data.2 hq sub (by omega) dep
 obtain⟨J,k,s,_,_,_,lin⟩:=f.uCWR hq (by omega) d hard wide ready stable49
 exact f.uCB9 data.1 data.2 hq k (by omega) lin
end ubr
end
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthLinearJet47

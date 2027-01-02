import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.FastF73
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6432
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6435
set_option Elab.async false
set_option linter.all false

section UnitAbSpread60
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
section
attribute [local irreducible] jF
namespace DF
variable {S:pX D}
open ujA
private theorem hWz{F:Type*} [Field F](f:BiPoly F)(x y:F)(j:ℕ):
  ((taylor (C y) f).coeff j).comp (C x+X)=(tU x y f).coeff j:=by
 let j₀:=compRingHom (C x+X)
 have inside:(X+C (C y):BiPoly F).map j₀=C (C y)+X:=by
  rw[Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
  change X+C ((C y).comp (C x+X))=C (C y)+X
  rw[C_comp,add_comm]
 have e:(taylor (C y) f).map j₀=tU x y f:=by
  rw[taylor_apply,Polynomial.map_comp,inside]
  rfl
 have h:=congrArg (fun p:BiPoly F=>p.coeff j) e
 rw[coeff_map] at h
 exact h
private theorem u5W(D:kA)(y:K):
  (taylor (C y) D.f0).coeff 2=(D.Pj 1).comp (X^2)+(D.gj 1).derivative*C y /\
  (taylor (C y) D.f0).coeff 4=(D.Pj 2).comp (X^2)+(D.gj 2).derivative*C y:=by
 have noShift (j:ℕ):(taylor (C y) D.f0).coeff j=(tU 0 y D.f0).coeff j:=by
  have e:=hWz D.f0 0 y j
  simpa only [map_zero,zero_add,comp_X] using e
 rw[noShift 2,noShift 4,D.uwD,Fin.sum_univ_three]
 constructor<;>
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow]<;>
  norm_num[ulj,kA.ahV,kA.Bsh,add_comp,mul_comp,C_comp]<;>ring
variable (f:DF S) {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]
include f
set_option maxHeartbeats 2800000
private theorem dtb (nz:f.C0.derivative≠0):f.W≠0:=by
 intro z
 have h:=f.BW nz
 rw[z,mul_zero] at h
 exact mul_ne_zero (mul_ne_zero (Ox _) f.zn) (f.Kn nz) h.symm
private theorem niq (nz:f.C0.derivative≠0):
 C f.μ*f.Q^2*f.E=f.m*f.H^2*C f.μ+jF*D.gj 2*f.W^2:=by
 have h:f.g^2*f.E+f.m*f.J^2=D.gj 2*(f.m*f.E).derivative:=by
  rw[f.gg,f.js,derivative_mul,derivative_mul,derivative_mul]
  linear_combination (D.gj 2).derivative*f.m*f.E*CharTwo.two_eq_zero (R:=K[X])
 rw[f.Qsq,f.ekV]
 linear_combination C f.μ*f.m*f.Hsq+C f.μ*jF*h
private theorem nRn:(D.gj 2*f.g*f.W).derivative=f.K0*f.J:=by
 rw[show D.gj 2*f.g*f.W=f.g*f.P by rw[f.PW];ring,P,mul_add,
  show f.g*(f.g*f.H)=f.g^2*f.H by ring,show f.g*(f.Q*f.J)=f.g*f.Q*f.J by ring,
  derivative_add,derivative_mul,RA,f.ekc,derivative_mul,f.jd,K0]
 ring
omit f in
private theorem ej4 (i:K →+* F) (x:F) {p:K[X]} (pn:p≠0)(pf:p.derivative=0):
    v4 i x p%2=0:=by
 obtain⟨u,hu⟩:=(uiP p).mp pf
 have un:u≠0:=by intro z;apply pn;rw[hu,z];simp
 rw[hu,Qg i x un];norm_num
private theorem nad (i:K →+* F) (x:F)(nz:f.C0.derivative≠0):
 let a:=v4 i x (D.gj 2);let m:=v4 i x f.m;let e:=v4 i x f.E
 let h:=v4 i x f.H;let w:=v4 i x f.W;let q:=v4 i x f.Q;let n:=v4 i x jF
 min (m+2*h) (n+a+2*w)<=2*q+e /\ (m+2*h≠n+a+2*w->2*q+e=min (m+2*h) (n+a+2*w)):=by
 have un:=C_ne_zero.mpr f.mn
 have r:=a1B i x (mul_ne_zero (mul_ne_zero un (pow_ne_zero 2 f.nQ)) f.en)
   (mul_ne_zero (mul_ne_zero f.m0 (pow_ne_zero 2 f.Hn)) un)
   (mul_ne_zero (mul_ne_zero aat D.GV) (pow_ne_zero 2 (f.dtb nz))) (f.niq nz)
 simp only [Kh i x (mul_ne_zero un (pow_ne_zero 2 f.nQ)) f.en,Kh i x un (pow_ne_zero 2 f.nQ),
  Kh i x (mul_ne_zero f.m0 (pow_ne_zero 2 f.Hn)) un,Kh i x f.m0 (pow_ne_zero 2 f.Hn),
  Kh i x (mul_ne_zero aat D.GV) (pow_ne_zero 2 (f.dtb nz)),Kh i x aat D.GV,
  Qg i x f.Hn,Qg i x f.nQ,Qg i x (f.dtb nz),aUp,zero_add,add_zero] at r
 norm_num only at r
 exact r
private theorem nh8 (i:K →+* F) (x:F)(nz:f.C0.derivative≠0):
 v4 i x f.H=2*v4 i x f.Δ+2*v4 i x (loc (off S))+v4 i x f.K0:=by
 have h:=congrArg (v4 i x) (f.HK nz)
 rw[Kh i x f.γn f.Hn,aUp,Kh i x (mul_ne_zero (pow_ne_zero _ (Ox _)) (uiH _)) (f.Kn nz),
  Kh i x (pow_ne_zero _ (Ox _)) (uiH _),Qg i x (Ox _),f.vΔ] at h
 omega
private theorem q81 (i:K →+* F) (x:F):
 v4 i x f.Q=v4 i x f.Δ+v4 i x f.q1+v4 i x (loc (low D)):=by
 rw[Q,Kh i x f.qn (Ox _),f.qd,Kh i x f.dn f.q1n]
private theorem k81 (i:K →+* F) (x:F)(nz:f.C0.derivative≠0):
 v4 i x f.g+v4 i x f.Q-1<=v4 i x f.K0:=
 ((a4 i x f.g).mul (a4 i x f.Q)).deriv (f.Kn nz)
open ujA
private theorem jjx (i:K →+* F) (x:F)
 (n:v4 i x jF=1)(l:v4 i x (loc (low D))=0)(a:1<=v4 i x (D.gj 2)):
 1<=v4 i x f.Δ+v4 i x f.C0+v4 i x (loc (off S)) /\
 ∃ y:K, GF i x (f.p+f.q*C y) 2 /\
  GF i x (D.gj 1*(S.R+delta S*C y)).derivative (2*v4 i x f.Δ+2):=by
 obtain⟨j,hj,hx⟩:=Finset.mem_image.mp (u7m i x n l a)
 change i (BinaryIRSProfile.domain j)=x at hx
 have jk:2<=D.k j:=(Finset.mem_filter.mp hj).2.1
 let y:=D.y j
 let ℓ:=X-C (BinaryIRSProfile.domain j)
 have ln:ℓ≠0:=X_sub_C_ne_zero _
 have lt:0<v4 i x ℓ:=by
  apply(aol i x ln).mpr
  rw[<-hx,aDC];simp[ℓ]
 have div (r:ℕ) (u:K[X]) (d:ℓ^r∣u):GF i x u (r:ℤ):=by
  intro un
  have:=agM i x un d
  rw[Qg i x ln] at this
  exact(le_mul_of_one_le_right (Int.natCast_nonneg r) lt).trans this
 have b:GF i x (D.gj 1) 1:=div 1 _ ((pow_dvd_pow _ (by omega:1<=2*D.k j-3)).trans (ujA.ul2 (D:=D) j))
 let A:=D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0
 have sm:GF i x A 3:=div 3 _ ((pow_dvd_pow _ (by omega:3<=2*D.k j-1)).trans (blJ D j))
 have pp:(f.p+f.q*C y)^2=(D.gj 2*A).derivative:=by
  unfold A
  rw[add_pow_char _ _ 2,mul_pow,f.p2,f.q2,mul_add,mul_add,derivative_add,derivative_add,
   <-mul_assoc,<-mul_assoc,<-sq (D.gj 2),derivative_mul (f:=(D.gj 2)^2),RA,ufG,derivative_mul (f:=D.gj 2*D.gj 1),RA]
  ring
 have rr:(f.r+f.q*(C y)^2)^2=(D.gj 1*A).derivative:=by
  unfold A
  rw[add_pow_char _ _ 2,mul_pow,f.r2,f.q2,mul_add,mul_add,derivative_add,derivative_add,
   <-mul_assoc,<-mul_assoc,mul_comm (D.gj 1) (D.gj 2),derivative_mul (f:=D.gj 2*D.gj 1),
   ufG,<-sq (D.gj 1),derivative_mul (f:=(D.gj 1)^2),RA,RA]
  ring
 have p:GF i x (f.p+f.q*C y) 2:=by
  intro h
  have t:=((a4 i x (D.gj 2)).mul sm).deriv (pp ▸ pow_ne_zero 2 h)
  rw[<-pp,Qg i x h] at t;omega
 have r:GF i x (f.r+f.q*(C y)^2) 2:=by
  intro h
  have t:=(b.mul sm).deriv (rr ▸ pow_ne_zero 2 h)
  rw[<-rr,Qg i x h] at t;omega
 have q:GF i x f.q 1:=by
  intro h
  have t:=((a4 i x (D.gj 2)).mul b).deriv (f.q2 ▸ pow_ne_zero 2 h)
  rw[<-f.q2,Qg i x h] at t;omega
 refine⟨?_,y,p,?_⟩
 ·have eq:(f.p+f.q*C y)^2+f.q*(f.r+f.q*(C y)^2)=delta S*loc (ueL S)^2*loc (off S)^4*f.C0:=by
   rw[add_pow_char _ _ 2,mul_pow]
   linear_combination f.ck+f.q^2*(C y)^2*CharTwo.two_eq_zero (R:=K[X])
  have t:GF i x (delta S*loc (ueL S)^2*loc (off S)^4*f.C0) 3:=by
   rw[<-eq];exact ((p.pow 2).weaken (by decide)).add (q.mul r)
  have h:=t (mul_ne_zero (mul_ne_zero (mul_ne_zero (uiH _) (pow_ne_zero 2 (Ox _))) (pow_ne_zero 4 (Ox _))) f.cn)
  rw[Kh i x (mul_ne_zero (mul_ne_zero (uiH _) (pow_ne_zero 2 (Ox _))) (pow_ne_zero 4 (Ox _))) f.cn,
    Kh i x (mul_ne_zero (uiH _) (pow_ne_zero 2 (Ox _))) (pow_ne_zero 4 (Ox _)),
    Kh i x (uiH _) (pow_ne_zero 2 (Ox _)),Qg i x (Ox _),Qg i x (Ox _),f.vΔ] at h
  have:=aCu i x S
  have:=FM i x (loc (off S))
  have:=FM i x f.Δ
  have:=FM i x f.C0
  omega
 ·have dv:=div 2 _ ((pow_dvd_pow _ (by omega:2<=2*D.k j-2)).trans (u7s (D:=D) j 2 (.inr (.inl rfl))))
  have id:(D.gj 1*(S.R+delta S*C y)).derivative=delta S*(taylor (C y) D.f0).coeff 2:=by
   rw[mul_add,derivative_add,uk2,derivative_mul,derivative_mul,show (delta S).derivative=0 from uif _,derivative_C,(u5W D y).1]
   unfold delta;ring
  rw[id]
  exact ((a4 i x (delta S)).mul dv).weaken (by rw[f.vΔ];omega)
noncomputable def bHK:=(f.m*loc (low D)*f.W).derivative
private theorem nxf (i:K →+* F) (x:F)(nz:f.C0.derivative≠0)
 (n:v4 i x jF=1)(l:v4 i x (loc (low D))=0)(a:1<=v4 i x (D.gj 2))
 (d:1<=v4 i x f.Δ)(b:v4 i x f.B=0)(kn:v4 i x f.K0=0):
 GF i x f.bHK 2:=by
 obtain⟨_,y,py,dy⟩:=f.jjx i x n l a
 let U:=S.R+delta S*C y
 let L:=loc (low D)
 let O:=loc (off S)
 let I₁:=jF*f.W+L*U*O^2*f.K0
 have rel:f.B*I₁=L*f.Δ*(f.p+f.q*C y)*f.W+
   L*U*(C f.γ*D.gj 2*f.Δ^3*L*O^4*f.C0.derivative):=by
  have mm:jF=L*loc (ueL S)*O:=by unfold L O;rw[aWS S];ring
  unfold I₁ U
  rw[mm]
  unfold L O
  have z:=f.by0
  rw[<-f.dd] at z ⊢
  have e:=f.Wq
  rw[f.qd] at z ⊢
  apply mul_left_cancel₀ f.dn
  linear_combination -loc (low D)*f.W*z-loc (low D)*f.Δ*(S.R+f.Δ^2*C y)*e+
   (f.Δ*loc (low D)*f.q1*S.R*f.W - f.Δ^4*loc (low D)^2*loc (off S)^4*(S.R+f.Δ^2*C y)*C f.γ*D.gj 2*f.C0.derivative)*CharTwo.two_eq_zero (R:=K[X])
 have e:GF i x I₁ 3:=by
  intro non
  have eq:GF i x (f.B*I₁) 3:=by
   rw[rel]
   refine((((PY i x L).mul (a4 i x f.Δ)).mul py).mul (PY i x _)).weaken (by omega) |>.add ?_
   exact ((PY i x (L*U)).mul ((((((PY i x _).mul (a4 i x (D.gj 2))).mul ((a4 i x f.Δ).pow 3)).mul
    (PY i x L)).mul (PY i x (O^4))).mul (PY i x _))).weaken (by omega)
  have z:=eq (mul_ne_zero f.Bn non)
  rw[Kh i x f.Bn non] at z
  omega
 have r:(jF*(f.m*L)*I₁).derivative=jF^2*f.bHK+
    L^4*O^2*f.K0*(D.gj 1*U).derivative:=by
  have eq:jF*(f.m*L)*I₁=jF^2*(f.m*L*f.W)+L^4*O^2*f.K0*(D.gj 1*U):=by
   unfold I₁ L
   linear_combination -loc (low D)^2*O^2*f.K0*U*f.mm
  rw[eq,derivative_add,derivative_mul,RA,derivative_mul (f:=L^4*O^2*f.K0),derivative_mul (f:=L^4*O^2),derivative_mul (f:=L^4),
   ufG,RA,show f.K0.derivative=0 from ukK _]
  unfold bHK L;ring
 have h:GF i x (jF^2*f.bHK) 3:=by
  rw[show jF^2*f.bHK=(jF*(f.m*L)*I₁).derivative+
    L^4*O^2*f.K0*(D.gj 1*U).derivative by rw[r,add_assoc,CharTwo.add_self_eq_zero,add_zero]]
  exact ((((a4 i x jF).mul (PY i x _)).mul e).deriv.weaken (by omega)).add
    (((PY i x _).mul dy).weaken (by omega))
 intro non
 have z:=h (mul_ne_zero (pow_ne_zero 2 aat) non)
 rw[Kh i x (pow_ne_zero _ aat) non,Qg i x aat] at z
 have:=ej4 i x non (ukK _)
 omega
omit f in
private theorem nza {a e n l d o w k g q r h m b z:ℤ}
 (n0:n=1)(l0:l=0)(a0:1<=a)(a1:2*a-2<=e)(e0:0<=e)(e1:e<=1)
 (d1:1<=d)(o0:0<=o)(w0:0<=w)(w1:¬2<=w)(g0:0<=g)(m0:0<=m)
 (b0:0<=b)(z0:0<=z)(qe:q=d+r+l)(r0:0<=r)
 (kn:g+q-1<=k)(pa:k%2=0)(he:h=2*d+2*o+k)
 (sq:min (m+2*h) (n+a+2*w)<=2*q+e /\ (m+2*h≠n+a+2*w->2*q+e=min (m+2*h) (n+a+2*w)))
 (ky:b+w=o+z+k)(rb:min (2*o+b+k) 4<=r+w): b=0/\k=0:=by
 have a2:a=1:=by omega
 by_cases kz:k=0
 ·have q1:q=1:=by clear*-g0 kn kz qe r0 d1 l0;omega
  have w2:w=0:=by have:=min_le_iff.mp sq.1;clear*-this he kz d1 o0 m0 n0 a2 q1 w0 e1;omega
  clear*-kz w2 q1 rb qe l0 d1 b0 o0;omega
 have kh:2<=k:=by clear*-pa kz g0 kn qe d1 r0 l0;omega
 have s:=sq.2 (by clear*-he kh d1 o0 m0 n0 a2 w1;omega)
 have qh:q<=1+w:=by have:=s.le.trans (min_le_right _ _);clear*-this a2 n0 e0;omega
 clear*-qh qe l0 d1 ky z0 o0 rb kh w1
 omega
private theorem nis (i:K →+* F) (x:F):
 let m:=v4 i x (D.gj 2)+v4 i x f.E;let h:=2*v4 i x f.H;let j:=v4 i x jF+2*v4 i x f.J
 min h j<=m /\ (h≠j->m=min h j):=by
 have tr:=a1B i x (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.GV) f.en)
   (pow_ne_zero 2 f.Hn) (mul_ne_zero aat (pow_ne_zero 2 f.Jn)) f.Hsq
 rw[Kh i x (mul_ne_zero (C_ne_zero.mpr f.mn) D.GV) f.en,
    Kh i x (C_ne_zero.mpr f.mn) D.GV,aUp,zero_add,Qg i x f.Hn,
    Kh i x aat (pow_ne_zero 2 f.Jn),Qg i x f.Jn] at tr
 norm_num only at tr
 exact tr
private theorem nvg (i:K →+* F) (x:F)(nz:f.C0.derivative≠0)
 (n:v4 i x jF=1)(l:v4 i x (loc (low D))=0)(a:1<=v4 i x (D.gj 2))
 (c:v4 i x f.C0=0)(e:v4 i x f.E<=1): GF i x f.bHK 2:=by
 by_cases w:2<=v4 i x f.W
 ·intro h
  have q:=(((PY i x f.m).mul (PY i x (loc (low D)))).mul (a4 i x f.W)).deriv h
  change _<=v4 i x f.bHK at q
  have:=ej4 i x h (ukK _)
  omega
 have bh:=(f.jjx i x n l a).1
 have op:=f.bO7 i x
 have aa:=f.gzj i x
 have wo:=FM i x f.W
 have oo:=FM i x (loc (off S))
 have gg:=FM i x f.g
 have eo:=FM i x f.E
 have nn:=FM i x f.m
 have bn:=FM i x f.B
 have qo:=FM i x f.q1
 have kn:=f.k81 i x nz
 have qp:=f.q81 i x
 have pa:=ej4 i x (f.Kn nz) (ukK _)
 have sq:=f.nad i x nz
 dsimp only at sq
 have h:=f.nh8 i x nz
 have tr:=f.nis i x
 have j0:=FM i x f.J
 have d:1<=v4 i x f.Δ:=by clear*-bh op n l c a e aa h kn gg qp qo tr eo j0 oo;have:=FM i x f.Δ;have:=FM i x f.K0;omega
 have b:GF i x (f.q1*f.W) (min (2*v4 i x (loc (off S))+v4 i x f.B+v4 i x f.K0) 4):=by
  rw[f.Wq]
  apply ((((a4 i x (loc (off S))).pow 2).mul (a4 i x f.B)).mul (a4 i x f.K0)).weaken
    (by clear *-a;norm_num only;exact min_le_left _ _) |>.add
  exact ((((((PY i x _).mul (a4 i x (D.gj 2))).mul ((a4 i x f.Δ).pow 3)).mul
    (PY i x _)).mul (PY i x _)).mul (PY i x _)).weaken (by clear *-a d;omega)
 have r:=b (mul_ne_zero f.q1n (f.dtb nz))
 rw[Kh i x f.q1n (f.dtb nz)] at r
 have ky:=congrArg (v4 i x) (f.BW nz)
 rw[Kh i x f.Bn (f.dtb nz),Kh i x (mul_ne_zero (Ox _) f.zn) (f.Kn nz),Kh i x (Ox _) f.zn] at ky
 have zn:=FM i x f.Z0
 have h81:=nza n l a aa eo e d oo wo w gg nn bn zn qp qo kn pa h sq ky r
 exact f.nxf i x nz n l a d h81.1 h81.2
private theorem m81 (i:K →+* F) (x:F):
 v4 i x (loc (low D))<=v4 i x f.m:=by
 have bn:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by rw[f.mm];exact mul_ne_zero aat f.m0)
 have h:=congrArg (v4 i x) f.mm
 rw[Kh i x bn (pow_ne_zero _ (Ox _)),Qg i x (Ox _),Kh i x aat f.m0] at h
 have:=FM i x f.m
 have:=FM i x (D.gj 1)
 have:=ar3 i x
 omega
private theorem nuj (i:K →+* F) (x:F)(nz:f.C0.derivative≠0)(dn:f.bHK≠0):
    2*(if x∈uy2 i D then 1 else 0:ℤ)+2*v4 i x (loc (low D))<=
      v4 i x f.bHK+2*v4 i x f.C0+v4 i x f.E:=by
 have c:=FM i x f.C0
 have e:=FM i x f.E
 have v:=FM i x f.bHK
 split
 ·rename_i ht
  obtain⟨j,hj,hx⟩:=Finset.mem_image.mp ht
  have n:0<v4 i x jF:=by
   rw[bWV]
   exact (aol i x (Ox _)).mpr (by rw[<-hx,aDC];exact congrArg i (dvd_iff_isRoot.mp (atn _ _ (Finset.mem_univ _))) |>.trans (map_zero i))
  have l:v4 i x (loc (low D))=0:=by
   by_contra jR
   have:=FM i x (loc (low D))
   obtain⟨j',hj',hx'⟩:=ax7 i x (A:=low D) (by omega)
   have:j'=j:=BinaryIRSProfile.domain.injective (i.injective (hx'.symm.trans hx.symm))
   subst j'
   have:=(Finset.mem_filter.mp hj').2
   have:=(Finset.mem_filter.mp hj).2.1
   omega
  have a:0<v4 i x (D.gj 2):=by
   apply(aol i x D.GV).mpr
   rw[<-hx,aDC,(Finset.mem_filter.mp hj).2.2,map_zero]
  have:=ar3 i x
  by_contra! u
  have:=f.nvg i x nz (by omega) l a (by omega) (by omega) dn
  omega
 ·have h:=(((a4 i x f.m).mul (a4 i x (loc (low D)))).mul (PY i x f.W)).deriv dn
  change _<=v4 i x f.bHK at h
  have:=ej4 i x dn (ukK _)
  have:=f.m81 i x
  omega
private theorem nvf (i:K →+* F) (nz:f.C0.derivative≠0)(dn:f.bHK≠0):
  2*(ac7 D).card+2*(loc (low D)).natDegree <=
   f.bHK.natDegree+2*f.C0.natDegree+f.E.natDegree:=by
 let s:=uy2 i D∪((loc (low D)).map i).roots.toFinset
 have ms:(∑ x∈s,(if x∈uy2 i D then 1 else 0:ℤ))=((ac7 D).card:ℤ):=by
  have eq:s.filter (fun x=>x∈uy2 i D)=uy2 i D:=by
   ext x
   simp [s]
  rw[<- Finset.sum_filter,eq,Finset.sum_const,nsmul_eq_mul,mul_one,uy2,Finset.card_image_of_injective]
  exact i.injective.comp BinaryIRSProfile.domain.injective
 have r:=Finset.sum_le_sum (s:=s) (fun x _=>f.nuj i x nz dn)
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,am7 i (loc (low D)) s Finset.subset_union_right,ms] at r
 have c:=ajY i f.C0 s
 have e:=ajY i f.E s
 have u:=ajY i f.bHK s
 omega
omit f in
private theorem nwl {n l o a d c dc e k h B j m w p Q g:ℤ}
 (l0:0<=l)(o0:0<=o)(a0:0<=a)(d0:0<=d)(c0:0<=c)(dc0:0<=dc)
 (b0:0<=B)(m0:0<=m)(p0:0<=p)(en:0<=e)(k0:0<=k)(q0:0<=Q)(w0:0<=w)(dp:dc%2=0)(n0:0<=n)(nt:n<=1)
 (op:2*a-2+n-4*(n-o-l)<=e)(ag:2*a-2<=e)
 (hk:h=2*d+2*o+k)(kc:d+c+k=a+l+B+dc)(ke:k%2=0)(je:j%2=0)
 (tr:min (2*h) (n+2*j)<=a+e /\ (2*h≠n+2*j->a+e=min (2*h) (n+2*j)))
 (kg:g+Q-1<=k)(gm:a+m-1<=2*g)
 (sq:min (m+2*h) (n+a+2*w)<=2*Q+e /\ (m+2*h≠n+a+2*w->2*Q+e=min (m+2*h) (n+a+2*w)))
 (pay:n=1->l=0->1<=a->(1<=m\/d+2<=Q)->1<=p)
 (flat:w=1->e=0->l=0->3<=m)
 (qy:Q+w<=a+4*d+2*l+4*o+2*dc+1-c)
 (ban:n=1->l=0->1<=a->1<=d+c+o)
 (ord:n=0->a=2->e=2->c=0->dc=0->False):
 w<=2*(d+o-a+c+dc+e+p):=by
 by_contra! jR
 have alt:2*Q+e>=m+2*h \/ 2*Q+e>=n+a+2*w:=by clear*-sq;omega
 clear sq
 have g1:2*Q<=2*k+3-a-m:=by clear*-kg gm;omega
 clear kg gm
 have th:2*h<=a+e ∨ a+e=n+2*j:=by clear*-tr;omega
 clear tr
 have lim:4*l<=e-2*a+5:=by clear*-op nt o0;omega
 rcases alt with alt|alt
 ·have u:3*e+6*c+4*p+m+2*k<=6*a+4*l:=by linarith only [alt,qy,hk,jR]
  have v:e>=2*m+4*(d+o)+a-3:=by linarith only [alt,g1,hk]
  have r:5*e+8*c+8*p+4*m+4*dc+4*B+4*o<=7*a+4*l+3:=by linarith only [kc,u,v]
  have a4:a<=5:=by clear*-ag r lim m0 dc0 c0 p0 o0 b0;omega
  have l1:l<=1:=by clear*-a0 lim r ag m0 dc0 c0 p0 o0 b0;omega
  have aw:a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5:=by clear*-a4 a0;omega
  have rp:a%2=0->e>=4*(d+o)+a-2:=by
   intro ae
   have g2:2*Q<=2*k+2-a:=by clear*-g1 ae m0;omega
   clear*-g2 hk alt m0;omega
  have bound:a<=2 ∧ e=2*max 0 (a-1) ∧ l=0 ∧ d=0 ∧ o=0 ∧ dc=0 ∧ (a=1 ∨ c=0):=by
   clear*-rp a4 aw lim l1 en ag r u v o0 d0 c0 p0 b0 m0 dc0 l0 n0 nt op ke kc th hk je dp k0
   have low:l=0 ∨ l=1:=by omega
   have high:d=0 ∨ d=1:=by clear*-r v m0 dc0 c0 p0 o0 l1 a4 b0 d0;omega
   rcases high with hi|hi <;> subst d
   all_goals rcases aw with au|au|au|au|au|au <;> subst a <;> norm_num at rp ⊢ <;> rcases th with th|th <;> omega
  obtain⟨a2,eq,lo,do',oo,dd,cc⟩:=bound
  subst l d o dc
  by_cases two:a=2
  ·have aa:a=2:=two
   have ee:e=2:=by omega
   have co:c=0:=by omega
   by_cases nn:n=0
   ·exact ord nn aa ee co rfl
   have:=ban (by omega) rfl (by omega)
   omega
  have ee:e=0:=by omega
  have zero: 1<=c \/ a=0:=by
   by_contra! not
   have n1:n=1:=by clear*-not ee a0 a2 two th hk kc b0 n0 nt;omega
   have:=ban n1 rfl (by omega)
   omega
  have w1:w=1 ∧ m<3:=by clear*-u alt qy jR zero a0 a2 two m0 c0 p0 ee hk k0;omega
  exact (not_le.mpr w1.2) (flat w1.1 ee rfl)
 ·have u:7*e+10*c+4*dc+8*p+2+n<=9*a+4*l:=by linarith only [alt,qy,jR]
  have a2:a<=2:=by clear*-u ag op nt n0 c0 o0 dc0 p0;omega
  have b:1<=a ∧ l=0 ∧ c=0 ∧ dc=0 ∧ p=0 ∧ (a=1 ∧ e=0 ∧ n=1 ∧ o=0 ∨ a=2 ∧ e=2):=by
   have aw:a=0 ∨ a=1 ∨ a=2:=by omega
   clear*-aw u ag op nt n0 c0 o0 dc0 p0 l0 en dp th hk ke kc b0 d0 k0 a0 je
   rcases aw with au|au|au <;>subst a <;> rcases th with th|th <;>omega
  obtain⟨ap,lo,co,dd,pp,ab⟩:=b
  subst l c dc p
  have nn:n=1:=by
   rcases ab with ab|ab
   ·exact ab.2.2.1
   by_contra hn
   exact ord (by omega) ab.1 ab.2 rfl rfl
  have gpay:=pay nn rfl ap
  have hban:=ban nn rfl ap
  rcases ab with ab|ab
  ·have hq:1<=m \/ d+2<=Q:=by
    by_contra! no
    have hw:w=1:=by clear*-ab alt hban no nn jR;omega
    have:=flat hw ab.2.1 rfl
    omega
   have:=gpay hq
   omega
  have:=gpay (.inr (by clear*-ab nn alt jR hban o0 d0;omega))
  omega
private theorem nws(j:I):
 delta S*(D.gj 2*(taylor (C (D.y j)) D.f0).coeff 2 +
  D.gj 1*(taylor (C (D.y j)) D.f0).coeff 4+f.q^2*C (D.y j))=f.q^2*S.R:=by
 have sy (n:Fin 3):(D.gj n).derivative*S.R+D.gj n*S.R.derivative=
   delta S*(D.Pj n).comp (X^2):=by rw[<-derivative_mul];exact uk2 S n
 have e:f.q^2*S.R=delta S*(D.gj 2*(D.Pj 1).comp (X^2)+D.gj 1*(D.Pj 2).comp (X^2)):=by
  rw[f.q2,derivative_mul]
  linear_combination (D.gj 1)*(sy 2)+(D.gj 2)*(sy 1)-
    D.gj 2*D.gj 1*S.R.derivative*CharTwo.two_eq_zero (R:=K[X])
 rw[e,(DF.u5W D (D.y j)).1,(DF.u5W D (D.y j)).2,f.q2,derivative_mul]
 linear_combination delta S*(D.gj 2*(D.gj 1).derivative+D.gj 1*(D.gj 2).derivative)*C (D.y j)*CharTwo.two_eq_zero (R:=K[X])
private theorem nze (i:K →+* F) (x:F)(n:v4 i x jF=1)
 (l:v4 i x (loc (low D))=0)(a:1<=v4 i x (D.gj 2))
 (h:1<=v4 i x f.m ∨ v4 i x f.Δ+2<=v4 i x f.Q):x∈cxH i D:=by
 obtain⟨j,hj,hx⟩:=Finset.mem_image.mp (u7m i x n l a)
 change i (BinaryIRSProfile.domain j)=x at hx
 have kj:2<=D.k j:=(Finset.mem_filter.mp hj).2.1
 refine Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,?_⟩,hx⟩
 have bn:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
   rw[f.mm];exact mul_ne_zero aat f.m0)
 have atj (P:K[X])(hp:GF i x P 1):P.eval (BinaryIRSProfile.domain j)=0:=by
  by_cases z:P=0
  ·rw[z,eval_zero]
  have t:=(aol i x z).mp (hp z)
  rw[<-hx,aDC] at t
  exact i.injective (t.trans (map_zero i).symm)
 by_cases two:2<=v4 i x (D.gj 1)
 ·left
  have eq:D.f0.coeff 3=(D.gj 1).derivative:=(D.uqE 1).trans (Hv.ulj D 1).symm
  rw[coeff_map,eq]
  exact atj _ ((a4 i x (D.gj 1)).deriv.weaken (by omega))
 right
 have eq:=congrArg (v4 i x) f.mm
 rw[Kh i x bn (pow_ne_zero _ (Ox _)),Qg i x (Ox _),Kh i x aat f.m0] at eq
 have eq':v4 i x f.Q=v4 i x f.q:=by rw[Q,Kh i x f.qn (Ox _),l,add_zero]
 have qm:v4 i x f.Δ+2<=v4 i x f.q:=by omega
 have dl:=f.vΔ i x
 have dn:=FM i x f.Δ
 let T:=taylor (C (D.y j)) D.f0
 have va2:GF i x (T.coeff 2) 2:=by
  intro tn
  let w:=X-C (BinaryIRSProfile.domain j)
  have wn:w≠0:=X_sub_C_ne_zero _
  have wt:0<v4 i x w:=by
   apply(aol i x wn).mpr
   rw[<-hx,aDC];simp[w]
  have dv:w^2∣T.coeff 2:=(pow_dvd_pow _ (by omega:2<=2*D.k j-2)).trans
    (u7s (D:=D) j 2 (.inr (.inl rfl)))
  have t:=agM i x tn dv
  rw[Qg i x wn] at t
  norm_num at t
  omega
 have qb:GF i x (f.q^2) (v4 i x (delta S)+4):=((a4 i x f.q).pow 2).weaken (by norm_num;omega)
 have cb:GF i x (delta S*(D.gj 1*T.coeff 4)) (v4 i x (delta S)+3):=by
  have id:delta S*(D.gj 1*T.coeff 4)=f.q^2*S.R+
    delta S*(D.gj 2*T.coeff 2+f.q^2*C (D.y j)):=by
   unfold T
   linear_combination f.nws j-delta S*(D.gj 2*(taylor (C (D.y j)) D.f0).coeff 2+
    f.q^2*C (D.y j))*CharTwo.two_eq_zero (R:=K[X])
  rw[id]
  exact((qb.mul (PY i x _)).weaken (by omega)).add ((a4 i x _).mul
    ((((a4 i x _).mul va2).weaken (by omega)).add ((qb.mul (PY i x _)).weaken (by omega))))
 have vv:GF i x (T.coeff 4) 1:=by
  intro tn
  specialize cb (mul_ne_zero (uiH _) (mul_ne_zero bn tn))
  rw[Kh i x (uiH _) (mul_ne_zero bn tn),Kh i x bn tn] at cb
  omega
 have eq:=congrArg (fun u:K[X]=>u.coeff 4)
   (Polynomial.map_taylor D.f0 (C (D.y j)) (evalRingHom (BinaryIRSProfile.domain j)))
 rw[coeff_map,coe_evalRingHom,eval_C] at eq
 exact eq.symm.trans (atj _ vv)
private theorem nRo (i:K →+* F)(x:F)(nz:f.C0.derivative≠0):
 v4 i x f.Q+v4 i x f.W<=v4 i x (D.gj 2)+4*v4 i x f.Δ+2*v4 i x (loc (low D))+
   4*v4 i x (loc (off S))+2*v4 i x f.C0.derivative+1-v4 i x f.C0:=by
 have kc:=congrArg (v4 i x) (f.KC nz)
 rw[Kh i x (mul_ne_zero f.dn f.cn) (f.Kn nz),Kh i x f.dn f.cn,
  Kh i x (mul_ne_zero (mul_ne_zero (mul_ne_zero f.γn D.GV) (Ox _)) f.Bn) nz,
  Kh i x (mul_ne_zero (mul_ne_zero f.γn D.GV) (Ox _)) f.Bn,
  Kh i x (mul_ne_zero f.γn D.GV) (Ox _),Kh i x f.γn D.GV,aUp] at kc
 have ky:=congrArg (v4 i x) (f.BW nz)
 rw[Kh i x f.Bn (f.dtb nz),Kh i x (mul_ne_zero (Ox _) f.zn) (f.Kn nz),Kh i x (Ox _) f.zn] at ky
 have:=f.ekz i x nz
 have:=f.q81 i x
 omega
private theorem nQ7 (i:K →+* F)(x:F)(nz:f.C0.derivative≠0)(flat:f.bHK=0)
 (w:v4 i x f.W=1)(e:v4 i x f.E=0)(l:v4 i x (loc (low D))=0):3<=v4 i x f.m:=by
 have pa:=ej4 i x (mul_ne_zero (mul_ne_zero f.m0 (Ox (low D))) (f.dtb nz)) flat
 rw[Kh i x (mul_ne_zero f.m0 (Ox _)) (f.dtb nz),Kh i x f.m0 (Ox _)] at pa
 have mn:=mul_ne_zero f.m0 f.en
 have h:=FM i x f.m
 by_contra! u
 have t:v4 i x (f.m*f.E)=1:=by rw[Kh i x f.m0 f.en];omega
 have wn:=(aol i x (f.dtb nz)).mp (by omega)
 have we:=congrArg (fun p:K[X]=>(p.map i).eval x) f.ekV
 simp only [Polynomial.map_pow,Polynomial.map_mul,eval_mul,eval_pow,wn,
  zero_pow (by decide:(2:ℕ)≠0),Polynomial.map_C,eval_C] at we
 have ve:=(mul_eq_zero.mp we.symm).resolve_left ((map_ne_zero i).mpr f.mn)
 have:=(bWW i x mn).mpr ⟨(aol i x mn).mp (by omega),ve⟩
 omega
private theorem nun (i:K →+* F)(x:F)(nz:f.C0.derivative≠0)(flat:f.bHK=0):
 v4 i x f.W<=2*(v4 i x f.Δ+v4 i x (loc (off S))-v4 i x (D.gj 2)+v4 i x f.C0+
  v4 i x f.C0.derivative+v4 i x f.E+(if x∈cxH i D then 1 else 0:ℤ)):=by
 have kc:=congrArg (v4 i x) (f.KC nz)
 rw[Kh i x (mul_ne_zero f.dn f.cn) (f.Kn nz),Kh i x f.dn f.cn,
  Kh i x (mul_ne_zero (mul_ne_zero (mul_ne_zero f.γn D.GV) (Ox _)) f.Bn) nz,
  Kh i x (mul_ne_zero (mul_ne_zero f.γn D.GV) (Ox _)) f.Bn,
  Kh i x (mul_ne_zero f.γn D.GV) (Ox _),Kh i x f.γn D.GV,aUp,zero_add] at kc
 have gm:=((a4 i x (D.gj 2)).mul (a4 i x f.m)).deriv
 rw[<-f.gg] at gm
 have g:=gm (pow_ne_zero 2 f.gn)
 rw[Qg i x f.gn] at g
 norm_num only at g
 refine nwl (FM i x _) (FM i x _) (FM i x _) (FM i x _) (FM i x _) (FM i x _)
   (FM i x _) (FM i x _) (by split<;>decide) (FM i x _) (FM i x _) (FM i x _)
   (FM i x _) (ej4 i x nz (ukK _)) (FM i x _) (ar3 i x) (f.bO7 i x)
   (f.gzj i x) (f.nh8 i x nz) kc (ej4 i x (f.Kn nz) (ukK _))
   (ej4 i x f.Jn f.jd) (f.nis i x) (f.k81 i x nz) g (f.nad i x nz) ?_
   (f.nQ7 i x nz flat) (f.nRo i x nz) (fun n l a=>(f.jjx i x n l a).1) (f.hXQ i x nz)
 intro n l a h
 rw[if_pos (f.nze i x n l a h)]
private theorem nvi (i:K →+* F)(nz:f.C0.derivative≠0)(flat:f.bHK=0):
 (f.W.natDegree:ℤ)<=2*(f.Δ.natDegree+((loc (off S)).natDegree:ℤ)-(D.gj 2).natDegree+
  f.C0.natDegree+f.C0.derivative.natDegree+f.E.natDegree+(aUY D).card):=by
 let s:=(f.W.map i).roots.toFinset∪((D.gj 2).map i).roots.toFinset
 have used:(∑ x∈s,(if x∈cxH i D then 1 else 0:ℤ))<=(aUY D).card:=by
  rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have ss:(s.filter fun x=>x∈cxH i D)⊆cxH i D:=fun _ h=>(Finset.mem_filter.mp h).2
  exact_mod_cast(Finset.card_le_card ss).trans (show (cxH i D).card<=(aUY D).card from Finset.card_image_le)
 have r:=Finset.sum_le_sum (s:=s) (fun x _=>f.nun i x nz flat)
 simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,
   am7 i f.W s Finset.subset_union_left,am7 i (D.gj 2) s Finset.subset_union_right] at r
 have c:=ajY i f.C0 s
 have e:=ajY i f.E s
 have d:=ajY i f.Δ s
 have o:=ajY i (loc (off S)) s
 have dc:=ajY i f.C0.derivative s
 omega
private theorem nzg(nz:f.C0.derivative≠0):
 loc (low D)^4*loc (off S)^4*(D.gj 2)^2*f.C0.derivative^2*ph S=
  f.Δ^4*jF^3*f.C0^2*f.E:=by
 let L:=loc (low D)
 let O:=loc (off S)
 let G:=loc (ueL S)
 have mm:jF=L*G*O:=by unfold L O G;rw[aWS S];ring
 have eq:f.q^2*ph S=D.gj 2*(f.Δ*G^2*O*f.Z0)^2+
    D.gj 1*(delta S)^2*(f.Δ*G*O*f.B)^2:=by
  unfold G O ph
  rw[<-f.za,<-f.by0]
  exact hYC _ _ _ _ _ _ _ _ f.p2 f.q2 f.r2
 have sq:C f.μ*f.Q^2*f.E=f.m*(O^2*f.Δ^2*f.K0)^2+jF*D.gj 2*f.W^2:=by
  rw[f.niq nz, f.dd,<-f.HK nz,mul_pow,<-C_pow,f.mg]
  ring
 have rel:f.q^2*ph S*(f.K0^2*L^4*O^4)=f.Δ^2*jF^3*f.B^2*(C f.μ*f.Q^2*f.E):=by
  rw[eq,sq,<-f.dd]
  have bz:O*f.Z0*f.K0=f.B*f.W:=(f.BW nz).symm
  have mt:D.gj 1*L^2=jF*f.m:=f.mm
  rw[mm] at mt ⊢
  linear_combination D.gj 2*f.Δ^2*G^4*L^4*O^4*congrArg (fun x=>x^2) bz+
    f.Δ^6*G^2*O^6*f.B^2*f.K0^2*L^2*mt
 have kc:f.Δ*f.C0*f.K0=C f.γ*D.gj 2*L*f.B*f.C0.derivative:=f.KC nz
 have kc2:=congrArg (fun x=>x^2) kc
 rw[mul_pow,mul_pow,mul_pow,mul_pow,mul_pow,mul_pow,<-C_pow,f.mg] at kc2
 apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 f.qn) (pow_ne_zero 2 (f.Kn nz)))
 rw[Q] at rel
 change _*(L^4*O^4*(D.gj 2)^2*f.C0.derivative^2*ph S)=_
 unfold L at rel kc2 ⊢
 linear_combination (D.gj 2)^2*f.C0.derivative^2*rel-
    f.q^2*f.Δ^2*jF^3*f.E*kc2
private theorem nw9(nz:f.C0.derivative≠0):
 (D.gj 2).natDegree+2*aoO S<=cost D+2*f.C0.natDegree:=by
 have top:=afM D
 by_cases no:(D.gj 2).natDegree+2*aoO S<=cost D
 ·omega
 have dr:S.R.natDegree=(delta S).natDegree+wY+aoO S:=by
  unfold aoO at *;omega
 have e:(ph S).natDegree=(D.gj 2).natDegree+4*S.R.natDegree:=
   fyO _ _ _ _ _ _ _ D.GV top.2.1 top.2.2 dr (by omega)
 have q:=f.nzg nz
 have rn:=mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 f.dn)
    (pow_ne_zero 3 aat)) (pow_ne_zero 2 f.cn)) f.en
 have nn:=q.symm ▸ rn
 have nn':ph S≠0:=right_ne_zero_of_mul (show _*ph S≠0 from nn)
 have u:=congrArg natDegree q
 rw[natDegree_mul (left_ne_zero_of_mul (show _*ph S≠0 from nn)) nn',
   natDegree_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 (Ox _)) (pow_ne_zero 4 (Ox _))) (pow_ne_zero 2 D.GV)) (pow_ne_zero 2 nz),
   natDegree_mul (mul_ne_zero (pow_ne_zero 4 (Ox _)) (pow_ne_zero 4 (Ox _))) (pow_ne_zero 2 D.GV),
   natDegree_mul (pow_ne_zero 4 (Ox _)) (pow_ne_zero 4 (Ox _)),
   natDegree_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 f.dn) (pow_ne_zero 3 aat)) (pow_ne_zero 2 f.cn)) f.en,
   natDegree_mul (mul_ne_zero (pow_ne_zero 4 f.dn) (pow_ne_zero 3 aat)) (pow_ne_zero 2 f.cn),
   natDegree_mul (pow_ne_zero 4 f.dn) (pow_ne_zero 3 aat)] at u
 simp only[natDegree_pow,UZ,e] at u
 have s:=f.slack
 rw[<-f.dd,natDegree_pow] at dr s
 norm_num[wY] at dr
 omega
private theorem nzm(nz:f.C0.derivative≠0):
 (D.gj 2).natDegree+4*(f.Δ.natDegree+(loc (off S)).natDegree)+(loc (low D)).natDegree+
   2*f.C0.derivative.natDegree<=1048576+cost D+f.C0.natDegree+f.W.natDegree:=by
 have k:=f.Kn nz
 have hk:=congrArg natDegree (f.HK nz)
 rw[natDegree_mul f.γn f.Hn,natDegree_C,<-f.dd,natDegree_mul (mul_ne_zero (pow_ne_zero _ (Ox _)) (pow_ne_zero _ f.dn)) k,
   natDegree_mul (pow_ne_zero _ (Ox _)) (pow_ne_zero _ f.dn),natDegree_pow,natDegree_pow] at hk
 have hd:f.H.natDegree<=1048576+f.J.natDegree:=by
  have h:f.H^2=C f.μ*D.gj 2*f.E+jF*f.J^2:=by
   rw[f.Hsq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have d:=natDegree_add_le (C f.μ*D.gj 2*f.E) (jF*f.J^2)
  rw[<-h,natDegree_pow,natDegree_mul (mul_ne_zero (C_ne_zero.mpr f.mn) D.GV) f.en,
    natDegree_mul (C_ne_zero.mpr f.mn) D.GV,natDegree_C,natDegree_mul aat (pow_ne_zero _ f.Jn),UZ,natDegree_pow] at d
  have ad:=(afM D).1
  have c:=f.cap
  rcases c with ⟨_,_,_,_,_,_,_,_,_,_⟩
  omega
 have kj:=u2j (D.gj 2*f.g) f.W
 rw[f.nRn,natDegree_mul k f.Jn,natDegree_mul D.GV f.gn] at kj
 have cb:=congrArg natDegree (f.KC nz)
 rw[natDegree_mul (mul_ne_zero f.dn f.cn) k,natDegree_mul f.dn f.cn,
  natDegree_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero f.γn D.GV) (Ox _)) f.Bn) nz,
  natDegree_mul (mul_ne_zero (mul_ne_zero f.γn D.GV) (Ox _)) f.Bn,
  natDegree_mul (mul_ne_zero f.γn D.GV) (Ox _),natDegree_mul f.γn D.GV,natDegree_C] at cb
 have d:=natDegree_sub_le (f.q1*f.W) (loc (off S)^2*f.B*f.K0)
 have sub:f.q1*f.W-loc (off S)^2*f.B*f.K0=
    C f.γ*D.gj 2*f.Δ^3*loc (low D)*loc (off S)^4*f.C0.derivative:=by rw[f.Wq];ring
 have b:=mul_ne_zero f.γn D.GV
 have c:=mul_ne_zero b (pow_ne_zero 3 f.dn)
 have h:=mul_ne_zero c (Ox (low D))
 rw[sub,natDegree_mul (mul_ne_zero h (pow_ne_zero _ (Ox _))) nz,
  natDegree_mul h (pow_ne_zero _ (Ox _)),natDegree_mul c (Ox _),
  natDegree_mul b (pow_ne_zero _ f.dn),natDegree_mul f.γn D.GV,natDegree_C,
  natDegree_mul f.q1n (f.dtb nz),natDegree_mul (mul_ne_zero (pow_ne_zero _ (Ox _)) f.Bn) k,
  natDegree_mul (pow_ne_zero _ (Ox _)) f.Bn] at d
 simp only[natDegree_pow] at d
 have q:=f.cqq f.gn
 rw[Q,natDegree_mul f.qn (Ox _),f.qd,natDegree_mul f.dn f.q1n] at q
 have g:=f.dtF
 have dc:=natDegree_derivative_le f.C0
 rcases le_max_iff.mp d with h1|h1<;>omega
private theorem nzn:
 2*f.W.natDegree<=cost D+2*(loc (low D)).natDegree+f.E.natDegree:=by
 have h:=congrArg natDegree f.ekV
 rw[natDegree_pow] at h
 have a:=natDegree_mul_le (p:=C f.μ) (q:=(f.m*f.E).derivative)
 rw[natDegree_C] at a
 have:=u2j f.m f.E
 have:=f.buD
 omega
theorem nuz (i:K →+* F) (nz:f.C0.derivative≠0):
 (denominator (D.gj 2)).natDegree<=(D.gj 2).natDegree /\
 (D.gj 2).natDegree<=cost D /\ 3*D.n3<=f.E.natDegree /\
 f.E.natDegree+2*f.C0.natDegree+2097166<=2*(D.gj 2).natDegree+5*cost D+8*(D.n0+D.n1) /\
 f.E.natDegree+8*D.n3+2097166<=2*(D.gj 2).natDegree+5*cost D+8*(D.n0+D.n1) /\
 (D.gj 2).natDegree+(D.n0+D.n1)+3*D.n3<=(ac7 D).card+f.C0.natDegree+f.E.natDegree /\
 (D.gj 2).natDegree+(denominator (D.gj 2)).natDegree+(D.n0+D.n1)+3*D.n3<=
  2*(ac7 D).card+2*f.C0.natDegree+f.E.natDegree /\
 (4*(ac7 D).card<=3*cost D+4*(D.n0+D.n1)+4*f.C0.natDegree+3*f.E.natDegree \/
 5*(D.gj 2).natDegree+4<=4*cost D+2*(D.n0+D.n1)+8*f.C0.natDegree+3*f.E.natDegree+4*(aUY D).card):=by
 have hc:D.gj 2*loc (low D)∣f.H*f.C0:=by
  refine⟨loc (off S)^2*f.Δ*f.B*f.C0.derivative,?_⟩
  apply mul_left_cancel₀ f.γn
  rw[<-mul_assoc (C f.γ) f.H,f.HK nz,<-f.dd]
  linear_combination (loc (off S))^2*f.Δ*(f.KC nz)
 have upper:=f.hXX i hc
 have cd:=f.cd
 have l:(loc (low D)).natDegree=D.n0+D.n1:=by rw[ada,awS]
 have hi:=f.cap.high
 have syz:=f.cap.syz
 have raw:=f.cap.raw
 have slack:=f.slack
 have top:=(afM D).1
 refine⟨?_,top,by omega,by omega,by omega,by omega,by omega,?_⟩
 ·obtain⟨g,gn,gf,ga⟩:=VE.u6m (D.gj 2) D.GV
  have eq:=congrArg natDegree ga
  rw[natDegree_mul gn (uta _ D.GV).1] at eq
  omega
 by_cases dn:f.bHK=0
 ·right
  have b:=f.nvi i nz dn
  have lo:=f.nzm nz
  have ov:=f.nw9 nz
  rw[<-f.dd,natDegree_pow] at slack
  omega
 ·left
  have s:=f.nvf i nz dn
  have d:=u2j (f.m*loc (low D)) f.W
  have p:=natDegree_mul_le (p:=f.m) (q:=loc (low D))
  have u:=f.nzn
  have m:=f.buD
  unfold bHK at s
  omega
end DF
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitAbSpread60
namespace ProximityPrize.SubmissionBinaryLower.ut2
def cQt(t n₀ n₁ v:ℤ):Prop :=
 ((200000:ℤ)<=t/\44000<=2*n₀+n₁-v) \/
 ((226200:ℤ)<=t/\28764<=2*n₀+n₁-v) \/
 ((240350:ℤ)<=t/\20545<=2*n₀+n₁-v) \/
 ((251400:ℤ)<=t/\14127<=2*n₀+n₁-v) \/
 ((260250:ℤ)<=t/\8986<=2*n₀+n₁-v)
def eDm(t n₀ n₁ v e z:ℤ):Prop :=
 0 < -18870234098697258034104+63759723761403166*t+154604517819217488*n₀+77297892431772600*n₁-72152740971554640*v-4995684090011472*z /\
 0 < -18869053899870524231958+63759718817355792*t+154604505831036854*n₀+77297886438020870*n₁-72145529459459392*v-4996274788849344*z /\
 0 < -18868004444284329735334+63759128118517920*t+154604505831036854*n₀+77297886438020870*n₁-72147323830744384*v-4995093003787744*z /\
 0 < -37740468157853649028250+127519447389183430*t+309209035314430094*n₀+154595784701551910*n₁-144305481791899060*v-9991368169553056*z /\
 0 < -37738107760200181423958+127519437501088682*t+309209011338068826*n₀+154595772714048450*n₁-144291058767708564*v-9992549567228800*z /\
 0 < -37736008849027792430710+127518256103412938*t+309209011338068826*n₀+154595772714048450*n₁-144294647510278548*v-9990185997105600*z
def btj(t n₀ n₁ v e z:ℤ):Prop :=
 289195000915<1000000*t+2318706*n₀+1159278*n₁-1111318*v-95195*z
def bAa(t n₀ n₁ v e z:ℤ):Prop :=
 286587345154<1000000*t+2271143*n₀+1135500*n₁-1099954*v-103694*z
def bPW(t n₀ n₁ v e z:ℤ):Prop :=
 287509361506<1000000*t+2288812*n₀+1144333*n₁-1104532*v-100568*z
def cv8(t n₀ n₁ v e z:ℤ):Prop :=
 z<=434716/\288270000091<1000000*t+2302447*n₀+1151151*n₁-1107731*v-98060*z
def uR81(t n₀ n₁ v e z:ℤ):Prop :=
 0 < -15035380515208743112284+53111521406246437*t+117676185922398710*n₀+58833726330058450*n₁-58392209975820092*v-6395307742421840*z /\
 0 < -15035642506347479185638+53111516134133272*t+117676174241436624*n₀+58833720490010862*n₁-58385351331980478*v-6396547073508256*z /\
 0 < -15033522357647217069617+53110276803046856*t+117676174241436624*n₀+58833720490010862*n₁-58387551718732322*v-6394067776486390*z /\
 0 < -30070760990084963361588+106223042670003329*t+235352371529095742*n₀+117667452502277776*n₁-116784419794985600*v-12790615467685598*z /\
 0 < -30071284972362435508296+106223032125776999*t+235352348167171570*n₀+117667440822182600*n₁-116770702507306372*v-12793094129858430*z /\
 0 < -30067044674961911276254+106220553463604167*t+235352348167171570*n₀+117667440822182600*n₁-116775103280810060*v-12788135535814698*z
def uHB81(t n₀ n₁ v e z:ℤ):Prop:=z≤434716 ∧ 28938162700000<100000000*t+231883137*n₀+115934414*n₁-110976849*v-9443331*z
def fIG(t n₀ n₁ v e z:ℤ):Prop:=eDm t n₀ n₁ v e z\/btj t n₀ n₁ v e z\/bAa t n₀ n₁ v e z\/bPW t n₀ n₁ v e z\/cv8 t n₀ n₁ v e z\/uR81 t n₀ n₁ v e z∨uHB81 t n₀ n₁ v e z
end ProximityPrize.SubmissionBinaryLower.ut2
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ucl
open sY (denominator)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
def ujH(D:kA):Prop:=
 (300866*1000000<=1000000*((D.W_F:ℤ)-5242874)+2436490*(D.n0:ℤ)+1218181*(D.n1:ℤ)-
   1087331*(D.n3:ℤ)-67688*((denominator (D.gj 2)).natDegree:ℤ) \/
 303531*1000000<=1000000*((D.W_F:ℤ)-5242874)+2490636*(D.n0:ℤ)+1245221*(D.n1:ℤ)-
   1108016*(D.n3:ℤ)-63613*((denominator (D.gj 2)).natDegree:ℤ) \/
 280852*1000000<=1000000*((D.W_F:ℤ)-5242874)+2157363*(D.n0:ℤ)+1078506*(D.n1:ℤ)-
   1072975*(D.n3:ℤ)-131578*((denominator (D.gj 2)).natDegree:ℤ)+63*(Ef.HV D:ℤ) \/
 285150*1000000<=1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((denominator (D.gj 2)).natDegree:ℤ)+128*(Ef.HV D:ℤ) \/
 286181*1000000<=1000000*((D.W_F:ℤ)-5242874)+2280921*(D.n0:ℤ)+1140374*(D.n1:ℤ)-
   1126357*(D.n3:ℤ)-109203*((denominator (D.gj 2)).natDegree:ℤ)+126*(Ef.HV D:ℤ) \/
 286390*1000000<=1000000*((D.W_F:ℤ)-5242874)+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
   1125920*(D.n3:ℤ)-108072*((denominator (D.gj 2)).natDegree:ℤ)+117*(Ef.HV D:ℤ) \/
 288503*1000000<=1000000*((D.W_F:ℤ)-5242874)+2316888*(D.n0:ℤ)+1158323*(D.n1:ℤ)-
   1124016*(D.n3:ℤ)-98910*((denominator (D.gj 2)).natDegree:ℤ)+129*(Ef.HV D:ℤ) \/
 298224*1000000<=1000000*((D.W_F:ℤ)-5242874)+2460846*(D.n0:ℤ)+1230349*(D.n1:ℤ)-
   1146553*(D.n3:ℤ)-75293*((denominator (D.gj 2)).natDegree:ℤ)+144*(Ef.HV D:ℤ) \/
 286466*1000000<=1000000*((D.W_F:ℤ)-5242874)+2276421*(D.n0:ℤ)+1138094*(D.n1:ℤ)-
   1113172*(D.n3:ℤ)-105408*((denominator (D.gj 2)).natDegree:ℤ)+125*(Ef.HV D:ℤ) \/
 (299784*1000000<=1000000*((D.W_F:ℤ)-5242874)+2478426*(D.n0:ℤ)+1239127*(D.n1:ℤ)-
   1147673*(D.n3:ℤ)-72576*((denominator (D.gj 2)).natDegree:ℤ)+22780*(Ef.HV D:ℤ) \/
 297478*1000000<=1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-
   1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)+31034*(Ef.HV D:ℤ) \/
 280613*1000000<=1000000*((D.W_F:ℤ)-5242874)+2137647*(D.n0:ℤ)+1068663*(D.n1:ℤ)-
   1070781*(D.n3:ℤ)-129025*((denominator (D.gj 2)).natDegree:ℤ)+104*(Ef.HV D:ℤ) \/
 303551*1000000<=1000000*((D.W_F:ℤ)-5242874)+2521551*(D.n0:ℤ)+1260696*(D.n1:ℤ)-
   1162101*(D.n3:ℤ)-67279*((denominator (D.gj 2)).natDegree:ℤ)+146*(Ef.HV D:ℤ) \/
 295460*1000000<=1000000*((D.W_F:ℤ)-5242874)+2409906*(D.n0:ℤ)+1204858*(D.n1:ℤ)-
   1123419*(D.n3:ℤ)-78860*((denominator (D.gj 2)).natDegree:ℤ)+147*(Ef.HV D:ℤ) \/
 291765*1000000<=1000000*((D.W_F:ℤ)-5242874)+2355789*(D.n0:ℤ)+1177788*(D.n1:ℤ)-
   1116839*(D.n3:ℤ)-87874*((denominator (D.gj 2)).natDegree:ℤ)+139*(Ef.HV D:ℤ) \/
 292512*1000000<=1000000*((D.W_F:ℤ)-5242874)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-
   1103560*(D.n3:ℤ)-85519*((denominator (D.gj 2)).natDegree:ℤ)+146*(Ef.HV D:ℤ) \/
 297683*1000000<=1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)+147*(Ef.HV D:ℤ) \/
 290883*1000000<=1000000*((D.W_F:ℤ)-5242874)+2325379*(D.n0:ℤ)+1162566*(D.n1:ℤ)-
   1100485*(D.n3:ℤ)-89951*((denominator (D.gj 2)).natDegree:ℤ)+135*(Ef.HV D:ℤ) \/
 296536*1000000<=1000000*((D.W_F:ℤ)-5242874)+2418879*(D.n0:ℤ)+1209322*(D.n1:ℤ)-
   1118652*(D.n3:ℤ)-76475*((denominator (D.gj 2)).natDegree:ℤ)+30003*(Ef.HV D:ℤ) \/
 290797*1000000<=1000000*((D.W_F:ℤ)-5242874)+2336795*(D.n0:ℤ)+1168273*(D.n1:ℤ)-
   1114047*(D.n3:ℤ)-90374*((denominator (D.gj 2)).natDegree:ℤ)+119*(Ef.HV D:ℤ)) \/
 (295074*1000000<=1000000*((D.W_F:ℤ)-5242874)+2387812*(D.n0:ℤ)+1193814*(D.n1:ℤ)-
   1107063*(D.n3:ℤ)-79247*((denominator (D.gj 2)).natDegree:ℤ) \/
 295279*1000000<=1000000*((D.W_F:ℤ)-5242874)+2378381*(D.n0:ℤ)+1189100*(D.n1:ℤ)-
   1098466*(D.n3:ℤ)-78933*((denominator (D.gj 2)).natDegree:ℤ) \/
 (294074*1000000<=1000000*((D.W_F:ℤ)-5242874)+2355321*(D.n0:ℤ)+1177491*(D.n1:ℤ)-
   1093916*(D.n3:ℤ)-82106*((denominator (D.gj 2)).natDegree:ℤ)+146691*((urW D).card:ℤ) \/
 ((0<=14831189-((D.W_F:ℤ)-5242874)-944*(D.n0:ℤ)-944*(D.n1:ℤ)+5746*(D.n3:ℤ)/\3194130621111<=10000000*((D.W_F:ℤ)-5242874)+25359682*(D.n0:ℤ)+12679033*(D.n1:ℤ)-12110500*(D.n3:ℤ)) \/
  (0<=14129887-((D.W_F:ℤ)-5242874)-1232*(D.n0:ℤ)-1232*(D.n1:ℤ)+6968*(D.n3:ℤ)/\3209544388013<=10000000*((D.W_F:ℤ)-5242874)+24880840*(D.n0:ℤ)+12439614*(D.n1:ℤ)-11617203*(D.n3:ℤ)) \/
  (0<=7921509-((D.W_F:ℤ)-5242874)-266*(D.n0:ℤ)-266*(D.n1:ℤ)+1552*(D.n3:ℤ)+652*((uiU.aC2 D).card:ℤ)/\3201348519360<=10000000*((D.W_F:ℤ)-5242874)+25160181*(D.n0:ℤ)+12576842*(D.n1:ℤ)-11896505*(D.n3:ℤ)+3261143*((uiU.aC2 D).card:ℤ)/\0<=2551483-((D.W_F:ℤ)-5242874)-172*(D.n0:ℤ)-172*(D.n1:ℤ)+1070*(D.n3:ℤ)+384*10000/\3204800000000<=10000000*((D.W_F:ℤ)-5242874)+25276482*(D.n0:ℤ)+12633427*(D.n1:ℤ)-11886707*(D.n3:ℤ)+3123203*10000) \/
  (0<=26023677-((D.W_F:ℤ)-5242874)-244*(D.n0:ℤ)-244*(D.n1:ℤ)+1414*(D.n3:ℤ)+824*((uiU.aC2 D).card:ℤ)/\3204471178790<=10000000*((D.W_F:ℤ)-5242874)+25197843*(D.n0:ℤ)+12595210*(D.n1:ℤ)-11836191*(D.n3:ℤ)+3998529*((uiU.aC2 D).card:ℤ)/\0<=2551483-((D.W_F:ℤ)-5242874)-172*(D.n0:ℤ)-172*(D.n1:ℤ)+1070*(D.n3:ℤ)+384*10000/\3204800000000<=10000000*((D.W_F:ℤ)-5242874)+25276482*(D.n0:ℤ)+12633427*(D.n1:ℤ)-11886707*(D.n3:ℤ)+3123203*10000) \/
   (0<=2551483-((D.W_F:ℤ)-5242874)-172*(D.n0:ℤ)-172*(D.n1:ℤ)+1070*(D.n3:ℤ)+384*((uiU.aC2 D).card:ℤ)/\3204800000000<=10000000*((D.W_F:ℤ)-5242874)+25276482*(D.n0:ℤ)+12633427*(D.n1:ℤ)-11886707*(D.n3:ℤ)+3123203*((uiU.aC2 D).card:ℤ)))) \/
 299113*1000000<=1000000*((D.W_F:ℤ)-5242874)+2370798*(D.n0:ℤ)+1185232*(D.n1:ℤ)-
   1062815*(D.n3:ℤ)-72994*((denominator (D.gj 2)).natDegree:ℤ)+179412*((urW D).card:ℤ) \/
 ((((urW D).card:ℤ)+(D.n1:ℤ)<=60000/\3648*(((urW D).card:ℤ)+((u2S D).card:ℤ))+160*((D.W_F:ℤ)-5242874)<=290000000/\0<=(-3231118)-((D.W_F:ℤ)-5242874)+3648*(((urW D).card:ℤ)+((u2S D).card:ℤ))+160*((uiU.aC2 D).card:ℤ)-378*(D.n0:ℤ)-378*(D.n1:ℤ)+2752*(D.n3:ℤ)/\319982065418<=1000000*((D.W_F:ℤ)-5242874)+2572029*(D.n0:ℤ)+1285841*(D.n1:ℤ)-1209858*(D.n3:ℤ)+256814*((urW D).card:ℤ)+183251*((u2S D).card:ℤ)+333990*((uo7 D).card:ℤ)+63952*((uiU.aC2 D).card:ℤ)) \/
 (((urW D).card:ℤ)+(D.n1:ℤ)<=60000/\3648*(((urW D).card:ℤ)+((u2S D).card:ℤ))+476*((D.W_F:ℤ)-5242874)<=290000000/\0<=(-3231118)-((D.W_F:ℤ)-5242874)+3648*(((urW D).card:ℤ)+((u2S D).card:ℤ))+476*((uiU.aC2 D).card:ℤ)-378*(D.n0:ℤ)-378*(D.n1:ℤ)+2752*(D.n3:ℤ)/\(320306096566<=1000000*((D.W_F:ℤ)-5242874)+2572029*(D.n0:ℤ)+1285841*(D.n1:ℤ)-1209858*(D.n3:ℤ)+256814*((urW D).card:ℤ)+183251*((u2S D).card:ℤ)+333990*((uo7 D).card:ℤ)+175269*((uiU.aC2 D).card:ℤ)\/(320852202784<=1000000*((D.W_F:ℤ)-5242874)+2572025*(D.n0:ℤ)+1285839*(D.n1:ℤ)-1209855*(D.n3:ℤ)+257419*((urW D).card:ℤ)+183331*((u2S D).card:ℤ)+333988*((uo7 D).card:ℤ)+379887*((uiU.aC2 D).card:ℤ)/\410504605364100<=1350000000*((D.W_F:ℤ)-5242874)+3472239150*(D.n0:ℤ)+1735885350*(D.n1:ℤ)-1633308300*(D.n3:ℤ)-292682412*((urW D).card:ℤ)-391992462*((u2S D).card:ℤ)+450886500*((uo7 D).card:ℤ))))) \/
 ((((urW D).card:ℤ)+(D.n1:ℤ)<=80000/\0<=801754322-((D.W_F:ℤ)-5242874)-2820*((denominator (D.gj 2)).natDegree:ℤ)+2702*((urW D).card:ℤ)-2576*(D.n0:ℤ)-2576*(D.n1:ℤ)+10540*(D.n3:ℤ)/\292557725112<=1000000*((D.W_F:ℤ)-5242874)+2349896*(D.n0:ℤ)+1174828*(D.n1:ℤ)-1187785*(D.n3:ℤ)-85475*((denominator (D.gj 2)).natDegree:ℤ)+156100*((urW D).card:ℤ)) \/
 (((urW D).card:ℤ)+(D.n1:ℤ)<=80000/\2702*((urW D).card:ℤ)+600*((D.W_F:ℤ)-5242874)<=270000000/\0<=801754322-((D.W_F:ℤ)-5242874)-2820*((denominator (D.gj 2)).natDegree:ℤ)+2702*((urW D).card:ℤ)-2576*(D.n0:ℤ)-2576*(D.n1:ℤ)+10540*(D.n3:ℤ)/\293360000000<=1000000*((D.W_F:ℤ)-5242874)+2349900*(D.n0:ℤ)+1174830*(D.n1:ℤ)-1187820*(D.n3:ℤ)-85480*((denominator (D.gj 2)).natDegree:ℤ)+155800*((urW D).card:ℤ)+137100*((uiU.aC2 D).card:ℤ))) \/
 ((((Ef.HV D:ℤ)+3*(D.n3:ℤ)<=299639->0<=1787079676-((D.W_F:ℤ)-5242874)-3288*((denominator (D.gj 2)).natDegree:ℤ)
     -2770*(D.n0:ℤ)-2770*(D.n1:ℤ)-66*(D.n3:ℤ)-2770*(Ef.HV D:ℤ)) /\
   296004287051<=1000000*((D.W_F:ℤ)-5242874)+2438450*(D.n0:ℤ)+1219161*(D.n1:ℤ)
     -1153087*(D.n3:ℤ)-81240*((denominator (D.gj 2)).natDegree:ℤ)) \/
  ((Ef.HV D:ℤ)+3*(D.n3:ℤ)<=299639 ->
   ut2.fIG ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 (Ef.HV D) (denominator (D.gj 2)).natDegree))))
end
section
def uqd{D:kA}(s:pX D):Prop:=
 ∃ (p q r:K[X])(R T:E)(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q),
  aeF A r/\Hj (St D)≠0 /\
  1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<337685001+1053*(D.n3:ℤ) /\
  1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=320796000+1197*(D.n3:ℤ) /\
  1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=324779000+1145*(D.n3:ℤ) /\
  (¬ ujH D)/\A.ag5 B=0 /\
  Xu (pU A B r) ((sY.denominator (D.gj 2)).natDegree:ℚ) /\
  (aku (pU A B r) ((denominator (D.gj 2)).natDegree:ℚ)/\(((aei (pU A B r) ((denominator (D.gj 2)).natDegree:ℚ)\/T60.u9Z A B r) /\ ¬T60.uoJ A B r)\/T60.uoJ A B r))
theorem uqd.uu3{D:kA}{s:pX D}(h:uqd s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=348200)/\D.n0+D.n1<=20272 /\
  D.n3<=23813/\193329<=(denominator (D.gj 2)).natDegree /\
  4*((D.W_F:ℤ)-5242874)+5*((D.n0:ℤ)+D.n1)<=1048577+((denominator (D.gj 2)).natDegree:ℤ) /\
  (D.W_F:ℤ)-5242874+((D.n0:ℤ)+D.n1)<=118694+((denominator (D.gj 2)).natDegree:ℤ) /\
  2*((D.W_F:ℤ)-5242874)+4*((D.n0:ℤ)+D.n1)<3*((denominator (D.gj 2)).natDegree:ℤ)+32500 /\
  (D.W_F:ℤ)-5242874+3*((D.n0:ℤ)+D.n1)<=348200:=by
 obtain⟨p,q,r,R,T,A,B,input,odd,g,i,j,jR,zero,sg,h,_⟩:=h
 have sg63:=sg.short63
 simp only[pU] at sg63
 have sgi:1000*((D.W_F:ℤ)-5242874)+1266*(2*(D.n0:ℤ)+D.n1)<=319953000+1186*(D.n3:ℤ):=by
  exact_mod_cast sg63
 obtain⟨lo,hi,den,ar,siz,gap,wid,rg,_⟩:=h
 simp only[pU] at lo hi siz gap wid rg
 have vl:D.n0+D.n1<=20272:=by exact_mod_cast lo
 have vh:D.n3<=23813:=by norm_cast at hi<;>omega
 have hd:193329<=(denominator (D.gj 2)).natDegree:=by exact_mod_cast den
 refine⟨by omega,vl,vh,by omega,?_,?_,?_,?_⟩
 ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at siz ⊢;exact siz
 ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at gap ⊢;linarith only[gap]
 ·apply(Int.cast_lt (R:=ℚ)).mp;push_cast at wid ⊢;exact wid
 ·apply(Int.cast_le (R:=ℚ)).mp;push_cast at rg ⊢;exact rg
theorem uqd.dzi{D:kA}{s:pX D}(h:uqd s):D.n0+D.n1+D.n3<=24100:=by
 obtain⟨p,q,r,R,T,A,B,input,odd,g,i,j,jR,zero,sg,fit,_⟩:=h
 have a:=fit.aoy
 simp only[pU] at a
 exact_mod_cast a
theorem uqd.fIW{D:kA}{s:pX D}(h:uqd s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=348200)/\D.n0+D.n1<=20272 /\
  D.n3<=23813/\193329<=(denominator (D.gj 2)).natDegree:=by
 have:=h.uu3
 omega
theorem uqd.bound{D:kA}{s:pX D}(h:uqd s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=348200)/\D.n0+D.n1<=20272 /\
  D.n3<=23813/\193329<=(denominator (D.gj 2)).natDegree:=by
 have:=h.fIW
 omega
theorem uqd.nonzero{D:kA}{s:pX D}(h:uqd s):
  D.gj 1≠0:=by
 obtain⟨_,_,_,_,_,_,_,input,_⟩:=h
 exact input.bn
end
end
section
open ucl
open sY (denominator)
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
open ub2
def fmU(D:kA):Prop:=
 1000*cost D+1278*(2*D.n0+D.n1)<=319555000+1210*D.n3 /\
 1000000*((D.W_F:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
  1107703*(D.n3:ℤ)-74453*((denominator (D.gj 2)).natDegree:ℤ)+
  33295*(((ac7 D).card:ℤ)-D.n3)<297493000000 /\
 1000000*((D.W_F:ℤ)-5242874)+2475327*(D.n0:ℤ)+1237537*(D.n1:ℤ)-1099190*(D.n3:ℤ)-63112*((denominator (D.gj 2)).natDegree:ℤ)+48622*(((ac7 D).card:ℤ)-D.n3)<303681920112 /\
 1000000*((D.W_F:ℤ)-5242874)+2449384*(D.n0:ℤ)+1224559*(D.n1:ℤ)-1102810*(D.n3:ℤ)-68473*((denominator (D.gj 2)).natDegree:ℤ)+40456*(((ac7 D).card:ℤ)-D.n3)<300476489651 /\
 1000000*((D.W_F:ℤ)-5242874)+2297518*(D.n0:ℤ)+1155158*(D.n1:ℤ)-1107443*(D.n3:ℤ)-
   95867*((denominator (D.gj 2)).natDegree:ℤ)<288991*1000000 /\
 1000000*((D.W_F:ℤ)-5242874)+2254000*(D.n0:ℤ)+1127000*(D.n1:ℤ)-1068800*(D.n3:ℤ)-
   95867*((denominator (D.gj 2)).natDegree:ℤ)<289366*1000000 /\
 1000000*((D.W_F:ℤ)-5242874)+2457319*(D.n0:ℤ)+1228544*(D.n1:ℤ)-1085106*(D.n3:ℤ)-63156*((denominator (D.gj 2)).natDegree:ℤ)+50796*(((ac7 D).card:ℤ)-D.n3)<303721233675 /\
 1000000*((D.W_F:ℤ)-5242874)+2703115*(D.n0:ℤ)+1351504*(D.n1:ℤ)+190079*(D.n3:ℤ)-13118*((denominator (D.gj 2)).natDegree:ℤ)+514859*(((ac7 D).card:ℤ)-D.n3)<450325118832 /\
 1000000*((D.W_F:ℤ)-5242874)+2389827*(D.n0:ℤ)+1194786*(D.n1:ℤ)-1092226*(D.n3:ℤ)-75685*((denominator (D.gj 2)).natDegree:ℤ)+33948*(((ac7 D).card:ℤ)-D.n3)<296802022469 /\
 10000000*((D.W_F:ℤ)-5242874)+24870083*(D.n0:ℤ)+12433986*(D.n1:ℤ)-10724534*(D.n3:ℤ)+609762*(((ac7 D).card:ℤ)-D.n3)-575879*((denominator (D.gj 2)).natDegree:ℤ)<=3076085838469
def ui1{D:kA}(s:pX D):Prop:=
 ∃f:DF s,f.C0.derivative=0/\¬ ujH D /\
 2097163+11*D.n3<=7*cost D+8*(D.n0+D.n1) /\
 1000*cost D+1300*(2*D.n0+D.n1)<=320796000+1197*D.n3/\D.gj 1≠0/\fmU D
theorem ui1.a4H{D:kA}{s:pX D}(h:ui1 s):
  1000000*(cost D:ℤ)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-1103560*(D.n3:ℤ)-
  85519*((denominator (D.gj 2)).natDegree:ℤ)<292512000000:=by
 obtain⟨_,_,jR,_⟩:=h
 by_contra paid
 apply jR
 unfold ujH
 iterate 9 right
 left
 iterate 6 right
 left
 have lo:=D.hWF_lo
 unfold cost at paid
 rw[show wY=1048575 from rfl] at paid lo
 have ex:=Int.natCast_nonneg (Ef.HV D)
 omega
theorem ui1.nonzero{D:kA}{s:pX D}(h:ui1 s):
  D.gj 1≠0:=by
 obtain⟨_,_,_,_,_,mid,_⟩:=h
 exact mid
theorem ui1.eB1{D:kA}{s:pX D}(h:ui1 s):
  2097166+11*D.n3<=7*cost D+8*(D.n0+D.n1):=by
 obtain⟨f,_⟩:=h
 have hh:=f.cap.high
 have hs:=f.cap.syz
 have hr:=f.cap.raw
 have card:(loc (low D)).natDegree=D.n0+D.n1:=by rw[ada,awS]
 omega
private theorem lf7(t n m v d:ℤ)
  (nn:0<=n)(mn:0<=m)(vn:0<=v)
  (h:2097166+11*v<=7*t+8*(n+m))
  (even:t-d+2097166+11*v<=7*t+8*(n+m))(deg:d<=t)
  (sh:1000*t+1278*(2*n+m)<=319555000+1210*v)
  (width:1000*t+1266*(n+m)<=319953000+1186*v)
  (MS:1000000*t+2416768*n+1208279*m-1140998*v-74453*d<297493000000)
  (low:1000000*t+2446384*n+1223102*m-1143624*v-74742*d<297683000000)
  (bonus: ¬ 297478*1000000<=1000000*t+2434298*n+1217079*m-1122903*v-74742*d)
  (extra:1000000*t+2460846*n+1230349*m-1146553*v-75293*d<298224000000)
  (no: ¬ 295279*1000000<=1000000*t+2378381*n+1189100*m-1098466*v-78933*d):
  t+n+m<=382597/\n+m+v<=122083/\v<=52819/\160072<=d /\
   t+n+m<=329778+v/\(100*t+200*(n+m)<=40506382/\250*t+493*(n+m)<=100600818)/\4*t+5*(n+m)<=1150145+d/\16*(t+n+m)+(n+m)<=3555731+7*d/\8*t+10*(n+m)<=2181258+2*d+4*v/\2*t+3*(n+m)<=686392+2*v/\t+n+m<=122083+d:=by
 push Not at no bonus
 refine⟨?_,?_,?_,?_,?_,⟨?_,?_⟩,?_,?_,?_,?_,?_⟩<;>linarith
theorem ui1.che{D:kA}{s:pX D}(h:ui1 s):
  (denominator (D.gj 2)).natDegree<=cost D /\
  1000000*(cost D:ℤ)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<297683000000:=by
 have deg:=DF.unP _ D.GV
 have adeg:=(afM D).1
 have lo:=D.hWF_lo
 obtain⟨_,_,jR,_⟩:=h
 have low63:1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<297683000000:=by
  by_contra paid
  apply jR
  unfold ujH
  iterate 9 right
  left
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (Ef.HV D)
  omega
 unfold cost at adeg ⊢
 unfold wY at lo adeg ⊢
 omega
theorem ui1.bRU{D:kA}{s:pX D}(h:ui1 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=382597)/\D.n0+D.n1+D.n3<=122083 /\
  D.n3<=52819/\160072<=(denominator (D.gj 2)).natDegree /\
   cost D+(D.n0+D.n1)<=329778+D.n3 /\
   (100*cost D+200*(D.n0+D.n1)<=40506382/\250*cost D+493*(D.n0+D.n1)<=100600818) /\
   4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=1150145+(denominator (D.gj 2)).natDegree/\
    16*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=3555731+7*(denominator (D.gj 2)).natDegree/\
    8*cost D+10*(D.n0+D.n1)<=2181258+2*(denominator (D.gj 2)).natDegree+4*D.n3/\
    2*cost D+3*(D.n0+D.n1)<=686392+2*D.n3 /\
    cost D+(D.n0+D.n1)<=122083+(denominator (D.gj 2)).natDegree:=by
 have high:=h.eB1
 obtain⟨f,_,jR,_,sh,_,tail⟩:=h
 have width:=f.width63
 rw[ada,awS] at width
 obtain⟨shB,tail,_⟩:=tail
 have even:=f.cxp
 have deg:=DF.unP _ D.GV
 have adeg:=(afM D).1
 have nrow: ¬uwT D:=by
  intro paid
  apply jR
  unfold ujH
  iterate 10 right
  right;left
  unfold uwT at paid
  omega
 have low63:1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)<297683000000:=by
  by_contra paid
  apply jR
  unfold ujH
  iterate 9 right
  left
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (Ef.HV D)
  omega
 have extra:1000000*((D.W_F:ℤ)-5242874)+2460846*(D.n0:ℤ)+1230349*(D.n1:ℤ)-
   1146553*(D.n3:ℤ)-75293*((denominator (D.gj 2)).natDegree:ℤ)<298224000000:=by
  by_contra paid
  apply jR
  unfold ujH
  iterate 7 right
  left
  have ex:=Int.natCast_nonneg (Ef.HV D)
  omega
 have bonus: ¬ 297478*1000000<=1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+
   1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ):=by
  intro paid
  apply jR
  unfold ujH
  iterate 9 right
  left
  right
  left
  omega
 have lo:=D.hWF_lo
 unfold cost at high sh shB even adeg width ⊢
 unfold wY at high sh shB lo even adeg width ⊢
 have b:=lf7 ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3 _
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) low63 bonus extra nrow
 omega
theorem ui1.narrow{D:kA}{s:pX D}(h:ui1 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=382597)/\D.n0+D.n1<=122083 /\
  D.n3<=52819/\160072<=(denominator (D.gj 2)).natDegree:=by
 have:=h.bRU
 omega
theorem ui1.bound{D:kA}{s:pX D}(h:ui1 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)<=382597)/\D.n0+D.n1<=122083 /\
  D.n3<=52819/\160072<=(denominator (D.gj 2)).natDegree:=by
 have:=h.narrow
 omega
theorem ui1.uu3{D:kA}{s:pX D}(h:ui1 s):
  (100*cost D+200*(D.n0+D.n1)<=40506382/\250*cost D+493*(D.n0+D.n1)<=100600818) /\
  4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=1150145+(denominator (D.gj 2)).natDegree/\
   16*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=3555731+7*(denominator (D.gj 2)).natDegree:=
 by have pr:=h.bRU;omega

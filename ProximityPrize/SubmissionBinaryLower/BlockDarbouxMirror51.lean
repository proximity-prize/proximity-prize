import ProximityPrize.SubmissionBinaryLower.BlockDarbouxNativeFour51
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthQuinticBase47
set_option linter.all false



set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}
section
structure Uniform51 (x:L) (B:ℕ) (u:K[X]):Prop where
 un:u≠0
 unit:(u.map ι).eval x=1
 eig:u.derivative=0
 jet:(X-C x)^(8*B+100)∣u.map ι-1
theorem uniform51 (x:L) (B:ℕ) (V:Finset K) (Q:K→ K[X])
  (qn:∀y∈V,((Q y).map ι).eval x≠0):
  ∃u:K[X],Uniform51 x B u∧∀y∈V,Q y∣u:=by
 let w:=∏ y∈V,Q y
 let m:=minpoly K x
 have n:(w.map ι).eval x≠0:=by
  change evalRingHom x (mapRingHom ι (∏ y∈V,Q y))≠0
  rw[map_prod,map_prod]
  exact Finset.prod_ne_zero_iff.mpr qn
 have z:(m.map ι).eval x=0:=by
  rw[eval_map]
  exact minpoly.aeval K x
 have cp:IsCoprime m w:=by
  apply (minpoly.irreducible (Algebra.IsIntegral.isIntegral (R:=K) x)).coprime_iff_not_dvd.mpr
  rintro ⟨r,h⟩
  exact n (by rw[h,Polynomial.map_mul,eval_mul,z,zero_mul])
 obtain ⟨r,s,e⟩:=cp.pow_left (m:=8*B+100)
 have dn:(X-C x)^(8*B+100)∣((s*w)^2).map ι-1:=by
  have d:(m.map ι)^(8*B+100)∣((s*w)^2).map ι-1:=by
   have m0:m^(8*B+100)∣(s*w)^2-1:=⟨-r*(s*w+1),by linear_combination (s*w+1)*e⟩
   simpa only [coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_one] using
    map_dvd (mapRingHom ι) m0
  exact dvd_trans (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr z) _) d
 have we:(((s*w)^2).map ι).eval x=1:=by
  apply sub_eq_zero.mp
  suffices p:IsRoot (((s*w)^2).map ι-1) x by simpa [IsRoot] using p
  exact dvd_iff_isRoot.mp (dvd_trans (dvd_pow_self _ (by omega)) dn)
 refine ⟨(s*w)^2,⟨?_,we,?_,dn⟩,?_⟩
 ·intro l
  simp[l] at we
 ·rw[sq,derivative_mul,mul_comm (s*w),CharTwo.add_self_eq_zero]
 ·intro j h
  exact dvd_pow (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem Q h) s) (by decide)
namespace Uniform51
variable {x:L} {B:ℕ} {u:K[X]} (a:Uniform51 x B u)
include a
theorem scale (D:KerD45Data):
  resultant (F47 D u) (H47 D u) 5 4=(u.map ι)^20*resultant47 D:=by
 have m:=S47.scaled D u 0
 rw[taylor_zero,taylor_zero] at m
 unfold F47 H47 large47
 rw[resultant_map_map,m]
 unfold resultant47 f h
 rw[resultant_map_map,map_mul,map_pow]
 rfl
theorem upper (D:KerD45Data):
  (F47 D u).natDegree≤5∧(H47 D u).natDegree=4:=by
 constructor
 ·apply natDegree_map_le.trans
  unfold S47.sc
  apply (natDegree_C_mul_le _ _).trans
  rw[natDegree_scaleRoots]
  exact D.f0_natDegree_le
 ·unfold H47 large47
  rw[S47.hsc,natDegree_map_eq_of_injective (map_injective ι ι.injective),
   natDegree_scaleRoots,D.f1_natDegree_eq]
theorem res (ct:ChartNative47 D):
  resultant (F47 D u) (H47 D u) 5 4≠0 ∧
  rootMultiplicity x (resultant (F47 D u) (H47 D u) 5 4)=
   rootMultiplicity x (resultant47 D):=by
 rw[a.scale]
 have n:(u.map ι)^20≠0:=pow_ne_zero _ (by intro e;have j:=a.unit;simp[e] at j)
 have w:=mul_ne_zero n (show resultant47 D≠0 from ct.rn)
 have t:¬IsRoot ((u.map ι)^20) x:=by simp[IsRoot,eval_pow,a.unit]
 rw[rootMultiplicity_mul w,rootMultiplicity_eq_zero t,zero_add]
 exact ⟨w,rfl⟩
end Uniform51
namespace Uniform51
variable {x:L} {B:ℕ} {u:K[X]} (a:Uniform51 x B u)
include a
theorem sect {Q P b:K[X]} (e:u=Q*b) (g:liftC D P Q=0∧liftH D P Q≠0):
  let zz:=(b*P).map ι
  (F47 D u).eval zz=(H47 D u).eval zz*zz.derivative ∧
  (H47 D u).eval zz≠0 ∧
  rootMultiplicity x ((H47 D u).eval zz)=rootMultiplicity x ((liftH D P Q).map ι):=by
 have c:liftC D (b*P) u=0:=by rw[e,mul_comm Q,scale_lift47,g.1,mul_zero]
 have h:liftH D (b*P) u=b^4*liftH D P Q:=by rw[e];unfold liftH;ring
 have v:liftF D (b*P) u=liftH D (b*P) u*(b*P).derivative:=by
  rw[liftC,a.eig,mul_zero,add_zero] at c
  apply mul_left_cancel₀ a.un
  rw[show u*(liftH D (b*P) u*(b*P).derivative)=(b*P).derivative*u*liftH D (b*P) u by ring]
  rw[eq_neg_of_add_eq_zero_left c,CharTwo.neg_eq]
 have ev:(b.map ι).eval x≠0:=by
  intro z
  have:=a.unit
  rw[e,Polynomial.map_mul,eval_mul,z,mul_zero] at this
  exact zero_ne_one this
 have bn:b.map ι≠0:=by intro z;simp[z] at ev
 have gn:(liftH D P Q).map ι≠0:=by
  intro z
  exact g.2 ((Polynomial.map_injective ι ι.injective) (by rwa [Polynomial.map_zero]))
 have t:=mul_ne_zero (pow_ne_zero 4 bn) gn
 have z:¬IsRoot ((b.map ι)^4) x:=by rw[IsRoot,eval_pow];exact pow_ne_zero _ ev
 dsimp only[F47,H47,large47]
 have se (p:BiPoly K):(p.map (mapRingHom ι)).eval ((b*P).map ι)=(p.eval (b*P)).map ι:=
  eval_map_apply (f:=mapRingHom ι) (x:=b*P) (p:=p)
 rw[se,se,S47.fval _ a.un,S47.hval _ a.un,v,h,derivative_map,Polynomial.map_mul,Polynomial.map_mul,
  Polynomial.map_pow,rootMultiplicity_mul t,rootMultiplicity_eq_zero z,zero_add]
 exact ⟨rfl,t,rfl⟩
end Uniform51
end
section
theorem pow_mod51 {a b:L[X]} (w:a∣b-1) (k:ℕ):a∣b^k-1:=by
 induction k with
 | zero=>simp
 | succ k ih=>
  rw[pow_succ,show b^k*b-1=(b^k-1)*b+(b-1) by ring]
  exact dvd_add (dvd_mul_of_dvd_left ih _) w
namespace Uniform51
variable {x:L} {B:ℕ} {u:K[X]} (e:Uniform51 x B u)
include e
theorem close {p:BiPoly K} {d:ℕ} (k:p.natDegree≤ d) (c:L):
  Jet49.bcut (shiftBi x c (large47 p u d)-shiftBi x c (p.map (mapRingHom ι))) (8*B+100):=by
 let m:=(X-C x)^(8*B+100)
 have v:C m∣large47 p u d-p.map (mapRingHom ι):=by
  refine (C_dvd_iff_dvd_coeff _ _).mpr ?_
  intro j
  rw[large47,coeff_sub,coeff_map,coeff_map,scale_coeff47 _ k,map_mul,_root_.map_pow,
   show ∀ a b:L[X],a*b-a=a*(b-1) by intros;ring]
  exact dvd_mul_of_dvd_right (pow_mod51 e.jet _) _
 obtain ⟨r,h⟩:=v
 have t:shiftBi x c (C m)=C (X:L[X])^(8*B+100):=by
  rw[shiftBi_C]
  simp[m,sub_comp,pow_comp]
 unfold Jet49.bcut
 refine ⟨shiftBi x c r,?_⟩
 rw[←t,←shiftBi_mul,←h]
 unfold shiftBi
 rw[Polynomial.map_sub,sub_comp]
end Uniform51
theorem near51 {B:ℕ} {p q:BiPoly L} (e:Jet49.bcut (p-q) (8*B+100)):Near47 p q:=by
 unfold Near47
 rw[map_pow]
 exact dvd_trans (pow_dvd_pow _ (show 8≤8*B+100 by omega)) e
theorem Uniform51.parity {x:L} {B:ℕ} {u:K[X]} (e:Uniform51 x B u) (D:KerD45Data) (c:L):
  Parity47 (shiftBi x c (F47 D u)) (shiftBi x c (H47 D u)):=by
 have pow (n:ℕ):derivative (u^n)=0:=by simp[derivative_pow,e.eig]
 have v:dXBi (F47 D u)=0∧(H47 D u).derivative=0∧(F47 D u).derivative=dXBi (H47 D u):=by
  apply three_equations47
  ·intro j
   rw[F47,large47,coeff_map,scale_coeff47 _ D.f0_natDegree_le,coe_mapRingHom,
    derivative_map,derivative_mul,(Native_eq47 D j).2.1,pow]
   simp
  ·intro j
   rw[F47,H47,large47,large47,coeff_map,coeff_map,scale_coeff47 _ D.f0_natDegree_le,
    scale_coeff47 _ D.f1_natDegree_eq.le,coe_mapRingHom,derivative_map,
    derivative_mul,(Native_eq47 D j).1,pow,mul_zero,add_zero,show 5-(2*j+1)=4-2*j by omega]
  ·intro j
   rw[H47,large47,coeff_map,scale_coeff47 _ D.f1_natDegree_eq.le,(Native_eq47 D j).2.2,zero_mul,map_zero]
 have z:shiftBi x c 0=0:=by simp[shiftBi]
 apply ofFlow47
 ·rw[(Tangent47.shiftD _ _ _).1,v.1,z]
 ·rw[(Tangent47.shiftD _ _ _).2,v.2.1,z]
 ·rw[(Tangent47.shiftD _ _ _).2,(Tangent47.shiftD _ _ _).1,v.2.2]
theorem Uniform51.chart {x:L} {B:ℕ} {u:K[X]} (e:Uniform51 x B u) (ct:ChartNative47 D) (y:L):
  Jet49.Shift (F47 D u) (H47 D u) x y:=by
 have p:=e.parity D y
 have k:=e.upper D
 refine ⟨k.1,k.2,(e.res ct).1,?_,p.hodd,p.fe⟩
 rw[(near51 (e.close D.f0_natDegree_le 0)).res,(near51 (e.close D.f1_natDegree_eq.le 0)).res]
 exact ct.prim x
end
section
open Jet49
section
theorem order51_inv (P:K[X]) (x:L) (σ:L≃ₐ[K]L):
  rootMultiplicity (σ x) (P.map ι)=rootMultiplicity x (P.map ι):=by
  let f:=σ.toRingEquiv.toRingHom
  have h:f.comp ι=ι:=RingHom.ext fun z=>σ.commutes z
  have e:=eq_rootMultiplicity_map (p:=P.map ι) (f:=f) σ.injective x
  rw[Polynomial.map_map,h] at e
  exact e.symm
def ax51 (B:ℕ) (x:L) (P:K[X]):ℕ:=if P=0 then B else rootMultiplicity x (P.map ι)
def der51 (D:KerD45Data) (P Q:K[X]) (k:ℕ):=Q^2*D.f0.coeff k+(Q*D.f1.coeff k*P).derivative
def mass51 (D:KerD45Data) (P Q:K[X]) (B:ℕ) (x:L) (j:ℕ):ℕ:=if j=0 then 0 else
  min (rootMultiplicity x ((liftH D P Q).map ι))
  (min (ax51 B x (D.f1.coeff 4)+4*j) (min (ax51 B x (D.f1.coeff 2)+2*j)
   (min (ax51 B x (der51 D P Q 4)+3*j+1) (ax51 B x (der51 D P Q 2)+j+1))))
theorem mass51_inv (D:KerD45Data) (P Q:K[X]) (B:ℕ) (x:L) (j:ℕ) (σ:L≃ₐ[K]L):
  mass51 D P Q B (σ x) j=mass51 D P Q B x j:=by
  simp only[mass51,ax51,order51_inv]
theorem ax51_eval {x:L} (B:ℕ) (A:K[X]):
  ordB B (taylor x (A.map ι))=ax51 B x A:=by
  by_cases n:A=0
  ·simp[ordB,ax51,n]
  have m:A.map ι ≠0:=(Polynomial.map_ne_zero_iff ι.injective).mpr n
  have r:taylor x (A.map ι)≠0:=fun v=>m ((taylorEquiv x).injective (by simpa using v))
  rw[ordB,if_neg r,ax51,if_neg n]
  exact Exception47.order_shift m x
theorem ax51_right (B:ℕ) (x:L) (A U:K[X]) (un:(U.map ι).eval x≠0):
  ax51 B x (A*U)=ax51 B x A:=by
  by_cases n:A=0
  ·simp[n]
  have u:U.map ι≠0:=by intro z;simp[z] at un
  have n':U≠0:=by intro z;simp[z] at u
  have k:¬ IsRoot (U.map ι) x:=un
  rw[ax51,if_neg (mul_ne_zero n n'),ax51,if_neg n,Polynomial.map_mul,
   rootMultiplicity_mul (mul_ne_zero ((Polynomial.map_ne_zero_iff ι.injective).mpr n) u),
   rootMultiplicity_eq_zero k,add_zero]
theorem Uniform51.ax {x:L} {B:ℕ} {u:K[X]} (e:Uniform51 x B u) (j:ℕ) (l:j≤4):
  ordB B (taylor x ((H47 D u).coeff j))=ax51 B x (D.f1.coeff j):=by
  rw[H47,large47,coeff_map,scale_coeff47 _ D.f1_natDegree_eq.le,coe_mapRingHom,ax51_eval,
   ax51_right _ _ _ _ (by rw[Polynomial.map_pow,eval_pow,e.unit,one_pow];exact one_ne_zero)]
theorem deriv51 {Q u b:K[X]} (h:u=Q*b) (ep:u.derivative=0)
  (P A V:K[X]) (k:ℕ):
  (V*u^(k+1)+(A*u^k*(b*P)).derivative)*Q^2 =
   (Q^2*V+(Q*A*P).derivative)*u^(k+1):=by
  have e:(u^k).derivative=0:=by simp[derivative_pow,ep]
  have d:Q.derivative*b+Q*b.derivative=0:=by rwa [h,derivative_mul] at ep
  rw[pow_succ,derivative_mul,derivative_mul,e,
   derivative_mul,derivative_mul,derivative_mul,show u^k*u=u^k*(Q*b) by rw[←h]]
  have two:(2:K[X])=0:=CharP.cast_eq_zero _ 2
  linear_combination u^k*Q*A*P*d-u^k*Q*b*A*P*Q.derivative*two
theorem Uniform51.ax' {x:L} {B:ℕ} {u:K[X]} (e:Uniform51 x B u) (j:ℕ) (l:j≤4)
  {P Q b:K[X]} (z:u=Q*b) (qn:(Q.map ι).eval x≠0):
  ordB B (taylor x ((F47 D u).coeff j)+(taylor x ((H47 D u).coeff j)*
    taylor x ((b*P).map ι)).derivative)=ax51 B x (der51 D P Q j):=by
  rw[←taylor_mul,←taylor_derivative,←map_add,F47,H47,large47,large47,coeff_map,coeff_map,
   scale_coeff47 _ D.f0_natDegree_le,scale_coeff47 _ D.f1_natDegree_eq.le,coe_mapRingHom,
   ←Polynomial.map_mul,derivative_map,←Polynomial.map_add,ax51_eval,
   show 5-j=4-j+1 by omega]
  rw[←ax51_right B x _ (Q^2) (by rwa [Polynomial.map_pow,eval_pow,pow_ne_zero_iff (by decide)]),
   deriv51 z e.eig,ax51_right _ _ _ _ (by rw[Polynomial.map_pow,eval_pow,e.unit,one_pow];exact one_ne_zero)]
  rfl
end
section
theorem unshift51 {g p:BiPoly L} {x y:L} (e:g=shiftBi x y p) (j:ℕ):
  (g.comp (X+C (C y))).coeff j=taylor x (p.coeff j):=by
  rw[e,shiftBi,comp_assoc,add_comp,C_comp,X_comp,←add_assoc,add_right_comm,
   CharTwo.add_self_eq_zero,zero_add,comp_X,coeff_map]
  simp[taylor_apply,add_comm]
theorem undo51 (g:Curve L) (y:L):
  (g.h.comp (X+C (C y))).coeff 4=g.a ∧
  (g.h.comp (X+C (C y))).coeff 2=g.b ∧
  (g.f.comp (X+C (C y))).coeff 4=g.u+g.a.derivative*C y ∧
  (g.f.comp (X+C (C y))).coeff 2=g.v+g.b.derivative*C y:=by
  let c:BiPoly L:=C (C y)
  have sq0:(X+c)^2=X^2+c^2:=CharTwo.add_sq X c
  have q4:(X+c)^4=X^4+c^4:=add_pow_char_pow X c 2 2
  have q3:(X+c)^3=X^3+c*X^2+c^2*X+c^3:=by rw[show 3=2+1 by decide,pow_succ,sq0];ring
  have q5:(X+c)^5=X^5+c*X^4+c^4*X+c^5:=by rw[show 5=4+1 by decide,pow_succ,q4];ring
  simp only[Curve.h,Curve.f,add_comp,mul_comp,pow_comp,C_comp,X_comp]
  change (((C g.a*(X+c)^4+C g.b*(X+c)^2+C g.c).coeff 4=g.a)∧_)
  dsimp[c] at sq0 q4 q3 q5 ⊢
  simp only[sq0,q4,q3,q5,coeff_add,coeff_C_mul,coeff_X_pow,←C_pow,coeff_C,coeff_X]
  norm_num
  exact ⟨add_comm _ _,add_comm _ _⟩
end
section
open Darboux51.Sections51.Grove Darboux51.Sections51.Move51
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
theorem shift51 (p:BiPoly L) (x y:L):
  shiftBi x y p=(p.map (shifted x)).comp (C (C y)+X):=by
  have e:compRingHom (C x+X)=shifted x:=by
   ext z<;>simp[shifted,taylor_apply,add_comm]
  rw[shiftBi,e]
theorem Uniform51.high {x:L} {B:ℕ} {u:K[X]} (e:Uniform51 x B u) {P Q b:K[X]}
  (eq:u=Q*b) (qn:(Q.map ι).eval x≠0):
  high (8*B+100) (move x (liftRat K L (φ P/φ Q))-ψ (taylor x ((b*P).map ι))):=by
  let T:=taylor x (Q.map ι)
  have nz:T.eval 0≠0:=by rwa [show T=_ from rfl,taylor_eval,zero_add]
  have tn:ψ T≠0:=fun v=>nz (by rw[(IsFractionRing.injective L[X] _)
   (show ψ T=ψ 0 from v.trans (map_zero _).symm),eval_zero])
  have v:(X:L[X])^(8*B+100)∣taylor x (P.map ι)-T*taylor x ((b*P).map ι):=by
   have c:(X-C x)^(8*B+100)∣P.map ι -Q.map ι*((b*P).map ι):=by
     have p:P.map ι -Q.map ι*((b*P).map ι)= -(u.map ι-1)*P.map ι:=by
      rw[eq,Polynomial.map_mul,Polynomial.map_mul];ring
     exact p ▸ dvd_mul_of_dvd_left (dvd_neg.mpr e.jet) _
   simpa only [T,taylor_mul,map_sub] using (taylor_power_dvd x _ _).mpr c
  obtain ⟨r,v⟩:=v
  refine ⟨r,T,nz,?_⟩
  rw[map_div₀,liftRat_map,liftRat_map,map_div₀,move_map,move_map,←v,map_sub,map_mul,mul_sub]
  exact congrArg (· - ψ T*ψ (taylor x ((b*P).map ι))) (mul_div_cancel₀ _ tn)
end
section
open Darboux51.Sections51.Grove Darboux51.Sections51.Move51
local notation "φ" => algebraMap K[X] (FractionRing K[X])
local notation "ψ" => algebraMap L[X] (FractionRing L[X])
theorem Uniform51.mass {x y:L} {B:ℕ} {u:K[X]} (e:Uniform51 x B u)
  {P Q b:K[X]} (z:u=Q*b) (qn:(Q.map ι).eval x≠0)
  (g:Curve L) (gf:g.f=shiftBi x y (F47 D u)) (gh:g.h=shiftBi x y (H47 D u))
  (s:g.Sect B) (sp:s.P=taylor x ((b*P).map ι)-C y)
  (sr:s.r=rootMultiplicity x ((liftH D P Q).map ι)) (j:ℕ):
  s.M j=mass51 D P Q B x j:=by
  obtain ⟨a,c,w,v⟩:=undo51 g y
  rw[unshift51 gh] at a c
  rw[unshift51 gf] at w v
  have e4:=e.ax' (D:=D) (P:=P) 4 (by decide) z qn
  have e2:=e.ax' (D:=D) (P:=P) 2 (by decide) z qn
  have lc (r:L[X]):(r*C y).derivative=r.derivative*C y:=by rw[derivative_mul,derivative_C,mul_zero,add_zero]
  have v4:g.E s.P=taylor x ((F47 D u).coeff 4)+(taylor x ((H47 D u).coeff 4)*taylor x ((b*P).map ι)).derivative:=by
   rw[Curve.E,sp,w,a,mul_sub,derivative_sub,lc,
    sub_eq_add_neg,CharTwo.neg_eq,add_assoc,add_comm _ (g.a.derivative*C y)]
  have v2:g.D s.P=taylor x ((F47 D u).coeff 2)+(taylor x ((H47 D u).coeff 2)*taylor x ((b*P).map ι)).derivative:=by
   rw[Curve.D,sp,v,c,mul_sub,derivative_sub,lc,
    sub_eq_add_neg,CharTwo.neg_eq,add_assoc,add_comm _ (g.b.derivative*C y)]
  rw[Curve.Sect.M,mass51,sr,Curve.Sect.e,Curve.Sect.d,v4,v2,e4,e2,
   Curve.Sect.a,Curve.Sect.b,←a,←c,e.ax (D:=D) 4 (by decide),e.ax (D:=D) 2 (by decide)]
theorem chart51 (ct:ChartNative47 D) (x y:L) (V:Finset K) (P Q:K→ K[X]) (B:ℕ)
  (qn:∀t∈V,((Q t).map ι).eval x≠0)
  (c:∀t∈V,liftC D (P t) (Q t)=0∧liftH D (P t) (Q t)≠0)
  (cap:∀t∈V,rootMultiplicity x ((liftH D (P t) (Q t)).map ι)≤ B):
  ∃g:Curve L,g.a≠0∧g.Prim∧resultant g.f g.h 5 4≠0 ∧
   rootMultiplicity 0 (resultant g.f g.h 5 4)=rootMultiplicity x (resultant47 D) ∧
   bcut (g.f-shiftBi x y (f D)) (8*B+100)∧bcut (g.h-shiftBi x y (h D)) (8*B+100) ∧
   ∀t∈V,∃s:g.Sect B,
    s.r=rootMultiplicity x ((liftH D (P t) (Q t)).map ι) ∧
    high (8*B+100) (move x (liftRat K L (φ (P t)/φ (Q t)))-ψ (C y+s.P)) ∧
    (s.P.eval 0=0↔((P t).map ι).eval x=y*((Q t).map ι).eval x) ∧
    (∀j:ℕ,s.M j=mass51 D (P t) (Q t) B x j):=by
  obtain ⟨u,e,d⟩:=uniform51 x B V Q qn
  obtain ⟨g,gf,gh,an,hp,rn,eq⟩:=(e.chart ct y).choose
  refine ⟨g,an,hp,rn,eq.trans (e.res ct).2,by rw[gf];exact e.close D.f0_natDegree_le _,
   by rw[gh];exact e.close D.f1_natDegree_eq.le _,?_⟩
  intro t ht
  obtain ⟨b,z⟩:=d t ht
  obtain ⟨sol,nn,r⟩:=e.sect z (c t ht)
  obtain ⟨s,sp,sr⟩:=Shift.shift_sol g gf gh (B:=B) _ nn sol (r.le.trans (cap t ht))
  refine ⟨s,sr.trans r,?_,?_,e.mass z (qn t ht) g gf gh s sp (sr.trans r)⟩
  ·rw[sp,add_sub_cancel]
   exact e.high z (qn t ht)
  ·rw[sp,eval_sub,eval_C,taylor_eval,zero_add,sub_eq_zero,Polynomial.map_mul,eval_mul]
   rw[←mul_right_inj' (qn t ht),←mul_assoc,←eval_mul,←Polynomial.map_mul,←z,e.unit,one_mul,mul_comm _ y]
end
section
theorem tilted51 (ct:ChartNative47 D) (S:KerD45Syzygy D) (i:I)
  (u:S.isU0 i) (g:Curve L) (gf:Near47 g.f (sf D i)) (gh:Near47 g.h (sh D i))
  (a:g.Core 4) (ha:g.a.eval 0 ≠0):
  ∃z:L,OrdinaryOrder (g.f+C (C z)*g.h) 5:=by
  have e:Shift (f D) (h D) (x i) (y D i):=⟨ct.fc,ct.hc,ct.rn,ct.prim _,ct.hodd i,ct.fe i⟩
  obtain ⟨q,qf,qh,_,_,_,_⟩:=e.choose
  have nf:Near47 g.f q.f:=by rw[qf];exact gf
  have nh:Near47 g.h q.h:=by rw[qh];exact gh
  have k:q.Core 4:=⟨(nf.ord (by decide:4≤8)).mp a.pf,(nh.ord (by decide:4≤8)).mp a.ph,
   by rw[←nf.ord (by decide:4+1≤8),←nh.ord (by decide:4+1≤8)];exact a.ex,a.top⟩
  have b:q.a.eval 0 ≠0:=by
   have m (r:Curve L):(residue r.h).coeff 4=r.a.eval 0:=by
     rw[residue,coeff_map]
     simp[Curve.h,coeff_add,coeff_C_mul_X_pow,coeff_C]
   rwa [←m,←nh.res,m]
  obtain ⟨z,e⟩:=Twin.Cool.Link.Root.nativeTiltFour51 S i u q qf qh k b
  have n:Near47 (g.f+C (C z)*g.h) (q.f+C (C z)*q.h):=by
   unfold Near47
   rw[add_sub_add_comm,←mul_sub]
   exact dvd_add nf (dvd_mul_of_dvd_right nh _)
  exact ⟨z,(n.ord (by decide:5≤8)).mpr e⟩
end
end
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47
open scoped Classical BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}
open Jet49
namespace Mirror51
section
def At (D:KerD45Data) (W T:ℕ):Prop:=
 (T+W)%2=0 ∧
 (∀j,(h D).coeff (2*j)≠0→((h D).coeff (2*j)).natDegree+2*j*W≤ T) ∧
 (∀j,(f D).coeff (2*j)≠0→((f D).coeff (2*j)).natDegree+2*j*W+2≤ T+W)
theorem native (D:KerD45Data) (j:ℕ):
  (f D).coeff (2*j+1)=((h D).coeff (2*j)).derivative ∧
  ((f D).coeff (2*j)).derivative=0∧(h D).coeff (2*j+1)=0:=by
  simp only[N47.h,N47.f,coeff_map,coe_mapRingHom,derivative_map,(Native_eq47 D j).1,
   (Native_eq47 D j).2.1,(Native_eq47 D j).2.2,Polynomial.map_zero,and_self]
variable {W T:ℕ}
theorem At.caps (s:At D W T):
  WeightedCap W T (h D)∧WeightedCap W (T+W-1) (f D):=by
  constructor
  ·intro j hn
   rcases Nat.even_or_odd j with ⟨k,e⟩|⟨k,e⟩
   ·rw[←two_mul] at e
    subst j
    exact s.2.1 k hn
   ·rw[e,(native D k).2.2] at hn
    contradiction
  intro j fn
  rcases Nat.even_or_odd j with ⟨k,e⟩|⟨k,e⟩
  ·rw[←two_mul] at e
   subst j
   have:=s.2.2 k fn
   omega
  rw[e,(native D k).1] at fn ⊢
  have n:((h D).coeff (2*k)).natDegree≠0:=fun v=>fn (derivative_of_natDegree_zero v)
  have:=natDegree_derivative_lt n
  have a:=(s.2.1 k (fun v=>n (by rw[v,natDegree_zero])))
  rw[add_mul,one_mul]
  omega
theorem At.large (s:At D W T) (ct:ChartNative47 D):4*W≤ T:=by
  have hn:(h D).coeff 4≠0:=by
   rw[←ct.hc]
   exact leadingCoeff_ne_zero.mpr (fun z=>by have:=ct.hc;rw[z,natDegree_zero] at this;omega)
  exact (Nat.le_add_left _ _).trans (s.2.1 2 hn)
theorem At.floor (s:At D W T) (ct:ChartNative47 D) (hw:1048575≤ W):H D≤ T:=by
  obtain ⟨a,b⟩:=s.caps
  have low:5242875≤ D.W_F+1:=D.hWF_lo
  have eq:H D+1048574=D.W_F:=by unfold H;omega
  by_contra! hi
  have hsmall:WeightedCap 1048575 (D.W_F-1048575) D.f1:=by
   intro j hn
   have k:=a j (by rw[h,coeff_map,coe_mapRingHom];exact map_ne_zero hn)
   rw[h,coeff_map,coe_mapRingHom,natDegree_map] at k
   have:=Nat.mul_le_mul_left j hw
   omega
  have tail:WeightedCap 1048575 (D.W_F-1048576) D.f0.divX:=by
   intro j hn
   rw[coeff_divX] at hn ⊢
   have k:=b (j+1) (by rw[f,coeff_map,coe_mapRingHom];exact map_ne_zero hn)
   rw[f,coeff_map,coe_mapRingHom,natDegree_map,add_mul,one_mul] at k
   have:=Nat.mul_le_mul_left j hw
   omega
  rcases ct.inf with t|t
  ·obtain ⟨j,jn,top⟩:=primitive_weight47 _ _ ct.fw t
   have nj:=jn
   rw[f,coeff_map,coe_mapRingHom,natDegree_map] at top
   rw[f,coeff_map,coe_mapRingHom] at nj
   cases j with
   | zero=>
    have:=native_top51 D tail hsmall
    omega
   | succ j=>
    have h:=tail j (by rw[coeff_divX];exact fun e=>nj (by rw[e,Polynomial.map_zero]))
    rw[coeff_divX] at h
    rw[Nat.succ_mul] at top
    omega
  ·obtain ⟨j,jn,top⟩:=primitive_weight47 _ _ ct.hw t
   have k:=a j jn
   have:=Nat.mul_le_mul_left j hw
   omega
theorem upper (ct:ChartNative47 D) (ix:ℕ):
  ∃ T:ℕ,At D (1048575+ix) T∧T≤ H D+4*ix+2:=by
  let T:=H D+4*ix+1+(H D+4*ix+1+(1048575+ix))%2
  have q:H D+4*ix+1≤ T∧T≤ H D+4*ix+2:=by unfold T;omega
  refine ⟨T,⟨by unfold T;omega,?_,?_⟩,q.2⟩
  ·intro j n
   have d:=le_natDegree_of_ne_zero n
   have:=ct.hc
   have m:=Nat.mul_le_mul_right ix (show 2*j≤4 by omega)
   have:=ct.hw _ n
   rw[Nat.mul_add (2*j) 1048575 ix]
   rw[←add_assoc]
   exact (Nat.add_le_add this m).trans ((Nat.le_succ _).trans q.1)
  intro j n
  have d:=le_natDegree_of_ne_zero n
  have:=ct.fc
  have m:=Nat.mul_le_mul_right ix (show 2*j≤4 by omega)
  have:=ct.fw _ n
  rw[Nat.mul_add (2*j) 1048575 ix]
  unfold H at *
  omega
end
section
variable {W T:ℕ}
theorem atcast (n W:ℕ) (s:(n+W)%2=0):(n:L)=(W:L):=by
  obtain ⟨j,e⟩:=Nat.even_iff.mpr s
  have u:=congrArg (fun a:ℕ=>(a:L)) e
  simp only[Nat.cast_add,CharTwo.add_self_eq_zero] at u
  exact (eq_neg_of_add_eq_zero_left u).trans (CharTwo.neg_eq _)
theorem flip (a:L[X]) (n W:ℕ) (s:(n+W)%2=0) (k:a.natDegree≤ n):
  X*(reflect n a).derivative=reflect (n-1) a.derivative+C (W:L)*reflect n a:=by
  by_cases n0:n=0
  ·have k0:a.natDegree=0:=by omega
   have e:reflect n a=a:=by
    rw[n0,eq_C_of_natDegree_eq_zero k0]
    simp
   rw[← atcast n W s,e,derivative_of_natDegree_zero k0,n0]
   simp
  rw[derivative_at_infinity a n (by omega) k,atcast n W s]
  linear_combination -(reflect n a)*CharTwo.add_self_eq_zero (C (W:L))
theorem bump (a:L[X]) (n:ℕ) (k:a.natDegree≤ n):
  X*reflect n a=reflect (n+1) a:=by
  have z:=reflect_mul a (1:L[X]) k (show (1:L[X]).natDegree≤1 by simp)
  rw[mul_one,reflect_one,pow_one,mul_comm (reflect n a)] at z
  exact z.symm
def top (D:KerD45Data) (W T j:ℕ):=
  reflect (T-2*j*W) ((h D).coeff (2*j))
def bot (D:KerD45Data) (W T j:ℕ):=
  reflect (T+W-2*j*W-2) ((f D).coeff (2*j))
def curve (D:KerD45Data) (W T:ℕ):Curve L:=
  ⟨top D W T 2,top D W T 1,top D W T 0,bot D W T 2,bot D W T 1,bot D W T 0⟩
theorem top_rev (s:At D W T) (j:ℕ):
  X*(top D W T j).derivative=reflect (T+W-1-(2*j+1)*W) ((f D).coeff (2*j+1))+
   C (W:L)*top D W T j:=by
  rw[(native D j).1,top]
  by_cases n:(h D).coeff (2*j)=0
  ·simp[n]
  have b:=s.2.1 j n
  have e:=s.1
  rw[add_mul,one_mul,show T+W-1-(2*j*W+W)=T-2*j*W-1 by omega]
  apply flip
  ·rw[mul_assoc] at b ⊢
   omega
  omega
theorem bot_rev (s:At D W T) (j:ℕ):
  X*bot D W T j=reflect (T+W-1-2*j*W) ((f D).coeff (2*j)):=by
  unfold bot
  by_cases n:(f D).coeff (2*j)=0
  ·simp[n]
  have b:=s.2.2 j n
  rw[bump _ _ (by omega),show T+W-2*j*W-2+1=T+W-1-2*j*W by omega]
end
section
theorem spare (a:L[X]) (n:ℕ) (k:a.natDegree≤ n) (nz:a≠0)
  (e:(reflect n a).eval 0=0) (f:(reflect n a).derivative.eval 0=0):
  a.natDegree+2≤ n:=by
  have q:a.coeff a.natDegree≠0:=leadingCoeff_ne_zero.mpr nz
  by_contra! p
  rcases eq_or_lt_of_le k with r|r
  ·apply q
   have u:(reflect n a).coeff 0=0:=by simpa only [coeff_zero_eq_eval_zero] using e
   rw[coeff_reflect,revAt_le (Nat.zero_le n),Nat.sub_zero,←r] at u
   exact u
  apply q
  have u:((reflect n a).derivative).coeff 0=0:=by simpa only [coeff_zero_eq_eval_zero] using f
  rw[coeff_derivative,Nat.zero_add,Nat.cast_zero,zero_add,mul_one,coeff_reflect,
   revAt_le (by omega:1≤ n),show n-1=a.natDegree by omega] at u
  exact u
theorem rev_even (a:L[X]) (n:ℕ) (k:a.natDegree≤ n) (e:n%2=0) (d:a.derivative=0):
  (reflect n a).derivative=0:=by
  have r:=flip a n 0 (by omega) k
  rw[d,reflect_zero,Nat.cast_zero,map_zero,zero_mul,add_zero] at r
  exact (mul_eq_zero.mp r).resolve_left X_ne_zero
end
section
variable {W T:ℕ}
theorem coeff_h (ct:ChartNative47 D) (j:ℕ):
  ((curve D W T).h).coeff (2*j)=top D W T j:=by
  by_cases bj:j≤2
  ·interval_cases j<;>simp[curve,Curve.h,coeff_C]
  ·have k:(h D).natDegree<2*j:=by have:=ct.hc;omega
   simp[Curve.h,coeff_C,top,coeff_eq_zero_of_natDegree_lt k,
    show j≠0 by omega,show j≠1 by omega,show 2*j≠4 by omega]
theorem coeff_hz (D:KerD45Data) (j:ℕ):
  ((curve D W T).h).coeff (2*j+1)=0:=by
  simp[Curve.h,coeff_C,show 2*j≠3 by omega,show 2*j≠1 by omega]
theorem coeff_f (ct:ChartNative47 D) (j:ℕ):
  ((curve D W T).f).coeff (2*j)=bot D W T j ∧
  ((curve D W T).f).coeff (2*j+1)=(top D W T j).derivative:=by
  by_cases bj:j≤2
  ·interval_cases j<;>simp[curve,Curve.f,coeff_C]
  ·have k:(h D).natDegree<2*j:=by have:=ct.hc;omega
   have r:(f D).natDegree<2*j:=by have:=ct.fc;omega
   rw[top,bot,coeff_eq_zero_of_natDegree_lt r,coeff_eq_zero_of_natDegree_lt k,
    reflect_zero,reflect_zero,map_zero]
   simp[Curve.f,coeff_C,coeff_X,show 1≠2*j by omega,show j≠0 by omega,show j≠1 by omega,
    show 2*j≠0 by omega,show 2*j≠1 by omega,show 2*j≠3 by omega,
    show 2*j≠4 by omega,show 2*j≠5 by omega]
end
section
variable {W T:ℕ}
theorem mirror_h (ct:ChartNative47 D) (W T:ℕ):
  (curve D W T).h=infinityChart W T (h D):=by
  apply Polynomial.ext
  intro i
  rw[infinity_coeff]
  rcases Nat.even_or_odd i with ⟨j,e⟩|⟨j,e⟩
  ·rw[←two_mul] at e
   rw[e,coeff_h ct,top]
  rw[e,coeff_hz,(native D j).2.2,reflect_zero]
theorem mirror_f (ct:ChartNative47 D) (s:At D W T):
  C X*(curve D W T).f=infinityChart W (T+W-1) (f D)+C (C (W:L))*X*(curve D W T).h:=by
  apply Polynomial.ext
  intro i
  rw[coeff_C_mul,coeff_add,infinity_coeff,mul_assoc,coeff_C_mul]
  rcases Nat.even_or_odd i with ⟨j,e⟩|⟨j,e⟩
  ·rw[←two_mul] at e
   rw[e,(coeff_f ct j).1,bot_rev s]
   have z:(X*(curve D W T).h).coeff (2*j)=0:=by
    cases j with
    | zero=>simp
    | succ j=>rw[show 2*(j+1)=2*j+1+1 by omega,coeff_X_mul,coeff_hz]
   rw[z,mul_zero,add_zero]
  rw[e,(coeff_f ct j).2,coeff_X_mul,coeff_h ct,top_rev s]
theorem mirror_a (ct:ChartNative47 D) (W T:ℕ):(curve D W T).a≠0:=by
  change top D W T 2≠0
  rw[top,Ne,reflect_eq_zero_iff,show 2*2=4 by decide,←ct.hc]
  exact leadingCoeff_ne_zero.mpr (fun z=>by have:=ct.hc;rw[z,natDegree_zero] at this;omega)
end
section
variable {W T:ℕ}
theorem decrease (ct:ChartNative47 D) (s:At D W T)
  (w:1048575≤ W) (z:¬(curve D W T).Prim):At D W (T-2):=by
  have h:=s.large ct
  have t:=s.1
  have q:=not_or.mp z
  have c (p:BiPoly L) (e:residue p=0) (j:ℕ):(p.coeff j).eval 0=0:=by
   simpa only [residue,coeff_map,coe_evalRingHom,coeff_zero] using congrArg (fun r:L[X]=>r.coeff j) e
  refine ⟨by omega,?_,?_⟩
  ·intro j n
   have a:=c _ (not_not.mp q.2) (2*j)
   have b:=c _ (not_not.mp q.1) (2*j+1)
   rw[coeff_h ct] at a
   rw[(coeff_f ct j).2] at b
   have k:=s.2.1 j n
   have:=spare _ (T-2*j*W) (by omega) n a b
   omega
  intro j n
  have a:=c _ (not_not.mp q.1) (2*j)
  rw[(coeff_f ct j).1] at a
  have k:=s.2.2 j n
  have b:=rev_even _ (T+W-2*j*W-2) (by omega) (by rw[mul_assoc] at k ⊢;omega) (native D j).2.1
  have u:=spare _ (T+W-2*j*W-2) (by omega) n a (by rw[b,eval_zero])
  omega
theorem least (ct:ChartNative47 D) (ix:ℕ):
  let W:=1048575+ix
  ∃T:ℕ,At D W T∧T≤ H D+4*ix+2∧(curve D W T).Prim:=by
  intro W
  obtain ⟨m,e,k⟩:=upper ct ix
  have ex:∃T,At D W T:=⟨m,e⟩
  have u:=Nat.find_spec ex
  refine ⟨_,u,(Nat.find_min' ex e).trans k,?_⟩
  by_contra x
  have q:=Nat.find_min' ex (decrease ct u (by unfold W;omega) x)
  have b:=u.large ct
  unfold W at b
  omega
end
section
variable {W T:ℕ}
theorem mirror_res (ct:ChartNative47 D) (s:At D W T)
  (w:1048575≤ W):
  let v:=curve D W T
  resultant v.f v.h 5 4≠0∧rootMultiplicity 0 (resultant v.f v.h 5 4)+
   (resultant47 D).natDegree+16*W+8 ≤9*T:=by
  intro v
  let d:=9*T-16*W-4
  have b:=s.large ct
  have y:(T+W-1)*4+T*5=d+W*(5*4):=by unfold d;omega
  obtain ⟨hc,fc⟩:=s.caps
  have cap:(resultant47 D).natDegree≤ d:=by
   have k:=B6401KerD2.natDegree_resultant_le_wdegBi W (T+W-1) T 5 4 (f D) (h D)
    ((tight_weight47 _ _ _).mp fc) ((tight_weight47 _ _ _).mp hc) ct.fc ct.hc.le
   unfold resultant47
   unfold d
   omega
  have eq:X^4*resultant v.f v.h 5 4=reflect d (resultant47 D):=by
   have g:=infinity_resultant (f D) (h D) W (T+W-1) T 5 4 d fc hc cap y
   have hd:(curve D W T).h.natDegree≤4:=by
    rw[mirror_h ct]
    exact (infinity_ordinate _ _ _).trans ct.hc.le
   have deg:(C (C (W:L))*X).natDegree+4≤5:=by
    have t:=natDegree_mul_le (p:=C (C (W:L))) (q:=X)
    rw[natDegree_C,natDegree_X] at t
    omega
   rw[←resultant_C_mul_left,mirror_f ct s,mul_comm (C (C _)*X),resultant_add_mul_left _ _ _ _ _ deg hd,
    mirror_h ct]
   exact g
  have n:X^4*resultant v.f v.h 5 4≠0:=by
   rw[eq,Ne,reflect_eq_zero_iff]
   exact ct.rn
  have t:=rootMultiplicity_mul (x:=0) n
  have p:rootMultiplicity 0 ((X:L[X])^4)=4:=by
   simpa only [reflect_one,natDegree_one,Nat.sub_zero] using
    reflection_order 1 4 (one_ne_zero:(1:L[X])≠0) (by simp)
  rw[eq,reflection_order _ _ ct.rn cap,p] at t
  unfold d resultant47 at *
  exact ⟨right_ne_zero_of_mul n,by omega⟩
end
end Mirror51
namespace Mirror51
end Mirror51
open Mirror51

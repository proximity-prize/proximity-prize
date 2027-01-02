import ProximityPrize.SubmissionLower.LegacyPart103
import ProximityPrize.SubmissionLower.LegacyPart135
import ArkLib.Data.CodingTheory.HiddenDerivative.NormalizedSubstitution
import ArkLib.Data.Polynomial.ResultantSpecialization
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.Linarith
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
/- The order-three pivot is shared by both interpolation problems. -/
/- PivotCount71 -/
namespace abk.asb
open Finset
def gap(W b c d:ℕ):ℕ:=
 let s:=W-(b+2*c+3*d)
 min (3*s) (min (s+b+c) ((6*s+3*b)/4))
def count(W m a b c d:ℕ):ℕ:=
 m-(a+min (3*a) (gap W b c d))
def aav(W m:ℕ):ℕ:=
 ∑d∈range (W+1), ∑c∈range (W+1), ∑b∈range (W+1),
  if b+2*c+3*d≤W then ∑a∈range m,count W m a b c d else 0
end abk.asb
noncomputable section
namespace abk.asb
open Finset
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
section
variable{m W a b c d i j h k s:ℕ}
variable{R:Type*} [CommRing R]
/- PivotUnit71 -/
section
structure Jet(R:Type*) where
 t:R
 u:R
 v:R
 w:R
 z:R
namespace Jet
variable(J:Jet R)
def raw(h a b c d:ℕ):R:=J.t^h*J.u^a*J.v^b*J.w^c*J.z^d
def L:=J.u-J.t*J.v
def M:=J.L+J.t^2*J.w
def N:=J.M-J.t^3*J.z
structure Hit(J:Jet R):Prop where
 first:J.t∣J.u
 next:J.t^2∣J.L
 arP:J.t^3∣J.M
 aum:J.t^4∣J.N
inductive aj0(l r e:ℕ):R→ Prop where
 | base (h a b c d:ℕ) (hl:l≤b+2*c+3*d) (hr:b+2*c+3*d≤r)
   (he:l=b+2*c+3*d→e≤c):aj0 l r e (J.raw h a b c d)
 | zero:aj0 l r e 0
 | add {x y:R}:aj0 l r e x→aj0 l r e y→aj0 l r e (x+y)
 | sub {x y:R}:aj0 l r e x→aj0 l r e y→aj0 l r e (x-y)
theorem auK(h a b c d k e f g l:ℕ):
  J.raw h a b c d*J.raw k e f g l=J.raw (h+k) (a+e) (b+f) (c+g) (d+l):=by
 simp only[raw,pow_add]
 ring
variable{J}{l r e l' r' e':ℕ}{x y:R}
theorem aj0.mul(hx:J.aj0 l r e x)(hy:J.aj0 l' r' e' y):
  J.aj0 (l+l') (r+r') (e+e') (x*y):=by
 induction hx with
 | zero=>rw[zero_mul];exact .zero
 | add _ _ hx hy=>rw[add_mul];exact .add hx hy
 | sub _ _ hx hy=>rw[sub_mul];exact .sub hx hy
 | base h a b c d h₁ h₂ h₃=>
  induction hy with
  | zero=>rw[mul_zero];exact .zero
  | add _ _ hx hy=>rw[mul_add];exact .add hx hy
  | sub _ _ hx hy=>rw[mul_sub];exact .sub hx hy
  | base k p q s u h₄ h₅ h₆=>
   rw[auK]
   exact .base _ _ _ _ _ (by omega) (by omega) (by omega)
theorem aj0.expand(hx:J.aj0 l r e x)(hr:r≤r')(he:e'≤e):
  J.aj0 l r' e' x:=by
 induction hx with
 | zero=>exact .zero
 | add _ _ hx hy=>exact .add hx hy
 | sub _ _ hx hy=>exact .sub hx hy
 | base h a b c d h₁ h₂ h₃=>
  exact .base _ _ _ _ _ h₁ (h₂.trans hr) (fun h=>he.trans (h₃ h))
def Cert(J:Jet R)(a b c s k:ℕ):Prop:=
 ∃x,J.t^(a+k)∣x∧J.aj0 (b+2*c) (b+2*c+s) (c+1) (x-J.raw 0 a b c 0)
theorem Cert.mul{p q v w f:ℕ}(hu:J.Cert a b c s k)(hv:J.Cert p q v w f):
  J.Cert (a+p) (b+q) (c+v) (s+w) (k+f):=by
 obtain⟨x,hd,hx⟩:=hu
 obtain⟨y,hg,hy⟩:=hv
 refine⟨x*y,?_,?_⟩
 · rw[show a+p+(k+f)=a+k+(p+f) by omega,pow_add]
   exact mul_dvd_mul hd hg
 have hr:J.aj0 (b+2*c) (b+2*c+s) c (J.raw 0 a b c 0):=
  .base _ _ _ _ _ (by omega) (by omega) (by omega)
 have hq:J.aj0 (q+2*v) (q+2*v+w) v y:=by
  have ht:J.aj0 (q+2*v) (q+2*v+w) v (J.raw 0 p q v 0):=
   .base _ _ _ _ _ (by omega) (by omega) (by omega)
  simpa only[sub_add_cancel] using (hy.expand le_rfl (Nat.le_succ _)).add ht
 have h₁:=hx.mul hq
 have h₂:=hr.mul hy
 rw[show c+1+v=c+(v+1) by omega] at h₁
 have h₃:=h₁.add h₂
 rw[sub_mul,mul_sub,sub_add_sub_cancel,auK] at h₃
 rw[show b+q+2*(c+v)=b+2*c+(q+2*v) by omega,
  show b+2*c+(q+2*v)+(s+w)=b+2*c+s+(q+2*v+w) by omega,add_assoc c v 1]
 exact h₃
theorem Cert.au4(hu:J.Cert a b c s k)(hs:s≤ i):J.Cert a b c i k:=by
 obtain⟨x,hd,hx⟩:=hu
 exact⟨x,hd,hx.expand (by omega) le_rfl⟩
end Jet
end
namespace Jet
section
variable{J:Jet R}
/- PivotSteps71 -/
section
theorem Hit.one(hp:J.Hit):J.Cert 1 0 0 1 1:=by
 refine⟨J.L,?_,?_⟩
 · exact hp.next
 rw[show(J.L)-J.raw 0 1 0 0 0 =
   0-J.raw 1 0 1 0 0 by
  unfold L raw
  ring]
 exact .sub (.zero) (.base 1 0 1 0 0 Dp Dp Dp)
theorem Hit.two(hp:J.Hit):J.Cert 1 0 0 2 2:=by
 refine⟨J.M,?_,?_⟩
 · exact hp.arP
 rw[show(J.M)-J.raw 0 1 0 0 0 =
   0-J.raw 1 0 1 0 0+J.raw 2 0 0 1 0 by
  unfold M L raw
  ring]
 exact .add (.sub (.zero) (.base 1 0 1 0 0 Dp Dp Dp)) (.base 2 0 0 1 0 Dp Dp Dp)
theorem Hit.three(hp:J.Hit):J.Cert 1 0 0 3 3:=by
 refine⟨J.N,?_,?_⟩
 · exact hp.aum
 rw[show(J.N)-J.raw 0 1 0 0 0 =
   0-J.raw 1 0 1 0 0+J.raw 2 0 0 1 0-J.raw 3 0 0 0 1 by
  unfold N M L raw
  ring]
 exact .sub (.add (.sub (.zero) (.base 1 0 1 0 0 Dp Dp Dp)) (.base 2 0 0 1 0 Dp Dp Dp)) (.base 3 0 0 0 1 Dp Dp Dp)
theorem Hit.cross(hp:J.Hit):J.Cert 1 1 0 1 2:=by
 refine⟨J.v*J.M+J.t*J.L*J.w,?_,?_⟩
 · exact dvd_add (dvd_mul_of_dvd_right hp.arP _) (dvd_mul_of_dvd_left (by rw[pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.next) _)
 rw[show(J.v*J.M+J.t*J.L*J.w)-J.raw 0 1 1 0 0 =
   0-J.raw 1 0 2 0 0+J.raw 1 1 0 1 0 by
  unfold M L raw
  ring]
 exact .add (.sub (.zero) (.base 1 0 2 0 0 Dp Dp Dp)) (.base 1 1 0 1 0 Dp Dp Dp)
theorem Hit.aTs(hp:J.Hit):J.Cert 1 1 0 2 3:=by
 refine⟨J.v*J.N-J.t^2*J.L*J.z,?_,?_⟩
 · exact dvd_sub (dvd_mul_of_dvd_right hp.aum _) (dvd_mul_of_dvd_left (by rw[show 1+3=2+2 by rfl,pow_add];exact mul_dvd_mul dvd_rfl hp.next) _)
 rw[show(J.v*J.N-J.t^2*J.L*J.z)-J.raw 0 1 1 0 0 =
   0-J.raw 1 0 2 0 0+J.raw 2 0 1 1 0-J.raw 2 1 0 0 1 by
  unfold N M L raw
  ring]
 exact .sub (.add (.sub (.zero) (.base 1 0 2 0 0 Dp Dp Dp)) (.base 2 0 1 1 0 Dp Dp Dp)) (.base 2 1 0 0 1 Dp Dp Dp)
theorem Hit.high(hp:J.Hit):J.Cert 1 0 1 2 3:=by
 refine⟨J.w*J.N+J.t*J.M*J.z,?_,?_⟩
 · exact dvd_add (dvd_mul_of_dvd_right hp.aum _) (dvd_mul_of_dvd_left (by rw[pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.arP) _)
 rw[show(J.w*J.N+J.t*J.M*J.z)-J.raw 0 1 0 1 0 =
   0-J.raw 1 0 1 1 0+J.raw 2 0 0 2 0+J.raw 1 1 0 0 1-J.raw 2 0 1 0 1 by
  unfold N M L raw
  ring]
 exact .sub (.add (.add (.sub (.zero) (.base 1 0 1 1 0 Dp Dp Dp)) (.base 2 0 0 2 0 Dp Dp Dp)) (.base 1 1 0 0 1 Dp Dp Dp)) (.base 2 0 1 0 1 Dp Dp Dp)
theorem Hit.cubic(hp:J.Hit):J.Cert 1 2 0 1 3:=by
 refine⟨J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v),?_,?_⟩
 · exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hp.aum _) (dvd_mul_of_dvd_right (by rw[show 1+3=2*2 by rfl,pow_mul];exact pow_dvd_pow_of_dvd hp.next 2) _)) (by rw[show 1+3=1+2+1 by rfl,pow_add,pow_add,pow_one];exact mul_dvd_mul (mul_dvd_mul (dvd_mul_right _ _) hp.next) (dvd_add hp.first (dvd_mul_right _ _)))
 rw[show(J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v))-J.raw 0 1 2 0 0 =
   0-J.raw 1 0 3 0 0-J.raw 0 2 0 1 0+J.raw 1 1 1 1 0+J.raw 1 1 1 1 0-J.raw 1 2 0 0 1 by
  unfold N M L raw
  ring]
 exact .sub (.add (.add (.sub (.sub (.zero) (.base 1 0 3 0 0 Dp Dp Dp)) (.base 0 2 0 1 0 Dp Dp Dp)) (.base 1 1 1 1 0 Dp Dp Dp)) (.base 1 1 1 1 0 Dp Dp Dp)) (.base 1 2 0 0 1 Dp Dp Dp)
end
/- PivotPack71 -/
section
theorem Hit.plain(hp:J.Hit)(a b c s:ℕ):J.Cert a b c s 0:=by
 refine⟨J.raw 0 a b c 0,?_,by rw[sub_self];exact .zero⟩
 simp only[raw,pow_zero,one_mul,mul_one,Nat.add_zero]
 exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hp.first _) _) _
theorem Cert.join{p q v w x y z i j:ℕ}
  (h₁:J.Cert 1 p q v w)(h₂:J.Cert a b c s k)
  (hb:b+p=x)(hc:c+q=y)(hs:s+v≤z)(hk:k+w=i)(ha:a+1=j):
  J.Cert j x y z i:=by
 subst x y i j
 exact(h₂.mul h₁).au4 hs
theorem Hit.pack(hp:J.Hit)(ha:k≤3*a)(hs:k≤3*s)
  (hb:k≤ s+b+c)(hc:4*k≤6*s+3*b):J.Cert a b c s k:=by
 induction a generalizing b c s k with
 | zero=>
  rw[show k=0 by omega]
  exact hp.plain _ _ _ _
 | succ a ih=>
  by_cases h:k<3
  · interval_cases k
    · exact hp.plain _ _ _ _
    · exact hp.one.join (hp.plain a b c 0) rfl rfl (by omega) rfl rfl
    · by_cases h₂:2≤ s
      · exact hp.two.join (hp.plain a b c 0) rfl rfl h₂ rfl rfl
      exact hp.cross.join (hp.plain a (b-1) c 0) (by omega) rfl (by omega) rfl rfl
  by_cases h₂:2≤b
  · exact hp.cubic.join (ih (b:=b-2) (c:=c) (k:=k-3) (s:=s-1)
     (by omega) (by omega) (by omega) (by omega))
     (by omega) rfl (by omega) (by omega) rfl
  by_cases h₁:1≤c
  · exact hp.high.join (ih (b:=b) (c:=c-1) (k:=k-3) (s:=s-2)
     (by omega) (by omega) (by omega) (by omega))
     rfl (by omega) (by omega) (by omega) rfl
  by_cases h₀:1≤b
  · exact hp.aTs.join (ih (b:=b-1) (c:=c) (k:=k-3) (s:=s-2)
     (by omega) (by omega) (by omega) (by omega))
     (by omega) rfl (by omega) (by omega) rfl
  exact hp.three.join (ih (b:=b) (c:=c) (k:=k-3) (s:=s-3)
   (by omega) (by omega) (by omega) (by omega))
   rfl rfl (by omega) (by omega) rfl
end
end
/- PivotExchange71 -/
section
variable{J:Jet R}{F:Type*} [Field F][Algebra F R]
variable(S:Submodule F R)
theorem aj0.mem{l r e:ℕ}{x:R}(hx:J.aj0 l r e x)
  (hs:∀h a b c d,l≤b+2*c+3*d→ b+2*c+3*d≤r →
   (l=b+2*c+3*d→e≤c)→J.raw h a b c d∈S):x∈S:=by
 induction hx with
 | zero=>exact S.zero_mem
 | add _ _ hx hy=>exact S.add_mem hx hy
 | sub _ _ hx hy=>exact S.sub_mem hx hy
 | base h a b c d h₁ h₂ h₃=>exact hs h a b c d h₁ h₂ h₃
theorem Hit.exchange(hp:J.Hit)(hw:b+2*c+3*d≤W)
  (hh:count W m a b c d≤h)
  (hz:∀r,J.t^m∣r→ r∈S)
  (hs:∀h' a' b' c' d',b+2*c+3*d≤b'+2*c'+3*d'→ b'+2*c'+3*d'≤W →
   (b+2*c+3*d=b'+2*c'+3*d'→c<c')→J.raw h' a' b' c' d'∈S):
  J.raw h a b c d∈S:=by
 let k:=min (3*a) (gap W b c d)
 let s:=W-(b+2*c+3*d)
 have hk:k≤3*a∧k≤3*s∧k≤ s+b+c∧4*k≤6*s+3*b:=by
  simp only[k,gap,s]
  omega
 obtain⟨x,hx,he⟩:=hp.pack hk.1 hk.2.1 hk.2.2.1 hk.2.2.2
 have ht:J.aj0 (3*d) (3*d) 0 (J.raw h 0 0 0 d):=
  .base _ _ _ _ _ (by omega) (by omega) (by omega)
 have hm:=he.mul ht
 rw[sub_mul,auK,zero_add,zero_add] at hm
 have hd:x*J.raw h 0 0 0 d∈S:=by
  apply hz
  have hu:m≤a+k+h:=by
   unfold count at hh
   unfold k
   omega
  refine(pow_dvd_pow _ hu).trans ?_
  rw[pow_add,raw]
  exact mul_dvd_mul hx (by simp)
 have hn:=hm.mem S (fun _ _ _ _ _ h₁ h₂ h₃=>hs _ _ _ _ _ h₁ (by unfold s at h₂;omega) h₃)
 simpa only[sub_sub_cancel,Nat.add_zero] using S.sub_mem hd hn
theorem Hit.reduce(hp:J.Hit)
  (hz:∀r,J.t^m∣r→ r∈S)
  (hs:∀h a b c d,b+2*c+3*d≤W→h<count W m a b c d→J.raw h a b c d∈S)
  (hw:b+2*c+3*d≤W):J.raw h a b c d∈S:=by
 suffices ∀i j h a b c d,b+2*c+3*d≤W→ W-(b+2*c+3*d)< i→ W-c<j →
   J.raw h a b c d∈S from this (W+1) (W+1) _ _ _ _ _ hw (by omega) (by omega)
 intro i
 induction i with
 | zero=>intros;omega
 | succ i ih=>
  intro j
  induction j with
  | zero=>intros;omega
  | succ j jh=>
   intro h a b c d h₁ h₂ h₃
   by_cases hh:h<count W m a b c d
   · exact hs _ _ _ _ _ h₁ hh
   apply hp.exchange S h₁ (le_of_not_gt hh) hz
   intro h' a' b' c' d' h₄ h₅ h₆
   by_cases h₇:b+2*c+3*d=b'+2*c'+3*d'
   · exact jh _ _ _ _ _ h₅ (by omega) (by omega)
   exact ih (W+1) _ _ _ _ _ h₅ (by omega) (by omega)
end
end Jet
section
open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
variable{F:Type*} [Field F]
/- PivotPull71 -/
section
def shift(e:kYh 3):kYh 3:=
 e+Finsupp.single (localT 3) (3*e (localE 3))
theorem j4I:Function.Injective shift:=by
 intro e f he
 have ha:=congrArg (fun a:kYh 3=>a (localE 3)) he
 simp[shift,localE,localT,localAux] at ha
 unfold shift at he
 rw[show e (localE 3)=f (localE 3) from ha] at he
 exact add_right_cancel he
theorem veX(e:kYh 3)(x:F):
  normalizeError 3 (monomial e x)=monomial (shift e) x:=by
 conv_rhs=>rw[shift,show x=x*1 by simp,←monomial_mul_monomial,←X_pow_eq_monomial]
 rw[monomial_eq,e.prod_fintype _ (fun _=>pow_zero _)]
 simp only[Fintype.prod_option,map_mul,algHom_C,map_pow,map_prod]
 change C x*(normalizeError 3 (MvPolynomial.X (localT 3))^e (localT 3) *
  (normalizeError 3 (MvPolynomial.X (localE 3))^e (localE 3) *
   ∏j:Fin 3,normalizeError 3 (MvPolynomial.X (localY j))^e (localY j))) =
  C x*(MvPolynomial.X (localT 3)^e (localT 3)*(MvPolynomial.X (localE 3)^e (localE 3) *
   ∏j:Fin 3,MvPolynomial.X (localY j)^e (localY j)))*MvPolynomial.X (localT 3)^(3*e (localE 3))
 simp only[normalizeError_T,normalizeError_E,normalizeError_Y,mul_pow,pow_mul]
 ring
def pull(F:Type*)[Field F](m:ℕ):
  LocalPolynomial F 3 →ₗ[F] (LowContactIndex 3 m→F):=
 LinearMap.pi fun e=>lcoeff F (shift e.val)
theorem veV(Q:LocalPolynomial F 3)(m:ℕ):
  pull F m (normalizeError 3 Q)=lowContactCoefficients m Q:=by
 classical
 rw[as_sum Q,map_sum,map_sum,map_sum]
 refine sum_congr rfl fun e _=> ?_
 rw[veX]
 ext i
 change (monomial (shift e) (Q.coeff e)).coeff (shift i.val)=(monomial e (Q.coeff e)).coeff i.val
 simp only[coeff_monomial,j4I.eq_iff]
theorem kfD(x y:F)(P:DifferentialPolynomial F 3)(m:ℕ):
  pull F m (normalizedLocalSubstitution 3 x y P)=localConstraintCoordinatesAt m x y P:=by
 rw[normalizedLocalSubstitution_eq_normalize_comp_unscaled,AlgHom.comp_apply,veV]
 rfl
theorem veU{P:LocalPolynomial F 3}(h:MvPolynomial.X (localT 3)^m∣P):
  pull F m P=0:=by
 obtain⟨Q,rfl⟩:=h
 ext i
 change (MvPolynomial.X (localT 3)^m*Q).coeff (shift i.val)=0
 rw[MvPolynomial.X_pow_eq_monomial,coeff_monomial_mul',ite_eq_right]
 intro he
 have hz:=Finsupp.single_le_iff.mp he
 have ht:=i.property
 rw[localContactOrder_eq] at ht
 simp[shift] at hz
 omega
end
/- PivotHit71 -/
section
def aMV(F:Type*)[Field F]:Jet (LocalPolynomial F 3):=
 ⟨MvPolynomial.X (localT 3),localCorrection 3+MvPolynomial.X (localT 3)^4*MvPolynomial.X (localE 3),
  MvPolynomial.X (localY (0:Fin 3)),MvPolynomial.X (localY (1:Fin 3)),MvPolynomial.X (localY (2:Fin 3))⟩
theorem veT(F:Type*)[Field F]:(aMV F).Hit:=by
 have hu:(aMV F).u=(aMV F).t*(aMV F).v-(aMV F).t^2*(aMV F).w +
   (aMV F).t^3*(aMV F).z+(aMV F).t^4*MvPolynomial.X (localE 3):=by
  simp[aMV,localCorrection,Fin.sum_univ_succ]
  ring
 constructor
 · refine⟨(aMV F).v-(aMV F).t*(aMV F).w+(aMV F).t^2*(aMV F).z+
    (aMV F).t^3*MvPolynomial.X (localE 3),?_⟩
   rw[hu];ring
 · refine⟨-(aMV F).w+(aMV F).t*(aMV F).z+(aMV F).t^2*MvPolynomial.X (localE 3),?_⟩
   rw[Jet.L,hu];ring
 · refine⟨(aMV F).z+(aMV F).t*MvPolynomial.X (localE 3),?_⟩
   rw[Jet.M,Jet.L,hu];ring
 · refine⟨MvPolynomial.X (localE 3),?_⟩
   rw[Jet.N,Jet.M,Jet.L,hu];ring
theorem aFq(e:kYg 3):fullDerivativeJetWeight e =
  e (some 1)+2*e (some 2)+3*e (some 3):=by
 rw[←k0G]
 simp[wt,kZk,Fin.sum_univ_succ]
 omega
theorem normalized(e:kYg 3)(c:F):
  normalizedLocalSubstitution 3 0 0 (monomial e c) =
   c•(aMV F).raw (e none) (e (some 0)) (e (some 1)) (e (some 2)) (e (some 3)):=by
 rw[monomial_eq,e.prod_fintype _ (fun _=>pow_zero _)]
 simp only[Fintype.prod_option,Fin.prod_univ_succ,
  map_mul,algHom_C,map_pow,normalizedLocalSubstitution_X,normalizedLocalSubstitution_Y_zero,
  map_zero,zero_add,normalizedLocalSubstitution_Y_succ,Algebra.smul_def,algebraMap_eq,Jet.raw]
 simp[aMV,mul_assoc]
end
end
/- PivotRows71 -/
section
open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative Module
open scoped Classical
variable{F:Type*} [Field F]
abbrev Row:=Σ _d:ℕ,Σ _c:ℕ,Σ _b:ℕ,Σ _a:ℕ,ℕ
def keys(W m:ℕ):Finset Row:=
 (range (W+1)).sigma fun d=>(range (W+1)).sigma fun c=>
  (range (W+1)).sigma fun b=>if b+2*c+3*d≤W then
   (range m).sigma fun a=>range (count W m a b c d) else ∅
theorem key(hw:b+2*c+3*d≤W)(hh:h<count W m a b c d):
  (⟨d,c,b,a,h⟩:Row)∈keys W m:=by
 simp only[keys,mem_sigma,mem_range,ite_eq_left hw]
 unfold count at *
 omega
def veW(F:Type*)[Field F](m:ℕ)(i:Row):LowContactIndex 3 m→F:=
 pull F m ((aMV F).raw i.2.2.2.2 i.2.2.2.1 i.2.2.1 i.2.1 i.1)
def hull(F:Type*)[Field F](W m:ℕ):=
 Submodule.span F (Set.range (fun i: ↥(keys W m)=>veW F m i.val))
instance (F:Type*) [Field F] (W m:ℕ):Module.Finite F (hull F W m):=
 Module.Finite.span_of_finite F (Set.finite_range _)
theorem aL8(hw:b+2*c+3*d≤W):
  pull F m ((aMV F).raw h a b c d)∈hull F W m:=by
 let S:=(hull F W m).comap (pull F m)
 change (aMV F).raw h a b c d∈S
 refine(veT F).reduce (m:=m) S ?_ ?_ hw
 · intro r hr
   change pull F m r∈hull F W m
   rw[veU hr]
   exact Submodule.zero_mem _
 intro h a b c d hw hh
 exact Submodule.subset_span (s:=Set.range (fun i: ↥(keys W m)=>veW F m i.val))
  ⟨⟨_,key hw hh⟩,rfl⟩
end
end
/- PivotRank71 -/
section
variable{m B W a b c d i j h k s:ℕ}
variable{R:Type*} [CommRing R]
open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative Module
variable{F:Type*} [Field F]{ι κ:Type*} [Fintype κ]
theorem at_zero(Q:DifferentialPolynomial F 3)
  (hw:∀u∈Q.support,fullDerivativeJetWeight u≤W):
  localConstraintCoordinatesAt m 0 0 Q∈hull F W m:=by
 rw[←kfD,as_sum Q,map_sum,map_sum]
 apply Submodule.sum_mem
 intro e he
 rw[normalized,map_smul]
 apply Submodule.smul_mem
 apply aL8
 rw[←aFq]
 exact hw _ he
theorem translate(x y:F)(Q:DifferentialPolynomial F 3):
  localConstraintCoordinatesAt m x y Q =
   localConstraintCoordinatesAt m 0 0 (globalPointTranslation x y Q):=by
 have hc (a b:F) (P:DifferentialPolynomial F 3):
   localConstraintCoordinatesAt m a b P =
   lowContactCoefficients m (localConstraintAt m a b P):=by
  ext r
  change (unscaledLocalSubstitution 3 a b P).coeff r.val =
   (projectLowContact m (unscaledLocalSubstitution 3 a b P)).coeff r.val
  simp[coeff_projectLowContact,r.property]
 rw[hc,localConstraintAt_eq_zero_globalPointTranslation,hc]
open Filtration
variable{x:ι ↪ F}{y:ι→F}{a:F}{g D:ℕ}
end
end abk.asb
end

import ProximityPrize.SubmissionLower.LegacyPart104
import ProximityPrize.SubmissionLower.LegacyPart135
import ArkLib.Data.CodingTheory.HiddenDerivative.NormalizedSubstitution
import ArkLib.Data.Polynomial.ResultantSpecialization
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
/- The order-three pivot is shared by both interpolation problems. -/
set_option linter.unusedSectionVars false
/- PivotCount71 -/
section
set_option autoImplicit false
section
namespace Koala73.Pivot7101
open Finset
def gap(W b c d:ℕ):ℕ:=
 let s:=W-(b+2*c+3*d)
 min (3*s) (min (s+b+c) ((6*s+3*b)/4))
def count(W m a b c d:ℕ):ℕ:=
 m-(a+min (3*a) (gap W b c d))
def bill(W m:ℕ):ℕ:=
 ∑d∈range (W+1), ∑c∈range (W+1), ∑b∈range (W+1),
  if b+2*c+3*d≤W then ∑a∈range m,count W m a b c d else 0
end Koala73.Pivot7101
end
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot7101
open Finset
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
 third:J.t^3∣J.M
 fourth:J.t^4∣J.N
inductive Window(l r e:ℕ):R→ Prop where
 | base (h a b c d:ℕ) (hl:l≤b+2*c+3*d) (hr:b+2*c+3*d≤r)
   (he:l=b+2*c+3*d→e≤c):Window l r e (J.raw h a b c d)
 | zero:Window l r e 0
 | add {x y:R}:Window l r e x→ Window l r e y→ Window l r e (x+y)
 | sub {x y:R}:Window l r e x→ Window l r e y→ Window l r e (x-y)
theorem raw_mul(h a b c d k e f g l:ℕ):
  J.raw h a b c d*J.raw k e f g l=J.raw (h+k) (a+e) (b+f) (c+g) (d+l):=by
 simp only[raw,pow_add]
 ring
variable{J}{l r e l' r' e':ℕ}{x y:R}
theorem Window.mul(hx:J.Window l r e x)(hy:J.Window l' r' e' y):
  J.Window (l+l') (r+r') (e+e') (x*y):=by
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
   rw[raw_mul]
   exact .base _ _ _ _ _ (by omega) (by omega) (by omega)
theorem Window.expand(hx:J.Window l r e x)(hr:r≤r')(he:e'≤e):
  J.Window l r' e' x:=by
 induction hx with
 | zero=>exact .zero
 | add _ _ hx hy=>exact .add hx hy
 | sub _ _ hx hy=>exact .sub hx hy
 | base h a b c d h₁ h₂ h₃=>
  exact .base _ _ _ _ _ h₁ (h₂.trans hr) (fun h=>he.trans (h₃ h))
def Cert(J:Jet R)(a b c s k:ℕ):Prop:=
 ∃x,J.t^(a+k)∣x∧J.Window (b+2*c) (b+2*c+s) (c+1) (x-J.raw 0 a b c 0)
theorem Cert.mul{p q v w f:ℕ}(hu:J.Cert a b c s k)(hv:J.Cert p q v w f):
  J.Cert (a+p) (b+q) (c+v) (s+w) (k+f):=by
 obtain⟨x,hd,hx⟩:=hu
 obtain⟨y,hg,hy⟩:=hv
 refine⟨x*y,?_,?_⟩
 · rw[show a+p+(k+f)=a+k+(p+f) by omega,pow_add]
   exact mul_dvd_mul hd hg
 have hr:J.Window (b+2*c) (b+2*c+s) c (J.raw 0 a b c 0):=
  .base _ _ _ _ _ (by omega) (by omega) (by omega)
 have hq:J.Window (q+2*v) (q+2*v+w) v y:=by
  have ht:J.Window (q+2*v) (q+2*v+w) v (J.raw 0 p q v 0):=
   .base _ _ _ _ _ (by omega) (by omega) (by omega)
  simpa only[sub_add_cancel] using (hy.expand le_rfl (Nat.le_succ _)).add ht
 have h₁:=hx.mul hq
 have h₂:=hr.mul hy
 rw[show c+1+v=c+(v+1) by omega] at h₁
 have h₃:=h₁.add h₂
 rw[sub_mul,mul_sub,sub_add_sub_cancel,raw_mul] at h₃
 rw[show b+q+2*(c+v)=b+2*c+(q+2*v) by omega,
  show b+2*c+(q+2*v)+(s+w)=b+2*c+s+(q+2*v+w) by omega,add_assoc c v 1]
 exact h₃
theorem Cert.spare(hu:J.Cert a b c s k)(hs:s≤ i):J.Cert a b c i k:=by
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
 · exact hp.third
 rw[show(J.M)-J.raw 0 1 0 0 0 =
   0-J.raw 1 0 1 0 0+J.raw 2 0 0 1 0 by
  unfold M L raw
  ring]
 exact .add (.sub (.zero) (.base 1 0 1 0 0 Dp Dp Dp)) (.base 2 0 0 1 0 Dp Dp Dp)
theorem Hit.three(hp:J.Hit):J.Cert 1 0 0 3 3:=by
 refine⟨J.N,?_,?_⟩
 · exact hp.fourth
 rw[show(J.N)-J.raw 0 1 0 0 0 =
   0-J.raw 1 0 1 0 0+J.raw 2 0 0 1 0-J.raw 3 0 0 0 1 by
  unfold N M L raw
  ring]
 exact .sub (.add (.sub (.zero) (.base 1 0 1 0 0 Dp Dp Dp)) (.base 2 0 0 1 0 Dp Dp Dp)) (.base 3 0 0 0 1 Dp Dp Dp)
theorem Hit.cross(hp:J.Hit):J.Cert 1 1 0 1 2:=by
 refine⟨J.v*J.M+J.t*J.L*J.w,?_,?_⟩
 · exact dvd_add (dvd_mul_of_dvd_right hp.third _) (dvd_mul_of_dvd_left (by rw[pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.next) _)
 rw[show(J.v*J.M+J.t*J.L*J.w)-J.raw 0 1 1 0 0 =
   0-J.raw 1 0 2 0 0+J.raw 1 1 0 1 0 by
  unfold M L raw
  ring]
 exact .add (.sub (.zero) (.base 1 0 2 0 0 Dp Dp Dp)) (.base 1 1 0 1 0 Dp Dp Dp)
theorem Hit.tall(hp:J.Hit):J.Cert 1 1 0 2 3:=by
 refine⟨J.v*J.N-J.t^2*J.L*J.z,?_,?_⟩
 · exact dvd_sub (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_left (by rw[show 1+3=2+2 by rfl,pow_add];exact mul_dvd_mul dvd_rfl hp.next) _)
 rw[show(J.v*J.N-J.t^2*J.L*J.z)-J.raw 0 1 1 0 0 =
   0-J.raw 1 0 2 0 0+J.raw 2 0 1 1 0-J.raw 2 1 0 0 1 by
  unfold N M L raw
  ring]
 exact .sub (.add (.sub (.zero) (.base 1 0 2 0 0 Dp Dp Dp)) (.base 2 0 1 1 0 Dp Dp Dp)) (.base 2 1 0 0 1 Dp Dp Dp)
theorem Hit.high(hp:J.Hit):J.Cert 1 0 1 2 3:=by
 refine⟨J.w*J.N+J.t*J.M*J.z,?_,?_⟩
 · exact dvd_add (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_left (by rw[pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.third) _)
 rw[show(J.w*J.N+J.t*J.M*J.z)-J.raw 0 1 0 1 0 =
   0-J.raw 1 0 1 1 0+J.raw 2 0 0 2 0+J.raw 1 1 0 0 1-J.raw 2 0 1 0 1 by
  unfold N M L raw
  ring]
 exact .sub (.add (.add (.sub (.zero) (.base 1 0 1 1 0 Dp Dp Dp)) (.base 2 0 0 2 0 Dp Dp Dp)) (.base 1 1 0 0 1 Dp Dp Dp)) (.base 2 0 1 0 1 Dp Dp Dp)
theorem Hit.cubic(hp:J.Hit):J.Cert 1 2 0 1 3:=by
 refine⟨J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v),?_,?_⟩
 · exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_right (by rw[show 1+3=2*2 by rfl,pow_mul];exact pow_dvd_pow_of_dvd hp.next 2) _)) (by rw[show 1+3=1+2+1 by rfl,pow_add,pow_add,pow_one];exact mul_dvd_mul (mul_dvd_mul (dvd_mul_right _ _) hp.next) (dvd_add hp.first (dvd_mul_right _ _)))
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
 exact(h₂.mul h₁).spare hs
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
  · exact hp.tall.join (ih (b:=b-1) (c:=c) (k:=k-3) (s:=s-2)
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
theorem Window.mem{l r e:ℕ}{x:R}(hx:J.Window l r e x)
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
 have ht:J.Window (3*d) (3*d) 0 (J.raw h 0 0 0 d):=
  .base _ _ _ _ _ (by omega) (by omega) (by omega)
 have hm:=he.mul ht
 rw[sub_mul,raw_mul,zero_add,zero_add] at hm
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
def shift(e:OutExp 3):OutExp 3:=
 e+Finsupp.single (localT 3) (3*e (localE 3))
theorem shift_inj:Function.Injective shift:=by
 intro e f he
 have ha:=congrArg (fun a:OutExp 3=>a (localE 3)) he
 simp[shift,localE,localT,localAux] at ha
 unfold shift at he
 rw[show e (localE 3)=f (localE 3) from ha] at he
 exact add_right_cancel he
theorem shift_monomial(e:OutExp 3)(x:F):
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
theorem pull_normalize(Q:LocalPolynomial F 3)(m:ℕ):
  pull F m (normalizeError 3 Q)=lowContactCoefficients m Q:=by
 classical
 rw[as_sum Q,map_sum,map_sum,map_sum]
 refine sum_congr rfl fun e _=> ?_
 rw[shift_monomial]
 ext i
 change (monomial (shift e) (Q.coeff e)).coeff (shift i.val)=(monomial e (Q.coeff e)).coeff i.val
 simp only[coeff_monomial,shift_inj.eq_iff]
theorem pull_eq(x y:F)(P:DifferentialPolynomial F 3)(m:ℕ):
  pull F m (normalizedLocalSubstitution 3 x y P)=localConstraintCoordinatesAt m x y P:=by
 rw[normalizedLocalSubstitution_eq_normalize_comp_unscaled,AlgHom.comp_apply,pull_normalize]
 rfl
theorem pull_kill{P:LocalPolynomial F 3}(h:MvPolynomial.X (localT 3)^m∣P):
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
def here(F:Type*)[Field F]:Jet (LocalPolynomial F 3):=
 ⟨MvPolynomial.X (localT 3),localCorrection 3+MvPolynomial.X (localT 3)^4*MvPolynomial.X (localE 3),
  MvPolynomial.X (localY (0:Fin 3)),MvPolynomial.X (localY (1:Fin 3)),MvPolynomial.X (localY (2:Fin 3))⟩
theorem here_hit(F:Type*)[Field F]:(here F).Hit:=by
 have hu:(here F).u=(here F).t*(here F).v-(here F).t^2*(here F).w +
   (here F).t^3*(here F).z+(here F).t^4*MvPolynomial.X (localE 3):=by
  simp[here,localCorrection,Fin.sum_univ_succ]
  ring
 constructor
 · refine⟨(here F).v-(here F).t*(here F).w+(here F).t^2*(here F).z+
    (here F).t^3*MvPolynomial.X (localE 3),?_⟩
   rw[hu];ring
 · refine⟨-(here F).w+(here F).t*(here F).z+(here F).t^2*MvPolynomial.X (localE 3),?_⟩
   rw[Jet.L,hu];ring
 · refine⟨(here F).z+(here F).t*MvPolynomial.X (localE 3),?_⟩
   rw[Jet.M,Jet.L,hu];ring
 · refine⟨MvPolynomial.X (localE 3),?_⟩
   rw[Jet.N,Jet.M,Jet.L,hu];ring
theorem weight_eq(e:InExp 3):fullDerivativeJetWeight e =
  e (some 1)+2*e (some 2)+3*e (some 3):=by
 rw[←weight_in]
 simp[wt,inJet,Fin.sum_univ_succ]
 omega
theorem normalized(e:InExp 3)(c:F):
  normalizedLocalSubstitution 3 0 0 (monomial e c) =
   c•(here F).raw (e none) (e (some 0)) (e (some 1)) (e (some 2)) (e (some 3)):=by
 rw[monomial_eq,e.prod_fintype _ (fun _=>pow_zero _)]
 simp only[Fintype.prod_option,Fin.prod_univ_succ,
  map_mul,algHom_C,map_pow,normalizedLocalSubstitution_X,normalizedLocalSubstitution_Y_zero,
  map_zero,zero_add,normalizedLocalSubstitution_Y_succ,Algebra.smul_def,algebraMap_eq,Jet.raw]
 simp[here,mul_assoc]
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
def rowValue(F:Type*)[Field F](m:ℕ)(i:Row):LowContactIndex 3 m→F:=
 pull F m ((here F).raw i.2.2.2.2 i.2.2.2.1 i.2.2.1 i.2.1 i.1)
def hull(F:Type*)[Field F](W m:ℕ):=
 Submodule.span F (Set.range (fun i: ↥(keys W m)=>rowValue F m i.val))
instance (F:Type*) [Field F] (W m:ℕ):Module.Finite F (hull F W m):=
 Module.Finite.span_of_finite F (Set.finite_range _)
theorem reach(hw:b+2*c+3*d≤W):
  pull F m ((here F).raw h a b c d)∈hull F W m:=by
 let S:=(hull F W m).comap (pull F m)
 change (here F).raw h a b c d∈S
 refine(here_hit F).reduce (m:=m) S ?_ ?_ hw
 · intro r hr
   change pull F m r∈hull F W m
   rw[pull_kill hr]
   exact Submodule.zero_mem _
 intro h a b c d hw hh
 exact Submodule.subset_span (s:=Set.range (fun i: ↥(keys W m)=>rowValue F m i.val))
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
 rw[←pull_eq,as_sum Q,map_sum,map_sum]
 apply Submodule.sum_mem
 intro e he
 rw[normalized,map_smul]
 apply Submodule.smul_mem
 apply reach
 rw[←weight_eq]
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
end Koala73.Pivot7101
end
end
end
end
section
set_option Elab.async false
set_option linter.all false
/- GoalPacket7101 -/
section GateDefinitions
namespace GoalPacket7101
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def ExcludeAt(budget lower upper:ℕ):Prop:=
 ∀{r:I→K} {g:Decoders} {t:Finset K} {B V:Polynomial K}
  {F:Decoders}{a:ℕ}{w:K},
  Chord r g t B V F a w →
  budget=t.card →
  (∀z∈t,178305≤(marks r (g z)).card) →
  a+lower≤B.natDegree →
  B.natDegree≤a+upper→False

abbrev Exclude(lower upper:ℕ):=ExcludeAt 245700000000000000 lower upper

def Low:Prop:=ExcludeAt 245700000000000000 1 969
def High:Prop:=ExcludeAt 250220000000000000 970 5464
end GoalPacket7101
end GateDefinitions
end
section
-- ArcOrigin
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterFamily71 -/
section
/-! Scalar families and their true and designated miss sets. -/

set_option maxHeartbeats 800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open Finset Polynomial ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open Koala73.Slices.Orbit
open scoped Classical

structure Family where
 r:I→K
 g:Decoders
 labels:Finset K
 many:1<labels.card
 mass:∀z∈labels,178305≤(marks r (g z)).card
 degree:∀{z},z∈labels→(g z).natDegree≤132162
 inj:Set.InjOn g (labels:Set K)

namespace Family
variable(f:Family){z y:K}{i:I}

theorem distinct(hz:z∈f.labels)(hy:y∈f.labels)(hne:z≠y):
  f.g z≠f.g y:=fun h=>hne (f.inj hz hy h)

def hits(z:K):=marks f.r (f.g z)
def misses(z:K):=(f.hits z)ᶜ

theorem mem_hits:i∈f.hits z↔eval (P1.node i) (f.g z)=f.r i:=by
 simp only[hits,marks,mem_filter,mem_univ,true_and]

theorem mem_misses:i∈f.misses z↔eval (P1.node i) (f.g z)≠f.r i:=by
 rw[misses,mem_compl,mem_hits]

theorem size_misses(hz:z∈f.labels):(f.misses z).card≤83839:=by
 have hh:178305≤(f.hits z).card:=f.mass z hz
 rw[misses,card_compl,IRSProfile.card_index]
 omega

theorem choose_hits(hz:z∈f.labels):
  ∃s⊆f.hits z,s.card=178305:=
 exists_subset_card_eq (f.mass z hz)

theorem pair_hits_bound{d:ℕ}(hdeg:∀{z},z∈f.labels→(f.g z).natDegree≤d)
  (hz:z∈f.labels)(hy:y∈f.labels)(hne:z≠y):
  (f.hits z ∩ f.hits y).card≤d:=by
 have h:(f.hits z ∩ f.hits y).card≤(f.g z-f.g y).natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
   (sub_ne_zero.mpr (f.distinct hz hy hne)) P1.node.injective.injOn
  intro i hi
  rw[eval_sub,f.mem_hits.mp (mem_inter.mp hi).1,
   f.mem_hits.mp (mem_inter.mp hi).2,sub_self]
 exact h.trans ((natDegree_sub_le ..).trans (max_le (hdeg hz) (hdeg hy)))

theorem pair_hits(hz:z∈f.labels)(hy:y∈f.labels)(hne:z≠y):
  (f.hits z ∩ f.hits y).card≤132162:=
 f.pair_hits_bound f.degree hz hy hne



theorem pair:∃z∈f.labels, ∃y∈f.labels,z≠y:=by
 exact Finset.one_lt_card.mp f.many

end Family

section SiteProduct

variable{E J:Type} [Field E](x:J→E)(s:Finset J)

def locator:Polynomial E:= ∏i∈s,(Polynomial.X-C (x i))

theorem locator_monic:(locator x s).Monic:=
 monic_prod_of_monic _ _ (fun _ _=>monic_X_sub_C _)

theorem locator_ne:locator x s≠0:=(locator_monic x s).ne_zero

theorem locator_degree:(locator x s).natDegree=s.card:=by
 unfold locator
 rw[natDegree_prod_of_monic _ _ (fun i _=>monic_X_sub_C _)]
 simp

theorem locator_eval(hx:Function.Injective x)(i:J):
  eval (x i) (locator x s)=0↔i∈s:=by
 simp[locator,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero,hx.eq_iff]

theorem locator_dvd(hx:Function.Injective x){P:Polynomial E}:
  locator x s∣P↔ ∀i∈s,eval (x i) P=0:=by
 constructor
 · rintro ⟨F,rfl⟩ i hi
   rw[eval_mul,(locator_eval x s hx i).mpr hi,zero_mul]
 intro h
 apply Finset.prod_dvd_of_coprime
 · intro i _ j _ hij
   exact pairwise_coprime_X_sub_C hx hij
 intro i hi
 exact dvd_iff_isRoot.mpr (h i hi)

end SiteProduct

namespace Family

variable(f:Family){z:K}

def missLoc(z:K):Polynomial K:=locator P1.node (f.misses z)

theorem miss_ne(z:K):f.missLoc z≠0:=locator_ne _ _

theorem miss_eval(z:K)(i:I):
  eval (P1.node i) (f.missLoc z)=0↔i∈f.misses z:=
 locator_eval P1.node _ P1.node.injective i

theorem miss_degree(hz:z∈f.labels):(f.missLoc z).natDegree≤83839:=by
 rw[missLoc,locator_degree]
 exact f.size_misses hz

theorem interpolate(z:K)(i:I):
  eval (P1.node i) (f.g z*f.missLoc z)=f.r i*eval (P1.node i) (f.missLoc z):=by
 rw[eval_mul]
 by_cases h:i∈f.misses z
 · rw[(f.miss_eval z i).mpr h,mul_zero,mul_zero]
 · rw[not_not.mp (mt f.mem_misses.mpr h)]

end Family

end Aster71
end
end

/- AsterBasis71 -/
section
/-! Shifted order bases for the interpolation module.  Adjoin sites one at a
time, increasing the weighted degree of a cheapest nonzero discrepancy. -/

set_option maxHeartbeats 1000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open Finset Polynomial
open scoped Classical

variable{E J:Type} [Field E]{D a b n:ℕ}
variable{P Q R S:Polynomial E}

/-- The two component weights are zero and D. -/
structure Fit(D n:ℕ) (P Q:Polynomial E):Prop where
 num:P.natDegree≤n
 den:Q=0∨Q.natDegree+D≤n

namespace Fit

theorem mono(h:Fit D a P Q)(hab:a≤b):Fit D b P Q:=
 ⟨h.num.trans hab,h.den.imp_right (fun x=>x.trans hab)⟩

theorem neg(h:Fit D a P Q):Fit D a (-P) (-Q):=by
 exact⟨by simpa using h.num,by simpa using h.den⟩

theorem lower(h:Fit D a P Q)(hne:Q≠0):D≤a:=
 le_trans (Nat.le_add_left _ _) (h.den.resolve_left hne)

theorem scale(h:Fit D a P Q)(c:E):Fit D a (C c*P) (C c*Q):=by
 refine⟨(natDegree_C_mul_le ..).trans h.num, ?_⟩
 rcases h.den with hq|hq
 · exact Or.inl (by rw[hq,mul_zero])
 exact Or.inr (le_trans (Nat.add_le_add_right (natDegree_C_mul_le ..) _) hq)

theorem sub(h:Fit D a P Q)(g:Fit D a R S):Fit D a (P-R) (Q-S):=by
 refine⟨(natDegree_sub_le ..).trans (max_le h.num g.num), ?_⟩
 rcases h.den with hq|hq
 · rw[hq,zero_sub,natDegree_neg,neg_eq_zero]
   exact g.den
 rcases g.den with hs|hs
 · rw[hs,sub_zero]
   exact .inr hq
 right
 have h':=natDegree_sub_le Q S
 omega

theorem mul(h:Fit D a P Q)(A:Polynomial E):
  Fit D (a+A.natDegree) (P*A) (Q*A):=by
 refine⟨(natDegree_mul_le ..).trans (Nat.add_le_add_right h.num _), ?_⟩
 rcases h.den with hq | hq
 · exact Or.inl (by rw[hq,zero_mul])
 right
 have:=show(Q*A).natDegree≤Q.natDegree+A.natDegree from natDegree_mul_le
 omega

theorem step(h:Fit D a P Q)(x:E):
  Fit D (a+1) (P*(Polynomial.X-C x)) (Q*(Polynomial.X-C x)):=by
 have hg:(Polynomial.X-C x).natDegree=1:=Polynomial.natDegree_X_sub_C x
 exact(h.mul _).mono (Nat.add_le_add_left hg.le _)

theorem det(h:Fit D a P Q)(g:Fit D b R S)(hne:P*S-Q*R≠0):
  (P*S-Q*R).natDegree+D≤a+b:=by
 have hp:=h.num
 have hr:=g.num
 have ht:=natDegree_sub_le (P*S) (Q*R)
 have h₁:=show(P*S).natDegree≤P.natDegree+S.natDegree from natDegree_mul_le
 have h₂:=show(Q*R).natDegree≤Q.natDegree+R.natDegree from natDegree_mul_le
 rcases h.den with hq | hq<;>rcases g.den with hs | hs
 · simp[hq,hs] at hne
 · rw[hq,zero_mul,sub_zero]
   omega
 · rw[hs,mul_zero,zero_sub,natDegree_neg]
   omega
 · omega

end Fit

def Matches(x w:J→E)(s:Finset J)(P Q:Polynomial E):Prop:=
 ∀i∈s,eval (x i) P=w i*eval (x i) Q

variable{x w:J→E}{s:Finset J}

structure Duo(x w:J→E) (s:Finset J) (D:ℕ) where
 P:Polynomial E
 Q:Polynomial E
 R:Polynomial E
 S:Polynomial E
 a:ℕ
 b:ℕ
 fitL:Fit D a P Q
 fitR:Fit D b R S
 sum:a+b=D+s.card
 det:P*S-Q*R=locator x s
 left:Matches x w s P Q
 right:Matches x w s R S

namespace Duo

variable(d:Duo x w s D)

def swap:Duo x w s D where
 P:=d.R
 Q:=d.S
 R:= -d.P
 S:= -d.Q
 a:=d.b
 b:=d.a
 fitL:=d.fitR
 fitR:=d.fitL.neg
 sum:=(add_comm ..).trans d.sum
 det:=by rw[←d.det];ring
 left:=d.right
 right:=by
  intro i hi
  rw[eval_neg,eval_neg,d.left i hi,mul_neg]

def diff(x v:E)(P Q:Polynomial E):=eval x P-v*eval x Q


def addLeft{i:J}(hi:i∉s)(c:E)
  (hc:diff (x i) (w i) d.R d.S=c*diff (x i) (w i) d.P d.Q)
  (hab:c=0∨d.a≤d.b):Duo x w (insert i s) D where
 P:=d.P*(Polynomial.X-C (x i))
 Q:=d.Q*(Polynomial.X-C (x i))
 R:=d.R-C c*d.P
 S:=d.S-C c*d.Q
 a:=d.a+1
 b:=d.b
 fitL:=d.fitL.step _
 fitR:=by
  apply d.fitR.sub
  rcases hab with hc|hle
  · simp only[hc,map_zero,zero_mul]
    exact⟨by simp, .inl rfl⟩
  · exact(d.fitL.scale _).mono hle
 sum:=by
  rw[card_insert_of_notMem hi]
  have:=d.sum
  omega
 det:=by
  rw[locator,prod_insert hi,←locator,←d.det]
  ring
 left:=by
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · simp
  · rw[eval_mul,eval_mul,d.left j hj,mul_assoc]
 right:=by
  intro j hj
  rw[eval_sub,eval_sub,eval_mul,eval_mul,eval_C]
  rcases mem_insert.mp hj with rfl|hj
  · unfold diff at hc
    linear_combination hc
  · rw[d.right j hj,d.left j hj]
    ring

include d in
theorem extend{i:J}(hi:i∉s):
  Nonempty (Duo x w (insert i s) D):=by
 let u:=diff (x i) (w i) d.P d.Q
 let v:=diff (x i) (w i) d.R d.S
 have neg:diff (x i) (w i) d.swap.R d.swap.S= -u:=by
  simp only[swap,diff,u,eval_neg,mul_neg]
  ring
 by_cases hv:v=0
 · exact⟨d.addLeft hi 0 (by rw[zero_mul];exact hv) (.inl rfl)⟩
 by_cases hu:u=0
 · exact⟨d.swap.addLeft hi 0 (by rw[neg,hu,neg_zero,zero_mul]) (.inl rfl)⟩
 rcases Nat.le_total d.a d.b with h|h
 · exact⟨d.addLeft hi (v/u) (div_mul_cancel₀ v hu).symm (.inr h)⟩
 · exact⟨d.swap.addLeft hi (-u/v) (neg.trans (div_mul_cancel₀ (-u) hv).symm) (.inr h)⟩

theorem exists_duo(x w:J→E)(s:Finset J)(D:ℕ):
  Nonempty (Duo x w s D):=by
 induction s using Finset.induction_on with
 | empty=>
  refine⟨⟨1,0,0,1,0,D,⟨by simp, .inl rfl⟩,⟨by simp, .inr (by simp)⟩,
   by simp,by simp[locator], ?_, ?_⟩⟩<;>intro i hi<;>simp at hi
 | @insert i s hi ih=>
  obtain⟨d⟩:=ih
  exact d.extend hi

theorem ordered(x w:J→E)(s:Finset J)(D:ℕ):
  ∃d:Duo x w s D,d.a≤d.b:=by
 obtain⟨d⟩:=exists_duo x w s D
 rcases Nat.le_total d.a d.b with h|h
 · exact⟨d,h⟩
 · exact⟨d.swap,h⟩

end Duo
end Aster71
end
end

/- AsterCramer71 -/
section
/-! Cramer's rule gives all the shifted coefficient bounds, including for
bases on a proper subset of the evaluation sites. -/

set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Aster71
open Finset Polynomial
open scoped Classical

variable{E J:Type} [Field E]{D a b n:ℕ}{x w:J→E}{s:Finset J}
variable{P Q R S A B:Polynomial E}

def Small(a n:ℕ)(P:Polynomial E):Prop:=
 P=0∨P.natDegree+a≤n

theorem Small.le(h:Small a n P)(hp:P≠0):a≤n:=
 le_trans (Nat.le_add_left _ _) (h.resolve_left hp)

theorem Small.mul(h:Small a n P)(Q:Polynomial E):
  Small a (n+Q.natDegree) (P*Q):=by
 rcases h with rfl|h
 · exact Or.inl (zero_mul _)
 right
 have hh:(P*Q).natDegree≤P.natDegree+Q.natDegree:=natDegree_mul_le
 omega

theorem Matches.det_dvd(h:Matches x w s P Q)(g:Matches x w s R S)
  (hx:Function.Injective x):locator x s∣P*S-Q*R:=by
 apply(locator_dvd x s hx).mpr
 intro i hi
 rw[eval_sub,eval_mul,eval_mul,h i hi,g i hi]
 ring

namespace Duo

variable(d:Duo x w s D)

theorem det_ne:d.P*d.S-d.Q*d.R≠0:=d.det.symm ▸ locator_ne x s

include d in
theorem clean(hx:Function.Injective x){i:J}(hi:i∈s):
  eval (x i) d.Q≠0∨eval (x i) d.S≠0:=by
 by_contra! hn
 have hq:=dvd_iff_isRoot.mpr (show IsRoot d.Q (x i) from hn.1)
 have hs:=dvd_iff_isRoot.mpr (show IsRoot d.S (x i) from hn.2)
 have hp:=dvd_iff_isRoot.mpr (show IsRoot d.P (x i) by
  rw[IsRoot,d.left i hi,hn.1,mul_zero])
 have hr:=dvd_iff_isRoot.mpr (show IsRoot d.R (x i) by
  rw[IsRoot,d.right i hi,hn.2,mul_zero])
 have hd:(Polynomial.X-C (x i))*(Polynomial.X-C (x i))∣locator x s:=
  d.det ▸ dvd_sub (mul_dvd_mul hp hs) (mul_dvd_mul hq hr)
 have dec:locator x s=(Polynomial.X-C (x i))*locator x (s.erase i):=
  (Finset.mul_prod_erase _ (fun j=>Polynomial.X-C (x j)) hi).symm
 rw[dec,mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at hd
 exact notMem_erase i s ((locator_eval x (s.erase i) hx i).mp (dvd_iff_isRoot.mp hd))

theorem solve(hx:Function.Injective x)
  (h:Matches x w s P Q)(hn:Fit D n P Q):
  ∃A B:Polynomial E,Small d.a n A∧Small d.b n B ∧
   P=A*d.P+B*d.R∧Q=A*d.Q+B*d.S:=by
 obtain⟨A,hA⟩:=h.det_dvd d.right hx
 obtain⟨B,hB⟩:=d.left.det_dvd h hx
 have h0:=locator_ne x s
 have ht:=d.sum
 refine⟨A,B,?_,?_,?_,?_⟩
 · by_cases ha:A=0
   · exact .inl ha
   right
   have hc:=hn.det d.fitR (by rw[hA];exact mul_ne_zero h0 ha)
   rw[hA,natDegree_mul h0 ha,locator_degree] at hc
   omega
 · by_cases hb:B=0
   · exact .inl hb
   right
   have hc:=d.fitL.det hn (by rw[hB];exact mul_ne_zero h0 hb)
   rw[hB,natDegree_mul h0 hb,locator_degree] at hc
   omega
 · apply mul_left_cancel₀ h0
   rw[mul_add,←mul_assoc,←mul_assoc _ B,←hA,←hB,←d.det]
   ring
 · apply mul_left_cancel₀ h0
   rw[mul_add,←mul_assoc,←mul_assoc _ B,←hA,←hB,←d.det]
   ring

theorem independent(hp:A*d.P+B*d.R=0)(hq:A*d.Q+B*d.S=0):
  A=0∧B=0:=by
 constructor
 · apply mul_right_cancel₀ d.det_ne
   rw[zero_mul]
   linear_combination d.S*hp-d.R*hq
 · apply mul_right_cancel₀ d.det_ne
   rw[zero_mul]
   linear_combination d.P*hq-d.Q*hp

theorem bound(hx:Function.Injective x)
  (hm:Matches x w s P Q)(hn:Fit D n P Q)
  (gm:Matches x w s R S)(gn:Fit D n R S)(hne:P*S-Q*R≠0):
  d.a≤n∧d.b≤n:=by
 obtain⟨A,B,ha,hb,hp,hq⟩:=d.solve hx hm hn
 obtain⟨A',B',ha',hb',hr,hs⟩:=d.solve hx gm gn
 rw[hp,hq,hr,hs] at hne
 constructor
 · by_contra! hn'
   have h0:A=0:=Classical.byContradiction (fun h=>hn'.not_ge (ha.le h))
   have h1:A'=0:=Classical.byContradiction (fun h=>hn'.not_ge (ha'.le h))
   apply hne
   rw[h0,h1]
   ring
 · by_contra! hn'
   have h0:B=0:=Classical.byContradiction (fun h=>hn'.not_ge (hb.le h))
   have h1:B'=0:=Classical.byContradiction (fun h=>hn'.not_ge (hb'.le h))
   apply hne
   rw[h0,h1]
   ring

theorem restrict_bound(hx:Function.Injective x)
  {t:Finset J}(d':Duo x w t D)(ht:t⊆s):
  d'.a≤ max d.a d.b∧d'.b≤ max d.a d.b:=by
 exact d'.bound hx (fun i hi=>d.left i (ht hi)) (d.fitL.mono (le_max_left ..))
  (fun i hi=>d.right i (ht hi)) (d.fitR.mono (le_max_right ..)) d.det_ne

end Duo
end Aster71
end
end

end
end
section
-- ArcHeight
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterShift71 -/
section
/-! Fixing the basis and its true locator multipliers in a scalar family. -/

set_option maxHeartbeats 1100000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open Finset Polynomial ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

theorem locator_simple{E J:Type} [Field E](x:J→E)(s:Finset J)
  (hx:Function.Injective x){i:J}(hi:i∈s):
  ¬ (Polynomial.X-C (x i))*(Polynomial.X-C (x i))∣locator x s:=by
 intro hd
 have dec:locator x s=(Polynomial.X-C (x i))*locator x (s.erase i):=
  (Finset.mul_prod_erase _ (fun j=>Polynomial.X-C (x j)) hi).symm
 rw[dec,mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at hd
 exact notMem_erase i s ((locator_eval x (s.erase i) hx i).mp (dvd_iff_isRoot.mp hd))

namespace Family

variable(f:Family){z y:K}

theorem fits(hdeg:∀{z},z∈f.labels→(f.g z).natDegree≤132051)(hz:z∈f.labels):
  Fit 132080 215919 (f.g z*f.missLoc z) (f.missLoc z):=by
 have h:=f.miss_degree hz
 refine⟨natDegree_mul_le.trans ?_, .inr (by omega)⟩
 have:=hdeg hz
 omega

theorem fits_matches(z:K):
  Matches P1.node f.r univ (f.g z*f.missLoc z) (f.missLoc z):=
 fun i _=>f.interpolate z i

theorem independent(hz:z∈f.labels)(hy:y∈f.labels)(hne:z≠y):
  f.g z*f.missLoc z*f.missLoc y-f.missLoc z*(f.g y*f.missLoc y)≠0:=by
 rw[show f.g z*f.missLoc z*f.missLoc y-f.missLoc z*(f.g y*f.missLoc y) =
  (f.g z-f.g y)*f.missLoc z*f.missLoc y by ring]
 exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (f.distinct hz hy hne)) (f.miss_ne z))
  (f.miss_ne y)

structure Basis extends Duo P1.node f.r univ 132080 where
 d:ℕ
 leftSize:a+d=197112
 rightSize:b=197112+d
 range:d≤18807
 capDegree:∀{z},z∈f.labels→(f.g z).natDegree≤132051

theorem basis(hdeg:∀{z},z∈f.labels→(f.g z).natDegree≤132051):Nonempty f.Basis:=by
 obtain⟨b,hle⟩:=Duo.ordered P1.node f.r univ 132080
 obtain⟨z,hz,y,hy,hne⟩:=f.pair
 have bound:=b.bound P1.node.injective (f.fits_matches z) (f.fits hdeg hz)
  (f.fits_matches y) (f.fits hdeg hy) (f.independent hz hy hne)
 have ht:=b.sum
 rw[card_univ,IRSProfile.card_index] at ht
 exact⟨⟨b,b.b-197112,by omega,by omega,by omega,hdeg⟩⟩

theorem one_simple_root{i:I}(hi:i∈f.misses z):
  ¬ (Polynomial.X-C (P1.node i))*(Polynomial.X-C (P1.node i))∣f.missLoc z:=by
 exact locator_simple P1.node _ P1.node.injective hi

theorem simple_defect{i:I}(hi:i∈f.misses z):
  ¬ (Polynomial.X-C (P1.node i))*(Polynomial.X-C (P1.node i)) ∣
   f.g z*f.missLoc z-C (f.r i)*f.missLoc z:=by
 intro hd
 rw[←sub_mul] at hd
 have hpr:=prime_X_sub_C (P1.node i)
 have hn:¬ Polynomial.X-C (P1.node i)∣f.g z-C (f.r i):=by
  rw[dvd_iff_isRoot,IsRoot,eval_sub,eval_C,sub_eq_zero]
  exact f.mem_misses.mp hi
 obtain⟨T,hT⟩:=dvd_iff_isRoot.mpr ((f.miss_eval z i).mpr hi)
 rw[hT,mul_left_comm,mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at hd
 have hc:=(hpr.dvd_or_dvd hd).resolve_left hn
 apply f.one_simple_root hi
 rw[hT]
 exact mul_dvd_mul_left _ hc

end Family

namespace Family.Basis

variable{f:Family}(b:f.Basis){z:K}

structure Locator(z:K) where
 L:Polynomial K
 M:Polynomial K
 smallL:Small b.a 215919 L
 smallM:Small b.b 215919 M
 numerator:f.g z*f.missLoc z=L*b.P+M*b.R
 denominator:f.missLoc z=L*b.Q+M*b.S

theorem exists_locator(hz:z∈f.labels):Nonempty (b.Locator z):=by
 obtain⟨L,M,hL,hM,hp,hq⟩:=
  b.solve P1.node.injective (f.fits_matches z) (f.fits b.capDegree hz)
 exact⟨⟨L,M,hL,hM,hp,hq⟩⟩

namespace Locator
variable{b}(h:b.Locator z)

theorem ne:h.L≠0∨h.M≠0:=by
 by_contra! hn
 exact f.miss_ne z (by rw[h.denominator,hn.1,hn.2,zero_mul,zero_add,zero_mul])

theorem at_miss{i:I}(hi:i∈f.misses z):
  eval (P1.node i) h.L≠0∨eval (P1.node i) h.M≠0:=by
 by_contra! hn
 have hl:=dvd_iff_isRoot.mpr (show IsRoot h.L (P1.node i) from hn.1)
 have hm:=dvd_iff_isRoot.mpr (show IsRoot h.M (P1.node i) from hn.2)
 have hb (P Q:Polynomial K) (hv:Matches P1.node f.r univ P Q):
   (Polynomial.X-C (P1.node i))∣P-C (f.r i)*Q:=by
  rw[dvd_iff_isRoot,IsRoot,eval_sub,eval_mul,eval_C,hv i (mem_univ _),sub_self]
 apply f.simple_defect hi
 rw[h.numerator,h.denominator,show h.L*b.P+h.M*b.R -
   C (f.r i)*(h.L*b.Q+h.M*b.S) =
   h.L*(b.P-C (f.r i)*b.Q)+h.M*(b.R-C (f.r i)*b.S) by ring]
 exact dvd_add (mul_dvd_mul hl (hb _ _ b.left)) (mul_dvd_mul hm (hb _ _ b.right))

end Locator
end Family.Basis
end Aster71
end
end

/- AsterSplit71 -/
section
/-! The true power-series defect factors into a common hit locator and a
short multiplier. At a miss the complementary linear combination is
proportional to the denominator row of the interpolation basis. -/

set_option maxHeartbeats 750000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable{E:Type} [Field E]{f:Family}{z:K}{b:f.Basis}

def translate(ρ:K →+* E)(u:E)(P:Polynomial K):=
 taylor u (P.map ρ)

variable(ρ:K →+* E)(u:E)(P Q:Polynomial K)

theorem translate_degree:(translate ρ u P).natDegree=P.natDegree:=by
 rw[translate,natDegree_taylor,natDegree_map]

theorem translate_mul:translate ρ u (P*Q)=translate ρ u P*translate ρ u Q:=by
 rw[translate,Polynomial.map_mul,taylor_mul]
 rfl

theorem translate_sub:translate ρ u (P-Q)=translate ρ u P-translate ρ u Q:=by
 rw[translate,Polynomial.map_sub,map_sub]
 rfl


theorem translate_eval(v:K):
  eval (ρ v-u) (translate ρ u P)=ρ (eval v P):=by
 rw[translate,taylor_apply,eval_comp,eval_add,eval_X,eval_C,sub_add_cancel,
  eval_map_apply]

namespace Family

def hitLoc(f:Family)(z:K):=locator P1.node (f.hits z)

theorem cover(f:Family)(z:K):
  f.missLoc z*f.hitLoc z=locator P1.node univ:=by
 unfold missLoc hitLoc locator misses
 rw[mul_comm]
 exact prod_mul_prod_compl _ _

namespace Basis.Locator

variable(l:b.Locator z)

theorem splitL:b.P-f.g z*b.Q=f.hitLoc z*l.M:=by
 apply mul_left_cancel₀ (f.miss_ne z)
 rw[←mul_assoc,f.cover,←b.det]
 linear_combination b.P*l.denominator-b.Q*l.numerator

theorem splitR:b.R-f.g z*b.S=f.hitLoc z*(-l.L):=by
 apply mul_left_cancel₀ (f.miss_ne z)
 rw[←mul_assoc,f.cover,←b.det]
 linear_combination b.R*l.denominator-b.S*l.numerator

theorem heightM:l.M.natDegree+b.d≤18807:=by
 have:=b.rightSize
 rcases l.smallM with h|h
 · rw[h,natDegree_zero,zero_add]
   exact b.range
 omega

theorem heightL:l.L.natDegree≤18807+b.d:=by
 have:=b.leftSize
 rcases l.smallL with h|h
 · rw[h,natDegree_zero]
   omega
 omega

theorem miss_proportional{i:I}(hi:i∈f.misses z):
  ∃c:K,c≠0∧eval (P1.node i) l.M=c*eval (P1.node i) b.Q ∧
   -eval (P1.node i) l.L=c*eval (P1.node i) b.S:=by
 let a:=P1.node i
 have hid:eval a l.L*eval a b.Q+eval a l.M*eval a b.S=0:=by
  have h:=(f.miss_eval z i).mpr hi
  rw[l.denominator,eval_add,eval_mul,eval_mul] at h
  exact h
 have hne:=l.at_miss hi
 rcases b.clean P1.node.injective (mem_univ i) with h|h
 · have hm:eval a l.M≠0:=by
    intro h0
    rw[h0,zero_mul,add_zero] at hid
    exact hne.elim (fun h'=>h' ((mul_eq_zero.mp hid).resolve_right h)) (fun h'=>h' h0)
   refine⟨eval a l.M/eval a b.Q,div_ne_zero hm h,(div_mul_cancel₀ _ h).symm,?_⟩
   rw[div_mul_eq_mul_div,eq_div_iff h]
   rw[neg_mul]
   exact(eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hid)).symm
 · have hl:eval a l.L≠0:=by
    intro h0
    rw[h0,zero_mul,zero_add] at hid
    exact hne.elim (fun h'=>h' h0) (fun h'=>h' ((mul_eq_zero.mp hid).resolve_right h))
   refine⟨-eval a l.L/eval a b.S,div_ne_zero (neg_ne_zero.mpr hl) h,?_,
    (div_mul_cancel₀ _ h).symm⟩
   rw[div_mul_eq_mul_div,eq_div_iff h,neg_mul]
   exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hid)

end Basis.Locator
end Family
end Aster71
end
end

/- AsterFrame71 -/
section
/-! Transport of order bases under coefficient embeddings and translation.
The zero set of a denominator may be removed without losing the interpolation
identity at any retained site. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable{E F J:Type} [Field E][Field F]{x w:J→E}{s:Finset J}
 {D a b n:ℕ}{P Q R S:Polynomial E}

def nodeAt(ρ:K →+* E)(u:E)(i:I):=ρ (P1.node i)-u

theorem nodeAt_inj(ρ:K →+* E)(u:E):Function.Injective (nodeAt ρ u):=
 fun _ _ h=>P1.node.injective (ρ.injective (sub_left_inj.mp h))

def move(ρ:K →+* E)(u:E):Polynomial K →+* Polynomial E:=
 (taylorAlgHom u).toRingHom.comp (Polynomial.mapRingHom ρ)

theorem move_line(ρ:K →+* E)(u:E)(a:K):
  move ρ u (Polynomial.X-C a)=Polynomial.X-C (ρ a-u):=by
 have hm:∀P,move ρ u P=translate ρ u P:=fun _=>rfl
 rw[hm,translate,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,map_sub,
  taylor_X,taylor_C,map_sub]
 ring

namespace Duo

def rebase(d:Duo x w s D)(T:Polynomial E →+* Polynomial F)
  (ρ:E →+* F)(y:J→F)
  (hdeg:∀U,(T U).natDegree=U.natDegree)
  (hline:∀i,T (Polynomial.X-C (x i))=Polynomial.X-C (y i))
  (heval:∀i U,eval (y i) (T U)=ρ (eval (x i) U)):
  Duo y (ρ ∘ w) s D where
 P:=T d.P
 Q:=T d.Q
 R:=T d.R
 S:=T d.S
 a:=d.a
 b:=d.b
 fitL:=by
  refine⟨by rw[hdeg];exact d.fitL.num,?_⟩
  rw[hdeg]
  exact d.fitL.den.imp_left fun h=>by rw[h,map_zero]
 fitR:=by
  refine⟨by rw[hdeg];exact d.fitR.num,?_⟩
  rw[hdeg]
  exact d.fitR.den.imp_left fun h=>by rw[h,map_zero]
 sum:=d.sum
 det:=by
  rw[←map_mul,←map_mul,←map_sub,d.det,locator,locator,map_prod]
  exact prod_congr rfl fun i _=>hline i
 left:=fun i hi=>by rw[heval,heval,d.left i hi,map_mul,Function.comp_apply]
 right:=fun i hi=>by rw[heval,heval,d.right i hi,map_mul,Function.comp_apply]

def lift(d:Duo x w s D)(ρ:E →+* F):Duo (ρ ∘ x) (ρ ∘ w) s D:=
 d.rebase (Polynomial.mapRingHom ρ) ρ (ρ ∘ x) (fun _=>natDegree_map ρ)
  (fun i=>by
   change (Polynomial.X-C (x i)).map ρ=_
   rw[Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,Function.comp_apply])
  (fun i _=>eval_map_apply ρ (x i))

def shift{w:I→K}{s:Finset I}(d:Duo P1.node w s D)
  (ρ:K →+* E)(u:E):Duo (nodeAt ρ u) (ρ ∘ w) s D:=
 d.rebase (move ρ u) ρ (nodeAt ρ u) (translate_degree ρ u)
  (fun i=>move_line ρ u (P1.node i)) (fun i U=>translate_eval ρ u U (P1.node i))

end Duo

theorem Fit.combine(h:Fit D a P Q)(g:Fit D b R S)(A B:Polynomial E)
  (ha:a+A.natDegree≤n)(hb:b+B.natDegree≤n):
  Fit D n (P*A+R*B) (Q*A+S*B):=by
 simpa only[sub_neg_eq_add] using ((h.mul A).mono ha).sub ((g.mul B).mono hb).neg

theorem Matches.combine(h:Matches x w s P Q)(g:Matches x w s R S)
  (A B:Polynomial E):
  Matches x w s (P*A+R*B) (Q*A+S*B):=by
 intro i hi
 simp only[eval_add,eval_mul,h i hi,g i hi]
 ring

variable[Fintype J][DecidableEq J]

theorem drop_sites(hx:Function.Injective x)(h:Matches x w univ P Q)
  (hg:Fit D n P Q)(hq:Q≠0)(hs:∀i,i∈s↔eval (x i) Q≠0):
  ∃U V,P=locator x sᶜ*U∧Q=locator x sᶜ*V ∧
   Matches x w s U V∧Fit D (n-sᶜ.card) U V∧sᶜ.card≤n:=by
 obtain⟨V,hV⟩:=(locator_dvd x sᶜ hx (P:=Q)).mpr (fun i hi=>
  not_not.mp (mt (hs i).mpr (mem_compl.mp hi)))
 obtain⟨U,hU⟩:=(locator_dvd x sᶜ hx (P:=P)).mpr (fun i hi=>by
  rw[h i (mem_univ i),hV,eval_mul,(locator_eval x sᶜ hx i).mpr hi,zero_mul,mul_zero])
 have hne:V≠0:=fun hh=>hq (by rw[hV,hh,mul_zero])
 have hb:=hg.den.resolve_left hq
 rw[hV,natDegree_mul (locator_ne _ _) hne,locator_degree] at hb
 refine⟨U,V,hU,hV,?_,⟨?_,.inr (by omega)⟩,by omega⟩
 · intro i hi
   have hn:eval (x i) (locator x sᶜ)≠0:=fun e=>
    (mem_compl.mp ((locator_eval x sᶜ hx i).mp e)) hi
   apply mul_left_cancel₀ hn
   rw[←eval_mul,←hU,h i (mem_univ i),hV,eval_mul,mul_left_comm]
 · by_cases hu:U=0
   · rw[hu,natDegree_zero];omega
   have h':=hg.num
   rw[hU,natDegree_mul (locator_ne _ _) hu,locator_degree] at h'
   omega

end Aster71
end
end

/- AsterResidual71 -/
section
/-! Reduction of the interpolation pair at sites whose denominators vanish
identically on the prime. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset
open scoped Classical

variable{E F J:Type} [Field E][Field F][Fintype J][DecidableEq J]{x w:J→E}
 {s:Finset J}{D n t k:ℕ}

namespace Duo
variable(d:Duo x w univ D)(g:Duo x w s D)(ρ:E →+* F)(A B:Polynomial F)

def mixP:Polynomial F:=d.P.map ρ*A+d.R.map ρ*B
def mixQ:Polynomial F:=d.Q.map ρ*A+d.S.map ρ*B

def retained:Finset J:=univ.filter fun i=>eval (ρ (x i)) (d.mixQ ρ A B)≠0

theorem mem_retained(i:J):i∈d.retained ρ A B↔
  eval (ρ (x i)) (d.mixQ ρ A B)≠0:=by simp only[retained,mem_filter,mem_univ,true_and]

structure Residual(d:Duo x w univ D) (g:Duo x w s D) (ρ:E →+* F)
  (A B:Polynomial F)(t:ℕ) where
 L:Polynomial F
 M:Polynomial F
 capL:L.natDegree≤t
 capM:M.natDegree≤t
 num:d.mixP ρ A B=locator (ρ ∘ x) sᶜ*(L*g.P.map ρ+M*g.R.map ρ)
 den:d.mixQ ρ A B=locator (ρ ∘ x) sᶜ*(L*g.Q.map ρ+M*g.S.map ρ)
 sites:∀i∈s,eval (ρ (x i)) (d.mixQ ρ A B)≠0

theorem residual(hx:Function.Injective x)(hg:g.a≤g.b)
  (ha:d.a+A.natDegree≤n)(hb:d.b+B.natDegree≤n)
  (hq:d.mixQ ρ A B≠0)(hs:s=d.retained ρ A B):
  ∃t,t+g.a+sᶜ.card=n∧Nonempty (d.Residual g ρ A B t):=by
 have hin:=ρ.injective.comp hx
 have htm:Matches (ρ ∘ x) (ρ ∘ w) univ (d.mixP ρ A B) (d.mixQ ρ A B):=
  (d.lift ρ).left.combine (d.lift ρ).right A B
 have htf:Fit D n (d.mixP ρ A B) (d.mixQ ρ A B):=
  (d.lift ρ).fitL.combine (d.lift ρ).fitR A B ha hb
 have hmem:∀i,i∈s↔eval ((ρ ∘ x) i) (d.mixQ ρ A B)≠0:=
  fun i=>hs.symm ▸ d.mem_retained ρ A B i
 obtain⟨U,V,hU,hV,hm,hf,hc⟩:=drop_sites hin htm htf hq hmem
 obtain⟨L,M,hL,hM,hu,hv⟩:=(g.lift ρ).solve hin hm hf
 change Small g.a (n-sᶜ.card) L at hL
 change Small g.b (n-sᶜ.card) M at hM
 have hne:L≠0∨M≠0:=by
  by_contra! hh
  apply hq
  rw[hV,hv,hh.1,hh.2,zero_mul,zero_mul,zero_add,mul_zero]
 have hc':g.a≤n-sᶜ.card:=hne.elim (fun h=>hL.le h) (fun h=>hg.trans (hM.le h))
 refine⟨n-sᶜ.card-g.a,by omega,⟨⟨L,M,?_,?_,?_,?_,fun i hi=>(hmem i).mp hi⟩⟩⟩
 · rcases hL with h|h
   · rw[h,natDegree_zero];omega
   omega
 · rcases hM with h|h
   · rw[h,natDegree_zero];omega
   omega
 · rw[hU,hu]
   rfl
 · rw[hV,hv]
   rfl

end Duo
end Aster71
end
end

end
end
section
-- ArcTables
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterConsecutive71 -/
section
/-! Consecutive singular Taylor systems determine one coprime multiplier
pair. This lemma is purely univariate and does not use differential invariance. -/

set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71

open Polynomial
open scoped Classical

variable{E:Type} [Field E]{a b d k m n y:ℕ}
variable{V W L M R S A B:Polynomial E}

def Approx(V W:Polynomial E)(d y:ℕ)(L M:Polynomial E):Prop:=
 (L≠0∨M≠0)∧L.natDegree<y+d∧M.natDegree+d<y ∧
  Polynomial.X^(2*y)∣V*L+W*M

theorem small_power{f:Polynomial E}(hd:f.natDegree<n)
  (h:Polynomial.X^n∣f):f=0:=by
 by_contra hn
 have he:=Polynomial.natDegree_le_of_dvd h hn
 rw[natDegree_X_pow] at he
 exact hd.not_ge he

theorem order_cancel_degree{f g:Polynomial E}(hg:g≠0)
  (hd:g.natDegree+m≤n)(h:Polynomial.X^n∣g*f):
  Polynomial.X^m∣f:=by
 by_cases hf:f=0
 · rw[hf];exact dvd_zero _
 have h₁:n≤(g*f).rootMultiplicity 0:=
  (le_rootMultiplicity_iff (mul_ne_zero hg hf)).mpr (by simpa using h)
 rw[rootMultiplicity_mul (mul_ne_zero hg hf)] at h₁
 have h₂:g.rootMultiplicity 0≤g.natDegree:=by
  have hx:(Polynomial.X:Polynomial E)^(g.rootMultiplicity 0)∣g:=by
   simpa using ((le_rootMultiplicity_iff hg (a:=0)).mp le_rfl)
  simpa only[natDegree_X_pow] using Polynomial.natDegree_le_of_dvd hx hg
 have h₃:m≤f.rootMultiplicity 0:=by omega
 simpa using (le_rootMultiplicity_iff hf).mp h₃

theorem same_ray(hv:¬ Polynomial.X∣V)
  (hL:Polynomial.X^n∣V*L+W*M)(hR:Polynomial.X^n∣V*R+W*S)
  (hs:L.natDegree+S.natDegree<n)(hr:M.natDegree+R.natDegree<n):
  L*S=M*R:=by
 apply sub_eq_zero.mp
 apply small_power (lt_of_le_of_lt (natDegree_sub_le _ _)
  (max_lt (natDegree_mul_le.trans_lt hs) (natDegree_mul_le.trans_lt hr)))
 apply prime_X.pow_dvd_of_dvd_mul_left n hv
 rw[show V*(L*S-M*R)=(V*L+W*M)*S-(V*R+W*S)*M by ring]
 exact dvd_sub (dvd_mul_of_dvd_left hL _) (dvd_mul_of_dvd_left hR _)

namespace Approx

theorem nonzero(h:Approx V W d y L M)
  (hv:¬Polynomial.X∣V)(hw:¬Polynomial.X∣W):
  L≠0∧M≠0:=by
 obtain⟨hne,hl,hm,hf⟩:=h
 constructor
 · intro h
   have hM:=hne.resolve_left (not_not.mpr h)
   rw[h,mul_zero,zero_add] at hf
   exact hM (small_power (by omega:M.natDegree<2*y)
    (prime_X.pow_dvd_of_dvd_mul_left _ hw hf))
 · intro h
   have hL:=hne.resolve_right (not_not.mpr h)
   rw[h,mul_zero,add_zero] at hf
   exact hL (small_power (by omega:L.natDegree<2*y)
    (prime_X.pow_dvd_of_dvd_mul_left _ hv hf))

theorem next_ray(h:Approx V W d y L M)(h':Approx V W d (y+1) R S)
  (hv:¬Polynomial.X∣V):L*S=M*R:=by
 obtain⟨_,hl,hm,h₀⟩:=h
 obtain⟨_,hr,hs,h₁⟩:=h'
 exact same_ray hv h₀ ((pow_dvd_pow _ (by omega:2*y≤2*(y+1))).trans h₁)
  (by omega) (by omega)

theorem walk(h:Approx V W d a L M)(hv:¬Polynomial.X∣V)(hw:¬Polynomial.X∣W)
  (hab:a≤b)(all:∀y,a≤y→y≤b→ ∃U T,Approx V W d y U T):
  ∃U T,Approx V W d b U T∧L*T=M*U:=by
 induction b,hab using Nat.le_induction with
 | base=>exact⟨L,M,h,mul_comm ..⟩
 | succ k ha ih=>
  obtain⟨U,T,hk,he⟩:=ih (fun y hy hy'=>all y hy (Nat.le_succ_of_le hy'))
  obtain⟨U',T',h'⟩:=all (k+1) (Nat.le_succ_of_le ha) le_rfl
  have hf:=hk.next_ray h' hv
  refine⟨U',T',h',?_⟩
  apply mul_left_cancel₀ (hk.nonzero hv hw).1
  linear_combination L*hf+U'*he

end Approx

theorem coprime_pair{L M:Polynomial E}(hl:L≠0)(hm:M≠0):
  ∃C A B:Polynomial E,C≠0∧A≠0∧B≠0 ∧
   IsCoprime A B∧L=C*A∧M=C*B:=by
 let C:=GCDMonoid.gcd L M
 have hc:C≠0:=gcd_ne_zero_of_right hm
 refine⟨C,L/C,M/C,hc,left_div_gcd_ne_zero hl,right_div_gcd_ne_zero hm,
  isCoprime_div_gcd_div_gcd hm,?_,?_⟩
 · exact(EuclideanDomain.mul_div_cancel' hc (GCDMonoid.gcd_dvd_left L M)).symm
 · exact(EuclideanDomain.mul_div_cancel' hc (GCDMonoid.gcd_dvd_right L M)).symm

theorem coprime_ray(hc:IsCoprime A B)(ha:A≠0)(h:A*M=B*L):
  ∃C:Polynomial E,L=C*A∧M=C*B:=by
 have hd:A∣L:=hc.dvd_of_dvd_mul_left (by rw[←h];exact dvd_mul_right _ _)
 obtain⟨C,hC⟩:=hd
 refine⟨C,hC.trans (mul_comm _ _),?_⟩
 apply mul_left_cancel₀ ha
 rw[h,hC]
 ring

structure Primitive(V W:Polynomial E) (d x n:ℕ) where
 A:Polynomial E
 B:Polynomial E
 nonzeroA:A≠0
 nonzeroB:B≠0
 gcd:IsCoprime A B
 capA:A.natDegree≤x+d
 capB:B.natDegree+d≤x
 full:A.natDegree=x+d∨B.natDegree+d=x
 contact:Polynomial.X^n∣V*A+W*B

theorem consecutive(hv:¬Polynomial.X∣V)(hw:¬Polynomial.X∣W)
  (hab:a≤b)(all:∀y,a≤y→y≤b→ ∃U T,Approx V W d y U T):
  ∃x,d≤x∧x<a∧Nonempty (Primitive V W d x (b+x)):=by
 obtain⟨L,M,h⟩:=all a le_rfl hab
 obtain⟨R,S,hb,he⟩:=h.walk hv hw hab all
 obtain⟨hl,hm⟩:=h.nonzero hv hw
 obtain⟨hr,hs⟩:=hb.nonzero hv hw
 obtain⟨C,A,B,hc,ha,hb',cop,hL,hM⟩:=coprime_pair hl hm
 have h':A*S=B*R:=by
  apply mul_left_cancel₀ hc
  rw[←mul_assoc, ←mul_assoc, ←hL, ←hM]
  exact he
 obtain⟨C',hR,hS⟩:=coprime_ray cop ha h'
 have hc':C'≠0:=by
  intro h0
  apply hr
  rw[hR,h0,zero_mul]
 obtain⟨_,h₁,h₂,_⟩:=h
 obtain⟨_,h₃,h₄,h₅⟩:=hb
 rw[hL,natDegree_mul hc ha] at h₁
 rw[hM,natDegree_mul hc hb'] at h₂
 rw[hR,natDegree_mul hc' ha] at h₃
 rw[hS,natDegree_mul hc' hb'] at h₄
 let x:=max (A.natDegree-d) (B.natDegree+d)
 have hx:x=max (A.natDegree-d) (B.natDegree+d):=rfl
 refine⟨x,by omega,by omega,⟨⟨A,B,ha,hb',cop,by omega,by omega,by omega,?_⟩⟩⟩
 apply order_cancel_degree hc' (by omega:C'.natDegree+(b+x)≤2*b)
 rw[show C'*(V*A+W*B)=V*R+W*S by rw[hR,hS];ring]
 exact h₅

namespace Primitive

variable{x:ℕ}(p:Primitive V W d x n)

theorem kernel(hv:¬Polynomial.X∣V)(hprec:2*x+k≤n)(hk:0<k):
  (L.natDegree<x+d+k∧M.natDegree+d<x+k ∧
   Polynomial.X^(2*x+k)∣V*L+W*M)↔
  ∃C:Polynomial E,C.natDegree<k∧L=C*p.A∧M=C*p.B:=by
 have hd:=p.capB
 have ha:=p.capA
 have hc:=(pow_dvd_pow Polynomial.X hprec).trans p.contact
 constructor
 · rintro ⟨hl,hm,hf⟩
   have ray:p.A*M=p.B*L:=same_ray hv hc hf (by omega) (by omega)
   obtain⟨C,hL,hM⟩:=coprime_ray p.gcd p.nonzeroA ray
   refine⟨C,?_,hL,hM⟩
   by_cases hC:C=0
   · simpa[hC] using hk
   rw[hL,natDegree_mul hC p.nonzeroA] at hl
   rw[hM,natDegree_mul hC p.nonzeroB] at hm
   have:=p.full
   omega
 · rintro ⟨C,hC,rfl,rfl⟩
   refine⟨natDegree_mul_le.trans_lt (by omega),?_,?_⟩
   · have h':(C*p.B).natDegree≤C.natDegree+p.B.natDegree:=natDegree_mul_le
     omega
   · rw[show V*(C*p.A)+W*(C*p.B)=C*(V*p.A+W*p.B) by ring]
     exact dvd_mul_of_dvd_right hc _

end Primitive

end Aster71
end
end

/- AsterTable71 -/
section
/-! Coefficient matrices of Taylor approximants, with an exact description
of the rectangular kernel by shifted copies of one polynomial pair. -/

set_option maxHeartbeats 1000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Aster71

open Polynomial Matrix Finset
open scoped Classical

abbrev Col(a b:ℕ):=Fin a ⊕ Fin b

def index{a b:ℕ}:Col a b→ℕ:=Sum.elim Fin.val Fin.val

variable{R:Type} [CommRing R]{a b m k d n x:ℕ}

def shiftRow(V W:Polynomial R)(i:ℕ):Col a b→R:=
 Sum.elim (fun j=>(V*Polynomial.X^(j:ℕ)).coeff i)
  (fun j=>(W*Polynomial.X^(j:ℕ)).coeff i)

def tableau(V W:Polynomial R)(a b m:ℕ):Matrix (Fin m) (Col a b) R:=
 Matrix.of fun i=>shiftRow V W i

def square(V W:Polynomial R)(a b:ℕ):Matrix (Col a b) (Col a b) R:=
 Matrix.of fun i=>shiftRow V W (finSumFinEquiv i)

def leftPoly(v:Col a b→R):=Polynomial.ofFn a (v ∘ Sum.inl)
def rightPoly(v:Col a b→R):=Polynomial.ofFn b (v ∘ Sum.inr)

theorem row_sum(V:Polynomial R)(i:ℕ)(v:Fin a→R):
  ∑j:Fin a,(V*Polynomial.X^(j:ℕ)).coeff i*v j =
   (V*Polynomial.ofFn a v).coeff i:=by
 rw[ofFn_eq_sum_monomial,mul_sum,finsetSum_coeff]
 apply sum_congr rfl
 intro j _
 rw[←C_mul_X_pow_eq_monomial,mul_comm (C _), ←mul_assoc,coeff_mul_C]

theorem dot_row(V W:Polynomial R)(i:ℕ)(v:Col a b→R):
  shiftRow V W i ⬝ᵥ v=(V*leftPoly v+W*rightPoly v).coeff i:=by
 rw[dotProduct,Fintype.sum_sum_type,coeff_add]
 exact congrArg₂ (· + ·) (row_sum V i (v ∘ Sum.inl)) (row_sum W i (v ∘ Sum.inr))

theorem zero_pair{v:Col a b→R}(hl:leftPoly v=0)(hr:rightPoly v=0):
  v=0:=by
 have h₁:v ∘ Sum.inl=0:=injective_ofFn a (hl.trans (ofFn_zero a).symm)
 have h₂:v ∘ Sum.inr=0:=injective_ofFn b (hr.trans (ofFn_zero b).symm)
 funext j
 cases j with
 | inl j=>exact congrFun h₁ j
 | inr j=>exact congrFun h₂ j

theorem tableau_kernel(V W:Polynomial R)(v:Col a b→R):
  tableau V W a b m *ᵥ v=0↔
   Polynomial.X^m∣V*leftPoly v+W*rightPoly v:=by
 rw[X_pow_dvd_iff]
 constructor
 · intro h j hj
   rw[←dot_row]
   exact congrFun h (⟨j,hj⟩:Fin m)
 intro h
 funext i
 exact(dot_row _ _ i _).trans (h i i.isLt)

theorem square_kernel(V W:Polynomial R)(v:Col a b→R):
  square V W a b *ᵥ v=0↔
   Polynomial.X^(a+b)∣V*leftPoly v+W*rightPoly v:=by
 rw[X_pow_dvd_iff]
 constructor
 · intro h j hj
   obtain⟨i,hi⟩:=(finSumFinEquiv (m:=a) (n:=b)).surjective ⟨j,hj⟩
   have hh:shiftRow V W (finSumFinEquiv i) ⬝ᵥ v=0:=congrFun h i
   rw[dot_row,hi] at hh
   exact hh
 intro h
 funext i
 exact(dot_row _ _ (finSumFinEquiv i) _).trans (h _ (finSumFinEquiv i).isLt)


def shifts(A B:Polynomial R)(a b k:ℕ):Matrix (Col a b) (Fin k) R:=
 Matrix.of (Sum.elim
  (fun i j=>(A*Polynomial.X^(j:ℕ)).coeff i)
  (fun i j=>(B*Polynomial.X^(j:ℕ)).coeff i))

theorem read_left(A B:Polynomial R)(v:Fin k→R)(h:A.natDegree+k≤a):
  leftPoly (shifts A B a b k *ᵥ v)=A*Polynomial.ofFn k v:=by
 by_cases hk:k=0
 · subst k
   have hh:v=0:=Subsingleton.elim _ _
   simp[hh,leftPoly]
 unfold leftPoly
 have hE:(shifts A B a b k *ᵥ v) ∘ Sum.inl=toFn a (A*Polynomial.ofFn k v):=by
  funext i
  exact row_sum A i v
 rw[hE]
 apply ofFn_comp_toFn_eq_id_of_natDegree_lt
 exact natDegree_mul_le.trans_lt (lt_of_lt_of_le
  (Nat.add_lt_add_left (ofFn_natDegree_lt (by omega) v) _) h)

theorem read_right(A B:Polynomial R)(v:Fin k→R)(h:B.natDegree+k≤b):
  rightPoly (shifts A B a b k *ᵥ v)=B*Polynomial.ofFn k v:=by
 by_cases hk:k=0
 · subst k
   have hh:v=0:=Subsingleton.elim _ _
   simp[hh,rightPoly]
 unfold rightPoly
 have hE:(shifts A B a b k *ᵥ v) ∘ Sum.inr=toFn b (B*Polynomial.ofFn k v):=by
  funext i
  exact row_sum B i v
 rw[hE]
 apply ofFn_comp_toFn_eq_id_of_natDegree_lt
 exact natDegree_mul_le.trans_lt (lt_of_lt_of_le
  (Nat.add_lt_add_left (ofFn_natDegree_lt (by omega) v) _) h)

section
variable{E:Type} [Field E]{V W:Polynomial E}{y:ℕ}

theorem approx_of_singular(hy:d<y)(hs:(square V W (y+d) (y-d)).det=0):
  ∃L M,Approx V W d y L M:=by
 obtain⟨v,hv,h⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hs
 rw[square_kernel,show y+d+(y-d)=2*y by omega] at h
 refine⟨leftPoly v,rightPoly v,?_,ofFn_natDegree_lt (by omega) _,?_,h⟩
 · by_contra! hn
   exact hv (zero_pair hn.1 hn.2)
 · have he:(rightPoly v).natDegree<y-d:=ofFn_natDegree_lt (by omega) _
   omega

theorem jet_of_square_run{l u:ℕ}(hd:d<l)(h:l≤u)
  (hv:¬Polynomial.X∣V)(hw:¬Polynomial.X∣W)
  (hs:∀y,l≤y→y≤u→(square V W (y+d) (y-d)).det=0):
  ∃x,d≤x∧x<l∧Nonempty (Primitive V W d x (u+x)):=
 consecutive hv hw h (fun y hl hu=>
  approx_of_singular (hd.trans_le hl) (hs y hl hu))

end
end Aster71
end
end

/- AsterStack71 -/
section
/-! A rectangular system with prescribed kernel has a common nonzero multiplier
on all determinants obtained by adjoining exactly as many rows as its nullity. -/

set_option maxHeartbeats 700000
set_option maxRecDepth 13000

noncomputable section
namespace Aster71

open Matrix Module
open scoped Classical

variable{I J U E R:Type} [Fintype I][Fintype J][Fintype U]
 [DecidableEq I][DecidableEq J][CommRing R][Field E]

def stackDet(e:(I ⊕ J) ≃ U)(M:Matrix I U R)(N:Matrix J U R):R:=
 ((fromRows M N).submatrix id e).det

theorem stack_factor(e:(I ⊕ J) ≃ U)
  (M:Matrix I U E)(A:Matrix U J E)
  (H:∀v,M *ᵥ v=0↔ ∃w,A *ᵥ w=v)
  (Hin:∀v,A *ᵥ v=0→v=0):
  ∃c:E,c≠0∧ ∀N:Matrix J U E,stackDet e M N=c*(N*A).det:=by
 have ker:LinearMap.ker M.mulVecLin=LinearMap.range A.mulVecLin:=by
  ext v
  exact H v
 have surj:Function.Surjective M.mulVec:=by
  change Function.Surjective M.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  have hd:=M.mulVecLin.finrank_range_add_finrank_ker
  have hp:=A.mulVecLin.finrank_range_le
  have ht:=Submodule.finrank_le (LinearMap.range M.mulVecLin)
  rw[ker,Module.finrank_pi] at hd
  rw[Module.finrank_pi] at hp ht ⊢
  have he:=Fintype.card_congr e
  rw[Fintype.card_sum] at he
  omega
 obtain⟨B,hB⟩:=Matrix.mulVec_surjective_iff_exists_right_inverse.mp surj
 have hA:M*A=0:=by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw[zero_mulVec,←mulVec_mulVec]
  exact(H _).mpr ⟨_,rfl⟩
 let T:=(fromCols B A).submatrix e id
 have hT:T.det≠0:=by
  intro hd
  obtain⟨v,hv,h⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hx:fromCols B A *ᵥ v=0:=by
   funext i
   obtain⟨j,rfl⟩:=e.surjective i
   exact congrFun h j
  rw[fromCols_mulVec] at hx
  have h1:=congrArg (fun z=>M *ᵥ z) hx
  change M *ᵥ (_+_)=M *ᵥ 0 at h1
  rw[mulVec_add,mulVec_mulVec,mulVec_mulVec,hA,hB,one_mulVec,
   zero_mulVec,add_zero,mulVec_zero] at h1
  rw[h1,mulVec_zero,zero_add] at hx
  have h2:=Hin _ hx
  apply hv
  funext i
  cases i with
  | inl i=>exact congrFun h1 i
  | inr j=>exact congrFun h2 j
 refine⟨T.det⁻¹,inv_ne_zero hT,fun N=> ?_⟩
 apply mul_left_cancel₀ hT
 rw[←mul_assoc,mul_inv_cancel₀ hT,one_mul]
 rw[mul_comm,stackDet,←Matrix.det_mul]
 unfold T
 rw[submatrix_mul_equiv,submatrix_id_id,fromRows_mul_fromCols,hB,hA,
  det_fromBlocks_zero₁₂,det_one,one_mul]

end Aster71
end
end

end
end
section
-- ArcCurve
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterLocal71 -/
section
/-! A finite local inequality on a curve. Every proper polynomial of every
degree is admitted at the same truncation level. Orders can be verified
modulo the prime independently at the different points. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

variable{E σ J:Type} [Field E][Finite σ]{x:σ→E}{n t L:ℕ}
 {P:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}

theorem local_near(h:g∈P⊔thick x t)(n:ℕ):
  localSize P x (n+t)≤localSize (P⊔Ideal.span {g}) x (n+t)+localSize P x n:=by
 obtain⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp h
 have hv':v∈P⊔Ideal.span {g}:=by
  have hh:=(P⊔Ideal.span {g}).sub_mem (Ideal.mem_sup_right
   (Ideal.mem_span_singleton_self g)) (Ideal.mem_sup_left hu)
  rwa[←he,add_sub_cancel_left,he] at hh
 have heq:P⊔Ideal.span {v}=P⊔Ideal.span {g}:=by
  apply le_antisymm
  · exact sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv'))
  refine sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  rw[←he]
  exact Ideal.add_mem _ (Ideal.mem_sup_left hu) (Ideal.mem_sup_right
   (Ideal.mem_span_singleton_self v))
 rw[←heq]
 exact local_step P P v x n t Ideal.le_colon hv

theorem local_small(h:g∈P⊔thick x t)(hn:n<t):
  localSize P x n=localSize (P⊔Ideal.span {g}) x n:=by
 have hh:g∈P⊔thick x (n+1):=(sup_le_sup_left (thick_anti x hn) _) h
 have he:P⊔Ideal.span {g}⊔thick x (n+1)=P⊔thick x (n+1):=by
  rw[sup_right_comm]
  exact sup_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hh))
 rw[localSize,localSize,he]

theorem local_product(h:g∈P⊔thick x t)(n:ℕ):
  localSize P x n*t≤(n+t)*localSize (P⊔Ideal.span {g}) x n:=by
 by_cases ht:t=0
 · rw[ht,mul_zero]
   exact Nat.zero_le _
 induction n using Nat.strong_induction_on with
 | ind n ih=>
  by_cases hn:n<t
  · rw[local_small h hn,mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have hu:=ih (n-t) (by omega)
  rw[Nat.sub_add_cancel (by omega)] at hu
  have hw:=hu.trans (Nat.mul_le_mul_left n
   (local_mono (P⊔Ideal.span {g}) x (Nat.sub_le _ _)))
  have hh:=local_near h (n-t)
  rw[Nat.sub_add_cancel (by omega)] at hh
  apply(Nat.mul_le_mul_right t hh).trans
  rw[add_mul,add_mul,mul_comm _ t,add_comm]
  exact Nat.add_le_add_right hw _

theorem site_sum{T:Finset J}{u:J→σ→E}{ord:J→ℕ}
  (hu:Set.InjOn u (T:Set J))(hv:∀z∈T,g∈P⊔thick (u z) (ord z))
  (hl:∀z∈T,ord z≤L)(n:ℕ):
  (∑z∈T,localSize P (u z) n*ord z) ≤
   (n+L)*volume (P⊔Ideal.span {g}) (T.image u) n:=by
 rw[volume,sum_image hu,mul_sum]
 refine sum_le_sum fun z hz=> ?_
 exact(local_product (hv z hz) n).trans
  (Nat.mul_le_mul_right _ (Nat.add_le_add_left (hl z hz) n))

theorem site_degree{T:Finset J}{u:J→σ→E}{ord:J→ℕ}
  (hu:Set.InjOn u (T:Set J))(hp:P.IsPrime)(hd:dim P=1)
  (hg:g∉P)(hv:∀z∈T,g∈P⊔thick (u z) (ord z))
  (hl:∀z∈T,ord z≤L)(n:ℕ):
  (∑z∈T,(localSize P (u z) n:ℚ)*ord z) ≤
   ((n:ℚ)+L)*g.totalDegree*(affineHilbertPolynomial P).leadingCoeff:=by
 have h₁:(∑z∈T,(localSize P (u z) n:ℚ)*ord z) ≤
   ((n:ℚ)+L)*volume (P⊔Ideal.span {g}) (T.image u) n:=by
  exact_mod_cast site_sum hu hv hl n
 obtain⟨h₂,h₃⟩:=principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime hp hg
  le_rfl
 rw[show(affineHilbertPolynomial P).natDegree=1 from hd] at h₂ h₃
 have h₄:=volume_dim_zero _ (show dim (P⊔Ideal.span {g})=0 by exact Nat.eq_zero_of_le_zero h₂)
  (T.image u) n
 rw[mul_assoc]
 refine h₁.trans (mul_le_mul_of_nonneg_left (h₄.trans ?_) (by positivity))
 simpa[Polynomial.leadingCoeff,show(affineHilbertPolynomial P).natDegree=1 from hd] using h₃

end Aster71
end
end

/- AsterSum71 -/
section
/-! Exact discrete antiderivatives for leading-coefficient estimates.
The accumulated coefficient may lie exactly at the allowed bound. -/
set_option maxHeartbeats 750000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Filter Koala73.Geometry
open scoped Classical

variable{d t:ℕ}{V F:ℕ→ℕ}{q c:ℚ}

theorem top_difference(m:ℕ)(t c:ℚ):
  (backwardDifference t (monomial (m+1) c)).coeff m=t*(m+1:ℕ)*c:=by
 by_cases h:c=0
 · simp[h,backwardDifference]
 have H:=coeff_backwardDifference_natDegree_sub_one t (monomial (m+1) c)
 simpa only[natDegree_monomial_eq _ h,Nat.succ_sub_one,leadingCoeff_monomial] using H

theorem summation(t:ℚ)(ht:t≠0)(d:ℕ)
  (P:ℚ[X])(hp:P.natDegree≤d):
  ∃Q:ℚ[X],Q.natDegree≤d+1∧backwardDifference t Q=P ∧
   Q.coeff (d+1)=P.coeff d/(t*(d+1:ℕ)):=by
 induction d using Nat.strong_induction_on generalizing P with
 | ind d ih=>
  let c:=P.coeff d/(t*(d+1:ℕ))
  let M:=monomial (d+1) c
  let R:=P-backwardDifference t M
  have hm:M.natDegree≤d+1:=by unfold M;rw[natDegree_monomial];split<;>omega
  have hr:R.natDegree≤d:=
   (natDegree_sub_le ..).trans (max_le hp ((natDegree_backwardDifference_le ..).trans (by omega)))
  have hc:R.coeff d=0:=by
   unfold R M c
   rw[coeff_sub,top_difference,mul_div_cancel₀ _ (mul_ne_zero ht (by positivity)),sub_self]
  by_cases hz:R=0
  · refine⟨M,hm,(sub_eq_zero.mp hz).symm,by simp[M,c]⟩
  have hh:R.natDegree<d:=lt_of_le_of_ne hr fun e=>
   leadingCoeff_ne_zero.mpr hz (by rw[leadingCoeff,e,hc])
  obtain⟨L,hL,he,_⟩:=ih (d-1) (by omega) R (by omega)
  refine⟨M+L,natDegree_add_le_of_degree_le hm (by omega),?_,?_⟩
  · rw[backwardDifference,map_add,add_sub_add_comm,←backwardDifference,←backwardDifference,he]
    exact add_sub_cancel _ _
  rw[coeff_add,coeff_eq_zero_of_natDegree_lt (by omega:L.natDegree<d+1),add_zero]
  simp[M,c]

theorem accumulate(hv:∀n,V (n+t)≤F (n+t)+V n)
  (hf:Cap F (d-1) c)(ht:0<t)(hd:0<d)
  (he:c≤t*(d:ℚ)*q):Cap V d q:=by
 obtain⟨Q,hq,hc,hf⟩:=hf
 obtain⟨P,hp,hP,hP'⟩:=summation t (by positivity) (d-1) Q hq
 rw[Nat.sub_add_cancel hd] at hp hP'
 obtain⟨N,hN⟩:=eventually_atTop.mp hf
 let diff:=fun n:ℕ=>(V n:ℚ)-P.eval (n:ℚ)
 obtain⟨M,hM⟩:=((Set.finite_Iic (N+t)).image diff).bddAbove
 have hbd (n:ℕ):diff n≤M:=by
  induction n using Nat.strong_induction_on with
  | ind n ih=>
   rcases le_or_gt n (N+t) with hn|hn
   · exact hM (Set.mem_image_of_mem _ (Set.mem_Iic.mpr hn))
   have hvt:(V n:ℚ)≤F n+(V (n-t):ℚ):=by
    have a:=hv (n-t)
    rw[Nat.sub_add_cancel (by omega:t≤n)] at a
    exact_mod_cast a
   have h₁:=hN n (by omega)
   have hh:=ih (n-t) (by omega)
   rw[←hP,eval_backwardDifference,←Nat.cast_sub (by omega:t≤n)] at h₁
   unfold diff at hh ⊢
   linarith only[hvt,h₁,hh]
 refine⟨P+C M,natDegree_add_le_of_degree_le hp (by simp),?_,?_⟩
 · rw[coeff_add,coeff_C_of_ne_zero hd.ne',add_zero,hP',div_le_iff₀ (by positivity),mul_comm q]
   exact hc.trans he
 filter_upwards with n
 rw[eval_add,eval_C,add_comm]
 exact sub_le_iff_le_add.mp (hbd n)

end Aster71
end
end

/- AsterWeighted71 -/
section
/-! Leading terms of weighted sums of local lengths. Orders can be checked
in the quotient at each point, and the bound is exact at the endpoint. -/
set_option maxHeartbeats 800000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

variable{E σ J:Type} [Field E][Finite σ]
 {P:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{w v:J→ℕ}
 {d l:ℕ}{c b:ℚ}{F G:ℕ→ℕ}

theorem cap_mono(h:Cap F d c)(hg:∀n,G n≤F n)(hb:c≤b):Cap G d b:=by
 obtain⟨Q,hq,hc,he⟩:=h
 refine⟨Q,hq,hc.trans hb,?_⟩
 filter_upwards [he] with n hn
 exact(show(G n:ℚ)≤F n by exact_mod_cast hg n).trans hn

theorem cap_scale(h:Cap F d c)(l:ℕ):
  Cap (fun n=>l*F n) d (l*c):=by
 obtain⟨Q,hq,hc,he⟩:=h
 refine⟨Polynomial.C (l:ℚ)*Q,(Polynomial.natDegree_C_mul_le _ _).trans hq,?_,?_⟩
 · rw[Polynomial.coeff_C_mul]
   exact mul_le_mul_of_nonneg_left hc (by positivity)
 filter_upwards [he] with n hn
 rw[Polynomial.eval_mul,Polynomial.eval_C,Nat.cast_mul]
 exact mul_le_mul_of_nonneg_left hn (by positivity)

theorem cap_cancel(h:Cap (fun n=>l*F n) d c)(hl:0<l)(hb:c≤l*b):
  Cap F d b:=by
 obtain⟨Q,hq,hc,he⟩:=h
 refine⟨Polynomial.C (l:ℚ)⁻¹*Q,(Polynomial.natDegree_C_mul_le _ _).trans hq,?_,?_⟩
 · rw[Polynomial.coeff_C_mul,inv_mul_le_iff₀ (by positivity)]
   exact hc.trans hb
 filter_upwards [he] with n hn
 rw[Polynomial.eval_mul,Polynomial.eval_C,le_inv_mul_iff₀ (by positivity)]
 rwa[Nat.cast_mul] at hn

def load(P:Ideal (MvPolynomial σ E))(T:Finset J)(u:J→σ→E)
  (w:J→ℕ)(n:ℕ):= ∑z∈T,w z*localSize P (u z) n

def band(P:Ideal (MvPolynomial σ E))(T:Finset J)(u:J→σ→E)
  (w v:J→ℕ)(n:ℕ):=
 ∑z∈T,w z * ∑i∈range (v z),localSize P (u z) (n+i)

omit [Finite σ] in
theorem load_one(h:Set.InjOn u (T:Set J)):
  load P T u (fun _=>1)=volume P (T.image u):=by
 funext n
 rw[load,volume,sum_image h]
 simp

omit [Finite σ] in
theorem load_scale(l:ℕ):
  load P T u (fun z=>l*w z)=fun n=>l*load P T u w n:=by
 funext n
 rw[load,load,mul_sum]
 simp only[mul_assoc]

omit [Finite σ] in
theorem load_mono(hw:∀z∈T,w z≤v z)(n:ℕ):load P T u w n≤load P T u v n:=
 sum_le_sum fun z hz=>Nat.mul_le_mul_right _ (hw z hz)

theorem load_subadd(g:MvPolynomial σ E)(n:ℕ):
  load P T u w n≤load (P⊔Ideal.span {g}) T u w n+load (P.colon {g}) T u w n:=by
 rw[load,load,load,←sum_add_distrib]
 apply sum_le_sum
 intro z _
 rw[←mul_add]
 exact Nat.mul_le_mul_left _ (by
  simpa[volume] using volume_subadd P g {u z} n)

theorem band_ge(n:ℕ):load P T u (fun z=>w z*v z) n≤band P T u w v n:=by
 apply sum_le_sum
 intro z _
 rw[mul_assoc]
 apply Nat.mul_le_mul_left
 have he:=sum_le_sum (s:=range (v z)) (f:=fun _=>localSize P (u z) n)
  (g:=fun i=>localSize P (u z) (n+i)) (fun i _=>local_mono P (u z) (by omega))
 simpa only[sum_const,card_range,smul_eq_mul] using he

theorem band_step(hv:∀z∈T,g∈P⊔thick (u z) (v z))(hl:∀z∈T,v z≤l)
  (n:ℕ):band P T u w v (n+1) ≤
   load (P⊔Ideal.span {g}) T u w (n+1+l)+band P T u w v n:=by
 rw[band,load,band,←sum_add_distrib]
 apply sum_le_sum
 intro z hz
 rw[←mul_add]
 apply Nat.mul_le_mul_left
 have he:=sum_range_succ' (fun i=>localSize P (u z) (n+i)) (v z)
 rw[sum_range_succ] at he
 have heq:(fun i=>localSize P (u z) (n+(i+1)))=(fun i=>localSize P (u z) (n+1+i)):=by
  funext i
  rw[show n+(i+1)=n+1+i by omega]
 rw[heq] at he
 simp only[Nat.add_zero] at he
 have hi:=local_near (hv z hz) n
 have ht:=local_mono (P⊔Ideal.span {g}) (u z)
  (show n+v z≤n+1+l by have:=hl z hz;omega)
 refine Nat.add_le_add_iff_right.mp (show _+localSize P (u z) n≤_ from ?_)
 rw[←he]
 omega

theorem load_cut(hv:∀z∈T,g∈P⊔thick (u z) (v z))
  (hd:0<d)(h:Cap (load (P⊔Ideal.span {g}) T u w) (d-1) c)
  (hb:c≤d*b):Cap (load P T u (fun z=>w z*v z)) d b:=by
 let l:=T.sup v
 have hh:∀z∈T,v z≤l:=fun z hz=>le_sup hz
 have ha:Cap (band P T u w v) d b:=
  accumulate (t:=1) (F:=fun n=>load (P⊔Ideal.span {g}) T u w (n+l))
   (band_step hv hh) (h.shift l) Dp hd (by simpa using hb)
 exact cap_mono ha band_ge le_rfl

end Aster71
end
end

end
end
section
set_option Elab.async false
set_option linter.all false
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterRect71 -/
section
/-! Consecutive singular orders give simultaneous proportionality for all
completions of the rectangular Taylor coefficient matrix. -/

set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71

open Polynomial Matrix
open scoped Classical

variable{E:Type} [Field E]{V W:Polynomial E}{x d a b m k n:ℕ}

theorem same_pair{v w:Col a b→E}(l:leftPoly v=leftPoly w)
  (r:rightPoly v=rightPoly w):v=w:=by
 have hl:v ∘ Sum.inl=w ∘ Sum.inl:=injective_ofFn a l
 have hr:v ∘ Sum.inr=w ∘ Sum.inr:=injective_ofFn b r
 funext j
 cases j with
 | inl j=>exact congrFun hl j
 | inr j=>exact congrFun hr j

namespace Primitive

variable(p:Primitive V W d x n)

theorem shift_injective(ha:a=x+d+k)(v:Fin k→E)
  (h:shifts p.A p.B a b k *ᵥ v=0):v=0:=by
 have h':p.A*ofFn k v=0:=by
  rw[←read_left (b:=b) p.A p.B v
   (show p.A.natDegree+k≤a from by have:=p.capA;omega),h]
  exact ofFn_zero _
 exact injective_ofFn _ ((mul_eq_zero.mp h').resolve_left p.nonzeroA |>.trans
  (ofFn_zero _).symm)

theorem rectangular(hv:¬Polynomial.X∣V)(ha:a=x+d+k)(hb:b+d=x+k)
  (hm:m=2*x+k)(hp:m≤n)(hk:0<k)(v:Col a b→E):
  tableau V W a b m *ᵥ v=0↔ ∃w,shifts p.A p.B a b k *ᵥ w=v:=by
 have hd:=p.capB
 have hl:p.A.natDegree+k≤a:=by have:=p.capA;omega
 have hr:p.B.natDegree+k≤b:=by omega
 rw[tableau_kernel,hm]
 have H:=p.kernel (L:=leftPoly v) (M:=rightPoly v) hv (by omega) hk
 constructor
 · intro h
   have h₁:(leftPoly v).natDegree<a:=ofFn_natDegree_lt (by omega) _
   have h₂:(rightPoly v).natDegree<b:=ofFn_natDegree_lt (by omega) _
   obtain⟨C,hc,hA,hB⟩:=H.mp ⟨by omega,by omega,h⟩
   refine⟨toFn k C,same_pair ?_ ?_⟩
   · rw[read_left _ _ _ hl,ofFn_comp_toFn_eq_id_of_natDegree_lt hc,hA,mul_comm]
   · rw[read_right _ _ _ hr,ofFn_comp_toFn_eq_id_of_natDegree_lt hc,hB,mul_comm]
 rintro ⟨w,hw⟩
 refine(H.mpr ⟨ofFn k w,ofFn_natDegree_lt hk _,?_,?_⟩).2.2
 · rw[←hw,read_left _ _ _ hl,mul_comm]
 · rw[←hw,read_right _ _ _ hr,mul_comm]

theorem multiplier(hv:¬Polynomial.X∣V)(ha:a=x+d+k)(hb:b+d=x+k)
  (hm:m=2*x+k)(hp:m≤n)(hk:0<k)(e:(Fin m ⊕ Fin k) ≃ Col a b):
  ∃c:E,c≠0∧ ∀N:Matrix (Fin k) (Col a b) E,
   stackDet e (tableau V W a b m) N=c*(N*shifts p.A p.B a b k).det:=
 stack_factor e _ _ (p.rectangular hv ha hb hm hp hk) (p.shift_injective ha)

end Primitive
end Aster71
end
end

/- AsterDen71 -/
section
/-! Nonvanishing of the denominator of a primitive Padé pair at the center,
and nonempty support among grid sites. -/
set_option maxHeartbeats 750000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset
open scoped Classical

variable{E F J:Type} [Field E][Field F][Fintype J][DecidableEq J]
 {x w:J→E}{D n t d k:ℕ}{ρ:E →+* F}
 {V W A B:Polynomial F}

namespace Duo

variable(g:Duo x w univ D)

theorem unit_at_zero(hx:∀i,x i≠0):
  eval 0 g.P*eval 0 g.S-eval 0 g.Q*eval 0 g.R≠0:=by
 rw[←eval_mul,←eval_mul,←eval_sub,g.det,locator,eval_prod]
 exact prod_ne_zero_iff.mpr fun i _=>by
  rw[eval_sub,eval_X,eval_C,zero_sub]
  exact neg_ne_zero.mpr (hx _)

theorem mix_independent(hx:∀i,x i≠0)
  (hp:eval 0 (g.mixP ρ A B)=0)(hq:eval 0 (g.mixQ ρ A B)=0):
  eval 0 A=0∧eval 0 B=0:=by
 let D:=g.lift ρ
 have hh:=D.unit_at_zero (fun i=>(map_ne_zero_iff ρ ρ.injective).mpr (hx i))
 change eval 0 (D.P*A+D.R*B)=0 at hp
 change eval 0 (D.Q*A+D.S*B)=0 at hq
 rw[eval_add,eval_mul,eval_mul] at hp hq
 constructor
 · apply mul_left_cancel₀ hh
   rw[mul_zero]
   linear_combination eval 0 D.S*hp-eval 0 D.R*hq
 · apply mul_left_cancel₀ hh
   rw[mul_zero]
   linear_combination eval 0 D.P*hq-eval 0 D.Q*hp

theorem mix_degree(ρ:E →+* F)(A B:Polynomial F)
  (ha:g.a+A.natDegree≤n)(hb:g.b+B.natDegree≤n)
  (hq:g.mixQ ρ A B≠0):
  (g.mixQ ρ A B).natDegree+D≤n:=by
 have H:Fit D n (g.mixP ρ A B) (g.mixQ ρ A B):=
  (g.lift ρ).fitL.combine (g.lift ρ).fitR A B ha hb
 exact H.den.resolve_left hq

theorem active(hx:Function.Injective x)
  (ha:g.a+A.natDegree≤n)(hb:g.b+B.natDegree≤n)
  (hq:g.mixQ ρ A B≠0)(hn:n<Fintype.card J+D):
  (g.retained ρ A B).Nonempty:=by
 by_contra hempty
 have hall (i:J) (_:i∈(univ:Finset J)):eval ((ρ ∘ x) i) (g.mixQ ρ A B)=0:=
  not_not.mp fun h=>hempty ⟨i,(g.mem_retained _ _ _ _).mpr h⟩
 have hh:=Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hq
  (ρ.injective.comp hx).injOn hall
 rw[card_univ] at hh
 have:=g.mix_degree _ _ _ ha hb hq
 omega

end Duo

theorem Primitive.mix_nonzero(p:Primitive V W d t n)(g:Duo x w univ D)
  (ρ:E →+* F)(u:F)(hx:∀i,x i≠0)(hn:0<n)
  (hv:eval 0 V=eval 0 (g.P.map ρ)-u*eval 0 (g.Q.map ρ))
  (hw:eval 0 W=eval 0 (g.R.map ρ)-u*eval 0 (g.S.map ρ)):
  g.mixQ ρ p.A p.B≠0:=by
 have hc:eval 0 (V*p.A+W*p.B)=0:=by
  obtain⟨G,hG⟩:=p.contact
  rw[hG,eval_mul,eval_pow,eval_X,zero_pow hn.ne',zero_mul]
 rw[eval_add,eval_mul,eval_mul,hv,hw] at hc
 intro h
 have hq:eval 0 (g.mixQ ρ p.A p.B)=0:=by rw[h,eval_zero]
 have hp:eval 0 (g.mixP ρ p.A p.B)=0:=by
  unfold Duo.mixQ at hq
  unfold Duo.mixP
  rw[eval_add,eval_mul,eval_mul] at hq ⊢
  linear_combination hc+u*hq
 obtain⟨hA,hB⟩:=g.mix_independent hx hp hq
 obtain⟨L,M,hLM⟩:=p.gcd
 have he:=congrArg (eval (0:F)) hLM
 rw[eval_add,eval_mul,eval_mul,hA,hB,mul_zero,mul_zero,zero_add,eval_one] at he
 exact zero_ne_one he

end Aster71
end
end

/- AsterPrice71 -/
section
/-! Costs of consecutive rows, shifted columns, and distinct selected Taylor
coefficients. All formulas are integral at both endpoints. -/
set_option maxHeartbeats 750000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset
open scoped Classical

variable{x d m a b k e:ℕ}

def ladder(m:ℕ):= ∑i:Fin m,i.val
def baseWeight(a b:ℕ):= ∑j:Col a b,index j
def tailWeight(e k:ℕ):=k*e+ladder k
def tariff(d x k e:ℕ):=x*x-d*d+k*e

theorem ladder_eq(m:ℕ):2*ladder m+m=m*m:=by
 rw[ladder,Fin.sum_univ_eq_sum_range (fun i=>i),mul_comm,sum_range_id_mul_two]
 cases m<;>simp only[Nat.succ_sub_one,Nat.zero_sub]<;>ring

theorem base_eq(a b:ℕ):baseWeight a b=ladder a+ladder b:=by
 rw[baseWeight,Fintype.sum_sum_type]
 rfl

theorem sum_lower(s:Finset ℕ):
  s.card*s.card≤2*(∑i∈s,i)+s.card:=by
 induction s using Finset.induction_on_max with
 | empty=>simp
 | insert i s h ih=>
  have hn:i∉s:=fun hi=>(h _ hi).false
  have hs:s⊆range i:=fun j hj=>mem_range.mpr (h j hj)
  have hc:s.card≤ i:=by simpa using card_le_card hs
  rw[card_insert_of_notMem hn,sum_insert hn]
  nlinarith only[hc,ih]

theorem tail_le(f:Fin k→Fin (e+k))(hf:Function.Injective f):
  (∑i,(f i).val)≤tailWeight e k:=by
 let g:=fun i=>e+k-1-(f i).val
 have hg:Function.Injective g:=by
  intro i j h
  apply hf
  apply Fin.ext
  unfold g at h
  have:=(f i).isLt
  have:=(f j).isLt
  omega
 have hlo:=sum_lower (univ.image g)
 rw[card_image_of_injective _ hg,card_univ,Fintype.card_fin,sum_image hg.injOn] at hlo
 have ht:(∑i,(f i).val)+(∑i,g i)+k=k*(e+k):=by
  have ht:(∑i,((f i).val+g i+1))= ∑_:Fin k,(e+k):=by
   exact sum_congr rfl fun i _=>by unfold g;have:=(f i).isLt;omega
  simpa[sum_add_distrib] using ht
 unfold tailWeight
 nlinarith only[hlo,ht,ladder_eq k]

theorem price_identity(ha:a=x+d+k)(hb:b+d=x+k)
  (hm:m=2*x+k)(hd:d≤x)(e:ℕ):
  ladder m+tailWeight e k=baseWeight a b+tariff d x k e:=by
 rw[base_eq,tailWeight,tariff]
 have hx:x*x-d*d+d*d=x*x:=Nat.sub_add_cancel (Nat.mul_le_mul hd hd)
 have ha₂:=congrArg (fun i:ℕ=>i*i) ha
 have hm₂:=congrArg (fun i:ℕ=>i*i) hm
 have hb':b*b+2*d*(x+k)=(x+k)*(x+k)+d*d:=by
  rw[←hb]
  ring
 nlinarith only[hx,ha,hb,hm,ha₂,hm₂,hb',ladder_eq a,ladder_eq b,
  ladder_eq m,ladder_eq k]

theorem square_identity(hd:d≤x):
  ladder (x+d+(x-d))=baseWeight (x+d) (x-d)+(x*x-d*d):=by
 have h:=price_identity (a:=x+d) (b:=x-d) (k:=0) (m:=x+d+(x-d))
  (by omega) (by omega) (by omega) hd 0
 simpa[tailWeight,tariff,show ladder 0=0 by simp[ladder]] using h

end Aster71
end
end

/- AsterWeight71 -/
section
/-! Weighted costs of Taylor determinants. A nonzero matrix term uses each
column once and therefore recovers every column shift. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical

variable{E σ I:Type} [Field E][Fintype I][DecidableEq I]{w:σ→ℕ}
 {c s n d x a b r q i j:ℕ}

def Priced(w:σ→ℕ)(c s i j:ℕ)(p:MvPolynomial σ E):Prop:=
 p≠0→j≤ i∧WeightCap w ((i-j)*c+s) p

theorem price_det{M:Matrix I I (MvPolynomial σ E)}(u v h:I→ℕ)
  (hh:∀i j,Priced w c (h i) (u i) (v j) (M i j))
  (hu:(∑i,u i)≤r + ∑i,v i)(ht:(∑i,h i)≤q):
  WeightCap w (r*c+q) M.det:=by
 rw[det_apply']
 refine WeightCap.sum fun π _=> ?_
 rw[←map_intCast (MvPolynomial.C (σ:=σ) (R:=E))]
 refine WeightCap.scal ?_ _
 by_cases he: ∏i,M (π i) i=0
 · rw[he]
   exact WeightCap.zero
 have hc (i:I):=hh (π i) i (prod_ne_zero_iff.mp he i (mem_univ i))
 apply(WeightCap.prod (fun i _=>(hc i).2)).mono
 rw[sum_add_distrib,←sum_mul,Equiv.sum_comp π h]
 refine Nat.add_le_add (Nat.mul_le_mul_right c ?_) ht
 have hu':(∑i,(u (π i)-v i))+(∑i,v i)≤r + ∑i,v i:=by
  rw[←sum_add_distrib]
  simp_rw [fun i=>Nat.sub_add_cancel (hc i).1]
  rwa[Equiv.sum_comp π u]
 omega

structure Budget(w:σ→ℕ) (c s n:ℕ) (V W:Polynomial (MvPolynomial σ E)):Prop where
 left:∀i<n,WeightCap w (i*c+s) (V.coeff i)
 right:∀i<n,WeightCap w (i*c+s) (W.coeff i)

variable{V W:Polynomial (MvPolynomial σ E)}

theorem price_shift(h:∀i<n,WeightCap w (i*c+s) (V.coeff i))(hi:i<n):
  Priced w c s i j ((V*Polynomial.X^j).coeff i):=by
 rw[coeff_mul_X_pow']
 split_ifs with hj
 · exact fun _=>⟨hj,h _ (by omega)⟩
 exact fun hn=>(hn rfl).elim

theorem Budget.row(h:Budget w c s n V W)(hi:i<n)(j:Col a b):
  Priced w c s i (index j) (shiftRow V W i j):=by
 cases j with
 | inl j=>exact price_shift h.left hi
 | inr j=>exact price_shift h.right hi

theorem Budget.square(h:Budget w c s n V W)(hd:d≤x)(hn:2*x≤n):
  WeightCap w ((x*x-d*d)*c+2*x*s) (Aster71.square V W (x+d) (x-d)).det:=by
 refine price_det (fun i=>(finSumFinEquiv i).val) index (fun _=>s)
  (fun i j=>h.row ((finSumFinEquiv i).isLt.trans_le (by omega)) j) ?_ ?_
 · rw[Equiv.sum_comp finSumFinEquiv Fin.val]
   exact le_of_eq ((square_identity hd).trans (add_comm _ _))
 · rw[sum_const,card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
    smul_eq_mul,show x+d+(x-d)=2*x by omega]

end Aster71
end
end

/- AsterPanel71 -/
section
/-! Clearing a common denominator in all Taylor coefficients only rescales
the prescribed rows and columns. This holds after every specialization with
a nonzero denominator. -/
set_option maxHeartbeats 750000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open Polynomial Matrix Finset
open scoped Classical

variable{R E:Type} [CommRing R][Field E]{m n a b k:ℕ}
 {φ:R →+* E}{D:R}{V W:Polynomial R}{P Q:Polynomial E}

structure Presents(φ:R →+* E) (D:R) (V W:Polynomial R)
  (P Q:Polynomial E)(m:ℕ):Prop where
 unit:φ D≠0
 left:∀i< m,φ (V.coeff i)=(φ D)^i*P.coeff i
 right:∀i< m,φ (W.coeff i)=(φ D)^i*Q.coeff i

def panel(D:R)(V W:Polynomial R)(a b m:ℕ):
  Matrix (Fin m) (Col a b) R:=
 Matrix.of fun i j=>D^index j*shiftRow V W i j

def weighed(D:R)(V W:Polynomial R)(a b:ℕ):
  Matrix (Col a b) (Col a b) R:=
 Matrix.of fun i j=>D^index j*square V W a b i j

theorem det_weighed:
  (weighed D V W a b).det =
   (∏j:Col a b,D^index j)*(square V W a b).det:=
 Matrix.det_mul_row _ _

theorem short_shift(h:∀i< m,φ (V.coeff i)=(φ D)^i*P.coeff i)
  {i:ℕ}(hi:i< m)(j:ℕ):
  φ (D^j*(V*Polynomial.X^j).coeff i) =
   (φ D)^i*(P*Polynomial.X^j).coeff i:=by
 rw[coeff_mul_X_pow',coeff_mul_X_pow',map_mul,map_pow]
 by_cases hh:j≤ i
 · rw[ite_eq_left hh,ite_eq_left hh,h _ (by omega),←mul_assoc,←pow_add,Nat.add_sub_of_le hh]
 rw[ite_eq_right hh,ite_eq_right hh,map_zero,mul_zero,mul_zero]

namespace Presents
variable(h:Presents φ D V W P Q n)

include h in
theorem row{i:ℕ}(hi:i<n)(j:Col a b):
  φ (D^index j*shiftRow V W i j)=(φ D)^i*shiftRow P Q i j:=by
 cases j with
 | inl j=>exact short_shift h.left hi j
 | inr j=>exact short_shift h.right hi j

include h in
theorem square_det(hn:a+b≤n):
  φ (∏j:Col a b,D^index j)*φ (square V W a b).det =
   (∏i:Col a b,(φ D)^(finSumFinEquiv i).val)*(square P Q a b).det:=by
 rw[←map_mul, ←det_weighed,RingHom.map_det,←det_mul_column]
 congr 1
 ext i j
 exact h.row ((finSumFinEquiv i).isLt.trans_le hn) j

include h in
theorem square_zero(hn:a+b≤n):
  φ (square V W a b).det=0↔(square P Q a b).det=0:=by
 have hd₁:φ (∏j:Col a b,D^index j)≠0:=by
  rw[map_prod]
  exact prod_ne_zero_iff.mpr fun i _=>by rw[map_pow];exact pow_ne_zero _ h.unit
 have hd₂:(∏i:Col a b,(φ D)^(finSumFinEquiv i).val)≠0:=
  prod_ne_zero_iff.mpr fun i _=>pow_ne_zero _ h.unit
 have hc:=congrArg (· = 0) (h.square_det hn)
 simpa only[mul_eq_zero,hd₁,hd₂,false_or] using Iff.of_eq hc

include h in
theorem stack_det(hn:m≤n)(e:(Fin m ⊕ Fin k) ≃ Col a b)
  (N:Matrix (Fin k) (Col a b) R):
  φ (stackDet e (panel D V W a b m) N) =
   (∏i:Fin m,(φ D)^i.val)*stackDet e (tableau P Q a b m) (N.map φ):=by
 let v:Fin m ⊕ Fin k→E:=Sum.elim (fun i=>(φ D)^i.val) (fun _=>1)
 have hp:(∏i:Fin m,(φ D)^i.val)= ∏i,v i:=by
  simp[Fintype.prod_sum_type,v]
 rw[hp,stackDet,stackDet,RingHom.map_det, ←det_mul_column]
 congr 1
 ext i j
 cases i with
 | inl i=>exact h.row (i.isLt.trans_le hn) (e j)
 | inr i=>
  change φ (N i (e j))=1*φ (N i (e j))
  simp

end Presents
end Aster71
end
end

/- AsterLaplace71 -/
section
/-! Row expansion for rectangular completions. Terms with a repeated
selected row vanish. -/
set_option maxHeartbeats 750000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open Matrix Finset
open scoped Classical

variable{R I J U V:Type} [CommRing R][Fintype I][Fintype J][Fintype V]
 [DecidableEq I][DecidableEq J]

theorem stack_transpose(e:(I ⊕ J) ≃ U)(M:Matrix I U R)(N:Matrix J U R):
  stackDet e M N=((fromRows M N).submatrix id e).transpose.det:=
 (det_transpose _).symm

theorem stack_sum(e:(I ⊕ J) ≃ U)(M:Matrix I U R)
  (B:Matrix J V R)(A:Matrix V U R):
  stackDet e M (B*A) =
   ∑f:J→V,(∏i,B i (f i))*stackDet e M (A.submatrix f id):=by
 simp only[stack_transpose,det_apply',transpose_apply,submatrix_apply,id_eq,
  Fintype.prod_sum_type,fromRows_apply_inl,fromRows_apply_inr,Matrix.mul_apply]
 simp_rw [prod_univ_sum (fun _:J=>(univ:Finset V)) (fun j v=>B j v*A v _),
  Fintype.piFinset_univ,mul_sum]
 rw[sum_comm]
 refine sum_congr rfl fun f _=> ?_
 refine sum_congr rfl fun π _=> ?_
 rw[prod_mul_distrib]
 ring

omit [Fintype V] in
theorem stack_repeat(e:(I ⊕ J) ≃ U)(M:Matrix I U R)
  (A:Matrix V U R){f:J→V}(h:¬Function.Injective f):
  stackDet e M (A.submatrix f id)=0:=by
 unfold Function.Injective at h
 push Not at h
 obtain⟨i,j,he,hij⟩:=h
 have hne:(Sum.inr i:I ⊕ J)≠Sum.inr j:=fun hh=>hij (Sum.inr.inj hh)
 unfold stackDet
 apply Matrix.det_zero_of_row_eq hne
 funext l
 simp only[submatrix_apply,id_eq,fromRows_apply_inr,he]

end Aster71
end
end

/- AsterSelect71 -/
section
/-! Exact denominator removal on every selection of distinct extra rows.
No factorization of complementary minors is required. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open Matrix Polynomial Finset
open scoped Classical

variable{R:Type} [CommRing R]{m n a b k t:ℕ}

theorem row_high(U V:Polynomial R)(j:Col a b)(i:ℕ)(hi:i< index j):
  shiftRow U V i j=0:=by
 cases j with
 | inl j=>
  change (U*Polynomial.X^(j:ℕ)).coeff i=0
  rw[coeff_mul_X_pow',ite_eq_right (show ¬ j.val≤ i from not_le.mpr hi)]
 | inr j=>
  change (V*Polynomial.X^(j:ℕ)).coeff i=0
  rw[coeff_mul_X_pow',ite_eq_right (show ¬ j.val≤ i from not_le.mpr hi)]

def selected(D:R)(U V:Polynomial R)(a b:ℕ)(f:Fin k→Fin n):
  Matrix (Fin k) (Col a b) R:=
 Matrix.of fun i j=>D^((f i).val-index j)*shiftRow U V (f i) j

theorem selected_entry(D:R)(U V:Polynomial R)(f:Fin k→Fin n)
  (i:Fin k)(j:Col a b):
  D^index j*selected D U V a b f i j =
   D^(f i).val*tableau U V a b n (f i) j:=by
 change D^index j*(D^((f i).val-index j)*shiftRow U V (f i) j)=_*shiftRow U V (f i) j
 rcases le_or_gt (index j) (f i).val with h|h
 · rw[←mul_assoc,←pow_add,Nat.add_sub_of_le h]
 rw[row_high _ _ _ _ h,mul_zero,mul_zero,mul_zero]

theorem selected_scale(e:(Fin m ⊕ Fin k) ≃ Col a b)
  (D:R)(P Q U V:Polynomial R)(f:Fin k→Fin n):
  D^baseWeight a b*stackDet e (tableau P Q a b m) (selected D U V a b f) =
  D^(∑i,(f i).val)*stackDet e (panel D P Q a b m)
   ((tableau U V a b n).submatrix f id):=by
 let g:Fin m ⊕ Fin k→R:=Sum.elim (fun _=>1) (fun i=>D^(f i).val)
 let h:Fin m ⊕ Fin k→R:=fun i=>D^index (e i)
 have hg:D^(∑i,(f i).val)= ∏i,g i:=by
  simp[g,Fintype.prod_sum_type,prod_pow_eq_pow_sum]
 have hh:D^baseWeight a b= ∏i,h i:=by
  unfold h baseWeight
  rw[prod_pow_eq_pow_sum,Equiv.sum_comp e index]
 rw[hh,hg,stackDet,stackDet,←det_mul_row,←det_mul_column]
 congr 1
 ext i j
 cases i with
 | inl i=>
  change D^index (e j)*shiftRow P Q i (e j)=1*(D^index (e j)*shiftRow P Q i (e j))
  rw[one_mul]
 | inr i=>exact selected_entry D U V f i (e j)

def cleaned(e:(Fin m ⊕ Fin k) ≃ Col a b)
  (D:R)(P Q U V:Polynomial R)(B:Matrix (Fin k) (Fin (t+k)) R):R:=
 ∑f:Fin k→Fin (t+k),if Function.Injective f then
  (∏i,B i (f i))*(D^(tailWeight t k - ∑i,(f i).val) *
   stackDet e (tableau P Q a b m) (selected D U V a b f)) else 0

theorem cleaned_scale(e:(Fin m ⊕ Fin k) ≃ Col a b)
  (D:R)(P Q U V:Polynomial R)(B:Matrix (Fin k) (Fin (t+k)) R):
  D^baseWeight a b*cleaned e D P Q U V B =
   D^tailWeight t k*stackDet e (panel D P Q a b m) (B*tableau U V a b (t+k)):=by
 rw[cleaned,stack_sum,mul_sum,mul_sum]
 refine sum_congr rfl fun f _=> ?_
 split_ifs with hf
 · rw[mul_left_comm (D^baseWeight a b),mul_left_comm (D^baseWeight a b),selected_scale,
    ←mul_assoc (D^_) (D^_),←pow_add,Nat.sub_add_cancel (tail_le f hf),mul_left_comm]
 rw[stack_repeat _ _ _ hf,mul_zero,mul_zero,mul_zero]

end Aster71
end
end

/- AsterTail71 -/
section
/-! Adjoined Taylor rows and a truncated scalar stream. On a shifted kernel,
a Taylor completion has determinant equal to a power of one evaluation. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open Polynomial Matrix Finset
open scoped Classical

variable{E:Type} [Field E]{m n a b k:ℕ}

def pairColumns(U V:Polynomial E){a b:ℕ}:Col a b→ Polynomial E:=
 Sum.elim (fun j=>U*Polynomial.X^(j:ℕ)) (fun j=>V*Polynomial.X^(j:ℕ))

def completion(U V:Polynomial E)(L:Fin k→ Polynomial E →ₗ[E] E)(a b:ℕ):
  Matrix (Fin k) (Col a b) E:=
 Matrix.of fun i j=>L i (pairColumns U V j)

def jetRow(c:E)(i:ℕ):Polynomial E →ₗ[E] E:=
 lcoeff E i ∘ₗ taylor c

def jetBlock(P:Polynomial E)(c:E)(k:ℕ):Matrix (Fin k) (Fin k) E:=
 Matrix.of fun i j=>(taylor c (P*Polynomial.X^(j:ℕ))).coeff i

theorem block_det(P:Polynomial E)(c:E)(k:ℕ):
  (jetBlock P c k).det=(eval c P)^k:=by
 let L:=Matrix.of fun i j:Fin k=>(taylor c P*Polynomial.X^(j:ℕ)).coeff i
 let U:=Matrix.of fun i j:Fin k=>(taylor c (Polynomial.X^(j:ℕ):Polynomial E)).coeff i
 have hL:L.IsLowerTriangular:=by
  intro i j h
  change i.val<j.val at h
  rw[show L i j=_ from Matrix.of_apply _ _ _,coeff_mul_X_pow',ite_eq_right (by omega)]
 have hU:U.IsUpperTriangular:=by
  intro i j h
  change j.val< i.val at h
  exact coeff_eq_zero_of_natDegree_lt (by rw[natDegree_taylor,natDegree_X_pow];exact h)
 have mU (i:Fin k):U i i=1:=by
  have h:=coeff_taylor_natDegree c (Polynomial.X^(i:ℕ):Polynomial E)
  rw[natDegree_X_pow,leadingCoeff_X_pow] at h
  exact h
 have mL (i:Fin k):L i i=eval c P:=by
  dsimp only[L,Matrix.of_apply]
  rw[coeff_mul_X_pow',ite_eq_left le_rfl,Nat.sub_self,taylor_coeff_zero]
 have h:jetBlock P c k=L*U:=by
  ext i j
  rw[Matrix.mul_apply,jetBlock,Matrix.of_apply,taylor_mul]
  change _= ∑r:Fin k,(taylor c P*Polynomial.X^(r:ℕ)).coeff i *
   toFn k (taylor c (Polynomial.X^(j:ℕ):Polynomial E)) r
  rw[row_sum,ofFn_comp_toFn_eq_id_of_natDegree_lt
   (by rw[natDegree_taylor,natDegree_X_pow];exact j.isLt)]
 rw[h,det_mul,det_of_isLowerTriangular L hL,det_of_isUpperTriangular hU]
 simp[mL,mU]

theorem functional_sum(L:Polynomial E →ₗ[E] E)(P:Polynomial E)(v:Fin a→E):
  ∑j:Fin a,L (P*Polynomial.X^(j:ℕ))*v j =
   L (P*Polynomial.ofFn a v):=by
 rw[ofFn_eq_sum_monomial,mul_sum,map_sum]
 apply sum_congr rfl
 intro j _
 rw[←C_mul_X_pow_eq_monomial,mul_left_comm, ←smul_eq_C_mul,map_smul,smul_eq_mul,mul_comm]

theorem functional_pair(L:Polynomial E →ₗ[E] E)(U V:Polynomial E)
  (v:Col a b→E):
  (fun j=>L (pairColumns U V j)) ⬝ᵥ v=L (U*leftPoly v+V*rightPoly v):=by
 rw[dotProduct,Fintype.sum_sum_type,map_add]
 exact congrArg₂ (· + ·) (functional_sum L U (v ∘ Sum.inl)) (functional_sum L V (v ∘ Sum.inr))

theorem completion_mul(A B U V:Polynomial E)(L:Fin k→ Polynomial E →ₗ[E] E)
  (ha:A.natDegree+k≤a)(hb:B.natDegree+k≤b)(i j:Fin k):
  (completion U V L a b*shifts A B a b k) i j =
   L i ((U*A+V*B)*Polynomial.X^(j:ℕ)):=by
 let v:=(shifts A B a b k).col j
 have hA:leftPoly v=A*Polynomial.X^(j:ℕ):=by
  change ofFn a (toFn a (A*Polynomial.X^(j:ℕ)))=_
  apply ofFn_comp_toFn_eq_id_of_natDegree_lt
  exact natDegree_mul_le.trans_lt (by rw[natDegree_X_pow];omega)
 have hB:rightPoly v=B*Polynomial.X^(j:ℕ):=by
  change ofFn b (toFn b (B*Polynomial.X^(j:ℕ)))=_
  apply ofFn_comp_toFn_eq_id_of_natDegree_lt
  exact natDegree_mul_le.trans_lt (by rw[natDegree_X_pow];omega)
 change (fun j=>L i (pairColumns U V j)) ⬝ᵥ v=_
 rw[functional_pair,hA,hB,add_mul,mul_assoc,mul_assoc V]

theorem jet_completion(A B U V:Polynomial E)(c:E)
  (ha:A.natDegree+k≤a)(hb:B.natDegree+k≤b):
  (completion U V (fun i:Fin k=>jetRow c i) a b*shifts A B a b k).det =
   (eval c (U*A+V*B))^k:=by
 rw[←block_det]
 congr 1
 ext i j
 exact completion_mul A B U V _ ha hb i j

end Aster71
end
end

/- AsterStream71 -/
section
/-! A single truncated scalar series can be used in all the adjoined rows.
The alternative presentations agree on the shift kernel to every requested
Taylor order. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open Polynomial Matrix Finset
open scoped Classical

variable{E F:Type} [Field E][Field F]{m n a b k:ℕ}

def trim(n:ℕ):Polynomial E →ₗ[E] Polynomial E:=ofFn n ∘ₗ toFn n

theorem trim_coeff(P:Polynomial E){i:ℕ}(hi:i<n):
  (trim n P).coeff i=P.coeff i:=by
 rw[trim,LinearMap.comp_apply,ofFn_coeff_eq_val_of_lt _ hi]
 rfl

theorem trim_high(P:Polynomial E){i:ℕ}(hi:n≤ i):
  (trim n P).coeff i=0:=ofFn_coeff_eq_zero_of_ge _ hi

theorem trim_map(P:Polynomial E)(φ:E →+* F):
  (trim n P).map φ=trim n (P.map φ):=by
 ext i
 rw[coeff_map]
 by_cases hi:i<n
 · rw[trim_coeff _ hi,trim_coeff _ hi,coeff_map]
 rw[trim_high _ (le_of_not_gt hi),trim_high _ (le_of_not_gt hi),map_zero]

theorem trim_low{P:Polynomial E}(h:P.natDegree<n):
  trim n P=P:=ofFn_comp_toFn_eq_id_of_natDegree_lt h

theorem trim_dvd{P Q:Polynomial E}(h:Polynomial.X^n∣P-Q):
  trim n P=trim n Q:=by
 ext i
 by_cases hi:i<n
 · have hh:=X_pow_dvd_iff.mp h i hi
   rw[trim_coeff _ hi,trim_coeff _ hi]
   rwa[coeff_sub,sub_eq_zero] at hh
 rw[trim_high _ (le_of_not_gt hi),trim_high _ (le_of_not_gt hi)]


def stream(U V:Polynomial E)(c:E)(a b n k:ℕ):=
 completion U V (fun i:Fin k=>jetRow c i ∘ₗ trim n) a b

theorem stream_entry(U V:Polynomial E)(c:E)(i:Fin k)(j:Col a b):
  stream U V c a b n k i j =
   ∑l:Fin n,jetRow c i (Polynomial.X^(l:ℕ))*shiftRow U V l j:=by
 change jetRow c i (ofFn n (toFn n (pairColumns U V j)))=_
 rw[ofFn_eq_sum_monomial,map_sum]
 apply sum_congr rfl
 intro l _
 rw[←C_mul_X_pow_eq_monomial,←smul_eq_C_mul,map_smul,smul_eq_mul,mul_comm]
 cases j<;>rfl

theorem pairColumns_map(U V:Polynomial E)(φ:E →+* F)(j:Col a b):
  (pairColumns U V j).map φ=pairColumns (U.map φ) (V.map φ) j:=by
 cases j<;>simp[pairColumns]

theorem stream_map(U V:Polynomial E)(c:E)(φ:E →+* F):
  (stream U V c a b n k).map φ =
   stream (U.map φ) (V.map φ) (φ c) a b n k:=by
 ext i j
 change φ ((taylor c (trim n (pairColumns U V j))).coeff i) =
  (taylor (φ c) (trim n (pairColumns (U.map φ) (V.map φ) j))).coeff i
 rw[←coeff_map,map_taylor,trim_map,pairColumns_map]

theorem jet_map(U V:Polynomial E)(c:E)(φ:E →+* F):
  (completion U V (fun i:Fin k=>jetRow c i) a b).map φ =
   completion (U.map φ) (V.map φ) (fun i=>jetRow (φ c) i) a b:=by
 ext i j
 change φ ((taylor c (pairColumns U V j)).coeff i) =
  (taylor (φ c) (pairColumns (U.map φ) (V.map φ) j)).coeff i
 rw[←coeff_map,map_taylor,pairColumns_map]

theorem stream_det(A B U V G:Polynomial E)(c:E)
  (ha:A.natDegree+k≤a)(hb:B.natDegree+k≤b)
  (hz:G.natDegree+k≤n)(he:Polynomial.X^n∣U*A+V*B-G):
  (stream U V c a b n k*shifts A B a b k).det=(eval c G)^k:=by
 rw[←block_det]
 congr 1
 ext i j
 rw[stream,completion_mul _ _ _ _ _ ha hb,LinearMap.comp_apply]
 have hd:Polynomial.X^n∣(U*A+V*B)*Polynomial.X^(j:ℕ)-G*Polynomial.X^(j:ℕ):=by
  rw[←sub_mul]
  exact dvd_mul_of_dvd_left he _
 rw[trim_dvd hd,trim_low (natDegree_mul_le.trans_lt (by rw[natDegree_X_pow];omega))]
 rfl

end Aster71
end
end

/- AsterCost71 -/
section
/-! The cleaned determinant has a charge of one short block per additional row. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical

variable{E σ:Type} [Field E]{w:σ→ℕ}{D:MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}{d x k a b m n t c s:ℕ}

def jetMatrix(u:E)(k n:ℕ):Matrix (Fin k) (Fin n) E:=
 Matrix.of fun i j=>jetRow u i (Polynomial.X^(j:ℕ))

theorem shift_map{R S:Type} [CommRing R][CommRing S](φ:R →+* S)
  (U V:Polynomial R)(i:ℕ)(j:Col a b):
  shiftRow (U.map φ) (V.map φ) i j=φ (shiftRow U V i j):=by
 cases j<;>simp[shiftRow,←coeff_map]

theorem stream_matrix(U V:Polynomial E)(u:E):
  (jetMatrix u k n).map MvPolynomial.C *
   tableau (U.map MvPolynomial.C) (V.map MvPolynomial.C) a b n =
   (stream U V u a b n k).map (MvPolynomial.C (σ:=σ)):=by
 ext i j:1
 rw[Matrix.mul_apply,Matrix.map_apply,stream_entry,map_sum]
 refine sum_congr rfl fun l _=> ?_
 rw[map_mul,tableau,Matrix.of_apply,shift_map]
 rfl

def witness(e:(Fin m ⊕ Fin k) ≃ Col a b)
  (D:MvPolynomial σ E)(P Q:Polynomial (MvPolynomial σ E))
  (t:ℕ)(U V:Polynomial E)(u:E):=
 cleaned e D P Q (U.map MvPolynomial.C) (V.map MvPolynomial.C)
  ((jetMatrix u k (t+k)).map MvPolynomial.C)

theorem witness_scale(e:(Fin m ⊕ Fin k) ≃ Col a b)
  (U V:Polynomial E)(u:E):
  D^baseWeight a b*witness e D P Q t U V u =
   D^tailWeight t k*stackDet e (panel D P Q a b m)
    ((stream U V u a b (t+k) k).map MvPolynomial.C):=by
 rw[witness,cleaned_scale,stream_matrix]

theorem selected_price(hD:WeightCap w c D)(U V:Polynomial E)
  (f:Fin k→Fin n)(i:Fin k)(j:Col a b):
  Priced w c 0 (f i) (index j)
   (selected D (U.map MvPolynomial.C) (V.map MvPolynomial.C) a b f i j):=by
 rw[selected,Matrix.of_apply,shift_map]
 intro h
 refine⟨?_,(hD.pow _).mul (WeightCap.const _)⟩
 by_contra! hn
 rw[row_high _ _ _ _ hn,map_zero,mul_zero] at h
 contradiction

theorem Budget.selected(h:Budget w c s n P Q)(hD:WeightCap w c D)
  (e:(Fin m ⊕ Fin k) ≃ Col a b)(U V:Polynomial E)(hm:m≤n)
  {r:ℕ}(f:Fin k→Fin (t+k))
  (hur:ladder m+(∑i,(f i).val)≤r+baseWeight a b):
  WeightCap w (r*c+m*s)
   (stackDet e (tableau P Q a b m)
    (Aster71.selected D (U.map MvPolynomial.C) (V.map MvPolynomial.C) a b f)):=by
 let L:Fin m ⊕ Fin k→ℕ:=Sum.elim Fin.val (fun i=>(f i).val)
 let J:Fin m ⊕ Fin k→ℕ:=Sum.elim (fun _=>s) (fun _=>0)
 refine price_det L (fun i=>index (e i)) J ?_ ?_ ?_
 · rintro (i|i) j
   · exact h.row (i.isLt.trans_le hm) (e j)
   · exact selected_price hD U V f i (e j)
 · rw[Equiv.sum_comp e index,Fintype.sum_sum_type]
   exact hur
 · simp[J,Fintype.sum_sum_type]

theorem Budget.witness(h:Budget w c s n P Q)(hD:WeightCap w c D)
  (e:(Fin m ⊕ Fin k) ≃ Col a b)(U V:Polynomial E)(u:E)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n):
  WeightCap w (tariff d x k t*c+m*s) (Aster71.witness e D P Q t U V u):=by
 unfold Aster71.witness cleaned
 refine WeightCap.sum fun f _=> ?_
 split_ifs with hf
 · rw[show(∏i,((jetMatrix u k (t+k)).map (MvPolynomial.C (σ:=σ))) i (f i)) =
     MvPolynomial.C (∏i,jetMatrix u k (t+k) i (f i)) by simp[map_prod]]
   refine WeightCap.scal ?_ _
   let l:=tailWeight t k-∑i,(f i).val
   have hl:l+(∑i,(f i).val)=tailWeight t k:=Nat.sub_add_cancel (tail_le f hf)
   have hl':l≤tariff d x k t:=by
    let g:=fun i=>(f i).val
    have hg:Function.Injective g:=fun _ _ h=>hf (Fin.ext h)
    have hs:=sum_lower (univ.image g)
    rw[card_image_of_injective _ hg,card_univ,Fintype.card_fin,sum_image hg.injOn] at hs
    dsimp only[g] at hs
    unfold tailWeight at hl
    unfold tariff
    have:=ladder_eq k
    omega
   have hr:ladder m+(∑i,(f i).val)≤tariff d x k t-l +baseWeight a b:=by
    have:=price_identity ha hb hm hd t
    omega
   have hp:=(hD.pow l).mul (h.selected hD e U V hn f hr)
   exact hp.mono (by rw[←add_assoc,←add_mul,Nat.add_sub_of_le hl'])
 exact WeightCap.zero

end Aster71
end
end

/- AsterDefect71 -/
section
/-! A coefficient factorization handles both the square and the extended
Taylor systems. Extra rows can be left free at the cost of their number. -/

set_option maxHeartbeats 750000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open Polynomial Matrix Finset Koala73.Geometry
open scoped Classical

variable{E σ I J U V:Type} [Field E][Fintype I][DecidableEq I]
 [Fintype J][DecidableEq J][Fintype U][Fintype V]
 {d m:ℕ}{a:σ→E}

local notation "R" => MvPolynomial σ E

theorem rank_defect{M:Matrix I I R}(P:U→I→E)(Q:U→I→E)
  (h:∀i j,MvPolynomial.eval a (M i j)= ∑l,P l i*Q l j)
  (he:Fintype.card U+m≤Fintype.card I):
  M.det∈thick a m:=by
 let v:=(Fintype.equivFin I).symm
 let u:=(Fintype.equivFin U).symm
 rw[←det_submatrix_equiv_self v M]
 refine Koala73.Window.defect (fun l i=>P (u l) (v i))
  (fun l j=>Q (u l) (v j)) (fun i j=> ?_) he
 rw[submatrix_apply,h]
 exact(Equiv.sum_comp u (fun l=>P l (v i)*Q l (v j))).symm

theorem coefficient_identity(L:Polynomial E →ₗ[E] E){P:Polynomial E}
  (h:P.natDegree<d):
  L P= ∑i:Fin d,L (Polynomial.X^(i:ℕ))*P.coeff i:=by
 conv=>lhs;rw[←ofFn_comp_toFn_eq_id_of_natDegree_lt h,ofFn_eq_sum_monomial]
 rw[map_sum]
 apply sum_congr rfl
 intro i _
 rw[←C_mul_X_pow_eq_monomial, ←smul_eq_C_mul,map_smul,smul_eq_mul,mul_comm]
 rfl

theorem row_defect{M:Matrix I I R}(L:I→ Polynomial E →ₗ[E] E)(P:I→ Polynomial E)
  (h:∀i j,MvPolynomial.eval a (M i j)=L i (P j))
  (hp:∀j,(P j).natDegree<d)(he:d+m≤Fintype.card I):
  M.det∈thick a m:=by
 refine rank_defect (fun (l:Fin d) i=>L i (Polynomial.X^(l:ℕ)))
  (fun l j=>(P j).coeff l) (fun i j=> ?_) (by rwa[Fintype.card_fin])
 rw[h]
 exact coefficient_identity _ (hp _)

theorem stack_defect(e:(I ⊕ J) ≃ V){M:Matrix I V R}(N:Matrix J V R)
  (L:I→ Polynomial E →ₗ[E] E)(P:V→ Polynomial E)
  (h:∀i j,MvPolynomial.eval a (M i j)=L i (P j))
  (hp:∀j,(P j).natDegree<d)(he:d+m≤Fintype.card I):
  stackDet e M N∈thick a m:=by
 let A:Fin d ⊕ J→I ⊕ J→E:=Sum.elim
  (fun l=>Sum.elim (fun i=>L i (Polynomial.X^(l:ℕ))) (fun _=>0))
  (fun l=>Sum.elim (fun _=>0) (fun j=>if l=j then 1 else 0))
 let B:Fin d ⊕ J→I ⊕ J→E:=Sum.elim (fun l j=>(P (e j)).coeff l)
  (fun i j=>MvPolynomial.eval a (N i (e j)))
 refine rank_defect A B (fun i j=> ?_) (by simp only[Fintype.card_sum,Fintype.card_fin];omega)
 cases i with
 | inl i=>
  change MvPolynomial.eval a (M i (e j))=_
  rw[h,Fintype.sum_sum_type]
  simp only[A,B,Sum.elim_inl,Sum.elim_inr,zero_mul,sum_const_zero,add_zero]
  exact coefficient_identity _ (hp _)
 | inr i=>
  change MvPolynomial.eval a (N i (e j))=_
  simp[A,B,Fintype.sum_sum_type,ite_mul]

theorem stack_full_defect(e:(I ⊕ J) ≃ V){M:Matrix I V R}{N:Matrix J V R}
  (L:I→ Polynomial E →ₗ[E] E)(W:J→ Polynomial E →ₗ[E] E)(P:V→ Polynomial E)
  (h:∀i j,MvPolynomial.eval a (M i j)=L i (P j))
  (hw:∀i j,MvPolynomial.eval a (N i j)=W i (P j))
  (hp:∀j,(P j).natDegree<d)(he:d+m≤Fintype.card I+Fintype.card J):
  stackDet e M N∈thick a m:=by
 refine row_defect (Sum.elim L W) (P ∘ e) (fun i j=> ?_) (fun j=>hp _)
  (by rwa[Fintype.card_sum])
 cases i with
 | inl i=>exact h i _
 | inr i=>exact hw i _

end Aster71
end
end

/- AsterOrder71 -/
section
/-! Rank defects of the square and rectangular systems, including the full
additional order at a miss. -/

set_option maxHeartbeats 800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open Polynomial Matrix Finset Koala73.Geometry
open scoped Classical

variable{E σ:Type} [Field E]{m n a b k d r:ℕ}{s:σ→E}

variable{D:MvPolynomial σ E}{V W:Polynomial (MvPolynomial σ E)}{P Q H:Polynomial E}

def factorRow(c:E)(H:Polynomial E)(i:ℕ):Polynomial E →ₗ[E] E:=
 c^i•(lcoeff E i ∘ₗ LinearMap.mulLeft E H)

structure Short(P Q:Polynomial E) (a b d:ℕ):Prop where
 left:P.natDegree+a≤d
 right:Q.natDegree+b≤d

theorem Short.bound(h:Short P Q a b d)(j:Col a b):
  (pairColumns P Q j).natDegree<d:=by
 cases j with
 | inl j=>
  change (P*Polynomial.X^(j:ℕ)).natDegree<_
  exact natDegree_mul_le.trans_lt (by rw[natDegree_X_pow];have:=h.left;omega)
 | inr j=>
  change (Q*Polynomial.X^(j:ℕ)).natDegree<_
  exact natDegree_mul_le.trans_lt (by rw[natDegree_X_pow];have:=h.right;omega)

namespace Trace

theorem factors(h:Presents (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
  {i:ℕ}(hi:i<n)(j:Col a b):
  MvPolynomial.eval s (D^index j*shiftRow V W i j) =
   factorRow (MvPolynomial.eval s D) H i (pairColumns P Q j):=by
 rw[h.row hi]
 cases j with
 | inl j=>
  change _*((H*P)*Polynomial.X^(j:ℕ)).coeff i =
   _*(H*(P*Polynomial.X^(j:ℕ))).coeff i
  rw[mul_assoc]
 | inr j=>
  change _*((H*Q)*Polynomial.X^(j:ℕ)).coeff i =
   _*(H*(Q*Polynomial.X^(j:ℕ))).coeff i
  rw[mul_assoc]

theorem square_order(h:Presents (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
  (hn:a+b≤n)(hd:Short P Q a b d)(he:d+r≤a+b):
  (square V W a b).det∈thick s r:=by
 have hne:MvPolynomial.eval s (∏j:Col a b,D^index j)≠0:=by
  rw[map_prod]
  exact prod_ne_zero_iff.mpr fun i _=>by rw[map_pow];exact pow_ne_zero _ h.unit
 apply Koala73.Window.cancel hne
 rw[←det_weighed]
 refine row_defect (fun i=>factorRow (MvPolynomial.eval s D) H (finSumFinEquiv i))
  (pairColumns P Q) (fun i j=>factors h ((finSumFinEquiv i).isLt.trans_le hn) _)
  hd.bound (by simpa using he)

theorem stack_order(h:Presents (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
  (hn:m≤n)(hd:Short P Q a b d)(he:d+r≤ m)
  (e:(Fin m ⊕ Fin k) ≃ Col a b)(N:Matrix (Fin k) (Col a b) (MvPolynomial σ E)):
  stackDet e (panel D V W a b m) N∈thick s r:=by
 refine stack_defect e N (fun i=>factorRow (MvPolynomial.eval s D) H i)
  (pairColumns P Q) (fun i j=>factors h (i.isLt.trans_le hn) _) hd.bound ?_
 simpa using he

theorem miss_order(h:Presents (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
  (hn:m≤n)(hd:Short P Q a b d)(he:d+r≤ m+k)
  (e:(Fin m ⊕ Fin k) ≃ Col a b)(c:E):
  stackDet e (panel D V W a b m)
   ((completion P Q (fun i:Fin k=>jetRow c i) a b).map MvPolynomial.C) ∈
    thick s r:=by
 refine stack_full_defect e (fun i=>factorRow (MvPolynomial.eval s D) H i)
  (fun i=>jetRow c i) (pairColumns P Q) (fun i j=>factors h (i.isLt.trans_le hn) _)
  (fun i j=> ?_) hd.bound (by simpa using he)
 rw[Matrix.map_apply,MvPolynomial.eval_C]
 rfl

end Trace
end Aster71
end
end

/- AsterCommon71 -/
section
/-! Matching row completions on a prime suffices for a local order bound. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical

variable{E F σ:Type} [Field E][Field F]{D:MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}{V W A B:Polynomial F}
 {d x k a b m n t r:ℕ}{s:σ→E}
 {φ:MvPolynomial σ E →+* F}{ρ:E →+* F}
 {e:(Fin m ⊕ Fin k) ≃ Col a b}

def Near(φ:MvPolynomial σ E →+* F)(s:σ→E)(n:ℕ)
  (P:MvPolynomial σ E):Prop:=
 P∈RingHom.ker φ⊔thick s n

theorem Near.cancel{p q:MvPolynomial σ E}(h:Near φ s n (q*p))
  (hu:MvPolynomial.eval s q≠0):Near φ s n p:=by
 induction n with
 | zero=>
  apply Ideal.mem_sup_right
  exact in_thick.mpr fun i hi=>(Nat.not_lt_zero _ hi).elim
 | succ n ih=>
  have h₀:=ih ((sup_le_sup_left (thick_anti s (Nat.le_succ n)) _) h)
  have hv:MvPolynomial.C (MvPolynomial.eval s q)-q∈thick s 1:=by
   rw[thick_one,MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_C,sub_self]
  obtain⟨u,hu',v,hv',he⟩:=Submodule.mem_sup.mp h₀
  have h₁:Near φ s (n+1) (p*(MvPolynomial.C (MvPolynomial.eval s q)-q)):=by
   rw[←he,add_mul]
   exact Submodule.mem_sup.mpr
    ⟨_,Ideal.mul_mem_right _ _ hu',_,thick_mul hv' hv,rfl⟩
  have h₂:=Ideal.mul_mem_left (RingHom.ker φ⊔thick s (n+1))
   (MvPolynomial.C ((MvPolynomial.eval s q)⁻¹)) (Ideal.add_mem _ h₁ h)
  rwa[mul_comm p,sub_mul,sub_add_cancel,←mul_assoc,←map_mul,inv_mul_cancel₀ hu,
   map_one,one_mul] at h₂

theorem near_of_equal{p q:MvPolynomial σ E}
  (he:φ p=φ q)(h:q∈thick s n):Near φ s n p:=by
 have hh:p-q∈RingHom.ker φ:=by rw[RingHom.mem_ker,map_sub,he,sub_self]
 exact Submodule.mem_sup.mpr ⟨_,hh,_,h,sub_add_cancel _ _⟩

structure Common(φ:MvPolynomial σ E →+* F) (ρ:E →+* F)
  (e:(Fin m ⊕ Fin k) ≃ Col a b)(D:MvPolynomial σ E)
  (P Q:Polynomial (MvPolynomial σ E))(A B:Polynomial F) where
 coeff:∀y,φ (MvPolynomial.C y)=ρ y
 unit:φ D≠0
 capA:A.natDegree+k≤a
 capB:B.natDegree+k≤b
 c:F
 ne:c≠0
 mul:∀N:Matrix (Fin k) (Col a b) E,
  φ (stackDet e (panel D P Q a b m) (N.map MvPolynomial.C)) =
   c*(N.map ρ*shifts A B a b k).det

theorem Primitive.common(p:Primitive V W d x n)
  (hφ:∀y,φ (MvPolynomial.C y)=ρ y)
  (h:Presents φ D P Q V W r)
  (hv:¬Polynomial.X∣V)(ha:a=x+d+k)(hb:b+d=x+k)
  (hm:m=2*x+k)(hp:m≤n)(hr:m≤r)(hk:0<k)
  (e:(Fin m ⊕ Fin k) ≃ Col a b):
  Nonempty (Common φ ρ e D P Q p.A p.B):=by
 obtain⟨c,hc,H⟩:=p.multiplier hv ha hb hm hp hk e
 let g:= ∏i:Fin m,(φ D)^i.val
 have hg:g≠0:=prod_ne_zero_iff.mpr fun i _=>pow_ne_zero _ h.unit
 refine⟨⟨hφ,h.unit,by have:=p.capA;omega,by have:=p.capB;omega,
  g*c,mul_ne_zero hg hc,fun N=> ?_⟩⟩
 have hmap:(N.map (MvPolynomial.C (σ:=σ))).map φ=N.map ρ:=
  Matrix.ext fun i j=>hφ _
 rw[h.stack_det hr,hmap,H,←mul_assoc]

namespace Common
variable(h:Common φ ρ e D P Q A B)

include h in
theorem jet(U V:Polynomial E)(u:E):
  φ (stackDet e (panel D P Q a b m)
   ((completion U V (fun i:Fin k=>jetRow u i) a b).map MvPolynomial.C)) =
   h.c*(eval (ρ u) (U.map ρ*A+V.map ρ*B))^k:=by
 rw[h.mul,jet_map,jet_completion _ _ _ _ _ h.capA h.capB]

include h in
theorem value(U V:Polynomial E)(u:E)(G:Polynomial F)
  (hg:G.natDegree≤t)
  (hv:Polynomial.X^(t+k)∣U.map ρ*A+V.map ρ*B-G):
  φ (D^baseWeight a b*witness e D P Q t U V u) =
   (φ D)^tailWeight t k*(h.c*(eval (ρ u) G)^k):=by
 rw[witness_scale,map_mul,map_pow,h.mul,stream_map,
  stream_det _ _ _ _ G _ h.capA h.capB (Nat.add_le_add_right hg _) hv]

include h in
theorem proper(U V:Polynomial E)(u:E)(G:Polynomial F)
  (hg:G.natDegree≤t)(hne:eval (ρ u) G≠0)
  (hv:Polynomial.X^(t+k)∣U.map ρ*A+V.map ρ*B-G):
  φ (witness e D P Q t U V u)≠0:=by
 intro hh
 have he:=h.value U V u G hg hv
 rw[map_mul,hh,mul_zero] at he
 exact mul_ne_zero (pow_ne_zero _ h.unit)
  (mul_ne_zero h.ne (pow_ne_zero _ hne)) he.symm

include h in
theorem at_miss(U V L M H: Polynomial E)(u: E)(G: Polynomial F)
    (hg: G.natDegree≤ t)
    (hv: Polynomial.X^(t+k)∣ U.map ρ*A+V.map ρ*B-G)
    (hz: Presents (MvPolynomial.eval s) D P Q (H*L) (H*M) n)
    (hn: m≤ n)(hd: Short L M a b d)(he: d+r≤ m+k)
    {l: E}(hl: l≠ 0)
    (ha: eval (ρ u) (L.map ρ*A+M.map ρ*B)= ρ l * eval (ρ u) G):
    Near φ s r (witness e D P Q t U V u):= by
  apply Near.cancel (q:=MvPolynomial.C (l^k)*D^baseWeight a b) _
    (by rw[map_mul,MvPolynomial.eval_C,map_pow]
        exact mul_ne_zero (pow_ne_zero _ hl) (pow_ne_zero _ hz.unit))
  rw[mul_assoc]
  refine near_of_equal ?_ (Ideal.mul_mem_left _ (D^tailWeight t k)
    (Trace.miss_order hz hn hd he e u))
  rw[map_mul,h.coeff,h.value U V u G hg hv,map_mul,map_pow,h.jet,ha,map_pow,mul_pow]
  ring

end Common

theorem witness_at_hit{L M H:Polynomial E}(U V:Polynomial E)(u:E)
  (hz:Presents (MvPolynomial.eval s) D P Q (H*L) (H*M) n)
  (hn:m≤n)(hd:Short L M a b d)(he:d+r≤ m):
  witness e D P Q t U V u∈thick s r:=by
 apply Koala73.Window.cancel (B:=D^baseWeight a b)
  (by rw[map_pow];exact pow_ne_zero _ hz.unit)
 rw[witness_scale]
 exact Ideal.mul_mem_left _ _ (Trace.stack_order hz hn hd he e _)

end Aster71
end
end

/- AsterTransfer71 -/
section
/-! The short scalar series in the recovered basis can be formed by taking
an arbitrary finite jet of the inverse of the full grid locator. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset
open scoped Classical

variable{E F J:Type} [Field E][Field F][Fintype J][DecidableEq J]{x w:J→E}
 {s:Finset J}{D n t k:ℕ}{ρ:E →+* F}{A B:Polynomial F}

theorem locator_map(ρ:E →+* F):
  (locator x s).map ρ=locator (ρ ∘ x) s:=by
 rw[locator,locator,Polynomial.map_prod]
 exact prod_congr rfl fun i _=>by rw[Polynomial.map_sub,Polynomial.map_X,
  Polynomial.map_C,Function.comp_apply]

theorem locator_unit(hx:∀i,x i≠0)(n:ℕ):
  ∃H:Polynomial E,Polynomial.X^n∣H*locator x univ-1:=by
 have h0:¬ Polynomial.X∣locator x univ:=by
  intro h
  obtain⟨G,hY⟩:=h
  have hn:eval 0 (locator x univ)≠0:=by
   rw[locator,eval_prod]
   exact prod_ne_zero_iff.mpr fun i _=>by rw[eval_sub,eval_X,eval_C,zero_sub];exact neg_ne_zero.mpr (hx _)
  exact hn (by rw[hY,eval_mul,eval_X,zero_mul])
 have h:IsCoprime (Polynomial.X^n) (locator x univ):=
  ((prime_X.irreducible.isCoprime_or_dvd _).resolve_right h0).pow_left
 obtain⟨U,H,he⟩:=h
 refine⟨H,-U,?_⟩
 linear_combination he

namespace Duo

def functional(g:Duo x w s D)(i:J)(P Q:Polynomial E):=
 C (eval (x i) g.Q)*(P*g.S-Q*g.R)+C (eval (x i) g.S)*(g.P*Q-g.Q*P)

namespace Residual
variable{d:Duo x w univ D}{g:Duo x w s D}(h:d.Residual g ρ A B t)

def scalar(i:J):Polynomial F:=
 C (ρ (eval (x i) g.Q))*h.L+C (ρ (eval (x i) g.S))*h.M

theorem scalar_cap(i:J):(h.scalar i).natDegree≤t:=
 (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans h.capL)
  ((natDegree_C_mul_le ..).trans h.capM))

theorem at_site(i:J):
  eval (ρ (x i)) (d.mixQ ρ A B) =
   ρ (eval (x i) (locator x sᶜ))*eval (ρ (x i)) (h.scalar i):=by
 rw[h.den,eval_mul,←locator_map,eval_map_apply,scalar,eval_add,eval_add,eval_mul,eval_mul,
  eval_mul,eval_mul,eval_C,eval_C,eval_map_apply,eval_map_apply]
 ring

theorem live{i:J}(hi:i∈s):eval (ρ (x i)) (h.scalar i)≠0:=by
 intro he
 exact h.sites i hi (by rw[h.at_site i,he,mul_zero])

theorem identity(i:J):
  (g.functional i d.P d.Q).map ρ*A+(g.functional i d.R d.S).map ρ*B =
   (locator x univ).map ρ*h.scalar i:=by
 have hg:(locator x univ).map ρ =
   locator (ρ ∘ x) sᶜ*(g.P.map ρ*g.S.map ρ-g.Q.map ρ*g.R.map ρ):=by
  rw[←Polynomial.map_mul,←Polynomial.map_mul,←Polynomial.map_sub,g.det,
   ←locator_map,←Polynomial.map_mul]
  congr 1
  unfold locator
  rw[mul_comm,prod_mul_prod_compl]
 have hp:d.P.map ρ*A+d.R.map ρ*B=_:=h.num
 have hq:d.Q.map ρ*A+d.S.map ρ*B=_:=h.den
 rw[hg,scalar]
 simp only[functional,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_C]
 linear_combination
  (C (ρ (eval (x i) g.Q))*g.S.map ρ-C (ρ (eval (x i) g.S))*g.Q.map ρ)*hp +
  (C (ρ (eval (x i) g.S))*g.P.map ρ-C (ρ (eval (x i) g.Q))*g.R.map ρ)*hq

theorem make(hx:∀i,x i≠0)(i:J)(n:ℕ):
  ∃U V:Polynomial E,Polynomial.X^n∣U.map ρ*A+V.map ρ*B-h.scalar i:=by
 obtain⟨H,T,hT⟩:=locator_unit hx n
 refine⟨H*g.functional i d.P d.Q,H*g.functional i d.R d.S,T.map ρ*h.scalar i,?_⟩
 rw[Polynomial.map_mul,Polynomial.map_mul,mul_assoc,mul_assoc,←mul_add,h.identity,
  ←mul_assoc,←sub_one_mul,←Polynomial.map_mul,←Polynomial.map_one ρ,
  ←Polynomial.map_sub,hT,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,mul_assoc]

end Residual
end Duo
end Aster71
end
end

/- AsterLive71 -/
section
/-! The shifted interpolation basis provides the short column factors,
and the true locator provides a matching minor at every miss. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Matrix Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable{E F σ:Type} [Field E][Field F]
 {f:Family}{b:f.Basis}{z:K}{ι:K →+* E}{u:E}
 {ρ:E →+* F}{s:Finset I}{g:Duo P1.node f.r s 132080}
 {D:MvPolynomial σ E}{V W:Polynomial (MvPolynomial σ E)}
 {j:σ→E}{A B:Polynomial F}{n t y a k m:ℕ}

theorem basic_order{D:MvPolynomial σ E}{V W:Polynomial (MvPolynomial σ E)}
  {H L M:Polynomial E}{j:σ→E}{n y d δ:ℕ}
  (h:Presents (MvPolynomial.eval j) D V W (H*L) (H*M) n)
  (hn:2*y≤n)(hd:d≤δ)(hy:δ≤y)
  (hs:Short L M (y+d) (y-d) (y+δ)):
  (Aster71.square V W (y+d) (y-d)).det∈thick j (y-δ):=by
 exact Trace.square_order h (by omega) hs (by omega)

namespace Family.Basis

def Sample(b:f.Basis)(ι:K →+* E)(u:E)(D:MvPolynomial σ E)
  (V W:Polynomial (MvPolynomial σ E))(n:ℕ)(z:K)(j:σ→E):Prop:=
 Presents (MvPolynomial.eval j) D V W
  (translate ι u (b.P-f.g z*b.Q)) (translate ι u (b.R-f.g z*b.S)) n

theorem Sample.present(h:b.Sample ι u D V W n z j)(l:b.Locator z):
  Presents (MvPolynomial.eval j) D V W
   (translate ι u (f.hitLoc z)*translate ι u l.M)
   (translate ι u (f.hitLoc z)*translate ι u (-l.L)) n:=by
 rw[←translate_mul,←translate_mul,←l.splitL,←l.splitR]
 exact h

theorem Locator.short(l:b.Locator z)(ι:K →+* E)(u:E)(hy:b.d≤y):
  Short (translate ι u l.M) (translate ι u (-l.L)) (y+b.d) (y-b.d) (y+18807):=by
 constructor
 · rw[translate_degree]
   have:=l.heightM
   omega
 rw[translate_degree,natDegree_neg]
 have:=l.heightL
 omega

theorem Sample.square(h:b.Sample ι u D V W n z j)(hz:z∈f.labels)
  {δ:ℕ}(hδ:18807=δ)(hy:δ≤y)(hn:2*y≤n):
  (Aster71.square V W (y+b.d) (y-b.d)).det∈thick j (y-δ):=by
 let l:b.Locator z:=Classical.choice (b.exists_locator hz)
 have hb:b.d≤δ:=b.range.trans_eq hδ
 have hd:=hb.trans hy
 have hs:=l.short ι u hd
 rw[hδ] at hs
 exact basic_order (Sample.present h l) hn hb hy hs

theorem Locator.matched(l:b.Locator z)
  (r:(b.shift ι u).Residual (g.shift ι u) ρ A B t)
  {i:I}(hi:i∈s)(hm:i∈f.misses z):
  ∃c:E,c≠0 ∧
   eval (ρ (nodeAt ι u i)) ((translate ι u l.M).map ρ*A+(translate ι u (-l.L)).map ρ*B) =
    ρ c*eval (ρ (nodeAt ι u i)) (r.scalar i):=by
 obtain⟨c,hc,hM,hL⟩:=l.miss_proportional hm
 have hne:eval (nodeAt ι u i) (locator (nodeAt ι u) sᶜ)≠0:=by
  intro he
  exact(mem_compl.mp ((locator_eval _ _ (nodeAt_inj ι u) _).mp he)) hi
 refine⟨ι c*eval (nodeAt ι u i) (locator (nodeAt ι u) sᶜ),
  mul_ne_zero ((map_ne_zero_iff ι ι.injective).mpr hc) hne,?_⟩
 rw[map_mul,mul_assoc]
 refine Eq.trans ?_ (congrArg (ρ (ι c) * ·) (r.at_site i))
 change _=ρ (ι c)*eval (ρ (nodeAt ι u i))
  ((translate ι u b.Q).map ρ*A+(translate ι u b.S).map ρ*B)
 simp only[eval_add,eval_mul,eval_map_apply,nodeAt,translate_eval,eval_neg,hM,hL,map_mul]
 ring

end Family.Basis
end Aster71
end
end

/- AsterGeneric71 -/
section
/-! At a moving generic value the first coefficients of both streams are
nonzero. The grid locator is a unit at the common center. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable{E F σ:Type} [Field E][Field F]{f:Family}{b:f.Basis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t y x:ℕ}

theorem moving_first{P Q:Polynomial E}(h:∀c,v≠ρ c)
  (hp:eval 0 Q=0→eval 0 P≠0)
  (hv:eval 0 V=eval 0 (P.map ρ)-v*eval 0 (Q.map ρ)):
  ¬ Polynomial.X∣V:=by
 intro hd
 obtain⟨G,hG⟩:=hd
 rw[hG,eval_mul,eval_X,zero_mul] at hv
 have h₀ (U:Polynomial E):eval 0 (U.map ρ)=ρ (eval 0 U):=by
  simpa only[map_zero] using eval_map_apply (p:=U) ρ 0
 rw[h₀,h₀] at hv
 by_cases hq:eval 0 Q=0
 · rw[hq,map_zero,mul_zero,sub_zero] at hv
   exact(map_ne_zero_iff ρ ρ.injective).mpr (hp hq) hv.symm
 apply h (eval 0 P/eval 0 Q)
 rw[map_div₀,eq_div_iff ((map_ne_zero_iff ρ ρ.injective).mpr hq)]
 exact(sub_eq_zero.mp hv.symm).symm

structure Generic(b:f.Basis) (ι:K →+* E) (u:E)
  (φ:MvPolynomial σ E →+* F)(ρ:E →+* F)
  (D:MvPolynomial σ E)(P Q:Polynomial (MvPolynomial σ E))
  (V W:Polynomial F)(v:F)(n:ℕ):Prop where
 coeff:∀y,φ (MvPolynomial.C y)=ρ y
 fresh:∀i,nodeAt ι u i≠0
 moving:∀c,v≠ρ c
 presents:Presents φ D P Q V W n
 left:eval 0 V=eval 0 ((b.shift ι u).P.map ρ)-v*eval 0 ((b.shift ι u).Q.map ρ)
 right:eval 0 W=eval 0 ((b.shift ι u).R.map ρ)-v*eval 0 ((b.shift ι u).S.map ρ)

namespace Generic
variable(h:Generic b ι u φ ρ D P Q V W v n)

include h in
theorem liveL:¬ Polynomial.X∣V:=by
 refine moving_first h.moving ?_ h.left
 intro hq hp
 have H:=(b.shift ι u).unit_at_zero h.fresh
 apply H
 rw[hp,hq,zero_mul,zero_mul,sub_zero]

include h in
theorem liveR:¬ Polynomial.X∣W:=by
 refine moving_first h.moving ?_ h.right
 intro hs hr
 have H:=(b.shift ι u).unit_at_zero h.fresh
 apply H
 rw[hs,hr,mul_zero,mul_zero,sub_zero]

end Generic
end Aster71
end
end

/- AsterWitness71 -/
section
/-! A rectangular witness valid simultaneously for all weight assignments
and all samples. -/
set_option maxHeartbeats 1100000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable{E F σ:Type} [Field E][Field F]
 {f:Family}{b:f.Basis}{z:K}{ι:K →+* E}{u:E}
 {ρ:E →+* F}{s:Finset I}{g:Duo P1.node f.r s 132080}
 {D:MvPolynomial σ E}{V W:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{A B:Polynomial F}{n t y x:ℕ}

def Cost(D:MvPolynomial σ E)(V W:Polynomial (MvPolynomial σ E))
  (n r:ℕ)(P:MvPolynomial σ E):Prop:=
 ∀(w:σ→ℕ) (c:ℕ),WeightCap w c D→Budget w c c n V W→ WeightCap w (r*c) P

theorem square_cost{d:ℕ}(hd:d≤x)(hn:2*x≤n):
  Cost D V W n (x*x-d*d+2*x) (square V W (x+d) (x-d)).det:=by
 intro w c _ h
 rw[add_mul]
 exact h.square hd hn

namespace Family.Basis

/-- Extra hits lower the degree of the two locator coefficients. We only
need a bounded fraction of the improvement in the rectangular minor. -/
def saving(b:f.Basis)(z:K):ℕ:=
 min (18807-b.d) (min 5000 ((f.hits z).card-178305))

def heightDiscount(b:f.Basis)(z:K):=18807-b.saving z

theorem smallLocator(b:f.Basis)(hz:z∈f.labels)(ι:K →+* E)(u:E)
  (hy:b.d≤y):
  ∃l:b.Locator z,Short (translate ι u l.M) (translate ι u (-l.L))
   (y+b.d) (y-b.d) (y+b.heightDiscount z):=by
 have hmass:178305≤(f.hits z).card:=f.mass z hz
 have hmiss:(f.missLoc z).natDegree+(f.hits z).card=262144:=by
  rw[Family.missLoc,locator_degree,Family.misses,card_compl,IRSProfile.card_index]
  have h:(f.hits z).card≤262144:=by rw[←IRSProfile.card_index];exact card_le_univ _
  omega
 have hfit:Fit 132080 (215919-b.saving z) (f.g z*f.missLoc z) (f.missLoc z):=by
  have hd:=b.capDegree hz
  unfold saving
  exact⟨natDegree_mul_le.trans (by omega),.inr (by omega)⟩
 obtain⟨L,M,hL,hM,hp,hq⟩:=b.solve P1.node.injective (f.fits_matches z) hfit
 have hL':Small b.a 215919 L:=hL.imp_right (fun h=>h.trans (Nat.sub_le ..))
 have hM':Small b.b 215919 M:=hM.imp_right (fun h=>h.trans (Nat.sub_le ..))
 let l:b.Locator z:=⟨L,M,hL',hM',hp,hq⟩
 refine⟨l,?_,?_⟩
 · rw[translate_degree]
   dsimp only[l,heightDiscount]
   have:=b.rightSize
   have hr:=b.range
   unfold Small at hM
   have hs:b.saving z≤18807-b.d:=min_le_left ..
   generalize b.saving z=k at hs hM ⊢
   rcases hM with e|e
   · rw[e,natDegree_zero];omega
   omega
 · rw[translate_degree,natDegree_neg]
   dsimp only[l,heightDiscount]
   have:=b.leftSize
   unfold Small at hL
   have hs:b.saving z≤18807-b.d:=min_le_left ..
   generalize b.saving z=k at hs hL ⊢
   rcases hL with e|e
   · rw[e,natDegree_zero];omega
   omega

theorem rectangular_witness
  (r:(b.shift ι u).Residual (g.shift ι u) ρ A B t)
  (hnz:∀i,nodeAt ι u i≠0)
  (hx:b.d≤x)(hxy:x<y)(hy:18807≤y)(hn:2*y≤n)
  (e:(Fin (x+y) ⊕ Fin (y-x)) ≃ Col (y+b.d) (y-b.d))
  (h:Common φ ρ e D V W A B){i:I}(hi:i∈s):
  ∃P,φ P≠0∧Cost D V W n (x*x-b.d*b.d+2*x+(y-x)*(t+1)) P ∧
   ∀z∈f.labels, ∀j,b.Sample ι u D V W n z j →
    Near φ j (if i∈f.hits z then x-b.heightDiscount z else y-b.heightDiscount z) P:=by
 obtain⟨L,M,hLM⟩:=r.make hnz i (t+(y-x))
 let v:=nodeAt ι u i
 have hd:b.d≤y:=hx.trans hxy.le
 refine⟨witness e D V W t L M v,h.proper _ _ _ _ (r.scalar_cap i) (r.live hi) hLM,
  ?_,fun z hz j hj=> ?_⟩
 · intro w c hD hB
   have hw:=hB.witness hD e L M v (d:=b.d) (x:=x) (t:=t)
    (by omega) (by omega) (by omega) hx (by omega)
   rw[←add_mul] at hw
   have he:tariff b.d x (y-x) t+(x+y)=x*x-b.d*b.d+2*x+(y-x)*(t+1):=by
    rw[tariff,mul_add (y-x) t 1,mul_one]
    omega
   rwa[he] at hw
 obtain⟨l,ht⟩:=b.smallLocator hz ι u hd
 have hy0:b.heightDiscount z≤y:=(Nat.sub_le ..).trans hy
 have hh:=hj.present l
 generalize hδ:b.heightDiscount z=δ at ht hy0 ⊢
 split_ifs with hm
 · apply Ideal.mem_sup_right
   by_cases hl:δ≤x
   · exact witness_at_hit L M v hh (by omega) ht (by omega)
   rw[show x-δ=0 by omega]
   exact in_thick.mpr fun _ h'=>(Nat.not_lt_zero _ h').elim
 have hm':i∈f.misses z:=mem_compl.mpr hm
 obtain⟨c,hc,hvalue⟩:=l.matched r hi hm'
 exact h.at_miss L M _ _ _ v _ (r.scalar_cap i) hLM hh (by omega) ht (by omega) hc hvalue

end Family.Basis
end Aster71
end
end

end
end
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterFeed71 -/
section
/-! Turning a denominator-cleared Taylor stream of the value coordinate into
the two streams of the shifted interpolation problem. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable{E F σ:Type} [Field E][Field F]{f:Family}{b:f.Basis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {φ:MvPolynomial σ E →+* F}{n c:ℕ}{w:σ→ℕ}

def defect(D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E)(n:ℕ)(P Q:Polynomial E):=
 ofFn n fun i=>D^i.val*MvPolynomial.C (P.coeff i) -
  ∑j∈antidiagonal i.val,(D^j.1*MvPolynomial.C (Q.coeff j.1))*G j.2

theorem defect_cap(hD:WeightCap w c D)
  (hG:∀i<n,WeightCap w (i*c+c) (G i))(P Q:Polynomial E)
  (i:ℕ)(hi:i<n):
  WeightCap w (i*c+c) ((defect D G n P Q).coeff i):=by
 rw[defect,ofFn_coeff_eq_val_of_lt _ hi]
 refine(WeightCap.mono ((hD.pow i).mul (WeightCap.const _)) (by omega)).sub ?_
 refine WeightCap.sum fun j hj=> ?_
 have he:j.1+j.2=i:=mem_antidiagonal.mp hj
 have h:=((hD.pow j.1).mul (WeightCap.const (Q.coeff j.1))).mul (hG j.2 (by omega))
 exact h.mono (by rw[add_zero,←add_assoc,←add_mul,he])

theorem defect_eval(hφ:∀c,φ (MvPolynomial.C c)=ρ c)
  {A:Polynomial F}(hG:∀i<n,φ (G i)=(φ D)^i*A.coeff i)
  (P Q:Polynomial E)(i:ℕ)(hi:i<n):
  φ ((defect D G n P Q).coeff i) =
   (φ D)^i*(P.map ρ-Q.map ρ*A).coeff i:=by
 rw[defect,ofFn_coeff_eq_val_of_lt _ hi,map_sub,map_mul,map_pow,hφ,coeff_sub,
  coeff_map,map_sum,coeff_mul,mul_sub,mul_sum]
 apply congrArg ((φ D)^i*ρ (P.coeff i) - ·)
 refine sum_congr rfl fun j hj=> ?_
 have he:j.1+j.2=i:=mem_antidiagonal.mp hj
 rw[map_mul,map_mul,map_pow,hφ,hG j.2 (by omega),coeff_map,←he,pow_add]
 ring

namespace Family.Basis

def sourceL(b:f.Basis)(ι:K →+* E)(u:E)
  (D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E)(n:ℕ):=
 defect D G n (translate ι u b.P) (translate ι u b.Q)

def sourceR(b:f.Basis)(ι:K →+* E)(u:E)
  (D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E)(n:ℕ):=
 defect D G n (translate ι u b.R) (translate ι u b.S)

theorem source_budget(b:f.Basis)(ι:K →+* E)(u:E)
  (hD:WeightCap w c D)(hG:∀i<n,WeightCap w (i*c+c) (G i)):
  Budget w c c n (b.sourceL ι u D G n) (b.sourceR ι u D G n):=
 ⟨defect_cap hD hG _ _,defect_cap hD hG _ _⟩

theorem source_sample(b:f.Basis)(ι:K →+* E)(u:E)(z:K){j:σ→E}
  (hD:MvPolynomial.eval j D≠0)
  (hG:∀i<n,MvPolynomial.eval j (G i) =
   (MvPolynomial.eval j D)^i*(translate ι u (f.g z)).coeff i):
  b.Sample ι u D (b.sourceL ι u D G n) (b.sourceR ι u D G n) n z j:=by
 have H (P Q:Polynomial K) (i:ℕ) (hi:i<n):
   MvPolynomial.eval j ((defect D G n (translate ι u P) (translate ι u Q)).coeff i) =
   (MvPolynomial.eval j D)^i*(translate ι u (P-f.g z*Q)).coeff i:=by
  have hh:=defect_eval (ρ:=RingHom.id E) (φ:=MvPolynomial.eval j) (fun c=>MvPolynomial.eval_C c) hG
   (translate ι u P) (translate ι u Q) i hi
  rw[Polynomial.map_id,Polynomial.map_id,mul_comm (translate ι u Q),
   ←translate_mul,←translate_sub] at hh
  exact hh
 exact⟨hD,H _ _,H _ _⟩

end Family.Basis
end Aster71
end
end

/- AsterRate71 -/
section
/-! Common integer windows for the scalar and regular graph determinant estimates. -/

set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace Aster71

structure Rate where
 lo:ℕ
 hi:ℕ
 x:ℕ
 c:ℕ
 surface:ℕ
 graph:ℕ
 alpha:ℕ
 beta:ℕ
 cross:ℕ

namespace Rate

def wt(r:Rate)(d:ℕ):=r.x*r.x+2*r.x-d*d

def Good(r:Rate):Prop:=
  r.lo≤r.hi∧r.hi≤18807 ∧
  31008≤r.x∧r.x≤37236 ∧
  95000≤r.c∧r.c+2≤117624 ∧
  49584≤r.surface∧64000≤r.graph∧r.c≤r.cross ∧
  18807<r.alpha∧r.alpha<r.beta∧2*r.beta<262144∧r.alpha+10<65032 ∧
  r.alpha+r.beta+2=r.c ∧
  r.alpha*r.alpha+2*r.alpha+10≤r.c*(r.alpha-18807)+r.lo*r.lo ∧
  r.beta*r.beta+2*r.beta+10≤r.c*(r.beta-18807)+r.lo*r.lo ∧
  65030+r.hi≤r.cross∧r.cross≤262144 ∧
  (r.cross=262144∨(r.hi≤13500∧r.cross=178305+(65030+r.hi))) ∧
  (r.alpha+r.hi+2)*r.cross≤r.c*(65030+r.hi) ∧
  r.wt r.lo<r.surface*(r.x-18807) ∧
  r.wt r.lo+1600010≤r.graph*(r.x-18807) ∧
  (r.c+1)*r.surface+117624<7709500000 ∧
  (r.c+1)*r.graph*r.graph≤567500000000000 ∧
  (r.x+r.hi+2)*1000000+r.wt r.lo≤51000000000 ∧
  r.wt r.lo+21000000≤(r.x-18807)*(r.surface+1240) ∧
  (r.c+1)*(r.surface+1240)≤89000^2∧r.surface≤75240 ∧
  79000*r.surface+(r.c+1)*1380≤6077000000 ∧
  77000*r.surface+(r.c+1)*1510≤77000*75240+1510*100000

instance (r:Rate):Decidable r.Good:=by unfold Good;infer_instance

def chain:ℕ→ List Rate→Bool
 | l,[]=>decide (18807<l)
 | l,r :: rs=>decide (r.lo=l∧r.Good) && chain (r.hi+1) rs

theorem from_chain{d l:ℕ}{rs:List Rate}
  (h:chain l rs=true)(h₁:l≤d)(h₂:d≤18807):
  ∃r:Rate,r.Good∧r.lo≤d∧d≤r.hi:=by
 induction rs generalizing l with
 | nil=>
  simp[chain] at h
  omega
 | cons r rs ih=>
  rw[chain,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨hl,hr⟩,ht⟩
  by_cases h':d≤r.hi
  · exact⟨r,hr,hl.symm ▸ h₁,h'⟩
  · exact ih ht (by omega)

private def table:List Rate:=[
 ⟨0,210,37236,96404,75240,75327,25612,70790,243545⟩,
 ⟨211,279,37236,96519,75238,75325,25594,70923,243614⟩,
 ⟨280,347,37236,96633,75236,75323,25576,71055,243682⟩,
 ⟨348,416,37236,96748,75234,75321,25558,71188,243751⟩,
 ⟨417,518,37236,96920,75231,75318,25532,71386,243853⟩,
 ⟨519,688,37236,97204,75226,75312,25488,71714,244023⟩,
 ⟨689,1061,37236,97835,75215,75301,25394,72439,244396⟩,
 ⟨1062,2263,37236,99896,75179,75266,25106,74788,245598⟩,
 ⟨2264,2861,37236,100755,74962,75049,24921,75832,246196⟩,
 ⟨2862,3197,37236,101201,74796,74883,24808,76391,246532⟩,
 ⟨3198,3421,37236,101502,74685,74772,24734,76766,246756⟩,
 ⟨3422,3582,37236,101719,74605,74692,24681,77036,246917⟩,
 ⟨3583,3706,37236,101888,74544,74631,24641,77245,247041⟩,
 ⟨3707,3805,37236,102023,74495,74581,24609,77412,247140⟩,
 ⟨3806,3886,37225,102134,74454,74541,24583,77549,247221⟩,
 ⟨3887,3954,37208,102226,74420,74507,24561,77663,247289⟩,
 ⟨3955,4013,37194,102307,74391,74478,24542,77763,247348⟩,
 ⟨4014,4063,37181,102375,74366,74453,24526,77847,247398⟩,
 ⟨4064,4107,37170,102435,74344,74431,24512,77921,247442⟩,
 ⟨4108,4147,37160,102491,74324,74411,24499,77990,247482⟩,
 ⟨4148,4182,37151,102538,74306,74394,24488,78048,247517⟩,
 ⟨4183,4214,37143,102582,74290,74378,24478,78102,247549⟩,
 ⟨4215,4243,37136,102623,74276,74363,24469,78152,247578⟩,
 ⟨4244,4270,37129,102659,74262,74350,24460,78197,247605⟩,
 ⟨4271,4296,37123,102695,74250,74337,24452,78241,247631⟩,
 ⟨4297,4319,37117,102728,74238,74325,24445,78281,247654⟩,
 ⟨4320,4341,37112,102758,74227,74314,24438,78318,247676⟩,
 ⟨4342,4361,37106,102786,74216,74304,24432,78352,247696⟩,
 ⟨4362,4382,37102,102814,74207,74294,24425,78387,247717⟩,
 ⟨4383,4402,37097,102842,74197,74284,24419,78421,247737⟩,
 ⟨4403,4420,37092,102866,74187,74275,24413,78451,247755⟩,
 ⟨4421,4437,37088,102891,74179,74266,24408,78481,247772⟩,
 ⟨4438,4453,37083,102913,74170,74258,24403,78508,247788⟩,
 ⟨4454,4469,37080,102935,74163,74250,24398,78535,247804⟩,
 ⟨4470,4485,37076,102957,74155,74242,24393,78562,247820⟩,
 ⟨4486,4501,37072,102979,74147,74234,24388,78589,247836⟩,
 ⟨4502,4516,37068,102999,74139,74227,24383,78614,247851⟩,
 ⟨4517,4532,37064,103022,74132,74219,24378,78642,247867⟩,
 ⟨4533,4547,37060,103044,74124,74211,24374,78668,247882⟩,
 ⟨4548,4562,37056,103064,74116,74204,24369,78693,247897⟩,
 ⟨4563,4578,37053,103086,74109,74196,24364,78720,247913⟩,
 ⟨4579,4594,37049,103108,74101,74188,24359,78747,247929⟩,
 ⟨4595,4609,37045,103129,74093,74180,24354,78773,247944⟩,
 ⟨4610,4623,37041,103149,74085,74173,24350,78797,247958⟩,
 ⟨4624,4638,37037,103169,74078,74166,24345,78822,247973⟩,
 ⟨4639,4652,37033,103189,74070,74158,24341,78846,247987⟩,
 ⟨4653,4668,37030,103211,74063,74151,24336,78873,248003⟩,
 ⟨4669,4684,37026,103233,74055,74143,24331,78900,248019⟩,
 ⟨4685,4700,37022,103255,74047,74135,24326,78927,248035⟩,
 ⟨4701,4717,37018,103280,74039,74126,24321,78957,248052⟩,
 ⟨4718,4733,37013,103302,74030,74118,24316,78984,248068⟩,
 ⟨4734,4752,37009,103328,74021,74109,24310,79016,248087⟩,
 ⟨4753,4772,37004,103356,74012,74099,24304,79050,248107⟩,
 ⟨4773,4791,36999,103382,74001,74089,24298,79082,248126⟩,
 ⟨4792,4811,36994,103411,73991,74079,24292,79117,248146⟩,
 ⟨4812,4831,36989,103439,73981,74069,24286,79151,248166⟩,
 ⟨4832,4853,36983,103469,73970,74058,24279,79188,248188⟩,
 ⟨4854,4877,36977,103504,73958,74046,24272,79230,248212⟩,
 ⟨4878,4903,36971,103540,73945,74033,24264,79274,248238⟩,
 ⟨4904,4930,36964,103579,73931,74019,24256,79321,248265⟩,
 ⟨4931,4959,36957,103619,73917,74005,24247,79370,248294⟩,
 ⟨4960,4991,36949,103663,73901,73989,24237,79424,248326⟩,
 ⟨4992,5024,36940,103710,73883,73972,24227,79481,248359⟩,
 ⟨5025,5061,36931,103763,73865,73953,24216,79545,248396⟩,
 ⟨5062,5102,36921,103820,73845,73933,24203,79615,248437⟩,
 ⟨5103,5147,36909,103884,73821,73910,24190,79692,248482⟩,
 ⟨5148,5200,36896,103958,73796,73884,24174,79782,248535⟩,
 ⟨5201,5260,36881,104043,73766,73854,24156,79885,248595⟩,
 ⟨5261,5327,36864,104138,73731,73820,24136,80000,248662⟩,
 ⟨5328,5407,36844,104251,73692,73780,24112,80137,248742⟩,
 ⟨5408,5499,36820,104383,73644,73733,24085,80296,248834⟩,
 ⟨5500,5611,36792,104543,73588,73677,24052,80489,248946⟩,
 ⟨5612,5748,36758,104739,73519,73608,24012,80725,249083⟩,
 ⟨5749,5919,36714,104984,73432,73521,23962,81020,249254⟩,
 ⟨5920,6054,36659,105143,73321,73410,23913,81228,249389⟩,
 ⟨6055,6165,36613,105274,73230,73320,23873,81399,249500⟩,
 ⟨6166,6257,36575,105384,73154,73244,23840,81542,249592⟩,
 ⟨6258,6335,36543,105477,73089,73179,23812,81663,249670⟩,
 ⟨6336,6402,36515,105556,73034,73124,23788,81766,249737⟩,
 ⟨6403,6459,36491,105625,72986,73076,23768,81855,249794⟩,
 ⟨6460,6510,36470,105687,72944,73035,23750,81935,249845⟩,
 ⟨6511,6555,36452,105741,72907,72997,23734,82005,249890⟩,
 ⟨6556,6595,36435,105789,72873,72964,23720,82067,249930⟩,
 ⟨6596,6632,36420,105834,72843,72934,23707,82125,249967⟩,
 ⟨6633,6665,36406,105873,72816,72907,23695,82176,250000⟩,
 ⟨6666,6694,36394,105908,72791,72882,23685,82221,250029⟩,
 ⟨6695,6720,36383,105940,72769,72860,23676,82262,250055⟩,
 ⟨6721,6745,36373,105970,72749,72840,23667,82301,250080⟩,
 ⟨6746,6768,36363,105998,72730,72821,23659,82337,250103⟩,
 ⟨6769,6789,36354,106024,72712,72803,23652,82370,250124⟩,
 ⟨6790,6808,36346,106046,72696,72787,23645,82399,250143⟩,
 ⟨6809,6826,36339,106069,72681,72772,23639,82428,250161⟩,
 ⟨6827,6843,36332,106089,72667,72758,23633,82454,250178⟩,
 ⟨6844,6859,36325,106109,72654,72745,23627,82480,250194⟩,
 ⟨6860,6874,36319,106126,72641,72733,23622,82502,250209⟩,
 ⟨6875,6889,36313,106145,72629,72721,23617,82526,250224⟩,
 ⟨6890,6903,36307,106162,72618,72709,23612,82548,250238⟩,
 ⟨6904,6915,36302,106177,72607,72698,23608,82567,250250⟩,
 ⟨6916,6927,36297,106192,72597,72689,23604,82586,250262⟩,
 ⟨6928,6938,36292,106205,72588,72679,23600,82603,250273⟩,
 ⟨6939,6949,36288,106218,72579,72670,23596,82620,250284⟩,
 ⟨6950,6959,36283,106232,72570,72662,23593,82637,250294⟩,
 ⟨6960,6969,36279,106242,72562,72654,23589,82651,250304⟩,
 ⟨6970,6979,36275,106256,72554,72646,23586,82668,250314⟩,
 ⟨6980,6988,36271,106267,72546,72638,23583,82682,250323⟩,
 ⟨6989,6996,36268,106276,72539,72631,23580,82694,250331⟩,
 ⟨6997,7004,36265,106285,72533,72624,23577,82706,250339⟩,
 ⟨7005,7013,36261,106297,72526,72618,23574,82721,250348⟩,
 ⟨7014,7021,36258,106307,72519,72611,23571,82734,250356⟩,
 ⟨7022,7028,36254,106316,72512,72604,23569,82745,250363⟩,
 ⟨7029,7036,36252,106325,72507,72599,23566,82757,250371⟩,
 ⟨7037,7043,36248,106335,72500,72592,23564,82769,250378⟩,
 ⟨7044,7049,36246,106342,72495,72586,23562,82778,250384⟩,
 ⟨7050,7054,36243,106347,72490,72582,23560,82785,250389⟩,
 ⟨7055,7060,36241,106355,72486,72578,23558,82795,250395⟩,
 ⟨7061,7066,36239,106363,72481,72573,23556,82805,250401⟩,
 ⟨7067,7072,36236,106370,72476,72568,23554,82814,250407⟩,
 ⟨7073,7077,36234,106375,72471,72563,23552,82821,250412⟩,
 ⟨7078,7083,36232,106383,72467,72559,23550,82831,250418⟩,
 ⟨7084,7089,36229,106391,72462,72554,23548,82841,250424⟩,
 ⟨7090,7095,36227,106398,72457,72549,23546,82850,250430⟩,
 ⟨7096,7100,36225,106403,72453,72544,23544,82857,250435⟩,
 ⟨7101,7106,36222,106411,72448,72540,23542,82867,250441⟩,
 ⟨7107,7111,36220,106417,72444,72535,23540,82875,250446⟩,
 ⟨7112,7115,36218,106422,72439,72531,23539,82881,250450⟩,
 ⟨7116,7120,36216,106428,72436,72528,23537,82889,250455⟩,
 ⟨7121,7124,36214,106434,72432,72524,23536,82896,250459⟩,
 ⟨7125,7129,36213,106439,72429,72521,23534,82903,250464⟩,
 ⟨7130,7133,36211,106445,72425,72517,23533,82910,250468⟩,
 ⟨7134,7138,36209,106450,72421,72513,23531,82917,250473⟩,
 ⟨7139,7142,36207,106456,72417,72509,23530,82924,250477⟩,
 ⟨7143,7146,36205,106459,72414,72506,23528,82929,250481⟩,
 ⟨7147,7150,36204,106465,72411,72503,23527,82936,250485⟩,
 ⟨7151,7153,36202,106469,72408,72500,23526,82941,250488⟩,
 ⟨7154,7156,36201,106473,72405,72497,23525,82946,250491⟩,
 ⟨7157,7159,36200,106477,72403,72495,23524,82951,250494⟩,
 ⟨7160,7162,36198,106480,72400,72492,23523,82955,250497⟩,
 ⟨7163,7165,36197,106484,72398,72490,23522,82960,250500⟩,
 ⟨7166,7168,36196,106488,72395,72487,23521,82965,250503⟩,
 ⟨7169,7171,36195,106492,72393,72485,23520,82970,250506⟩,
 ⟨7172,7174,36193,106496,72390,72482,23519,82975,250509⟩,
 ⟨7175,7177,36192,106499,72388,72480,23518,82979,250512⟩,
 ⟨7178,7181,36191,106504,72385,72477,23516,82986,250516⟩,
 ⟨7182,7185,36189,106508,72382,72474,23515,82991,250520⟩,
 ⟨7186,7188,36188,106512,72379,72471,23514,82996,250523⟩,
 ⟨7189,7191,36186,106516,72376,72468,23513,83001,250526⟩,
 ⟨7192,7194,36185,106520,72374,72466,23512,83006,250529⟩,
 ⟨7195,7197,36184,106524,72371,72463,23511,83011,250532⟩,
 ⟨7198,7200,36183,106527,72369,72461,23510,83015,250535⟩,
 ⟨7201,7203,36181,106531,72366,72458,23509,83020,250538⟩,
 ⟨7204,7206,36180,106535,72364,72456,23508,83025,250541⟩,
 ⟨7207,7209,36179,106539,72361,72453,23507,83030,250544⟩,
 ⟨7210,7212,36178,106542,72359,72451,23506,83034,250547⟩,
 ⟨7213,7215,36176,106546,72356,72448,23505,83039,250550⟩,
 ⟨7216,7217,36175,106548,72354,72446,23504,83042,250552⟩,
 ⟨7218,7220,36174,106551,72352,72444,23503,83046,250555⟩,
 ⟨7221,7223,36173,106555,72350,72442,23502,83051,250558⟩,
 ⟨7224,7226,36172,106559,72347,72439,23501,83056,250561⟩,
 ⟨7227,7229,36171,106563,72345,72437,23500,83061,250564⟩,
 ⟨7230,7232,36169,106567,72342,72434,23499,83066,250567⟩,
 ⟨7233,7235,36168,106570,72340,72432,23498,83070,250570⟩,
 ⟨7236,7238,36167,106574,72337,72429,23497,83075,250573⟩,
 ⟨7239,7240,36166,106575,72335,72427,23496,83077,250575⟩,
 ⟨7241,7243,36165,106579,72333,72425,23495,83082,250578⟩,
 ⟨7244,7247,36163,106585,72330,72423,23494,83089,250582⟩,
 ⟨7248,7250,36162,106589,72327,72419,23493,83094,250585⟩,
 ⟨7251,7252,36161,106591,72325,72417,23492,83097,250587⟩,
 ⟨7253,7255,36160,106594,72323,72415,23491,83101,250590⟩,
 ⟨7256,7258,36158,106598,72320,72413,23490,83106,250593⟩,
 ⟨7259,7261,36157,106602,72318,72410,23489,83111,250596⟩,
 ⟨7262,7264,36156,106606,72315,72408,23488,83116,250599⟩,
 ⟨7265,7267,36155,106610,72313,72405,23487,83121,250602⟩,
 ⟨7268,7270,36153,106613,72310,72403,23486,83125,250605⟩,
 ⟨7271,7273,36152,106617,72308,72400,23485,83130,250608⟩,
 ⟨7274,7276,36151,106621,72305,72398,23484,83135,250611⟩,
 ⟨7277,7279,36150,106625,72303,72395,23483,83140,250614⟩,
 ⟨7280,7282,36148,106628,72300,72393,23482,83144,250617⟩,
 ⟨7283,7285,36147,106632,72298,72390,23481,83149,250620⟩,
 ⟨7286,7288,36146,106636,72295,72388,23480,83154,250623⟩,
 ⟨7289,7290,36145,106637,72293,72385,23479,83156,250625⟩,
 ⟨7291,7293,36144,106641,72291,72383,23478,83161,250628⟩,
 ⟨7294,7296,36143,106645,72289,72381,23477,83166,250631⟩,
 ⟨7297,7299,36141,106649,72286,72378,23476,83171,250634⟩,
 ⟨7300,7302,36140,106653,72284,72376,23475,83176,250637⟩,
 ⟨7303,7305,36139,106656,72281,72373,23474,83180,250640⟩,
 ⟨7306,7308,36137,106660,72278,72371,23473,83185,250643⟩,
 ⟨7309,7311,36136,106664,72276,72368,23472,83190,250646⟩,
 ⟨7312,7314,36135,106668,72273,72366,23471,83195,250649⟩,
 ⟨7315,7317,36134,106671,72271,72363,23470,83199,250652⟩,
 ⟨7318,7320,36132,106675,72268,72361,23469,83204,250655⟩,
 ⟨7321,7323,36131,106679,72266,72358,23468,83209,250658⟩,
 ⟨7324,7326,36130,106683,72263,72356,23467,83214,250661⟩,
 ⟨7327,7329,36129,106687,72261,72353,23466,83219,250664⟩,
 ⟨7330,7332,36127,106690,72258,72351,23465,83223,250667⟩,
 ⟨7333,7335,36126,106694,72256,72348,23464,83228,250670⟩,
 ⟨7336,7338,36125,106698,72253,72346,23463,83233,250673⟩,
 ⟨7339,7340,36124,106699,72251,72343,23462,83235,250675⟩,
 ⟨7341,7343,36123,106703,72249,72341,23461,83240,250678⟩,
 ⟨7344,7347,36121,106709,72246,72339,23460,83247,250682⟩,
 ⟨7348,7350,36120,106713,72243,72335,23459,83252,250685⟩,
 ⟨7351,7353,36118,106717,72240,72333,23458,83257,250688⟩,
 ⟨7354,7355,36117,106718,72238,72330,23457,83259,250690⟩,
 ⟨7356,7358,36116,106722,72236,72329,23456,83264,250693⟩,
 ⟨7359,7361,36115,106726,72234,72326,23455,83269,250696⟩,
 ⟨7362,7364,36114,106730,72231,72324,23454,83274,250699⟩,
 ⟨7365,7367,36113,106733,72229,72321,23453,83278,250702⟩,
 ⟨7368,7370,36111,106737,72226,72318,23452,83283,250705⟩,
 ⟨7371,7374,36110,106743,72223,72316,23451,83290,250709⟩,
 ⟨7375,7378,36108,106746,72220,72312,23449,83295,250713⟩,
 ⟨7379,7382,36107,106752,72217,72309,23448,83302,250717⟩,
 ⟨7383,7385,36105,106756,72213,72306,23447,83307,250720⟩,
 ⟨7386,7388,36104,106760,72211,72303,23446,83312,250723⟩,
 ⟨7389,7391,36102,106764,72208,72301,23445,83317,250726⟩,
 ⟨7392,7396,36101,106769,72205,72298,23443,83324,250731⟩,
 ⟨7397,7400,36099,106775,72201,72294,23442,83331,250735⟩,
 ⟨7401,7405,36097,106780,72198,72290,23440,83338,250740⟩,
 ⟨7406,7409,36095,106786,72193,72286,23439,83345,250744⟩,
 ⟨7410,7414,36093,106791,72190,72283,23437,83352,250749⟩,
 ⟨7415,7417,36091,106795,72186,72278,23436,83357,250752⟩,
 ⟨7418,7422,36090,106802,72183,72276,23434,83366,250757⟩,
 ⟨7423,7426,36088,106806,72179,72271,23433,83371,250761⟩,
 ⟨7427,7432,36086,106814,72175,72268,23431,83381,250767⟩,
 ⟨7433,7437,36083,106819,72170,72263,23429,83388,250772⟩,
 ⟨7438,7441,36081,106825,72166,72259,23428,83395,250776⟩,
 ⟨7442,7446,36080,106831,72163,72255,23426,83403,250781⟩,
 ⟨7447,7452,36077,106839,72158,72251,23424,83413,250787⟩,
 ⟨7453,7458,36075,106846,72153,72246,23422,83422,250793⟩,
 ⟨7459,7464,36072,106853,72148,72241,23420,83431,250799⟩,
 ⟨7465,7470,36070,106861,72143,72235,23418,83441,250805⟩,
 ⟨7471,7476,36067,106868,72138,72230,23416,83450,250811⟩,
 ⟨7477,7482,36064,106876,72132,72225,23414,83460,250817⟩,
 ⟨7483,7488,36062,106883,72127,72220,23412,83469,250823⟩,
 ⟨7489,7494,36059,106891,72122,72215,23410,83479,250829⟩,
 ⟨7495,7500,36057,106898,72117,72209,23408,83488,250835⟩,
 ⟨7501,7507,36054,106908,72111,72204,23406,83500,250842⟩,
 ⟨7508,7515,36051,106917,72105,72198,23403,83512,250850⟩,
 ⟨7516,7523,36047,106928,72098,72191,23400,83526,250858⟩,
 ⟨7524,7530,36044,106936,72091,72184,23398,83536,250865⟩,
 ⟨7531,7538,36041,106945,72085,72178,23395,83548,250873⟩,
 ⟨7539,7547,36037,106957,72078,72171,23392,83563,250882⟩,
 ⟨7548,7556,36033,106968,72070,72163,23389,83577,250891⟩,
 ⟨7557,7565,36030,106979,72063,72155,23386,83591,250900⟩,
 ⟨7566,7574,36026,106990,72055,72148,23383,83605,250909⟩,
 ⟨7575,7583,36022,107002,72047,72140,23380,83620,250918⟩,
 ⟨7584,7593,36018,107015,72039,72132,23377,83636,250928⟩,
 ⟨7594,7604,36013,107028,72030,72123,23373,83653,250939⟩,
 ⟨7605,7616,36008,107043,72020,72113,23369,83672,250951⟩,
 ⟨7617,7628,36003,107058,72010,72103,23365,83691,250963⟩,
 ⟨7629,7640,35998,107073,71999,72092,23361,83710,250975⟩,
 ⟨7641,7653,35992,107091,71988,72081,23357,83732,250988⟩,
 ⟨7654,7667,35987,107107,71977,72070,23352,83753,251002⟩,
 ⟨7668,7682,35980,107126,71964,72057,23347,83777,251017⟩,
 ⟨7683,7697,35974,107145,71951,72044,23342,83801,251032⟩,
 ⟨7698,7715,35967,107167,71937,72031,23336,83829,251050⟩,
 ⟨7716,7733,35959,107190,71921,72015,23330,83858,251068⟩,
 ⟨7734,7752,35951,107215,71905,71998,23324,83889,251087⟩,
 ⟨7753,7772,35942,107239,71888,71981,23317,83920,251107⟩,
 ⟨7773,7793,35933,107265,71870,71963,23310,83953,251128⟩,
 ⟨7794,7817,35924,107295,71851,71944,23302,83991,251152⟩,
 ⟨7818,7842,35913,107328,71829,71922,23294,84032,251177⟩,
 ⟨7843,7869,35901,107362,71806,71899,23285,84075,251204⟩,
 ⟨7870,7899,35889,107399,71781,71875,23275,84122,251234⟩,
 ⟨7900,7932,35875,107440,71753,71847,23264,84174,251267⟩,
 ⟨7933,7968,35860,107485,71723,71817,23252,84231,251303⟩,
 ⟨7969,8008,35843,107537,71689,71783,23239,84296,251343⟩,
 ⟨8009,8051,35824,107591,71652,71746,23225,84364,251386⟩,
 ⟨8052,8100,35804,107654,71611,71705,23209,84443,251435⟩,
 ⟨8101,8156,35780,107726,71564,71659,23191,84533,251491⟩,
 ⟨8157,8218,35754,107805,71511,71605,23171,84632,251553⟩,
 ⟨8219,8288,35724,107894,71452,71545,23148,84744,251623⟩,
 ⟨8289,8367,35689,107993,71386,71477,23122,84869,251702⟩,
 ⟨8368,8456,35650,108106,71311,71399,23093,85011,251791⟩,
 ⟨8457,8558,35606,108236,71225,71311,23060,85174,251893⟩,
 ⟨8559,8676,35554,108387,71126,71207,23022,85363,252011⟩,
 ⟨8677,8816,35493,108566,71009,71086,22977,85587,252151⟩,
 ⟨8817,8984,35420,108784,70867,70939,22924,85858,252319⟩,
 ⟨8985,9190,35330,109050,70694,70759,22859,86189,252525⟩,
 ⟨9191,9449,35216,109390,70475,70533,22779,86609,252784⟩,
 ⟨9450,9785,35068,109833,70191,70238,22676,87155,253120⟩,
 ⟨9786,10236,34868,110436,69807,69839,22542,87892,253571⟩,
 ⟨10237,10875,34584,111303,69264,69274,22357,88944,254210⟩,
 ⟨10876,11847,34151,112653,68434,68410,22089,90562,255182⟩,
 ⟨11848,13493,33414,115016,67028,66940,21670,93344,256828⟩,
 ⟨13494,13500,31908,113321,64183,64000,21147,92172,256835⟩,
 ⟨13501,14811,31901,117622,64169,64000,21011,96609,262144⟩,
 ⟨14812,15696,31008,117622,61310,64000,20523,97097,262144⟩,
 ⟨15697,16331,31008,117622,59097,64000,20173,97447,262144⟩,
 ⟨16332,16808,31008,117622,57430,64000,19910,97710,262144⟩,
 ⟨16809,17174,31008,117622,56134,64000,19708,97912,262144⟩,
 ⟨17175,17462,31008,117621,55115,64000,19549,98070,262144⟩,
 ⟨17463,17693,31008,117622,54297,64000,19422,98198,262144⟩,
 ⟨17694,17880,31008,117622,53631,64000,19319,98301,262144⟩,
 ⟨17881,18032,31008,117622,53086,64000,19235,98385,262144⟩,
 ⟨18033,18157,31008,117621,52639,64000,19166,98453,262144⟩,
 ⟨18158,18261,31008,117622,52268,64000,19109,98511,262144⟩,
 ⟨18262,18348,31008,117622,51958,64000,19061,98559,262144⟩,
 ⟨18349,18420,31008,117621,51697,64000,19021,98598,262144⟩,
 ⟨18421,18480,31008,117622,51480,64000,18988,98632,262144⟩,
 ⟨18481,18531,31008,117622,51298,64000,18960,98660,262144⟩,
 ⟨18532,18573,31008,117622,51143,64000,18937,98683,262144⟩,
 ⟨18574,18609,31008,117622,51016,64000,18917,98703,262144⟩,
 ⟨18610,18640,31008,117622,50906,64000,18900,98720,262144⟩,
 ⟨18641,18665,31008,117622,50811,64000,18886,98734,262144⟩,
 ⟨18666,18687,31008,117622,50735,64000,18874,98746,262144⟩,
 ⟨18688,18705,31008,117622,50667,64000,18864,98756,262144⟩,
 ⟨18706,18721,31008,117621,50612,64000,18855,98764,262144⟩,
 ⟨18722,18734,31008,117622,50563,64000,18848,98772,262144⟩,
 ⟨18735,18745,31008,117622,50523,64000,18842,98778,262144⟩,
 ⟨18746,18754,31008,117622,50490,64000,18837,98783,262144⟩,
 ⟨18755,18763,31008,117622,50462,64000,18832,98788,262144⟩,
 ⟨18764,18770,31008,117621,50434,64000,18828,98791,262144⟩,
 ⟨18771,18776,31008,117622,50413,64000,18825,98795,262144⟩,
 ⟨18777,18781,31008,117621,50394,64000,18822,98797,262144⟩,
 ⟨18782,18785,31008,117622,50379,64000,18820,98800,262144⟩,
 ⟨18786,18788,31008,117621,50366,64000,18818,98801,262144⟩,
 ⟨18789,18792,31008,117622,50357,64000,18816,98804,262144⟩,
 ⟨18793,18794,31008,117622,50345,64000,18815,98805,262144⟩,
 ⟨18795,18796,31008,117622,50339,64000,18814,98806,262144⟩,
 ⟨18797,18797,31008,117621,50333,64000,18813,98806,262144⟩,
 ⟨18798,18799,31008,117621,50329,64000,18812,98807,262144⟩,
 ⟨18800,18801,31008,117621,50323,64000,18811,98808,262144⟩,
 ⟨18802,18803,31008,117622,50317,64000,18810,98810,262144⟩,
 ⟨18804,18805,31008,117622,50311,64000,18809,98811,262144⟩,
 ⟨18806,18807,31008,117622,50305,64000,18808,98812,262144⟩]

set_option maxHeartbeats 16000000 in
private theorem table_ok:chain 0 table=true:=by decide+kernel

theorem exists_good{d:ℕ}(hd:d≤18807):
  ∃r:Rate,r.Good∧r.lo≤d∧d≤r.hi:=
 from_chain table_ok (Nat.zero_le d) hd

structure Valid(r:Rate) (d:ℕ):Prop where
 good:r.Good
 left:r.lo≤d
 right:d≤r.hi

theorem valid{d:ℕ}(hd:d≤18807):∃r:Rate,r.Valid d:=by
 obtain⟨r,hr,h₁,h₂⟩:=exists_good hd
 exact⟨r,hr,h₁,h₂⟩

namespace Valid

variable{r:Rate}{d:ℕ}(h:r.Valid d)

include h in
theorem bounds:
  d≤18807∧31008≤r.x∧r.x≤37236 ∧
  95000≤r.c∧r.c+1≤117624∧49584≤r.surface∧64000≤r.graph ∧
  18807<r.alpha∧r.alpha<r.beta∧2*r.beta<262144∧r.alpha+10<65032 ∧
  r.alpha+r.beta+2=r.c:=by
 obtain⟨_,hd,hx,hx',hc,hc',hs,hg,_,ha,hb,hb',ha',he,_⟩:=h.good
 exact⟨h.right.trans hd,hx,hx',hc,by omega,hs,hg,ha,hb,hb',ha',he⟩

include h in
theorem tight:r.c+2≤117624:=h.good.2.2.2.2.2.1

include h in
/-- The two pole estimates share a surcharge. Charge the larger loss
    against the actual width at the left endpoint of this row. -/
theorem fresh_cost:r.wt d+21000000≤(r.x-18807)*(r.surface+1240):=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩:=h.good
 have hw:r.wt d≤r.wt r.lo:=
  Nat.sub_le_sub_left (Nat.mul_le_mul h.left h.left) _
 exact(Nat.add_le_add_right hw _).trans hp.1

include h in
/-- The adjusted surface charge and the first coordinate of this row
    must be multiplied before taking the maximum over all rows. -/
theorem pole_product:(r.c+1)*(r.surface+1240)≤89000^2:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩:=h.good
 exact hp.2.1

include h in
theorem ceiling:r.surface≤75240:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩:=h.good
 exact hp.2.2.1

include h in
theorem joint_price:79000*r.surface+(r.c+1)*1380≤6077000000:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩:=h.good
 exact hp.2.2.2.1

include h in
theorem shield:77000*r.surface+(r.c+1)*1510≤77000*75240+1510*100000:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩:=h.good
 exact hp.2.2.2.2

include h in
theorem charges:
  r.wt d<r.surface*(r.x-18807) ∧
  r.wt d+1600010≤r.graph*(r.x-18807) ∧
  (r.c+1)*r.surface+117624<7709500000 ∧
  (r.c+1)*r.graph*r.graph≤567500000000000 ∧
  (r.x+d+2)*1000000+r.wt d≤51000000000:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h1,h2,h3,h4,h5,_⟩:=h.good
 have hw:r.wt d≤r.wt r.lo:=
  Nat.sub_le_sub_left (Nat.mul_le_mul h.left h.left) _
 have hr:r.x+d+2≤r.x+r.hi+2:=
  Nat.add_le_add_right (Nat.add_le_add_left h.right _) _
 exact⟨lt_of_le_of_lt hw h1,(Nat.add_le_add_right hw _).trans h2,h3,h4,
  (Nat.add_le_add (Nat.mul_le_mul_right 1000000 hr) hw).trans h5⟩

include h in
theorem determinant{y:ℕ}(ha:r.alpha≤y)(hb:y≤r.beta):
  y*y+2*y+10≤r.c*(y-18807)+d*d:=by
 obtain⟨_,_,_,_,_,_,_,_,_,ha',_,_,_,he,h1,_⟩:=h.good
 have h2:=Nat.mul_le_mul h.left h.left
 have h4:r.c*18807+r.c*(y-18807)=r.c*y:=by
  rw[←Nat.mul_add,Nat.add_sub_of_le (by omega)]
 have h5:r.c*18807+r.c*(r.alpha-18807)=r.c*r.alpha:=by
  rw[←Nat.mul_add,Nat.add_sub_of_le (by omega)]
 have h6:y*y+r.alpha*r.beta≤y*r.alpha+y*r.beta:=by
  have hm:=Nat.mul_le_mul_left (r.beta-y) ha
  rw[Nat.sub_mul,Nat.sub_mul] at hm
  have h₁:=Nat.mul_le_mul_right r.alpha hb
  have h₂:=Nat.mul_le_mul_right y hb
  rw[mul_comm r.beta r.alpha] at h₁ hm
  rw[mul_comm r.beta y] at h₂ hm
  omega
 have h7:r.c*y=y*r.alpha+y*r.beta+2*y:=by rw[←he];ring
 have h8:r.c*r.alpha=r.alpha*r.alpha+r.alpha*r.beta+2*r.alpha:=by rw[←he];ring
 omega

end Valid
end Rate
end Aster71
end

/- AsterMiss71 -/
section
/-! The crossing bound for the weighted miss fraction, and the terminal
inequality excluding the rectangular Taylor minor with additional order. -/

set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
noncomputable section

namespace Aster71.Rate

private theorem interpolate_price{m c H h u t μ:ℝ}
  (hm:0< m)(hc:0≤c)(hcm:c≤ m)(hh:h≤H)
  (hμ:h≤ m*μ)(hprice:(u+H-t)*m≤c*H):
  u+h-t≤c*μ:=by
 apply le_of_mul_le_mul_right _ hm
 have h1:=mul_le_mul_of_nonneg_left hμ hc
 have h2:=mul_nonneg (sub_nonneg.mpr hcm) (sub_nonneg.mpr hh)
 linarith only[h1,h2,hprice]

namespace Valid

variable{r:Rate}{d:ℕ}(h:r.Valid d)

include h in
/-- An additional match improves the minor order and can be charged as
a fractional miss. On the lower rows this gives a direct crossing bound. -/
theorem adjusted_cross{n μ u δ:ℝ}
  (hu:u≤65032+d)(hn:n≤262144)(hμ:0≤μ)(hle:μ≤1)
  (hδ:0≤δ)(hfloor:u-2≤n*μ)
  (hbulk:d≤13500→μ≤1/3→n*(1-μ)≤178305+4*δ):
  u-2≤(r.cross:ℝ)*(μ+δ/120000):=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcr,_⟩:=h.good
 rcases hcr with hfull | ⟨hsmall,hcross⟩
 · rw[hfull,Nat.cast_ofNat]
   linarith only[hfloor,mul_le_mul_of_nonneg_right hn hμ,hδ]
 have hc:(r.cross:ℝ)=178305+(65030+r.hi:ℝ):=by exact_mod_cast hcross
 have hl:(243335:ℝ)≤r.cross:=by
  linarith only[hc,Nat.cast_nonneg (α:=ℝ) r.hi]
 have ha:u-2≤65030+(r.hi:ℝ):=by
  have hd:(d:ℝ)≤r.hi:=by exact_mod_cast h.right
  linarith only[hu,hd]
 have hx:=mul_le_mul_of_nonneg_right hl hδ
 rcases le_or_gt μ (1/3) with hm|hm
 · have hb:=hbulk (h.right.trans hsmall) hm
   have h₁:=mul_le_mul_of_nonneg_right hfloor (sub_nonneg.mpr hle)
   have h₂:=mul_le_mul_of_nonneg_right hb hμ
   have h₃:=mul_le_mul_of_nonneg_right ha hμ
   have h₄:=mul_le_mul_of_nonneg_right hm hδ
   have h₅:=congrArg (fun v:ℝ=>v*μ) hc
   linarith only[h₁,h₂,h₃,h₄,h₅,hx,hδ]
 · have hh:(r.hi:ℝ)≤13500:=by exact_mod_cast hsmall
   linarith only[ha,hh,hm,hx,hδ,mul_le_mul_of_nonneg_right hl hμ]

include h in
theorem miss{μ h':ℝ}
  (hmax:h'≤65032+d)(hbound:h'-2≤r.cross*μ):
  (r.alpha:ℝ)+h'-65030≤r.c*μ:=by
 obtain⟨_,_,_,_,_,_,_,_,hcm,_,_,_,_,_,_,_,hh,_,hcr,hp,_⟩:=h.good
 have hm:(0:ℝ)<r.cross:=by exact_mod_cast (show 0<r.cross by omega)
 have hm':(65030:ℝ)+r.hi≤r.cross:=by exact_mod_cast hh
 have hh':h'-2≤(65030:ℝ)+r.hi:=by
  have h':(d:ℝ)≤r.hi:=by exact_mod_cast h.right
  linarith only[h',hmax]
 have hp':((r.alpha:ℝ)+r.hi+2)*r.cross≤(r.c:ℝ)*(65030+r.hi):=by
  exact_mod_cast hp
 have hfinal:=interpolate_price (u:=(r.alpha:ℝ)) (t:=65028) (c:=(r.c:ℝ))
  hm (by positivity) (by exact_mod_cast hcm) hh' hbound (by linarith only[hp'])
 linarith only[hfinal]

include h in
theorem impossible{μ u s:ℝ}
  (hs:s≤r.alpha)(hu:u≤65032+d)(hcross:u-2≤(r.cross:ℝ)*μ)
  (hminor:(r.c:ℝ)*(s-18807+(r.beta-s)*μ) ≤
   s*s-(d:ℝ)*d+2*s+(r.beta-s)*(s+u-65031)):False:=by
 obtain⟨_,_,_,_,_,_,_,ha,hb,_,_,he⟩:=h.bounds
 have hA:(r.alpha:ℝ)≤r.beta:=by exact_mod_cast hb.le
 have he':(r.alpha:ℝ)+r.beta+2=r.c:=by exact_mod_cast he
 have hdet:=h.determinant (le_refl _) hb.le
 have hl:(r.alpha:ℝ)*r.alpha+2*r.alpha+10 ≤
   (r.c:ℝ)*((r.alpha-18807:ℕ):ℝ)+(d:ℝ)*d:=by exact_mod_cast hdet
 rw[Nat.cast_sub ha.le,Nat.cast_ofNat] at hl
 have h1:=mul_le_mul_of_nonneg_left (h.miss hu hcross)
  (sub_nonneg.mpr (hs.trans hA))
 have h2:=congrArg (fun x:ℝ=>x*(s-r.alpha)) he'
 linarith only[hminor,hl,h1,h2,hs,hA]

end Valid
end Aster71.Rate
end
end

/- AsterDistribution71 -/
section
/-! Weighted sampling on any set of remaining sites. Choose a site of least
hit mass. Its miss probability satisfies both required one-dimensional bounds. -/

set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open Finset Polynomial ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

structure Distribution(f:Family) where
 support:Finset K
 inside:support⊆f.labels
 weight:K→ℝ
 pos:∀z∈support,0≤weight z
 total: ∑z∈support,weight z=1
 atom:∀z∈support,262144*weight z≤5

namespace Distribution

variable{f:Family}(p:Distribution f){s:Finset I}

def hit(i:I):= ∑z∈p.support,if i∈f.hits z then p.weight z else 0

theorem hit_nonneg(i:I):0≤p.hit i:=by
 apply sum_nonneg
 intro z hz
 exact ite_nonneg (p.pos z hz) le_rfl

theorem hit_le(i:I):p.hit i≤1:=by
 rw[←p.total]
 apply sum_le_sum
 intro z hz
 split_ifs
 · exact le_rfl
 · exact p.pos z hz

theorem sum_hit(s:Finset I):
  ∑i∈s,p.hit i =
   ∑z∈p.support,p.weight z*((s ∩ f.hits z).card:ℝ):=by
 unfold hit
 rw[sum_comm]
 apply sum_congr rfl
 intro z _
 rw[←sum_filter,show s.filter (fun i=>i∈f.hits z)=s ∩ f.hits z by
  ext i;simp,sum_const,nsmul_eq_mul,mul_comm]

theorem except(v:K→ℕ)(a:ℕ)(z:K)
  (hd:v z≤262144)
  (hs:∀y∈p.support,y≠z→v y≤a):
  ∑y∈p.support,p.weight y*(v y:ℝ)≤a+5:=by
 calc
  _≤ ∑y∈p.support,(p.weight y*(a:ℝ)+if y=z then 5 else 0):=by
   apply sum_le_sum
   intro y hy
   by_cases he:y=z
   · subst y
     rw[ite_eq_left rfl]
     have hd':(v z:ℝ)≤262144:=by exact_mod_cast hd
     have hz:=mul_le_mul_of_nonneg_left hd' (p.pos z hy)
     have hn:=mul_nonneg (p.pos z hy) (Nat.cast_nonneg (α:=ℝ) a)
     linarith only[p.atom z hy,hz,hn]
   · rw[ite_eq_right he,add_zero]
     exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs y hy he) (p.pos y hy)
  _≤_:=by
   rw[sum_add_distrib, ←sum_mul,p.total,one_mul,sum_ite_eq']
   split_ifs<;>linarith

/-- At large minimum hit probability, the pair-intersection bound controls
the contribution of each individual label, even after truncating the saving. -/
theorem hit_cap(b:f.Basis)(hd:b.d≤13500){i:I}
  (hmin:∀j∈s,p.hit i≤p.hit j)(hi:1-p.hit i≤1/3)
  (z:K)(hz:z∈p.support):
  (s ∩ f.hits z).card≤178305+4*b.saving z:=by
 have hs: ∑j∈s ∩ f.hits z,p.hit j≤132085:=by
  rw[p.sum_hit]
  have hh:=p.except (fun y=>((s ∩ f.hits z) ∩ f.hits y).card) 132080 z
   (by rw[←IRSProfile.card_index];exact card_le_univ _) (by
     intro y hy hne
     have hd:=f.pair_hits_bound b.capDegree (p.inside hz) (p.inside hy) hne.symm
     rw[inter_assoc]
     exact(card_le_card (inter_subset_right (s₁:=s))).trans (hd.trans Dp))
  exact hh.trans_eq (by norm_num)
 have hf:∀j∈s ∩ f.hits z,(2:ℝ)/3≤p.hit j:=by
  intro j hj
  exact le_trans (by linarith only[hi]) (hmin j (mem_inter.mp hj).1)
 have hconst:=(sum_le_sum hf).trans hs
 rw[sum_const,nsmul_eq_mul] at hconst
 have hu:(s ∩ f.hits z).card≤198180:=by
  exact_mod_cast (show((s ∩ f.hits z).card:ℝ)≤198180 by linarith only[hconst])
 have ht:(s ∩ f.hits z).card≤(f.hits z).card:=card_le_card inter_subset_right
 unfold Family.Basis.saving
 omega

def credit(b:f.Basis):= ∑z∈p.support,p.weight z*(b.saving z:ℝ)

theorem bulk(b:f.Basis)(hd:b.d≤13500){i:I}
  (hmin:∀j∈s,p.hit i≤p.hit j)(hi:1-p.hit i≤1/3):
  (s.card:ℝ)*(1-(1-p.hit i))≤178305+4*p.credit b:=by
 rw[sub_sub_cancel]
 have h:=sum_le_sum hmin
 rw[sum_const,nsmul_eq_mul,p.sum_hit] at h
 refine h.trans ?_
 calc
  _≤ ∑z∈p.support,(p.weight z*178305+4*(p.weight z*(b.saving z:ℝ))):=by
   apply sum_le_sum
   intro z hz
   have hc:((s ∩ f.hits z).card:ℝ)≤178305+4*(b.saving z:ℝ):=by
    exact_mod_cast (p.hit_cap b hd hmin hi z hz).trans (Nat.add_le_add_right (by decide:178305≤178305) _)
   exact(mul_le_mul_of_nonneg_left hc (p.pos z hz)).trans_eq (by ring)
  _=_:=by rw[sum_add_distrib, ←sum_mul, ←mul_sum,p.total,one_mul];rfl

/-- For the selected set of sites only the excess over the degree bound
can contribute a diagonal error. At most 83839 extra sites remain. -/
theorem except_restricted(v:K→ℕ)(a:ℕ)(z:K)
  (hd:v z≤a+83839)
  (hs:∀y∈p.support,y≠z→v y≤a):
  ∑y∈p.support,p.weight y*(v y:ℝ)≤a+2:=by
 calc
  _≤ ∑y∈p.support,(p.weight y*(a:ℝ)+if y=z then 2 else 0):=by
   apply sum_le_sum
   intro y hy
   by_cases he:y=z
   · subst y
     rw[ite_eq_left rfl]
     have hd':(v z:ℝ)≤(a:ℝ)+83839:=by exact_mod_cast hd
     have hz:=mul_le_mul_of_nonneg_left hd' (p.pos z hy)
     linarith only[p.atom z hy,hz]
   · rw[ite_eq_right he,add_zero]
     exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs y hy he) (p.pos y hy)
  _≤_:=by
   rw[sum_add_distrib, ←sum_mul,p.total,one_mul,sum_ite_eq']
   split_ifs<;>linarith

theorem reduced(hdeg:∀{z},z∈f.labels→(f.g z).natDegree≤132051)
  (b:Duo P1.node f.r s 132080)(hsz:s.card≤b.a+83839):
  ∑i∈s,p.hit i≤(b.a:ℝ)+2:=by
 let v (y:K):=(s ∩ f.hits y).card
 rw[p.sum_hit]
 have singled:∃z:K, ∀y,y∈p.support→y≠z→ b.P≠f.g y*b.Q:=by
  by_cases he:∃z∈p.support,b.P=f.g z*b.Q
  · obtain⟨z,hz,hp⟩:=he
    refine⟨z,fun y hy hne H=> ?_⟩
    have hq:b.Q≠0:=by
     intro h
     apply b.det_ne
     simp[hp,h]
    exact f.distinct (p.inside hy) (p.inside hz) hne
     (mul_right_cancel₀ hq (H.symm.trans hp))
  · exact⟨0,fun y hy _ hp=>he ⟨y,hy,hp⟩⟩
 obtain⟨z,hz⟩:=singled
 apply p.except_restricted v b.a z
 · exact(card_le_card (inter_subset_left (s₁:=s) (s₂:=f.hits z))).trans hsz
 intro y hy hne
 have ht:v y≤(b.P-f.g y*b.Q).natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
   (sub_ne_zero.mpr (hz y hy hne)) P1.node.injective.injOn
  intro i hi
  obtain⟨hi,hj⟩:=mem_inter.mp hi
  rw[eval_sub,eval_mul,f.mem_hits.mp hj,b.left i hi,sub_self]
 apply ht.trans
 apply(natDegree_sub_le ..).trans
 refine max_le b.fitL.num ?_
 rcases b.fitL.den with hq|hq
 · simp[hq]
 apply natDegree_mul_le.trans
 have:=hdeg (p.inside hy)
 omega

theorem find_site(hdeg:∀{z},z∈f.labels→(f.g z).natDegree≤132051)
  (b:Duo P1.node f.r s 132080)(hs:s.Nonempty)
  (hsz:s.card≤b.a+83839):
  ∃i∈s,0≤1-p.hit i ∧
   (s.card:ℝ)-b.a-2≤ s.card*(1-p.hit i)∧(∀j∈s,p.hit i≤p.hit j):=by
 obtain⟨i,hi,hmin⟩:=exists_min_image s p.hit hs
 refine⟨i,hi,sub_nonneg.mpr (p.hit_le i),?_,hmin⟩
 · have hx:=(sum_le_sum hmin).trans (p.reduced hdeg b hsz)
   rw[sum_const,nsmul_eq_mul] at hx
   linarith only[hx]

theorem sum_base(i:I)(x y:ℝ):
  ∑z∈p.support,p.weight z*(if i∈f.hits z then x else y) =
   x+(y-x)*(1-p.hit i):=by
 calc
  _= ∑z∈p.support,(p.weight z*y+(x-y)*
    (if i∈f.hits z then p.weight z else 0)):=by
   apply sum_congr rfl
   intro z _
   split_ifs<;>ring
  _=_:=by
   rw[sum_add_distrib, ←sum_mul, ←mul_sum,p.total]
   unfold hit
   ring

/-- A rectangular minor of order at least x₀−Δ on the hits and β−Δ on
misses contradicts the distribution inequality. The use of natural truncated
subtraction at the hits includes the case x₀<Δ. -/
theorem minor_false(b:f.Basis){r:Rate}(hr:r.Valid b.d)
  (g:Duo P1.node f.r s 132080)(hs:s.Nonempty){x₀ A:ℕ}
  (hx₁:b.d≤x₀)(hx₂:x₀≤r.alpha)
  (ha:A+g.a+65032≤x₀+s.card)
  (hm:∀i∈s,(r.c:ℝ) *
    ∑z∈p.support,p.weight z*(if i∈f.hits z then ((x₀-b.heightDiscount z:ℕ):ℝ)
     else ((r.beta-b.heightDiscount z:ℕ):ℝ)) ≤
    ((x₀*x₀-b.d*b.d+2*x₀+(r.beta-x₀)*(A+1):ℕ):ℝ)):False:=by
 have bound:=b.restrict_bound P1.node.injective g (subset_univ _)
 have hsize:s.card≤65032+b.d+g.a:=by
  have:=b.leftSize
  have:=b.rightSize
  have:=g.sum
  omega
 have hsz:s.card≤g.a+83839:=by have:=b.range;omega
 obtain⟨i,hi,hμ,hfloor,hmin⟩:=p.find_site b.capDegree g hs hsz
 have hu:(s.card:ℝ)-g.a≤65032+b.d:=by
  rw[sub_le_iff_le_add]
  exact_mod_cast hsize
 have hn:(s.card:ℝ)≤262144:=by
  exact_mod_cast (show s.card≤262144 by rw[←IRSProfile.card_index];exact card_le_univ _)
 have hδ:0≤p.credit b:=
  sum_nonneg (fun z hz=>mul_nonneg (p.pos z hz) (Nat.cast_nonneg _))
 have hcross:=hr.adjusted_cross hu hn hμ
  (by linarith only[p.hit_nonneg i]) hδ hfloor (fun hd=>p.bulk b hd hmin)
 apply hr.impossible (s:=(x₀:ℝ)) (by exact_mod_cast hx₂) hu hcross
 obtain⟨_,_,_,_,hwidth,_,_,hα,hβ,_,_,he⟩:=hr.bounds
 have hbx:x₀≤r.beta:=hx₂.trans hβ.le
 have hbx':(x₀:ℝ)≤r.beta:=by exact_mod_cast hbx
 have hA:(A:ℝ)+g.a+65032≤x₀+(s.card:ℝ):=by exact_mod_cast ha
 have hA':=mul_le_mul_of_nonneg_left
  (show(A:ℝ)+1≤x₀+((s.card:ℝ)-g.a)-65031 by linarith only[hA])
  (sub_nonneg.mpr hbx')
 have hc:=hm i hi
 have hupper:(r.beta:ℝ)≤120000:=by
  exact_mod_cast (show r.beta≤120000 by omega)
 have hgap:(r.beta:ℝ)-x₀≤120000:=by
  linarith only[hupper,Nat.cast_nonneg (α:=ℝ) x₀]
 have hgain:(x₀:ℝ)-18807+(r.beta-x₀)*(1-p.hit i+p.credit b/120000) ≤
   ∑z∈p.support,p.weight z*(if i∈f.hits z then ((x₀-b.heightDiscount z:ℕ):ℝ)
     else ((r.beta-b.heightDiscount z:ℕ):ℝ)):=by
  calc
   _≤(x₀:ℝ)-18807+(r.beta-x₀)*(1-p.hit i)+p.credit b:=by
    linarith only[mul_le_mul_of_nonneg_right hgap hδ]
   _=(∑z∈p.support,p.weight z*(if i∈f.hits z then (x₀:ℝ)-18807
     else (r.beta:ℝ)-18807))+p.credit b:=by rw[p.sum_base];ring
   _≤_:=by
    unfold credit
    rw[←sum_add_distrib]
    apply sum_le_sum
    intro z hz
    rw[←mul_add]
    apply mul_le_mul_of_nonneg_left _ (p.pos z hz)
    have hbase (w:ℕ):(w:ℝ)-18807+b.saving z≤((w-b.heightDiscount z:ℕ):ℝ):=by
     have h:w+b.saving z≤w-b.heightDiscount z+18807:=by
      unfold Family.Basis.heightDiscount
      have hh:b.saving z≤18807:=(min_le_left ..).trans (Nat.sub_le ..)
      omega
     have h':=(Nat.cast_le (α:=ℝ)).mpr h
     rw[Nat.cast_add,Nat.cast_add,Nat.cast_ofNat] at h'
     linarith only[h']
    split_ifs<;>exact hbase _
 have hw:=(mul_le_mul_of_nonneg_left hgain (Nat.cast_nonneg (α:=ℝ) r.c)).trans hc
 rw[Nat.cast_add,Nat.cast_add,Nat.cast_sub (Nat.mul_le_mul hx₁ hx₁)] at hw
 push_cast at hw
 rw[Nat.cast_sub hbx] at hw
 linarith only[hw,hA']

end Distribution
end Aster71
end
end

/- AsterMass71 -/
section
/-! One finite truncation witnesses the weighted curve inequalities for all
proper polynomial cuts, with orders bounded by the four-jet windows. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

variable{E σ J:Type} [Field E][Finite σ]{x:σ→E}{n t L l c:ℕ}
 {P:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}

theorem not_linear_bound{F:ℕ→ℕ}{a:ℚ}(h:¬Cap F 1 a)(L:ℕ):
  ∃n:ℕ,((n:ℚ)+L)*a<F n:=by
 by_contra! hn
 apply h
 refine⟨Polynomial.C a*Polynomial.X+Polynomial.C ((L:ℚ)*a),?_,?_,
  Eventually.of_forall fun i=> ?_⟩
 · exact Polynomial.natDegree_add_le_of_degree_le
    ((Polynomial.natDegree_C_mul_le ..).trans_eq Polynomial.natDegree_X)
    (by rw[Polynomial.natDegree_C];omega)
 · simp
 rw[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
  Polynomial.eval_C,mul_comm a,←add_mul]
 exact hn i

def curveRate(P:Ideal (MvPolynomial σ E))(l c:ℕ):=
 ((c:ℚ)*(affineHilbertPolynomial P).leadingCoeff)/l

structure CurveLevel(P:Ideal (MvPolynomial σ E)) (T:Finset J)
  (u:J→σ→E)(l c L n:ℕ):Prop where
 prime:P.IsPrime
 dim:Koala73.Geometry.dim P=1
 inj:Set.InjOn u (T:Set J)
 scale:0<l
 high:((n:ℚ)+L*l)*curveRate P l c<volume P (T.image u) n

namespace CurveLevel

variable(h:CurveLevel P T u l c L n)
def weight(P:Ideal (MvPolynomial σ E))(T:Finset J)
  (u:J→σ→E)(n:ℕ)(z:J):=
 (localSize P (u z) n:ℝ)/volume P (T.image u) n

include h in
theorem positive:0<volume P (T.image u) n:=by
 have hc:0<(affineHilbertPolynomial P).leadingCoeff:=
  leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
 have hl:=h.scale
 have he:0<(volume P (T.image u) n:ℚ):=lt_of_le_of_lt
  (by unfold curveRate;positivity) h.high
 exact_mod_cast he

include h in
theorem total: ∑z∈T,weight P T u n z=1:=by
 have hp:=h.positive
 unfold weight
 rw[←sum_div,←Nat.cast_sum,volume,sum_image h.inj,div_self]
 rw[volume,sum_image h.inj] at hp
 positivity

include h in
theorem normalized{q:ℕ}{ord:J→ℕ}(hg:g∉P)
  (hv:∀z∈T,g∈P⊔thick (u z) (ord z*l))
  (ht:∀z∈T,ord z≤L)(hq:g.totalDegree≤q):
  (c:ℝ)*(∑z∈T,weight P T u n z*(ord z:ℝ))≤(q:ℝ):=by
 have hl:0<(l:ℚ):=by exact_mod_cast h.scale
 have hp:0<(volume P (T.image u) n:ℝ):=by exact_mod_cast h.positive
 have hcut:=site_degree h.inj h.prime h.dim hg hv
  (fun z hz=>Nat.mul_le_mul_right l (ht z hz)) n
 simp_rw [Nat.cast_mul,←mul_assoc] at hcut
 rw[←sum_mul] at hcut
 have H:(∑z∈T,(localSize P (u z) n:ℚ)*(ord z:ℚ))*c ≤
   (q:ℚ)*volume P (T.image u) n:=by
  apply le_of_mul_le_mul_right _ hl
  rw[mul_right_comm _ (c:ℚ) (l:ℚ),mul_assoc (q:ℚ)]
  refine(mul_le_mul_of_nonneg_right hcut (Nat.cast_nonneg c)).trans ?_
  have hr:=h.high
  rw[curveRate,←mul_div_assoc,div_lt_iff₀ hl] at hr
  rw[show((n:ℚ)+L*l)*g.totalDegree*(affineHilbertPolynomial P).leadingCoeff*c =
    g.totalDegree*(((n:ℚ)+L*l)*(c*(affineHilbertPolynomial P).leadingCoeff)) by ring]
  exact mul_le_mul (by exact_mod_cast hq) hr.le
   (mul_nonneg (by positivity) (mul_nonneg (by positivity)
    (leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top).le)) (by positivity)
 unfold weight
 simp_rw [div_mul_eq_mul_div]
 rw[←sum_div,mul_comm,div_mul_eq_mul_div,div_le_iff₀ hp]
 exact_mod_cast H

end CurveLevel
end Aster71
end
end

/- AsterRetain71 -/
section
/-! Specialization of the reduction formula with a variable degree shift. -/
set_option maxHeartbeats 450000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable{E F:Type} [Field E][Field F]{w:I→K}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{A B:Polynomial F}{n D:ℕ}

theorem Duo.retain(d:Duo (nodeAt ι u) (ι ∘ w) univ D)
  (ha:d.a+A.natDegree≤n)(hb:d.b+B.natDegree≤n)
  (hq:d.mixQ ρ A B≠0)(hn:n<Fintype.card I+D):
  ∃(s:Finset I) (g:Duo P1.node w s D) (t:ℕ),
   s.Nonempty∧t+g.a+sᶜ.card=n∧Nonempty (d.Residual (g.shift ι u) ρ A B t):=by
 let s:=d.retained ρ A B
 have hs:s.Nonempty:=d.active (nodeAt_inj ι u) ha hb hq hn
 obtain⟨g,hg⟩:=Duo.ordered P1.node w s D
 obtain⟨t,ht,hr⟩:=d.residual (g.shift ι u) ρ A B (nodeAt_inj ι u)
  hg ha hb hq (show s=d.retained ρ A B from rfl)
 exact⟨s,g,t,hs,ht,hr⟩

end Aster71
end
end

/- AsterProper71 -/
section
/-! At a moving generic value the first coefficients of both streams are
nonzero. The grid locator is a unit at the common center. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable{E F σ:Type} [Field E][Field F]{f:Family}{b:f.Basis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t y x:ℕ}

namespace Generic
variable(h:Generic b ι u φ ρ D P Q V W v n)

include h in
theorem proper_mix(p:Primitive V W b.d x t)(ht:0<t):
  (b.shift ι u).mixQ ρ p.A p.B≠0:=by
 let d:=b.shift ι u
 exact p.mix_nonzero d ρ v h.fresh ht h.left h.right

end Generic
end Aster71
end
end

/- AsterRecover71 -/
section
/-! At a moving generic value the first coefficients of both streams are
nonzero. The grid locator is a unit at the common center. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable{E F σ:Type} [Field E][Field F]{f:Family}{b:f.Basis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t y x:ℕ}

theorem size_bound{k:ℕ}(hk:k=262144)(hx:x≤65032):
  197112+x<k+132080:=by omega

theorem price_bound{s:Finset I}{a t:ℕ}(h:t+a+sᶜ.card=197112+x):
  t+a+65032≤x+s.card:=by
 have hs:=card_add_card_compl s
 rw[IRSProfile.card_index] at hs
 omega

namespace Generic
variable(h:Generic b ι u φ ρ D P Q V W v n)

include h in
theorem residual(p:Primitive V W b.d x t)(ht:0<t)(hx:x≤65032):
  ∃(s:Finset I) (g:Duo P1.node f.r s 132080) (A:ℕ),
   s.Nonempty∧A+g.a+65032≤x+s.card ∧
   Nonempty ((b.shift ι u).Residual (g.shift ι u) ρ p.A p.B A):=by
 let d:=b.shift ι u
 have hq:=h.proper_mix p ht
 have ha:d.a+p.A.natDegree≤197112+x:=by
  change b.a+p.A.natDegree≤_
  have:=b.leftSize
  have:=p.capA
  omega
 have hb:d.b+p.B.natDegree≤197112+x:=by
  change b.b+p.B.natDegree≤_
  have:=b.rightSize
  have:=p.capB
  omega
 have hn:=size_bound (k:=Fintype.card I) IRSProfile.card_index hx
 obtain⟨s,g,A,hs,hA,hG⟩:=d.retain (n:=197112+x) ha hb hq hn
 exact⟨s,g,A,hs,price_bound hA,hG⟩

end Generic
end Aster71
end
end

/- AsterCurve71 -/
section
/-! Exclusion of a moving curve once its weighted proper-cut inequality is
available. This uses consecutive singular orders and one common rectangular
minor at the best remaining grid site. -/

set_option maxHeartbeats 1000000
set_option maxRecDepth 55000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable{E F σ:Type} [Field E][Field F]{f:Family}{b:f.Basis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}{r:Rate}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t y x:ℕ}

structure Curve(b:f.Basis) (ι:K →+* E) (u:E)
  (φ:MvPolynomial σ E →+* F)(D:MvPolynomial σ E)(P Q:Polynomial (MvPolynomial σ E))
  (n:ℕ)(r:Rate) where
 valid:r.Valid b.d
 enough:2*r.beta≤n
 p:Distribution f
 j:K→σ→E
 samples:∀z∈p.support,b.Sample ι u D P Q n z (j z)
 cut:∀(R:MvPolynomial σ E) (height:ℕ) (order:K→ℕ),
  φ R≠0→ Cost D P Q n height R→(∀z∈p.support,order z≤262144) →
  (∀z∈p.support,Near φ (j z) (order z) R) →
  (r.c:ℝ)*(∑z∈p.support,p.weight z*(order z:ℝ))≤(height:ℝ)

namespace Curve

variable(C:Curve b ι u φ D P Q n r)
 (h:Generic b ι u φ ρ D P Q V W v n)

include C in
theorem singular(h₁:r.alpha≤y)(h₂:y≤r.beta):
  φ (square P Q (y+b.d) (y-b.d)).det=0:=by
 by_contra hne
 obtain⟨hd,_,_,_,_,_,_,ha,_,hbeta,_,_⟩:=C.valid.bounds
 have hy:18807≤y:=ha.le.trans h₁
 have hn:2*y≤n:=(Nat.mul_le_mul_left _ h₂).trans C.enough
 generalize hδ:(18807:ℕ)=δ at hd hy
 have hs (z:K) (hz:z∈C.p.support):=
  Family.Basis.Sample.square (C.samples z hz) (C.p.inside hz) hδ hy hn
 have hk:=C.cut _ _ (fun _=>y-δ) hne (square_cost (hd.trans hy) hn)
  (fun _ _=>by omega) (fun z hz=>Ideal.mem_sup_right (hs z hz))
 rw[←hδ,←sum_mul,C.p.total,one_mul] at hk
 have hx:r.c*(y-18807)≤y*y-b.d*b.d+2*y:=by exact_mod_cast hk
 have hdy:=Nat.mul_le_mul (hd.trans hy) (hd.trans hy)
 have he:=C.valid.determinant h₁ h₂
 omega

include C h in
theorem primitive:∃x,b.d≤x∧x<r.alpha ∧
  Nonempty (Primitive V W b.d x (r.beta+x)):=by
 obtain⟨hd,_,_,_,_,_,_,ha,hb,_,_,_⟩:=C.valid.bounds
 refine jet_of_square_run (hd.trans_lt ha) hb.le h.liveL h.liveR ?_
 intro y h₁ h₂
 have hn:2*y≤n:=(Nat.mul_le_mul_left _ h₂).trans C.enough
 exact(h.presents.square_zero (by omega:y+b.d+(y-b.d)≤n)).mp (C.singular h₁ h₂)

include C h in
theorem impossible: False:= by
  obtain⟨hd,_,_,_,_,_,_,ha,hb,hbeta,halpha,_⟩:= C.valid.bounds
  obtain⟨x,hx,hx',p⟩:= C.primitive h
  let p':= Classical.choice p
  obtain⟨s,g,T,hs,hT,H⟩:= h.residual p' (by omega) (by omega)
  let e: (Fin (x+r.beta) ⊕ Fin (r.beta-x)) ≃ Col (r.beta+b.d) (r.beta-b.d):=
    Fintype.equivOfCardEq (by rw[Fintype.card_sum,Fintype.card_sum]
                              simp only[Fintype.card_fin];omega)
  have hm: x+r.beta≤ n:= (show x+r.beta≤ 2*r.beta by omega).trans C.enough
  let c:= Classical.choice (p'.common h.coeff h.presents h.liveL
    (by omega) (by omega) (by omega) (by omega) hm (by omega) e)
  apply C.p.minor_false b C.valid g hs hx hx'.le hT
  intro i hi
  obtain⟨R,hne,hw,ho⟩:= Family.Basis.rectangular_witness (Classical.choice H)
    h.fresh hx (hx'.trans hb) (ha.trans hb).le C.enough e c hi
  have hc:= C.cut R _ (fun z=>if i∈ f.hits z then x-b.heightDiscount z else r.beta-b.heightDiscount z) hne hw
    (fun z _=>by split_ifs<;>omega) (fun z hz=>ho z (C.p.inside hz) _ (C.samples z hz))
  simpa only[Nat.cast_ite] using hc

end Curve
end Aster71
end
end

/- AsterSlice71 -/
section
/-! A curve cannot carry more than its charged leading coefficient in the
affine embedding by a fixed weighted box of monomials. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable{E F σ τ:Type} [Field E][Field F][Finite τ]
 {f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t l h c:ℕ}
 {T:Finset K}{S:Ideal (MvPolynomial τ E)}{r:Rate}{j:K→τ→E}

def orderPower{E σ:Type} [Field E](P:Ideal (MvPolynomial σ E))(s:σ→E)
  (h:ℕ):=P⊔thick s h

theorem orderPower_pow{p:MvPolynomial σ E}{s:σ→E}
  {P:Ideal (MvPolynomial σ E)}(hp:p∈orderPower P s h)(l:ℕ):
  p^l∈orderPower P s (h*l):=by
 induction l with
 | zero=>
  apply Ideal.mem_sup_right
  rw[Nat.mul_zero]
  exact in_thick.mpr fun _ h'=>(Nat.not_lt_zero _ h').elim
 | succ l ih=>
  obtain⟨a,ha,b,hb,h1⟩:=Submodule.mem_sup.mp ih
  obtain⟨c,hc,d,hd,h2⟩:=Submodule.mem_sup.mp hp
  rw[pow_succ,Nat.mul_succ,←h1,←h2,add_mul,mul_add b]
  exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ ha))
   (Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ hc))
    (Ideal.mem_sup_right (thick_mul hb hd)))

structure Chart(φ:MvPolynomial σ E →+* F) (S:Ideal (MvPolynomial τ E))
  (D:MvPolynomial σ E)(P Q:Polynomial (MvPolynomial σ E))(n l:ℕ) where
 coord:σ→MvPolynomial τ E
 kernel:∀p,φ p=0↔aeval coord p∈S
 scale:0<l
 reduce:∀{p h},Cost D P Q n h p →
  ∃g:MvPolynomial τ E,g.totalDegree≤h∧g-(aeval coord p)^l∈S

namespace Chart
variable(C:Chart φ S D P Q n l)

def point(y:τ→E):σ→E:=fun i=>eval y (C.coord i)

theorem proper{p:MvPolynomial σ E}(hp:φ p≠0)
  (hh:Cost D P Q n h p)(hs:S.IsPrime):
  ∃g:MvPolynomial τ E,g∉S∧g.totalDegree≤h ∧
   ∀y a,Near φ (C.point y) a p→ g∈S⊔thick y (a*l):=by
 obtain⟨g,hg,he⟩:=C.reduce hh
 refine⟨g,?_,hg,fun y a hv=> ?_⟩
 · intro hn
   have hx:(aeval C.coord p)^l∈S:=by
    have H:=S.sub_mem hn he
    rwa[sub_sub_cancel] at H
   exact hp ((C.kernel _).mpr (hs.mem_of_pow_mem _ hx))
 have ht:aeval C.coord p∈orderPower S y a:=by
  obtain⟨a',ha,b',hb,heq⟩:=Submodule.mem_sup.mp hv
  rw[←heq,map_add]
  exact Submodule.mem_sup.mpr
   ⟨_,(C.kernel _).mp ha,_,mapped_thick (fun i=>rfl) hb,rfl⟩
 have H:=Ideal.add_mem (S⊔thick y (a*l)) (Ideal.mem_sup_left he) (orderPower_pow ht l)
 rwa[sub_add_cancel] at H

theorem counted(hl:CurveLevel S T j l c 262144 t){p:MvPolynomial σ E}
  {ord:K→ℕ}(hp:φ p≠0)(hc:Cost D P Q n h p)
  (ho:∀z∈T,ord z≤262144)
  (hv:∀z∈T,Near φ (C.point (j z)) (ord z) p):
  (c:ℝ)*(∑z∈T,CurveLevel.weight S T j t z*(ord z:ℝ))≤(h:ℝ):=by
 obtain⟨g,hg,hd,hv'⟩:=C.proper hp hc hl.prime
 exact hl.normalized hg (fun z hz=>hv' _ _ (hv z hz)) ho hd

end Chart
end Aster71
end
end

/- AsterAtom71 -/
section
/-! The constant Taylor coefficient supplies an atom bound for every
weighted sample. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable{E F σ τ:Type} [Field E][Field F][Finite τ]
 {f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t l h c:ℕ}
 {T:Finset K}{S:Ideal (MvPolynomial τ E)}{r:Rate}{j:K→τ→E}

theorem moving_base{P Q:Polynomial E}(hv:∀c,v≠ρ c)
  (hq:eval 0 Q≠0)
  (h:eval 0 V=eval 0 (P.map ρ)-v*eval 0 (Q.map ρ)):
  ∀c,V.coeff 0≠ρ c:=by
 intro c hc
 have h₀ (U:Polynomial E):eval 0 (U.map ρ)=ρ (eval 0 U):=by
  simpa only[map_zero] using eval_map_apply (p:=U) ρ 0
 rw[h₀,h₀,←coeff_zero_eq_eval_zero V,hc] at h
 apply hv ((eval 0 P-c)/eval 0 Q)
 rw[map_div₀,eq_div_iff ((map_ne_zero_iff ρ ρ.injective).mpr hq),map_sub]
 linear_combination h

namespace Generic
variable(H:Generic b ι u φ ρ D P Q V W v n)

include H in
theorem moving_polynomial(hn:0<n):
  ∃G,Cost D P Q n 1 G∧ ∀c,φ G≠ρ c:=by
 have hL:=H.presents.left 0 hn
 have hR:=H.presents.right 0 hn
 rw[pow_zero,one_mul] at hL hR
 let d:=b.shift ι u
 by_cases hq:eval 0 d.Q≠0
 · refine⟨P.coeff 0,fun w c _ hB=> ?_,?_⟩
   · simpa only[zero_mul,zero_add,one_mul] using hB.left 0 hn
   rw[hL]
   exact moving_base H.moving hq H.left
 have hs:eval 0 d.S≠0:=by
  intro hs
  apply d.unit_at_zero H.fresh
  rw[not_not.mp hq,hs,mul_zero,zero_mul,sub_zero]
 refine⟨Q.coeff 0,fun w c _ hB=> ?_,?_⟩
 · simpa only[zero_mul,zero_add,one_mul] using hB.right 0 hn
 rw[hR]
 exact moving_base H.moving hs H.right

include H in
theorem separator(hn:0<n)(x:σ→E):
  ∃G,φ G≠0∧Cost D P Q n 1 G∧Near φ x 1 G:=by
 obtain⟨G,hG,hc⟩:=H.moving_polynomial hn
 refine⟨G-MvPolynomial.C (MvPolynomial.eval x G),?_,fun w c hD hB=> ?_,?_⟩
 · rw[map_sub,H.coeff,sub_ne_zero]
   exact hc _
 · exact(hG w c hD hB).sub ((WeightCap.const _).mono (Nat.zero_le _))
 apply Ideal.mem_sup_right
 rw[thick_one,MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_C,sub_self]

end Generic

namespace Chart
variable(C:Chart φ S D P Q n l)
 (hl:CurveLevel S T j l r.c 262144 t)
 (H:Generic b ι u φ ρ D P Q V W v n)

include C H hl in
theorem atom(hr:r.Valid b.d)(hn:0<n){z:K}(hz:z∈T):
  262144*CurveLevel.weight S T j t z≤5:=by
 let ord:=fun y:K=>if z=y then 1 else (0:ℕ)
 obtain⟨G,hG,hc,he⟩:=H.separator hn (C.point (j z))
 have hh:=C.counted hl (ord:=ord) hG hc
  (fun _ _=>by unfold ord;split_ifs<;>decide) (by
   intro y hy
   unfold ord
   split_ifs with h
   · subst y
     exact he
   apply Ideal.mem_sup_right
   exact in_thick.mpr fun _ h'=>(Nat.not_lt_zero _ h').elim)
 have hh':(r.c:ℝ)*CurveLevel.weight S T j t z≤1:=by
  simpa[ord,mul_ite,hz] using hh
 have hc:(95000:ℝ)≤r.c:=by exact_mod_cast hr.bounds.2.2.2.1
 have hp:0≤CurveLevel.weight S T j t z:=by unfold CurveLevel.weight;positivity
 linarith only[hh',mul_le_mul_of_nonneg_right hc hp,hp]

include C H in
theorem curve(hr:r.Valid b.d)(hn:2*r.beta≤n)
  (ht:T⊆f.labels)(hu:Set.InjOn j (T:Set K))(hs:S.IsPrime)(hd:dim S=1)
  (hj:∀z∈T,b.Sample ι u D P Q n z (C.point (j z))):
  Cap (volume S (T.image j)) 1 (curveRate S l r.c):=by
 by_contra heavy
 obtain⟨m,hm⟩:=not_linear_bound heavy (262144*l)
 rw[Nat.cast_mul,Nat.cast_ofNat] at hm
 have h₀:CurveLevel S T j l r.c 262144 m:=⟨hs,hd,hu,C.scale,hm⟩
 have hp:0<n:=by
  obtain⟨_,_,_,_,_,_,_,ha,hb,_⟩:=hr.bounds
  omega
 let p:Distribution f:=⟨T,ht,CurveLevel.weight S T j m,
  fun z _=>by unfold CurveLevel.weight;positivity,h₀.total,
  fun z hz=>C.atom h₀ H hr hp hz⟩
 let curve:Curve b ι u φ D P Q n r:=
  ⟨hr,hn,p,fun z=>C.point (j z),hj,fun R h order hne hc ho hv=>
   C.counted h₀ hne hc ho hv⟩
 exact curve.impossible H

end Chart
end Aster71
end
end

/- AsterUnwind71 -/
section
/-! A denominator-cleared Taylor stream on a curve gives the affine
Hilbert bound at the shifted interpolation rate. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable{E F σ τ:Type} [Field E][Field F][Finite τ]
 {f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {φ:MvPolynomial σ E →+* F}{n c l:ℕ}{w:σ→ℕ}

def unwind(φ:MvPolynomial σ E →+* F)(D:MvPolynomial σ E)
  (G:ℕ→MvPolynomial σ E)(n:ℕ):=
 ofFn n fun i=>φ (G i)/(φ D)^i.val

theorem unwind_coeff(hD:φ D≠0)(G:ℕ→MvPolynomial σ E)
  (i:ℕ)(hi:i<n):
  φ (G i)=(φ D)^i*(unwind φ D G n).coeff i:=by
 rw[unwind,ofFn_coeff_eq_val_of_lt _ hi,mul_div_cancel₀ _ (pow_ne_zero _ hD)]

theorem unwind_value(φ:MvPolynomial σ E →+* F)(D:MvPolynomial σ E)
  (G:ℕ→MvPolynomial σ E)(hn:0<n):
  eval 0 (unwind φ D G n)=φ (G 0):=by
 rw[←coeff_zero_eq_eval_zero,unwind,ofFn_coeff_eq_val_of_lt _ hn]
 simp

namespace Family.Basis

theorem source_generic(b:f.Basis)(ι:K →+* E)(u:E)
  (hf:∀i,nodeAt ι u i≠0)
  (hφ:∀c,φ (MvPolynomial.C c)=ρ c)
  (hD:φ D≠0)(hm:∀c,φ (G 0)≠ρ c)(hn:0<n):
  Generic b ι u φ ρ D (b.sourceL ι u D G n) (b.sourceR ι u D G n)
   ((translate ι u b.P).map ρ-(translate ι u b.Q).map ρ*unwind φ D G n)
   ((translate ι u b.R).map ρ-(translate ι u b.S).map ρ*unwind φ D G n)
   (φ (G 0)) n:=by
 refine⟨hφ,hf,hm,⟨hD,defect_eval hφ (unwind_coeff hD G) _ _,
  defect_eval hφ (unwind_coeff hD G) _ _⟩,?_,?_⟩
 · rw[eval_sub,eval_mul,unwind_value φ D G hn,mul_comm _ (φ (G 0))]
   rfl
 rw[eval_sub,eval_mul,unwind_value φ D G hn,mul_comm _ (φ (G 0))]
 rfl

end Family.Basis
end Aster71
end
end

/- AsterLift71 -/
section
/-! The curve estimate for a general monomial embedding. Its ordinary
degree is measured in the embedding coordinates, and its local orders in
the original coordinates. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable{E F σ τ:Type} [Field E][Field F]
 {f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{n c l:ℕ}{w:σ→ℕ}

structure Embedding(E σ τ:Type) [Field E] where
 tile:MvPolynomial τ E →ₐ[E] MvPolynomial σ E
 slot:σ→τ
 unit:∀i,tile (MvPolynomial.X (slot i))=MvPolynomial.X i

namespace Embedding

variable(B:Embedding E σ τ)

def image(x:σ→E)(i:τ):=eval x (B.tile (MvPolynomial.X i))

def pull(P:Ideal (MvPolynomial σ E)):=Ideal.comap B.tile P

theorem value(x:σ→E)(i:σ):B.image x (B.slot i)=x i:=by
 rw[image,B.unit,eval_X]

theorem image_inj:Function.Injective B.image:=by
 intro x y h
 funext i
 exact(B.value x i).symm.trans ((congrFun h (B.slot i)).trans (B.value y i))

theorem eval_image(x:σ→E)(R:MvPolynomial τ E):
  eval (B.image x) R=eval x (B.tile R):=by
 have he:(aeval (B.image x):MvPolynomial τ E →ₐ[E] E) =
   (aeval x).comp B.tile:=by
  ext i
  rw[aeval_X,AlgHom.comp_apply,aeval_eq_eval]
  rfl
 simpa only[aeval_eq_eval,AlgHom.comp_apply] using DFunLike.congr_fun he R

theorem retract(R:MvPolynomial σ E):
  B.tile (aeval (fun i=>MvPolynomial.X (B.slot i)) R)=R:=by
 have h:B.tile.comp (aeval fun i=>MvPolynomial.X (B.slot i)) =
   AlgHom.id E (MvPolynomial σ E):=by
  ext i
  rw[AlgHom.comp_apply,aeval_X,B.unit,AlgHom.id_apply]
 exact DFunLike.congr_fun h R

theorem surjective:Function.Surjective B.tile:=fun R=>⟨_,B.retract R⟩

def lifts(R:MvPolynomial σ E)(r:ℕ):Prop:=
 ∃L:MvPolynomial τ E,L.totalDegree≤r∧B.tile L=R

def Realizes(D:MvPolynomial σ E)(P Q:Polynomial (MvPolynomial σ E))(n l:ℕ):Prop:=
 ∀{R h},Cost D P Q n h R→B.lifts (R^l) h

def chart(φ:MvPolynomial σ E →+* F)(hl:0<l)
  (h:B.Realizes D P Q n l):Chart φ (B.pull (RingHom.ker φ)) D P Q n l where
 coord:=fun i=>MvPolynomial.X (B.slot i)
 kernel:=by
  intro R
  change φ R=0↔φ (B.tile (aeval (fun i=>MvPolynomial.X (B.slot i)) R))=0
  rw[B.retract]
 scale:=hl
 reduce:=by
  intro R h' hr
  obtain⟨L,hL,e⟩:=h hr
  refine⟨L,hL,?_⟩
  change φ (B.tile (L-(aeval (fun i=>MvPolynomial.X (B.slot i)) R)^l))=0
  rw[map_sub,map_pow,B.retract,e,sub_self,map_zero]

theorem chart_point(φ:MvPolynomial σ E →+* F)(hl:0<l)
  (h:B.Realizes D P Q n l)(x:σ→E):
  (B.chart φ hl h).point (B.image x)=x:=by
 funext i
 change eval (B.image x) (MvPolynomial.X (B.slot i))=_
 rw[eval_X,B.value]

variable[Finite τ]{r:Rate}{T:Finset K}{j:K→σ→E}

theorem curve(hr:r.Valid b.d)(hn:2*r.beta≤n)(hl:0<l)
  (hf:∀i,nodeAt ι u i≠0)(hφ:∀c,φ (MvPolynomial.C c)=ρ c)
  (hD:φ D≠0)(hm:∀c,φ (G 0)≠ρ c)
  (h:B.Realizes D (b.sourceL ι u D G n) (b.sourceR ι u D G n) n l)
  (hd:dim (B.pull (RingHom.ker φ))=1)
  (ht:T⊆f.labels)(hj:Set.InjOn j (T:Set K))
  (hu:∀z∈T,eval (j z) D≠0)
  (hG:∀z∈T, ∀i<n,eval (j z) (G i) =
   (eval (j z) D)^i*(translate ι u (f.g z)).coeff i):
  Cap (volume (B.pull (RingHom.ker φ)) (T.image (B.image ∘ j))) 1
   (curveRate (B.pull (RingHom.ker φ)) l r.c):=by
 have hi:0<n:=by
  obtain⟨_,_,_,_,_,_,_,ha,hb,_⟩:=hr.bounds
  omega
 have H:=b.source_generic ι u hf hφ hD hm hi
 have hp:(B.pull (RingHom.ker φ)).IsPrime:=
  (RingHom.ker_isPrime φ).comap B.tile
 have hji:Set.InjOn (B.image ∘ j) (T:Set K):=
  fun _ hx _ hy he=>hj hx hy (B.image_inj he)
 refine(B.chart φ hl h).curve H hr hn ht hji hp hd (fun z hz=> ?_)
 rw[Function.comp_apply,B.chart_point]
 exact b.source_sample ι u z (hu z hz) (hG z hz)

end Embedding
end Aster71
end
end

/- AsterImage71 -/
section
/-! Pullback along an affine monomial embedding preserves dimension and
every truncated local length. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Embedding
open MvPolynomial Finset Koala73.Geometry Module
open scoped Classical

variable{E σ τ:Type} [Field E](B:Embedding E σ τ)

def factor(P:Ideal (MvPolynomial σ E)):
  MvPolynomial τ E ⧸ B.pull P →ₐ[E] MvPolynomial σ E ⧸ P:=
 Ideal.quotientMapₐ P B.tile le_rfl

theorem factor_mk(P:Ideal (MvPolynomial σ E))(p:MvPolynomial τ E):
  B.factor P (Ideal.Quotient.mk (B.pull P) p)=Ideal.Quotient.mk P (B.tile p):=rfl

theorem factor_bij(P:Ideal (MvPolynomial σ E)):Function.Bijective (B.factor P):=by
 constructor
 · intro x y h
   obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
   obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective y
   rw[B.factor_mk,B.factor_mk,Ideal.Quotient.eq] at h
   rw[Ideal.Quotient.eq,pull,Ideal.mem_comap,map_sub]
   exact h
 intro a
 obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective a
 obtain⟨y,rfl⟩:=B.surjective x
 exact⟨_,B.factor_mk P y⟩

theorem dimension[Finite σ][Finite τ](P:Ideal (MvPolynomial σ E)):
  dim (B.pull P)=dim P:=
 (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective (B.factor P)
  (RingHom.Finite.of_surjective _ (B.factor_bij P).2) (B.factor_bij P).1).symm

theorem thick_map(x:σ→E)(n:ℕ):
  thick (B.image x) n≤B.pull (thick x n):=by
 have h:(thick (B.image x) 1).map B.tile≤thick x 1:=by
  rw[Ideal.map_le_iff_le_comap]
  intro p hp
  change B.tile p∈thick x 1
  rw[thick_one,aeval_eq_eval,←B.eval_image,←aeval_eq_eval]
  exact thick_one.mp hp
 rw[pull,←Ideal.map_le_iff_le_comap,thick_eq_pow,thick_eq_pow x,Ideal.map_pow]
 exact Ideal.pow_right_mono h _

theorem pull_local(P:Ideal (MvPolynomial σ E))(x:σ→E)(n:ℕ):
  B.pull P⊔thick (B.image x) n=B.pull (P⊔thick x n):=by
 refine le_antisymm (sup_le (Ideal.comap_mono le_sup_left)
  ((B.thick_map x n).trans (Ideal.comap_mono le_sup_right))) ?_
 intro p hp
 change B.tile p∈P⊔thick x n at hp
 obtain⟨a,ha,b,hb,he⟩:=Submodule.mem_sup.mp hp
 let q:MvPolynomial τ E:=aeval (fun i=>MvPolynomial.X (B.slot i)) b
 have hq:q∈thick (B.image x) n:=
  mapped_thick (fun i=>by rw[eval_X,B.value]) hb
 have hq':p-q∈B.pull P:=by
  change B.tile (p-q)∈P
  rw[map_sub,←he,show B.tile q=b from B.retract b,add_sub_cancel_right]
  exact ha
 exact Submodule.mem_sup.mpr ⟨_,hq',_,hq,sub_add_cancel _ _⟩

theorem local_eq(P:Ideal (MvPolynomial σ E))(x:σ→E)(n:ℕ):
  localSize (B.pull P) (B.image x) n=localSize P x n:=by
 rw[localSize,localSize,B.pull_local]
 exact(LinearEquiv.ofBijective (B.factor (P⊔thick x (n+1))).toLinearMap
  (B.factor_bij _)).finrank_eq

theorem volume_eq(P:Ideal (MvPolynomial σ E))(T:Finset (σ→E)):
  volume (B.pull P) (T.image B.image)=volume P T:=by
 funext n
 rw[volume,volume,sum_image B.image_inj.injOn]
 exact sum_congr rfl fun _ _=>B.local_eq _ _ _

end Aster71.Embedding
end
end

/- AsterHilbert71 -/
section
/-! A single local length is bounded by the ordinary affine Hilbert
function. Consequently lower-dimensional primes can always be dropped
from an upper estimate of the leading coefficient. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

variable{E σ τ J:Type} [Field E][Finite σ][Finite τ]
 {P I:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{w v:J→ℕ}
 {d l:ℕ}{c b:ℚ}{B:Embedding E σ τ}

theorem around_degree(u:σ→E)(f:MvPolynomial σ E):
  (around u f).totalDegree≤f.totalDegree:=by
 letI:=Fintype.ofFinite σ
 exact mapped_price (F:=fun i=>MvPolynomial.C (u i)+MvPolynomial.X i)
  (fun i=>(totalDegree_add ..).trans (by simp)) (WeightCap.of_total le_rfl)

theorem local_hilbert(P:Ideal (MvPolynomial σ E))(x:σ→E)(n:ℕ):
  localSize P x n≤affineHilbertFunction P n:=by
 let hP:P≤P⊔thick x (n+1):=le_sup_left
 let F:=(Ideal.Quotient.factorₐ E hP).toLinearMap.domRestrict (quotientDegreeLE P n)
 suffices Function.Surjective F from LinearMap.finrank_le_finrank_of_surjective this
 intro a
 obtain⟨f,rfl⟩:=Ideal.Quotient.mk_surjective a
 obtain⟨g,hg,he⟩:=low_part (around x f) n
 refine⟨⟨Ideal.Quotient.mk P (around (-x) g),
  mk_mem_quotientDegreeLE ((around_degree _ _).trans hg)⟩,?_⟩
 symm
 change Ideal.Quotient.mk _ f=Ideal.Quotient.mk _ (around (-x) g)
 rw[Ideal.Quotient.eq]
 apply Ideal.mem_sup_right
 change around x (f-around (-x) g)∈idealOfVars σ E^(n+1)
 rwa[map_sub,around_around]

theorem load_hilbert(P:Ideal (MvPolynomial σ E))(T:Finset J)
  (u:J→σ→E)(w:J→ℕ):
  Cap (load P T u w) (dim P)
   ((∑z∈T,w z:ℕ)*(affineHilbertPolynomial P).leadingCoeff):=by
 have h:Cap (affineHilbertFunction P) (dim P)
   (affineHilbertPolynomial P).leadingCoeff:=
  ⟨_,le_rfl,le_rfl,(eventually_eval_affineHilbertPolynomial P).mono fun _ h=>h.ge⟩
 refine cap_mono (cap_scale h (∑z∈T,w z)) (fun n=> ?_) le_rfl
 rw[load,sum_mul]
 exact sum_le_sum fun z _=>Nat.mul_le_mul_left _ (local_hilbert P (u z) n)

theorem load_lower_dim(hd:dim P<d):
  Cap (load P T u w) d 0:=cap_raise (load_hilbert ..) hd le_rfl

def coeff(B:Embedding E σ τ)(P:Ideal (MvPolynomial σ E))(d:ℕ):ℚ:=
 (affineHilbertPolynomial (B.pull P)).coeff d

theorem coeff_nonneg(hd:dim P≤d):0≤coeff B P d:=
 hp_nonneg _ _ ((B.dimension P).trans_le hd)

theorem coeff_pos(hp:P≠ ⊤)(hd:dim P=d):0<coeff B P d:=by
 have h:B.pull P≠ ⊤ := by
  intro h
  have ht:(1:MvPolynomial τ E)∈B.pull P:=(Ideal.eq_top_iff_one _).mp h
  change B.tile 1∈P at ht
  rw[map_one] at ht
  exact hp ((Ideal.eq_top_iff_one _).mpr ht)
 rw[coeff,←hd,←B.dimension P]
 exact leadingCoeff_affineHilbertPolynomial_pos h

theorem coeff_lower(hd:dim P<d):coeff B P d=0:=
 Polynomial.coeff_eq_zero_of_natDegree_lt ((B.dimension P).trans_lt hd)

theorem Embedding.pull_span(B:Embedding E σ τ)(P:Ideal (MvPolynomial σ E))
  (g:MvPolynomial τ E):
  B.pull (P⊔Ideal.span {B.tile g})=B.pull P⊔Ideal.span {g}:=by
 refine le_antisymm ?_ (sup_le (Ideal.comap_mono le_sup_left)
  (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
 · intro p hp
   change B.tile p∈P⊔Ideal.span {B.tile g} at hp
   obtain⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp hp
   obtain⟨q,rfl⟩:=Ideal.mem_span_singleton.mp hv
   obtain⟨a,rfl⟩:=B.surjective q
   have h:p-g*a∈B.pull P:=by
    change B.tile (p-g*a)∈P
    rwa[map_sub,map_mul,←he,add_sub_cancel_right]
   exact Submodule.mem_sup.mpr
    ⟨_,h,_,Ideal.mem_span_singleton.mpr ⟨a,rfl⟩,sub_add_cancel _ _⟩
 exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

theorem Embedding.pull_colon(B:Embedding E σ τ)(P:Ideal (MvPolynomial σ E))
  (g:MvPolynomial τ E):
  B.pull (P.colon {B.tile g})=(B.pull P).colon {g}:=by
 ext p
 rw[Submodule.mem_colon_singleton,smul_eq_mul,pull,pull,Ideal.mem_comap,Ideal.mem_comap,
  Submodule.mem_colon_singleton,smul_eq_mul,map_mul]

theorem coeff_step(hd:dim P≤d)(g:MvPolynomial σ E):
  coeff B (P⊔Ideal.span {g}) d+coeff B (P.colon {g}) d≤coeff B P d:=by
 obtain⟨a,rfl⟩:=B.surjective g
 rw[coeff,coeff,B.pull_span,B.pull_colon]
 exact hp_step _ _ _ ((B.dimension P).trans_le hd)

end Aster71
end
end

/- AsterLength71 -/
section
/-! Length of the image of an arbitrary ideal in a truncated
neighbourhood. The ambient quotient always has finite dimension. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise

variable{E σ:Type} [Field E][Finite σ]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}

def slot(I J:Ideal (MvPolynomial σ E))(x:σ→E)(n:ℕ):=
 (J.restrictScalars E).map (Ideal.Quotient.mkₐ E (I⊔thick x (n+1))).toLinearMap

def jetLength(I J:Ideal (MvPolynomial σ E))(x:σ→E)(n:ℕ):=
 Module.finrank E (slot I J x n)

theorem slot_mem(g:MvPolynomial σ E)(hg:g∈J):
  Ideal.Quotient.mk (I⊔thick x (n+1)) g∈slot I J x n:=
 Submodule.mem_map.mpr ⟨g,hg,rfl⟩

theorem split_jet(I J:Ideal (MvPolynomial σ E))(x:σ→E)(n:ℕ):
  localSize I x n=localSize (I⊔J) x n+jetLength I J x n:=by
 let h:I⊔thick x (n+1)≤I⊔J⊔thick x (n+1):=
  sup_le_sup_right le_sup_left _
 let f:=(Ideal.Quotient.factorₐ E h).toLinearMap
 have he:LinearMap.ker f=slot I J x n:=by
  ext y
  obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective y
  rw[LinearMap.mem_ker]
  change Ideal.Quotient.mk (I⊔J⊔thick x (n+1)) p=0↔_
  rw[Ideal.Quotient.eq_zero_iff_mem,sup_right_comm I J]
  constructor
  · intro hp
    obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hp
    rw[map_add,Ideal.Quotient.eq_zero_iff_mem.mpr ha,zero_add]
    exact slot_mem _ hb
  · intro hp
    obtain⟨a,ha,he⟩:=Submodule.mem_map.mp hp
    change Ideal.Quotient.mk _ a=Ideal.Quotient.mk _ p at he
    have hh:=Ideal.Quotient.eq.mp he.symm
    exact Submodule.mem_sup.mpr ⟨_,hh,_,ha,sub_add_cancel _ _⟩
 have hr:=f.finrank_range_add_finrank_ker
 rw[LinearMap.range_eq_top.mpr (Ideal.Quotient.factor_surjective h),finrank_top,he] at hr
 exact hr.symm


end Aster71
end
end

end

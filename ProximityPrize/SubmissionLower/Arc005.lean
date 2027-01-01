import ProximityPrize.SubmissionLower.LegacyPart103
import ProximityPrize.SubmissionLower.LegacyPart146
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
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Module.ZMod
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
/- The order-three pivot is shared by both interpolation problems. -/
/- PivotCount71 -/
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
noncomputable section
namespace Koala73.Pivot7101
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
   exact .base _ _ _ _ _ (by omega) (by omega) (by clear * - h₁ h₃ h₄ h₆; omega)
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
 rw[show b+q+2*(c+v)=b+2*c+(q+2*v) by clear * -; omega,
  show b+2*c+(q+2*v)+(s+w)=b+2*c+s+(q+2*v+w) by clear * -; omega,add_assoc c v 1]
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
      exact hp.cross.join (hp.plain a (b-1) c 0) (by clear * - hs hc h₂; omega) rfl (by omega) rfl rfl
  by_cases h₂:2≤b
  · exact hp.cubic.join (ih (b:=b-2) (c:=c) (k:=k-3) (s:=s-1)
     (by omega) (by omega) (by omega) (by clear * - hs hc h h₂; omega))
     (by omega) rfl (by omega) (by omega) rfl
  by_cases h₁:1≤c
  · exact hp.high.join (ih (b:=b) (c:=c-1) (k:=k-3) (s:=s-2)
     (by omega) (by omega) (by omega) (by clear * - hs hc h h₂; omega))
     rfl (by omega) (by clear * - hs hc h h₂; omega) (by omega) rfl
  by_cases h₀:1≤b
  · exact hp.tall.join (ih (b:=b-1) (c:=c) (k:=k-3) (s:=s-2)
     (by omega) (by omega) (by omega) (by clear * - hs hb h h₂ h₁ h₀; omega))
     (by omega) rfl (by clear * - hs hb h h₂ h₁ h₀; omega) (by omega) rfl
  exact hp.three.join (ih (b:=b) (c:=c) (k:=k-3) (s:=s-3)
   (by omega) (by omega) (by omega) (by clear * - hs hb hc h h₂ h₁ h₀; omega))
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
  clear * - hw; omega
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
   clear * - hw hh; omega
  refine(pow_dvd_pow _ hu).trans ?_
  rw[pow_add,raw]
  exact mul_dvd_mul hx (by simp)
 have hn:=hm.mem S (fun _ _ _ _ _ h₁ h₂ h₃=>hs _ _ _ _ _ h₁ (by unfold s at h₂;clear * - hw h₁ h₂ h₃; omega) h₃)
 simpa only[sub_sub_cancel,Nat.add_zero] using S.sub_mem hd hn
theorem Hit.reduce(hp:J.Hit)
  (hz:∀r,J.t^m∣r→ r∈S)
  (hs:∀h a b c d,b+2*c+3*d≤W→h<count W m a b c d→J.raw h a b c d∈S)
  (hw:b+2*c+3*d≤W):J.raw h a b c d∈S:=by
 suffices ∀i j h a b c d,b+2*c+3*d≤W→ W-(b+2*c+3*d)< i→ W-c<j →
   J.raw h a b c d∈S from this (W+1) (W+1) _ _ _ _ _ hw (by omega) (by clear * - hw; omega)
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
   · exact jh _ _ _ _ _ h₅ (by omega) (by clear * - h₃ h₅ h₆ h₇; omega)
   exact ih (W+1) _ _ _ _ _ h₅ (by omega) (by clear * - h₄ h₅; omega)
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
theorem card_keys(W m:ℕ):(keys W m).card=bill W m:=by
 simp[keys,bill,card_sigma,apply_ite Finset.card]
theorem key(hw:b+2*c+3*d≤W)(hh:h<count W m a b c d):
  (⟨d,c,b,a,h⟩:Row)∈keys W m:=by
 simp only[keys,mem_sigma,mem_range,ite_eq_left hw]
 unfold count at *
 clear * - hw hh; omega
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
section
/- GoalPacket7101 -/
section GateDefinitions
namespace GoalPacket7101
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def ExcludeAt(budget lower upper:ℕ):Prop:=
 ∀{r:I→K} {g:Decoders} {t:Finset K} {B V:Polynomial K}
  {F:Decoders}{a:ℕ}{w:K},
  Chord r g t B V F a w →
  budget=t.card →
  (∀z∈t,178286≤(marks r (g z)).card) →
  a+lower≤B.natDegree →
  B.natDegree≤a+upper→False
def Low:Prop:=ExcludeAt 245700000000000000 1 969
def High:Prop:=ExcludeAt 250220000000000000 970 5464
end GoalPacket7101
end GateDefinitions
end
section
-- ArcOrigin
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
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
 mass:∀z∈labels,178286≤(marks r (g z)).card
 degree:∀{z},z∈labels→(g z).natDegree≤132178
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
theorem size_misses(hz:z∈f.labels):(f.misses z).card≤83858:=by
 have hh:178286≤(f.hits z).card:=f.mass z hz
 rw[misses,card_compl,IRSProfile.card_index]
 omega
theorem choose_hits(hz:z∈f.labels):
  ∃s⊆f.hits z,s.card=178286:=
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
  (f.hits z ∩ f.hits y).card≤132178:=
 f.pair_hits_bound f.degree hz hy hne
theorem pair_misses(hz:z∈f.labels)(hy:y∈f.labels)(hne:z≠y):
  129966≤(f.misses z ∪ f.misses y).card:=by
 have h:=f.pair_hits hz hy hne
 rw[misses,misses, ←compl_inter,card_compl,IRSProfile.card_index]
 omega
theorem outside_misses(hz:z∈f.labels)(hy:y∈f.labels)(hne:z≠y)
  {zeros:Finset I}(hzero:f.misses y⊆zeros)(hsmall:zeros.card≤102332):
  27634≤(f.misses z \ zeros).card:=by
 have h:=f.pair_misses hz hy hne
 have sub:f.misses z ∪ f.misses y⊆f.misses z \ zeros ∪ zeros:=by
  intro i hi
  rcases mem_union.mp hi with hi | hi
  · by_cases he:i∈zeros
    · exact mem_union_right _ he
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,he⟩)
  · exact mem_union_right _ (hzero hi)
 have ht:=(card_le_card sub).trans (card_union_le ..)
 omega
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
theorem miss_degree(hz:z∈f.labels):(f.missLoc z).natDegree≤83858:=by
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
 · clear * - hp hr ht h₁ h₂ hq hs; omega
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
theorem diff_ne(hx:Function.Injective x){i:J}(hi:i∉s):
  diff (x i) (w i) d.P d.Q≠0∨diff (x i) (w i) d.R d.S≠0:=by
 by_contra! h
 have h₁:=sub_eq_zero.mp h.1
 have h₂:=sub_eq_zero.mp h.2
 apply hi
 apply(locator_eval x s hx i).mp
 rw[←d.det,eval_sub,eval_mul,eval_mul,h₁,h₂]
 ring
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
section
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
theorem fits(hdeg:∀{z},z∈f.labels→(f.g z).natDegree≤131994)(hz:z∈f.labels):
  Fit 132080 215938 (f.g z*f.missLoc z) (f.missLoc z):=by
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
 range:d≤18826
 capDegree:∀{z},z∈f.labels→(f.g z).natDegree≤131994
theorem basis(hdeg:∀{z},z∈f.labels→(f.g z).natDegree≤131994):Nonempty f.Basis:=by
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
 smallL:Small b.a 215938 L
 smallM:Small b.b 215938 M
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
theorem translate_neg:translate ρ u (-P)= -translate ρ u P:=by
 rw[translate,Polynomial.map_neg,map_neg]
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
theorem heightM:l.M.natDegree+b.d≤18826:=by
 have:=b.rightSize
 rcases l.smallM with h|h
 · rw[h,natDegree_zero,zero_add]
   exact b.range
 omega
theorem heightL:l.L.natDegree≤18826+b.d:=by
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
 refine⟨n-sᶜ.card-g.a,by clear * - hc hc'; omega,⟨⟨L,M,?_,?_,?_,?_,fun i hi=>(hmem i).mp hi⟩⟩⟩
 · rcases hL with h|h
   · rw[h,natDegree_zero];omega
   clear * - hc hc' h; omega
 · rcases hM with h|h
   · rw[h,natDegree_zero];omega
   clear * - hg hc hc' h; omega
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
section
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
 refine⟨x,by omega,by omega,⟨⟨A,B,ha,hb',cop,by omega,by omega,by clear * -; omega,?_⟩⟩⟩
 apply order_cancel_degree hc' (by clear * - h₃ h₄; omega:C'.natDegree+(b+x)≤2*b)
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
   have ray:p.A*M=p.B*L:=same_ray hv hc hf (by clear * - ha hm; omega) (by omega)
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
theorem shifted_product(V:Polynomial R)(v:Fin k→R):
  (Matrix.of (fun i:Fin a=>fun j:Fin k=>
   (V*Polynomial.X^(j:ℕ)).coeff i)) *ᵥ v=toFn a (V*Polynomial.ofFn k v):=by
 funext i
 exact row_sum V i v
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
 change Polynomial.ofFn a ((Matrix.of fun i:Fin a=>fun j:Fin k=>
  (A*Polynomial.X^(j:ℕ)).coeff i) *ᵥ v)=_
 rw[shifted_product]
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
 change Polynomial.ofFn b ((Matrix.of fun i:Fin b=>fun j:Fin k=>
  (B*Polynomial.X^(j:ℕ)).coeff i) *ᵥ v)=_
 rw[shifted_product]
 apply ofFn_comp_toFn_eq_id_of_natDegree_lt
 exact natDegree_mul_le.trans_lt (lt_of_lt_of_le
  (Nat.add_lt_add_left (ofFn_natDegree_lt (by omega) v) _) h)
section
variable{E:Type} [Field E]{V W:Polynomial E}{y:ℕ}
theorem approx_of_singular(hy:d<y)(hs:(square V W (y+d) (y-d)).det=0):
  ∃L M,Approx V W d y L M:=by
 obtain⟨v,hv,h⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hs
 rw[square_kernel,show y+d+(y-d)=2*y by clear * - hy; omega] at h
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
  clear * - hd hp ht he; omega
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
section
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
   (band_step hv hh) (h.shift l) (by decide) hd (by simpa using hb)
 exact cap_mono ha band_ge le_rfl
end Aster71
end
end
end
end
section
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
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
 have hl:p.A.natDegree+k≤a:=by have:=p.capA;clear * - ha hb hm this; omega
 have hr:p.B.natDegree+k≤b:=by omega
 rw[tableau_kernel,hm]
 have H:=p.kernel (L:=leftPoly v) (M:=rightPoly v) hv (by omega) hk
 constructor
 · intro h
   have h₁:(leftPoly v).natDegree<a:=ofFn_natDegree_lt (by clear * - ha hb hm hk hl; omega) _
   have h₂:(rightPoly v).natDegree<b:=ofFn_natDegree_lt (by clear * - hb hm hk hd; omega) _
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
  (fun i j=>h.row ((finSumFinEquiv i).isLt.trans_le (by clear * - hd hn; omega)) j) ?_ ?_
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
    clear * - hb hm hl hs this; omega
   have hr:ladder m+(∑i,(f i).val)≤tariff d x k t-l +baseWeight a b:=by
    have:=price_identity ha hb hm hd t
    clear * - hl hl' this; omega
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
 refine⟨⟨hφ,h.unit,by have:=p.capA;clear * - ha hb hm this; omega,by have:=p.capB;omega,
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
theorem at_miss (U V L M H : Polynomial E) (u : E) (G : Polynomial F)
    (hg : G.natDegree ≤ t)
    (hv : Polynomial.X^(t+k) ∣ U.map ρ*A+V.map ρ*B-G)
    (hz : Presents (MvPolynomial.eval s) D P Q (H*L) (H*M) n)
    (hn : m ≤ n) (hd : Short L M a b d) (he : d+r ≤ m+k)
    {l : E} (hl : l ≠ 0)
    (ha : eval (ρ u) (L.map ρ*A+M.map ρ*B) = ρ l * eval (ρ u) G) :
    Near φ s r (witness e D P Q t U V u) := by
  apply Near.cancel (q:=MvPolynomial.C (l^k)*D^baseWeight a b) _
    (by rw [map_mul,MvPolynomial.eval_C,map_pow]
        exact mul_ne_zero (pow_ne_zero _ hl) (pow_ne_zero _ hz.unit))
  rw [mul_assoc]
  refine near_of_equal ?_ (Ideal.mul_mem_left _ (D^tailWeight t k)
    (Trace.miss_order hz hn hd he e u))
  rw [map_mul,h.coeff,h.value U V u G hg hv,map_mul,map_pow,h.jet,ha,map_pow,mul_pow]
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
 exact Trace.square_order h (by clear * - hn hd hy; omega) hs (by omega)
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
  Short (translate ι u l.M) (translate ι u (-l.L)) (y+b.d) (y-b.d) (y+18826):=by
 constructor
 · rw[translate_degree]
   have:=l.heightM
   omega
 rw[translate_degree,natDegree_neg]
 have:=l.heightL
 omega
theorem Sample.square(h:b.Sample ι u D V W n z j)(hz:z∈f.labels)
  {δ:ℕ}(hδ:18826=δ)(hy:δ≤y)(hn:2*y≤n):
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
 min (18826-b.d) (min 5000 ((f.hits z).card-178286))
def heightDiscount(b:f.Basis)(z:K):=18826-b.saving z
theorem smallLocator(b:f.Basis)(hz:z∈f.labels)(ι:K →+* E)(u:E)
  (hy:b.d≤y):
  ∃l:b.Locator z,Short (translate ι u l.M) (translate ι u (-l.L))
   (y+b.d) (y-b.d) (y+b.heightDiscount z):=by
 have hmass:178286≤(f.hits z).card:=f.mass z hz
 have hmiss:(f.missLoc z).natDegree+(f.hits z).card=262144:=by
  rw[Family.missLoc,locator_degree,Family.misses,card_compl,IRSProfile.card_index]
  have h:(f.hits z).card≤262144:=by rw[←IRSProfile.card_index];exact card_le_univ _
  omega
 have hfit:Fit 132080 (215938-b.saving z) (f.g z*f.missLoc z) (f.missLoc z):=by
  have hd:=b.capDegree hz
  unfold saving
  exact⟨natDegree_mul_le.trans (by omega),.inr (by clear * - hmass hmiss; omega)⟩
 obtain⟨L,M,hL,hM,hp,hq⟩:=b.solve P1.node.injective (f.fits_matches z) hfit
 have hL':Small b.a 215938 L:=hL.imp_right (fun h=>h.trans (Nat.sub_le ..))
 have hM':Small b.b 215938 M:=hM.imp_right (fun h=>h.trans (Nat.sub_le ..))
 let l:b.Locator z:=⟨L,M,hL',hM',hp,hq⟩
 refine⟨l,?_,?_⟩
 · rw[translate_degree]
   dsimp only[l,heightDiscount]
   have:=b.rightSize
   have hr:=b.range
   unfold Small at hM
   have hs:b.saving z≤18826-b.d:=min_le_left ..
   generalize b.saving z=k at hs hM ⊢
   rcases hM with e|e
   · rw[e,natDegree_zero];clear * - this hr hs; omega
   clear * - this e; omega
 · rw[translate_degree,natDegree_neg]
   dsimp only[l,heightDiscount]
   have:=b.leftSize
   unfold Small at hL
   have hs:b.saving z≤18826-b.d:=min_le_left ..
   generalize b.saving z=k at hs hL ⊢
   rcases hL with e|e
   · rw[e,natDegree_zero];clear * - hy this; omega
   clear * - hy this e; omega
theorem rectangular_witness
  (r:(b.shift ι u).Residual (g.shift ι u) ρ A B t)
  (hnz:∀i,nodeAt ι u i≠0)
  (hx:b.d≤x)(hxy:x<y)(hy:18826≤y)(hn:2*y≤n)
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
    (by omega) (by omega) (by clear * - hxy; omega) hx (by omega)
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
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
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
  r.lo≤r.hi∧r.hi≤18826 ∧
  31008≤r.x∧r.x≤37236 ∧
  95000≤r.c∧r.c+2≤117717 ∧
  49584≤r.surface∧64000≤r.graph∧r.c≤r.cross ∧
  18826<r.alpha∧r.alpha<r.beta∧2*r.beta<262144∧r.alpha+10<65032 ∧
  r.alpha+r.beta+2=r.c ∧
  r.alpha*r.alpha+2*r.alpha+10≤r.c*(r.alpha-18826)+r.lo*r.lo ∧
  r.beta*r.beta+2*r.beta+10≤r.c*(r.beta-18826)+r.lo*r.lo ∧
  65030+r.hi≤r.cross∧r.cross≤262144 ∧
  (r.cross=262144∨(r.hi≤13500∧r.cross=178286+(65030+r.hi))) ∧
  (r.alpha+r.hi+2)*r.cross≤r.c*(65030+r.hi) ∧
  r.wt r.lo<r.surface*(r.x-18826) ∧
  r.wt r.lo+1600010≤r.graph*(r.x-18826) ∧
  (r.c+1)*r.surface+117717<7724500000 ∧
  (r.c+1)*r.graph*r.graph≤569250000000000 ∧
  (r.x+r.hi+2)*1000000+r.wt r.lo≤51000000000 ∧
  r.wt r.lo+21000000≤(r.x-18826)*(r.surface+1240) ∧
  (r.c+1)*(r.surface+1240)≤89000^2∧r.surface≤75318 ∧
  79000*r.surface+(r.c+1)*1380≤6083200000 ∧
  77000*r.surface+(r.c+1)*1510≤77000*75318+1510*100000
instance (r:Rate):Decidable r.Good:=by unfold Good;infer_instance
def chain:ℕ→ List Rate→Bool
 | l,[]=>decide (18826<l)
 | l,r :: rs=>decide (r.lo=l∧r.Good) && chain (r.hi+1) rs
theorem from_chain{d l:ℕ}{rs:List Rate}
  (h:chain l rs=true)(h₁:l≤d)(h₂:d≤18826):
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
 ⟨0,171,37236,96430,75318,75405,25649,70779,243487⟩,
 ⟨172,240,37236,96546,75316,75403,25631,70913,243556⟩,
 ⟨241,274,37236,96602,75315,75402,25622,70978,243590⟩,
 ⟨275,308,37236,96659,75314,75401,25613,71044,243624⟩,
 ⟨309,343,37236,96718,75313,75400,25604,71112,243659⟩,
 ⟨344,377,37236,96774,75312,75398,25595,71177,243693⟩,
 ⟨378,446,37236,96890,75310,75397,25577,71311,243762⟩,
 ⟨447,548,37236,97062,75307,75394,25551,71509,243864⟩,
 ⟨549,718,37236,97346,75302,75388,25507,71837,244034⟩,
 ⟨719,1124,37236,98033,75290,75377,25405,72626,244440⟩,
 ⟨1125,2444,37236,100298,75249,75336,25091,75205,245760⟩,
 ⟨2445,2963,37236,100983,74993,75080,24914,76067,246279⟩,
 ⟨2964,3270,37236,101393,74841,74928,24812,76579,246586⟩,
 ⟨3271,3479,37236,101674,74737,74824,24743,76929,246795⟩,
 ⟨3480,3635,37236,101885,74660,74747,24692,77191,246951⟩,
 ⟨3636,3755,37236,102047,74600,74687,24653,77392,247071⟩,
 ⟨3756,3852,37236,102180,74552,74639,24622,77556,247168⟩,
 ⟨3853,3935,37236,102292,74512,74598,24595,77695,247251⟩,
 ⟨3936,4004,37236,102387,74476,74563,24573,77812,247320⟩,
 ⟨4005,4063,37222,102467,74447,74534,24554,77911,247379⟩,
 ⟨4064,4115,37209,102539,74421,74508,24537,78000,247431⟩,
 ⟨4116,4161,37197,102602,74398,74485,24523,78077,247477⟩,
 ⟨4162,4204,37187,102661,74377,74464,24509,78150,247520⟩,
 ⟨4205,4243,37177,102715,74357,74444,24497,78216,247559⟩,
 ⟨4244,4278,37168,102763,74339,74427,24486,78275,247594⟩,
 ⟨4279,4312,37160,102809,74323,74410,24475,78332,247628⟩,
 ⟨4313,4344,37152,102854,74307,74394,24465,78387,247660⟩,
 ⟨4345,4373,37144,102894,74292,74379,24456,78436,247689⟩,
 ⟨4374,4400,37137,102931,74278,74366,24447,78482,247716⟩,
 ⟨4401,4426,37131,102966,74265,74353,24439,78525,247742⟩,
 ⟨4427,4452,37125,103002,74253,74340,24431,78569,247768⟩,
 ⟨4453,4476,37118,103037,74240,74328,24424,78611,247792⟩,
 ⟨4477,4500,37112,103069,74228,74316,24416,78651,247816⟩,
 ⟨4501,4523,37107,103101,74217,74304,24409,78690,247839⟩,
 ⟨4524,4546,37101,103134,74205,74293,24402,78730,247862⟩,
 ⟨4547,4569,37095,103166,74194,74281,24395,78769,247885⟩,
 ⟨4570,4591,37089,103196,74182,74270,24388,78806,247907⟩,
 ⟨4592,4613,37084,103226,74171,74259,24381,78843,247929⟩,
 ⟨4614,4636,37078,103259,74160,74248,24374,78883,247952⟩,
 ⟨4637,4659,37073,103291,74149,74236,24367,78922,247975⟩,
 ⟨4660,4681,37067,103321,74137,74225,24360,78959,247997⟩,
 ⟨4682,4705,37061,103356,74126,74213,24353,79001,248021⟩,
 ⟨4706,4730,37055,103390,74113,74201,24345,79043,248046⟩,
 ⟨4731,4756,37048,103426,74100,74188,24337,79087,248072⟩,
 ⟨4757,4782,37042,103462,74087,74175,24329,79131,248098⟩,
 ⟨4783,4810,37035,103501,74073,74161,24320,79179,248126⟩,
 ⟨4811,4840,37027,103543,74058,74146,24311,79230,248156⟩,
 ⟨4841,4871,37019,103588,74042,74130,24302,79284,248187⟩,
 ⟨4872,4903,37011,103632,74026,74114,24292,79338,248219⟩,
 ⟨4904,4938,37003,103680,74009,74097,24281,79397,248254⟩,
 ⟨4939,4975,36993,103733,73990,74078,24270,79461,248291⟩,
 ⟨4976,5015,36983,103789,73970,74058,24258,79529,248331⟩,
 ⟨5016,5060,36972,103851,73948,74036,24244,79605,248376⟩,
 ⟨5061,5109,36960,103920,73923,74011,24229,79689,248425⟩,
 ⟨5110,5164,36946,103999,73895,73983,24213,79784,248480⟩,
 ⟨5165,5226,36930,104086,73864,73952,24194,79890,248542⟩,
 ⟨5227,5296,36912,104185,73828,73917,24173,80010,248612⟩,
 ⟨5297,5377,36892,104300,73787,73876,24149,80149,248693⟩,
 ⟨5378,5472,36868,104436,73740,73828,24121,80313,248788⟩,
 ⟨5473,5587,36839,104599,73682,73771,24087,80510,248903⟩,
 ⟨5588,5726,36804,104797,73612,73701,24046,80749,249042⟩,
 ⟨5727,5899,36760,105046,73524,73613,23996,81048,249215⟩,
 ⟨5900,6042,36704,105218,73412,73501,23945,81271,249358⟩,
 ⟨6043,6158,36656,105355,73316,73406,23903,81450,249474⟩,
 ⟨6159,6254,36617,105470,73237,73327,23869,81599,249570⟩,
 ⟨6255,6334,36583,105564,73170,73260,23840,81722,249650⟩,
 ⟨6335,6404,36555,105648,73113,73203,23815,81831,249720⟩,
 ⟨6405,6464,36530,105720,73063,73153,23794,81924,249780⟩,
 ⟨6465,6517,36508,105783,73019,73109,23775,82006,249833⟩,
 ⟨6518,6565,36488,105841,72980,73071,23758,82081,249881⟩,
 ⟨6566,6608,36470,105893,72944,73035,23743,82148,249924⟩,
 ⟨6609,6646,36454,105940,72912,73003,23730,82208,249962⟩,
 ⟨6647,6679,36440,105979,72884,72974,23718,82259,249995⟩,
 ⟨6680,6710,36428,106016,72859,72950,23707,82307,250026⟩,
 ⟨6711,6739,36416,106051,72835,72926,23697,82352,250055⟩,
 ⟨6740,6765,36405,106083,72813,72904,23688,82393,250081⟩,
 ⟨6766,6790,36395,106113,72793,72884,23679,82432,250106⟩,
 ⟨6791,6813,36385,106141,72774,72865,23671,82468,250129⟩,
 ⟨6814,6834,36376,106167,72756,72847,23664,82501,250150⟩,
 ⟨6835,6854,36368,106192,72739,72831,23657,82533,250170⟩,
 ⟨6855,6872,36360,106214,72724,72815,23651,82561,250188⟩,
 ⟨6873,6888,36353,106232,72710,72801,23645,82585,250204⟩,
 ⟨6889,6905,36347,106253,72697,72789,23639,82612,250221⟩,
 ⟨6906,6920,36340,106272,72684,72775,23634,82636,250236⟩,
 ⟨6921,6934,36334,106288,72672,72763,23629,82657,250250⟩,
 ⟨6935,6948,36329,106305,72661,72752,23624,82679,250264⟩,
 ⟨6949,6961,36323,106322,72650,72741,23620,82700,250277⟩,
 ⟨6962,6974,36318,106337,72639,72731,23615,82720,250290⟩,
 ⟨6975,6986,36313,106352,72629,72721,23611,82739,250302⟩,
 ⟨6987,6998,36308,106367,72619,72711,23607,82758,250314⟩,
 ⟨6999,7009,36303,106380,72610,72701,23603,82775,250325⟩,
 ⟨7010,7019,36299,106393,72601,72693,23600,82791,250335⟩,
 ⟨7020,7029,36295,106404,72593,72685,23596,82806,250345⟩,
 ⟨7030,7038,36291,106415,72585,72677,23593,82820,250354⟩,
 ⟨7039,7047,36287,106427,72578,72669,23590,82835,250363⟩,
 ⟨7048,7056,36283,106438,72570,72662,23587,82849,250372⟩,
 ⟨7057,7065,36280,106449,72563,72655,23584,82863,250381⟩,
 ⟨7066,7073,36276,106458,72556,72648,23581,82875,250389⟩,
 ⟨7074,7082,36273,106470,72549,72641,23578,82890,250398⟩,
 ⟨7083,7090,36269,106479,72542,72634,23575,82902,250406⟩,
 ⟨7091,7097,36266,106489,72536,72627,23573,82914,250413⟩,
 ⟨7098,7105,36263,106498,72530,72622,23570,82926,250421⟩,
 ⟨7106,7112,36260,106508,72523,72615,23568,82938,250428⟩,
 ⟨7113,7119,36257,106514,72518,72610,23565,82947,250435⟩,
 ⟨7120,7126,36254,106524,72512,72604,23563,82959,250442⟩,
 ⟨7127,7134,36251,106533,72506,72598,23560,82971,250450⟩,
 ⟨7135,7140,36248,106541,72500,72592,23558,82981,250456⟩,
 ⟨7141,7146,36246,106548,72495,72587,23556,82990,250462⟩,
 ⟨7147,7152,36243,106556,72490,72582,23554,83000,250468⟩,
 ⟨7153,7158,36241,106563,72485,72577,23552,83009,250474⟩,
 ⟨7159,7164,36238,106571,72480,72572,23550,83019,250480⟩,
 ⟨7165,7170,36236,106578,72475,72567,23548,83028,250486⟩,
 ⟨7171,7176,36233,106586,72470,72562,23546,83038,250492⟩,
 ⟨7177,7181,36231,106591,72465,72557,23544,83045,250497⟩,
 ⟨7182,7187,36229,106599,72461,72553,23542,83055,250503⟩,
 ⟨7188,7193,36226,106606,72456,72548,23540,83064,250509⟩,
 ⟨7194,7199,36224,106614,72451,72543,23538,83074,250515⟩,
 ⟨7200,7205,36221,106621,72446,72538,23536,83083,250521⟩,
 ⟨7206,7210,36219,106627,72441,72533,23534,83091,250526⟩,
 ⟨7211,7216,36217,106634,72437,72529,23532,83100,250532⟩,
 ⟨7217,7222,36214,106642,72432,72524,23530,83110,250538⟩,
 ⟨7223,7228,36212,106649,72427,72519,23528,83119,250544⟩,
 ⟨7229,7233,36209,106654,72422,72514,23526,83126,250549⟩,
 ⟨7234,7239,36207,106662,72418,72510,23524,83136,250555⟩,
 ⟨7240,7245,36205,106670,72413,72505,23522,83146,250561⟩,
 ⟨7246,7251,36202,106677,72408,72500,23520,83155,250567⟩,
 ⟨7252,7256,36200,106682,72403,72495,23518,83162,250572⟩,
 ⟨7257,7260,36198,106689,72399,72491,23517,83170,250576⟩,
 ⟨7261,7266,36196,106696,72395,72488,23515,83179,250582⟩,
 ⟨7267,7272,36193,106704,72390,72483,23513,83189,250588⟩,
 ⟨7273,7278,36191,106711,72385,72478,23511,83198,250594⟩,
 ⟨7279,7283,36188,106716,72380,72473,23509,83205,250599⟩,
 ⟨7284,7289,36186,106724,72376,72468,23507,83215,250605⟩,
 ⟨7290,7295,36184,106732,72371,72463,23505,83225,250611⟩,
 ⟨7296,7301,36181,106739,72366,72458,23503,83234,250617⟩,
 ⟨7302,7306,36179,106744,72361,72453,23501,83241,250622⟩,
 ⟨7307,7310,36177,106750,72357,72449,23500,83248,250626⟩,
 ⟨7311,7315,36175,106756,72354,72446,23498,83256,250631⟩,
 ⟨7316,7321,36173,106764,72349,72442,23496,83266,250637⟩,
 ⟨7322,7327,36170,106771,72344,72436,23494,83275,250643⟩,
 ⟨7328,7333,36168,106778,72339,72431,23492,83284,250649⟩,
 ⟨7334,7339,36165,106786,72334,72426,23490,83294,250655⟩,
 ⟨7340,7345,36163,106793,72329,72421,23488,83303,250661⟩,
 ⟨7346,7351,36160,106801,72324,72416,23486,83313,250667⟩,
 ⟨7352,7357,36158,106808,72319,72411,23484,83322,250673⟩,
 ⟨7358,7363,36155,106816,72314,72406,23482,83332,250679⟩,
 ⟨7364,7368,36153,106821,72309,72401,23480,83339,250684⟩,
 ⟨7369,7375,36150,106831,72304,72397,23478,83351,250691⟩,
 ⟨7376,7381,36147,106839,72298,72391,23476,83361,250697⟩,
 ⟨7382,7387,36145,106846,72293,72386,23474,83370,250703⟩,
 ⟨7388,7393,36142,106854,72288,72381,23472,83380,250709⟩,
 ⟨7394,7399,36140,106861,72283,72375,23470,83389,250715⟩,
 ⟨7400,7405,36137,106869,72278,72370,23468,83399,250721⟩,
 ⟨7406,7411,36135,106876,72273,72365,23466,83408,250727⟩,
 ⟨7412,7417,36132,106884,72268,72360,23464,83418,250733⟩,
 ⟨7418,7424,36130,106891,72263,72355,23461,83428,250740⟩,
 ⟨7425,7431,36127,106900,72257,72349,23459,83439,250747⟩,
 ⟨7432,7437,36124,106908,72251,72343,23457,83449,250753⟩,
 ⟨7438,7445,36121,106918,72245,72338,23454,83462,250761⟩,
 ⟨7446,7452,36117,106927,72238,72331,23452,83473,250768⟩,
 ⟨7453,7460,36114,106936,72232,72325,23449,83485,250776⟩,
 ⟨7461,7467,36111,106946,72226,72318,23447,83497,250783⟩,
 ⟨7468,7475,36108,106955,72220,72312,23444,83509,250791⟩,
 ⟨7476,7483,36105,106964,72213,72305,23441,83521,250799⟩,
 ⟨7484,7491,36101,106976,72206,72298,23439,83535,250807⟩,
 ⟨7492,7499,36098,106985,72199,72291,23436,83547,250815⟩,
 ⟨7500,7508,36094,106996,72192,72284,23433,83561,250824⟩,
 ⟨7509,7517,36090,107007,72184,72277,23430,83575,250833⟩,
 ⟨7518,7526,36086,107019,72176,72269,23427,83590,250842⟩,
 ⟨7527,7536,36082,107032,72168,72261,23424,83606,250852⟩,
 ⟨7537,7546,36078,107043,72160,72252,23420,83621,250862⟩,
 ⟨7547,7556,36074,107056,72151,72244,23417,83637,250872⟩,
 ⟨7557,7567,36069,107069,72142,72235,23413,83654,250883⟩,
 ⟨7568,7579,36064,107084,72132,72225,23409,83673,250895⟩,
 ⟨7580,7591,36059,107099,72122,72215,23405,83692,250907⟩,
 ⟨7592,7603,36054,107114,72111,72204,23401,83711,250919⟩,
 ⟨7604,7615,36049,107129,72101,72194,23397,83730,250931⟩,
 ⟨7616,7630,36043,107148,72090,72183,23392,83754,250946⟩,
 ⟨7631,7645,36037,107167,72077,72170,23387,83778,250961⟩,
 ⟨7646,7661,36030,107188,72063,72156,23382,83804,250977⟩,
 ⟨7662,7678,36023,107208,72049,72142,23376,83830,250994⟩,
 ⟨7679,7696,36015,107231,72034,72127,23370,83859,251012⟩,
 ⟨7697,7714,36007,107254,72018,72111,23364,83888,251030⟩,
 ⟨7715,7734,35999,107278,72002,72095,23357,83919,251050⟩,
 ⟨7735,7755,35990,107304,71984,72077,23350,83952,251071⟩,
 ⟨7756,7777,35981,107332,71965,72058,23343,83987,251093⟩,
 ⟨7778,7801,35971,107362,71945,72038,23335,84025,251117⟩,
 ⟨7802,7828,35960,107396,71923,72017,23326,84068,251144⟩,
 ⟨7829,7856,35947,107432,71898,71992,23317,84113,251172⟩,
 ⟨7857,7886,35935,107470,71873,71966,23307,84161,251202⟩,
 ⟨7887,7919,35921,107511,71845,71939,23296,84213,251235⟩,
 ⟨7920,7955,35906,107556,71815,71908,23284,84270,251271⟩,
 ⟨7956,7995,35889,107607,71781,71875,23271,84334,251311⟩,
 ⟨7996,8038,35870,107662,71744,71838,23257,84403,251354⟩,
 ⟨8039,8087,35850,107725,71703,71797,23241,84482,251403⟩,
 ⟨8088,8142,35827,107794,71657,71751,23223,84569,251458⟩,
 ⟨8143,8204,35800,107874,71604,71699,23203,84669,251520⟩,
 ⟨8205,8275,35771,107964,71545,71639,23180,84782,251591⟩,
 ⟨8276,8355,35736,108066,71477,71570,23154,84910,251671⟩,
 ⟨8356,8446,35697,108180,71401,71491,23124,85054,251762⟩,
 ⟨8447,8551,35651,108314,71314,71401,23090,85222,251867⟩,
 ⟨8552,8672,35598,108469,71212,71295,23051,85416,251988⟩,
 ⟨8673,8815,35536,108652,71092,71171,23005,85645,252131⟩,
 ⟨8816,8985,35461,108870,70948,71021,22951,85917,252301⟩,
 ⟨8986,9194,35370,109143,70772,70839,22886,86255,252510⟩,
 ⟨9195,9456,35254,109483,70551,70610,22804,86677,252772⟩,
 ⟨9457,9796,35105,109934,70263,70312,22701,87231,253112⟩,
 ⟨9797,10254,34903,110544,69875,69908,22564,87978,253570⟩,
 ⟨10255,10902,34614,111424,69323,69334,22377,89045,254218⟩,
 ⟨10903,11890,34174,112796,68480,68456,22105,90689,255206⟩,
 ⟨11891,13500,33422,115069,67046,66957,21684,93383,256816⟩,
 ⟨13501,14813,31947,117715,64258,64020,21038,96675,262144⟩,
 ⟨14814,15699,31008,117715,61402,64000,20550,97163,262144⟩,
 ⟨15700,16336,31008,117715,59183,64000,20199,97514,262144⟩,
 ⟨16337,16813,31008,117714,57508,64000,19936,97776,262144⟩,
 ⟨16814,17182,31008,117715,56210,64000,19733,97980,262144⟩,
 ⟨17183,17472,31008,117715,55180,64000,19573,98140,262144⟩,
 ⟨17473,17704,31008,117714,54355,64000,19445,98267,262144⟩,
 ⟨17705,17891,31008,117714,53685,64000,19342,98370,262144⟩,
 ⟨17892,18044,31008,117715,53139,64000,19258,98455,262144⟩,
 ⟨18045,18171,31008,117715,52687,64000,19188,98525,262144⟩,
 ⟨18172,18276,31008,117715,52310,64000,19130,98583,262144⟩,
 ⟨18277,18363,31008,117714,51996,64000,19082,98630,262144⟩,
 ⟨18364,18436,31008,117715,51734,64000,19042,98671,262144⟩,
 ⟨18437,18498,31008,117715,51513,64000,19008,98705,262144⟩,
 ⟨18499,18548,31008,117714,51325,64000,18980,98732,262144⟩,
 ⟨18549,18592,31008,117715,51173,64000,18956,98757,262144⟩,
 ⟨18593,18628,31008,117714,51039,64000,18936,98776,262144⟩,
 ⟨18629,18659,31008,117715,50929,64000,18919,98794,262144⟩,
 ⟨18660,18684,31008,117714,50834,64000,18905,98807,262144⟩,
 ⟨18685,18706,31008,117714,50758,64000,18893,98819,262144⟩,
 ⟨18707,18724,31008,117714,50690,64000,18883,98829,262144⟩,
 ⟨18725,18741,31008,117715,50635,64000,18874,98839,262144⟩,
 ⟨18742,18755,31008,117714,50582,64000,18866,98846,262144⟩,
 ⟨18756,18766,31008,117714,50539,64000,18860,98852,262144⟩,
 ⟨18767,18775,31008,117714,50506,64000,18855,98857,262144⟩,
 ⟨18776,18784,31008,117714,50478,64000,18850,98862,262144⟩,
 ⟨18785,18792,31008,117715,50450,64000,18846,98867,262144⟩,
 ⟨18793,18799,31008,117715,50425,64000,18842,98871,262144⟩,
 ⟨18800,18804,31008,117714,50404,64000,18839,98873,262144⟩,
 ⟨18805,18808,31008,117715,50388,64000,18837,98876,262144⟩,
 ⟨18809,18812,31008,117715,50376,64000,18835,98878,262144⟩,
 ⟨18813,18815,31008,117714,50364,64000,18833,98879,262144⟩,
 ⟨18816,18817,31008,117715,50354,64000,18832,98881,262144⟩,
 ⟨18818,18819,31008,117715,50348,64000,18831,98882,262144⟩,
 ⟨18820,18821,31008,117715,50342,64000,18830,98883,262144⟩,
 ⟨18822,18822,31008,117714,50336,64000,18829,98883,262144⟩,
 ⟨18823,18824,31008,117714,50333,64000,18828,98884,262144⟩,
 ⟨18825,18826,31008,117715,50327,64000,18827,98886,262144⟩]
set_option maxHeartbeats 16000000 in
private theorem table_ok:chain 0 table=true:=by decide+kernel
theorem exists_good{d:ℕ}(hd:d≤18826):
  ∃r:Rate,r.Good∧r.lo≤d∧d≤r.hi:=
 from_chain table_ok (Nat.zero_le d) hd
structure Valid(r:Rate) (d:ℕ):Prop where
 good:r.Good
 left:r.lo≤d
 right:d≤r.hi
theorem valid{d:ℕ}(hd:d≤18826):∃r:Rate,r.Valid d:=by
 obtain⟨r,hr,h₁,h₂⟩:=exists_good hd
 exact⟨r,hr,h₁,h₂⟩
namespace Valid
variable{r:Rate}{d:ℕ}(h:r.Valid d)
include h in
theorem bounds:
  d≤18826∧31008≤r.x∧r.x≤37236 ∧
  95000≤r.c∧r.c+1≤117717∧49584≤r.surface∧64000≤r.graph ∧
  18826<r.alpha∧r.alpha<r.beta∧2*r.beta<262144∧r.alpha+10<65032 ∧
  r.alpha+r.beta+2=r.c:=by
 obtain⟨_,hd,hx,hx',hc,hc',hs,hg,_,ha,hb,hb',ha',he,_⟩:=h.good
 exact⟨h.right.trans hd,hx,hx',hc,by omega,hs,hg,ha,hb,hb',ha',he⟩
include h in
theorem tight:r.c+2≤117717:=h.good.2.2.2.2.2.1
include h in
/-- The two pole estimates share a surcharge. Charge the larger loss
    against the actual width at the left endpoint of this row. -/
theorem fresh_cost:r.wt d+21000000≤(r.x-18826)*(r.surface+1240):=by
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
theorem ceiling:r.surface≤75318:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩:=h.good
 exact hp.2.2.1
include h in
theorem joint_price:79000*r.surface+(r.c+1)*1380≤6083200000:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩:=h.good
 exact hp.2.2.2.1
include h in
theorem shield:77000*r.surface+(r.c+1)*1510≤77000*75318+1510*100000:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp⟩:=h.good
 exact hp.2.2.2.2
include h in
theorem charges:
  r.wt d<r.surface*(r.x-18826) ∧
  r.wt d+1600010≤r.graph*(r.x-18826) ∧
  (r.c+1)*r.surface+117717<7724500000 ∧
  (r.c+1)*r.graph*r.graph≤569250000000000 ∧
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
  y*y+2*y+10≤r.c*(y-18826)+d*d:=by
 obtain⟨_,_,_,_,_,_,_,_,_,ha',_,_,_,he,h1,_⟩:=h.good
 have h2:=Nat.mul_le_mul h.left h.left
 have h4:r.c*18826+r.c*(y-18826)=r.c*y:=by
  rw[←Nat.mul_add,Nat.add_sub_of_le (by omega)]
 have h5:r.c*18826+r.c*(r.alpha-18826)=r.c*r.alpha:=by
  rw[←Nat.mul_add,Nat.add_sub_of_le (by omega)]
 have h6:y*y+r.alpha*r.beta≤y*r.alpha+y*r.beta:=by
  have hm:=Nat.mul_le_mul_left (r.beta-y) ha
  rw[Nat.sub_mul,Nat.sub_mul] at hm
  have h₁:=Nat.mul_le_mul_right r.alpha hb
  have h₂:=Nat.mul_le_mul_right y hb
  rw[mul_comm r.beta r.alpha] at h₁ hm
  rw[mul_comm r.beta y] at h₂ hm
  clear * - hm h₁ h₂; omega
 have h7:r.c*y=y*r.alpha+y*r.beta+2*y:=by rw[←he];ring
 have h8:r.c*r.alpha=r.alpha*r.alpha+r.alpha*r.beta+2*r.alpha:=by rw[←he];ring
 clear * - he h1 h2 h4 h5 h6 h7 h8; omega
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
  (hbulk:d≤13500→μ≤1/3→n*(1-μ)≤178286+4*δ):
  u-2≤(r.cross:ℝ)*(μ+δ/120000):=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcr,_⟩:=h.good
 rcases hcr with hfull | ⟨hsmall,hcross⟩
 · rw[hfull,Nat.cast_ofNat]
   linarith only[hfloor,mul_le_mul_of_nonneg_right hn hμ,hδ]
 have hc:(r.cross:ℝ)=178286+(65030+r.hi:ℝ):=by exact_mod_cast hcross
 have hl:(243316:ℝ)≤r.cross:=by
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
  (hminor:(r.c:ℝ)*(s-18826+(r.beta-s)*μ) ≤
   s*s-(d:ℝ)*d+2*s+(r.beta-s)*(s+u-65031)):False:=by
 obtain⟨_,_,_,_,_,_,_,ha,hb,_,_,he⟩:=h.bounds
 have hA:(r.alpha:ℝ)≤r.beta:=by exact_mod_cast hb.le
 have he':(r.alpha:ℝ)+r.beta+2=r.c:=by exact_mod_cast he
 have hdet:=h.determinant (le_refl _) hb.le
 have hl:(r.alpha:ℝ)*r.alpha+2*r.alpha+10 ≤
   (r.c:ℝ)*((r.alpha-18826:ℕ):ℝ)+(d:ℝ)*d:=by exact_mod_cast hdet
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
  (s ∩ f.hits z).card≤178286+4*b.saving z:=by
 have hs: ∑j∈s ∩ f.hits z,p.hit j≤132085:=by
  rw[p.sum_hit]
  have hh:=p.except (fun y=>((s ∩ f.hits z) ∩ f.hits y).card) 132080 z
   (by rw[←IRSProfile.card_index];exact card_le_univ _) (by
     intro y hy hne
     have hd:=f.pair_hits_bound b.capDegree (p.inside hz) (p.inside hy) hne.symm
     rw[inter_assoc]
     exact(card_le_card (inter_subset_right (s₁:=s))).trans (hd.trans (by decide)))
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
 clear * - hd hu ht; omega
def credit(b:f.Basis):= ∑z∈p.support,p.weight z*(b.saving z:ℝ)
theorem bulk(b:f.Basis)(hd:b.d≤13500){i:I}
  (hmin:∀j∈s,p.hit i≤p.hit j)(hi:1-p.hit i≤1/3):
  (s.card:ℝ)*(1-(1-p.hit i))≤178286+4*p.credit b:=by
 rw[sub_sub_cancel]
 have h:=sum_le_sum hmin
 rw[sum_const,nsmul_eq_mul,p.sum_hit] at h
 refine h.trans ?_
 calc
  _≤ ∑z∈p.support,(p.weight z*178286+4*(p.weight z*(b.saving z:ℝ))):=by
   apply sum_le_sum
   intro z hz
   have hc:((s ∩ f.hits z).card:ℝ)≤178286+4*(b.saving z:ℝ):=by
    exact_mod_cast (p.hit_cap b hd hmin hi z hz).trans (Nat.add_le_add_right (by decide:178286≤178286) _)
   exact(mul_le_mul_of_nonneg_left hc (p.pos z hz)).trans_eq (by ring)
  _=_:=by rw[sum_add_distrib, ←sum_mul, ←mul_sum,p.total,one_mul];rfl
/-- For the selected set of sites only the excess over the degree bound
can contribute a diagonal error. At most 83858 extra sites remain. -/
theorem except_restricted(v:K→ℕ)(a:ℕ)(z:K)
  (hd:v z≤a+83858)
  (hs:∀y∈p.support,y≠z→v y≤a):
  ∑y∈p.support,p.weight y*(v y:ℝ)≤a+2:=by
 calc
  _≤ ∑y∈p.support,(p.weight y*(a:ℝ)+if y=z then 2 else 0):=by
   apply sum_le_sum
   intro y hy
   by_cases he:y=z
   · subst y
     rw[ite_eq_left rfl]
     have hd':(v z:ℝ)≤(a:ℝ)+83858:=by exact_mod_cast hd
     have hz:=mul_le_mul_of_nonneg_left hd' (p.pos z hy)
     linarith only[p.atom z hy,hz]
   · rw[ite_eq_right he,add_zero]
     exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs y hy he) (p.pos y hy)
  _≤_:=by
   rw[sum_add_distrib, ←sum_mul,p.total,one_mul,sum_ite_eq']
   split_ifs<;>linarith
theorem reduced(hdeg:∀{z},z∈f.labels→(f.g z).natDegree≤131994)
  (b:Duo P1.node f.r s 132080)(hsz:s.card≤b.a+83858):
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
theorem find_site(hdeg:∀{z},z∈f.labels→(f.g z).natDegree≤131994)
  (b:Duo P1.node f.r s 132080)(hs:s.Nonempty)
  (hsz:s.card≤b.a+83858):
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
 have hsz:s.card≤g.a+83858:=by have:=b.range;omega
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
 have hgain:(x₀:ℝ)-18826+(r.beta-x₀)*(1-p.hit i+p.credit b/120000) ≤
   ∑z∈p.support,p.weight z*(if i∈f.hits z then ((x₀-b.heightDiscount z:ℕ):ℝ)
     else ((r.beta-b.heightDiscount z:ℕ):ℝ)):=by
  calc
   _≤(x₀:ℝ)-18826+(r.beta-x₀)*(1-p.hit i)+p.credit b:=by
    linarith only[mul_le_mul_of_nonneg_right hgap hδ]
   _=(∑z∈p.support,p.weight z*(if i∈f.hits z then (x₀:ℝ)-18826
     else (r.beta:ℝ)-18826))+p.credit b:=by rw[p.sum_base];ring
   _≤_:=by
    unfold credit
    rw[←sum_add_distrib]
    apply sum_le_sum
    intro z hz
    rw[←mul_add]
    apply mul_le_mul_of_nonneg_left _ (p.pos z hz)
    have hbase (w:ℕ):(w:ℝ)-18826+b.saving z≤((w-b.heightDiscount z:ℕ):ℝ):=by
     have h:w+b.saving z≤w-b.heightDiscount z+18826:=by
      unfold Family.Basis.heightDiscount
      have hh:b.saving z≤18826:=(min_le_left ..).trans (Nat.sub_le ..)
      clear * - hh; omega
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
 have hy:18826≤y:=ha.le.trans h₁
 have hn:2*y≤n:=(Nat.mul_le_mul_left _ h₂).trans C.enough
 generalize hδ:(18826:ℕ)=δ at hd hy
 have hs (z:K) (hz:z∈C.p.support):=
  Family.Basis.Sample.square (C.samples z hz) (C.p.inside hz) hδ hy hn
 have hk:=C.cut _ _ (fun _=>y-δ) hne (square_cost (hd.trans hy) hn)
  (fun _ _=>by omega) (fun z hz=>Ideal.mem_sup_right (hs z hz))
 rw[←hδ,←sum_mul,C.p.total,one_mul] at hk
 have hx:r.c*(y-18826)≤y*y-b.d*b.d+2*y:=by exact_mod_cast hk
 have hdy:=Nat.mul_le_mul (hd.trans hy) (hd.trans hy)
 have he:=C.valid.determinant h₁ h₂
 clear * - hx hdy he; omega
include C h in
theorem primitive:∃x,b.d≤x∧x<r.alpha ∧
  Nonempty (Primitive V W b.d x (r.beta+x)):=by
 obtain⟨hd,_,_,_,_,_,_,ha,hb,_,_,_⟩:=C.valid.bounds
 refine jet_of_square_run (hd.trans_lt ha) hb.le h.liveL h.liveR ?_
 intro y h₁ h₂
 have hn:2*y≤n:=(Nat.mul_le_mul_left _ h₂).trans C.enough
 exact(h.presents.square_zero (by omega:y+b.d+(y-b.d)≤n)).mp (C.singular h₁ h₂)
include C h in
theorem impossible : False := by
  obtain ⟨hd,_,_,_,_,_,_,ha,hb,hbeta,halpha,_⟩ := C.valid.bounds
  obtain ⟨x,hx,hx',p⟩ := C.primitive h
  let p' := Classical.choice p
  obtain ⟨s,g,T,hs,hT,H⟩ := h.residual p' (by omega) (by omega)
  let e : (Fin (x+r.beta) ⊕ Fin (r.beta-x)) ≃ Col (r.beta+b.d) (r.beta-b.d) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];clear * - hb hx hx'; omega)
  have hm : x+r.beta ≤ n := (show x+r.beta ≤ 2*r.beta by clear * - hb hx'; omega).trans C.enough
  let c := Classical.choice (p'.common h.coeff h.presents h.liveL
    (by omega) (by omega) (by omega) (by omega) hm (by clear * - hb hx'; omega) e)
  apply C.p.minor_false b C.valid g hs hx hx'.le hT
  intro i hi
  obtain ⟨R,hne,hw,ho⟩ := Family.Basis.rectangular_witness (Classical.choice H)
    h.fresh hx (hx'.trans hb) (ha.trans hb).le C.enough e c hi
  have hc := C.cut R _ (fun z => if i ∈ f.hits z then x-b.heightDiscount z else r.beta-b.heightDiscount z) hne hw
    (fun z _ => by split_ifs <;> omega) (fun z hz => ho z (C.p.inside hz) _ (C.samples z hz))
  simpa only [Nat.cast_ite] using hc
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
theorem jet_le(h:I≤A)(hh:A≤I⊔J):
  localSize I x n=localSize A x n+jetLength I J x n-jetLength A J x n:=by
 have hi:A⊔J=I⊔J:=
  le_antisymm (sup_le hh le_sup_right) (sup_le_sup_right h _)
 have h1:=split_jet I J x n
 have h2:=split_jet A J x n
 rw[hi] at h2
 clear * - h1 h2; omega
end Aster71
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section HalyardPrelude
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Halyard71
open MvPolynomial Finset Filter
open scoped Classical
abbrev J:=Fin 4
abbrev Vec:=J →₀ ℕ
variable{n a b c d:ℕ}
def vec(a b c d:ℕ):Vec:=Finsupp.equivFunOnFinite.symm ![a,b,c,d]
end Koala73.Geometry.Halyard71
end
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Halyard71
open MvPolynomial Finset
open scoped Classical
variable{a b c d n:ℕ}
theorem portion(h:b+2*c+3*d≤6*(n+1)):
  ∃r s t:ℕ,r≤b∧s≤c∧t≤d∧r+2*s+3*t≤6 ∧
   b-r+2*(c-s)+3*(d-t)≤6*n:=by
 by_cases h₀:b+2*c+3*d≤6
 · exact⟨b,c,d,by omega⟩
 by_cases h₁:2≤d
 · exact⟨0,0,2,by clear * - h h₁; omega⟩
 by_cases h₂:3≤c
 · exact⟨0,3,0,by clear * - h h₁ h₂; omega⟩
 by_cases h₃:6≤b
 · exact⟨6,0,0,by clear * - h h₁ h₂ h₃; omega⟩
 by_cases h₄:1≤d∧3≤b
 · exact⟨3,0,1,by clear * - h h₁ h₂ h₃ h₄; omega⟩
 by_cases h₅:2≤c∧2≤b
 · exact⟨2,2,0,by clear * - h h₁ h₂ h₃ h₅; omega⟩
 by_cases h₆:1≤c∧4≤b
 · exact⟨4,1,0,by clear * - h h₁ h₂ h₃ h₆; omega⟩
 exact⟨0,0,1,by clear * - h h₀ h₁ h₂ h₃ h₅ h₆; omega⟩
end Koala73.Geometry.Halyard71
end
end HalyardPrelude
section
/- AsterSlot71 -/
section
/-! Quotient multiplication on the truncated image of an ideal. -/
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
theorem jet_mul(I J:Ideal (MvPolynomial σ E))(hg:g∈thick x q)(n:ℕ):
  jetLength I (Ideal.span {g}*J) x (n+q)≤jetLength I J x n:=by
 let L:=I⊔thick x (n+q+1)
 let B:=I⊔thick x (n+1)
 let f:(MvPolynomial σ E ⧸ B) →ₗ[MvPolynomial σ E] (MvPolynomial σ E ⧸ L):=
  Submodule.liftQ B
   ((Ideal.Quotient.mkₐ (MvPolynomial σ E) L).toLinearMap.comp
    (LinearMap.mulLeft (MvPolynomial σ E) g))
   (by
    intro p hp
    rw[LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mulLeft_apply,
     AlgHom.toLinearMap_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]
    obtain⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hp
    rw[mul_add]
    refine Ideal.add_mem L (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ ha))
     (Ideal.mem_sup_right ?_)
    rw[show n+q+1=q+(n+1) by omega]
    exact thick_mul hg hb)
 let v:=(f.restrictScalars E).domRestrict (slot I J x n)
 have he:slot I (Ideal.span {g}*J) x (n+q)≤LinearMap.range v:=by
  intro y hy
  obtain⟨p,hp,rfl⟩:=Submodule.mem_map.mp hy
  obtain⟨a,ha,rfl⟩:=Ideal.mem_span_singleton_mul.mp hp
  exact⟨⟨_,slot_mem _ ha⟩,rfl⟩
 exact(Submodule.finrank_mono he).trans v.finrank_range_le
theorem jet_step(I J:Ideal (MvPolynomial σ E))(hg:g∈thick x q)(n:ℕ):
  jetLength I J x (n+q) ≤
  jetLength (I⊔Ideal.span {g}*J) J x (n+q)+jetLength I J x n:=by
 have he:I⊔Ideal.span {g}*J⊔J=I⊔J:=by
  rw[sup_assoc,sup_eq_right.mpr (show Ideal.span {g}*J≤J from Ideal.mul_le_right)]
 have h1:=split_jet I J x (n+q)
 have h2:=split_jet I (Ideal.span {g}*J) x (n+q)
 have h3:=split_jet (I⊔Ideal.span {g}*J) J x (n+q)
 rw[he] at h3
 have h4:=jet_mul I J hg n
 omega
end Aster71
end
end
/- AsterPrime71 -/
section
/-! Prime splitting for weighted local length estimates. The degree used
here is the degree of the image under an arbitrary affine embedding. -/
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
def RateCap(B:Embedding E σ τ)(I:Ideal (MvPolynomial σ E))
  (T:Finset J)(u:J→σ→E)(w:J→ℕ)(d:ℕ)(b:ℚ):=
 ∀P:Ideal (MvPolynomial σ E),I≤P→ P.IsPrime→dim P=d →
  Cap (load P T u w) d (b*coeff B P d)
theorem RateCap.restrict(h:RateCap B I T u w d b)(hi:I≤P):
  RateCap B P T u w d b:=
 fun Q hq=>h Q (hi.trans hq)
omit [Finite σ] in
theorem split_not_prime(hp:¬ P.IsPrime)(ht:P≠ ⊤):
  ∃g,P<P⊔Ideal.span {g}∧P<P.colon {g}:=by
 have he:∃f g,f*g∈P∧f∉P∧g∉P:=by
  by_contra! h
  exact hp ⟨ht,fun {f g} hm=>or_iff_not_imp_left.mpr (h f g hm)⟩
 obtain⟨f,g,hfg,hf,hg⟩:=he
 refine⟨g,lt_of_le_not_ge le_sup_left ?_,lt_of_le_not_ge Ideal.le_colon ?_⟩
 · exact fun h=>hg (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
 exact fun h=>hf (h (Submodule.mem_colon_singleton.mpr hfg))
theorem RateCap.all(h:RateCap B I T u w d b)(hb:0≤b)(hd:0<d)(hI:dim I≤d):
  Cap (load I T u w) d (b*coeff B I d):=by
 induction I using WellFounded.induction (wellFounded_gt (α:=Ideal (MvPolynomial σ E))) with
 | h I ih=>
  rcases hI.eq_or_lt with hI|hI
  · by_cases hp:I.IsPrime
    · exact h _ le_rfl hp hI
    have ht:I≠ ⊤ := by
     rintro rfl
     simp[dim] at hI
     omega
    obtain⟨g,ha,hc⟩:=split_not_prime hp ht
    have h₁:=ih _ ha (h.restrict ha.le) ((natDegree_affineHilbertPolynomial_le_of_le ha.le).trans_eq hI)
    have h₂:=ih _ hc (h.restrict hc.le) ((natDegree_affineHilbertPolynomial_le_of_le hc.le).trans_eq hI)
    refine Cap.plus (load_subadd g) h₁ h₂ ?_
    rw[←mul_add]
    exact mul_le_mul_of_nonneg_left (coeff_step hI.le g) hb
  rw[coeff_lower hI,mul_zero]
  exact load_lower_dim hI
theorem RateCap.bound(h:RateCap B I T u w d b)(hb:0≤b)(hd:0<d)
  (hP:I≤P)(hp:dim P≤d)(hc:b*coeff B P d≤c):
  Cap (load P T u w) d c:=
 cap_mono ((h.restrict hP).all hb hd hp) (fun _=>le_rfl) hc
theorem cut_drop(hp:P.IsPrime)(hg:g∉P):
  dim (P⊔Ideal.span {g})≤dim P-1:=
 (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime hp hg le_rfl).1
theorem coeff_principal(hp:P.IsPrime)(hd:dim P=d)(hg:g∉P)
  (h:B.lifts g l):
  coeff B (P⊔Ideal.span {g}) (d-1)≤l*(d:ℚ)*coeff B P d:=by
 obtain⟨a,ha,rfl⟩:=h
 have hp':(B.pull P).IsPrime:=Ideal.comap_isPrime _ _
 have hg':a∉B.pull P:=hg
 have hd':dim (B.pull P)=d:=(B.dimension P).trans hd
 have hc:=(principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
  hp' hg' le_rfl).2
 change (affineHilbertPolynomial (B.pull P)).natDegree=d at hd'
 rw[hd',Polynomial.leadingCoeff,hd'] at hc
 rw[coeff,B.pull_span]
 refine hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
  (coeff_nonneg hd.le))
 exact_mod_cast ha
end Aster71
end
end
/- AsterParameters71 -/
section
/-! A list of local parameters multiplies the denominator of the
leading coefficient by its length factorial and the product of orders. -/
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
def cutList:List (MvPolynomial σ E)→Ideal (MvPolynomial σ E)
 | []=> ⊥
 | g::L=>Ideal.span {g}⊔cutList L
theorem jet_parameters(hq:0<q)(L:List (MvPolynomial σ E))
  (hg:∀g∈L,g∈thick x q)
  (h:Cap (jetLength (I⊔cutList L*J) J x) 0 a):
  Cap (jetLength I J x) L.length
   (a/(q^L.length*(Nat.factorial L.length:ℚ))):=by
 induction L generalizing I with
 | nil=>
  simpa[cutList] using h
 | cons g L ih=>
  rw[cutList,Ideal.sup_mul,←sup_assoc] at h
  have hh:=ih (fun f hf=>hg f (List.mem_cons_of_mem _ hf)) h
  rw[List.length_cons]
  apply accumulate (jet_step I J (hg g (by simp))) _ hq (Nat.succ_pos _)
   (c:=a/(q^L.length*(Nat.factorial L.length:ℚ)))
  · rw[pow_succ,Nat.factorial_succ,Nat.cast_mul]
    have hp:(q:ℚ)≠0:=by positivity
    have hL:(L.length+1:ℕ)≠0:=Nat.succ_ne_zero _
    have hL':((L.length+1:ℕ):ℚ)≠0:=by exact_mod_cast hL
    have hv:(Nat.factorial L.length:ℚ)≠0:=by positivity
    apply le_of_eq
    field_simp
  · exact hh
theorem jet_parameters_full(hp:P.IsPrime)(hd:dim P=d)(hJ:¬ J≤P)(hd':0<d)
  (hq:0<q)(L:List (MvPolynomial σ E))(hl:L.length=d)
  (hg:∀g∈L,g∈thick x q)
  (h:Cap (jetLength (P⊔cutList L*J) J x) 0 a):
  Cap (localSize P x) d (a/(q^d*(Nat.factorial d:ℚ))):=by
 obtain⟨g,hgJ,hgP⟩:=Set.not_subset.mp hJ
 have h':dim (P⊔J)<d:=by
  have ht:P⊔Ideal.span {g}≤P⊔J:=
   sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr hgJ) P
  have hc:dim (P⊔J)≤dim P-1:=
   (natDegree_affineHilbertPolynomial_le_of_le ht).trans (cut_drop hp hgP)
  omega
 have hi:=jet_parameters hq L hg h
 rw[hl] at hi
 refine Cap.plus (c:=0) (F:=localSize (P⊔J) x) (G:=jetLength P J x)
  (fun n=>(split_jet P J x n).le) ?_ hi (by simp)
 refine cap_raise (c:=(affineHilbertPolynomial (P⊔J)).leadingCoeff) ?_ h' (le_refl 0)
 refine⟨affineHilbertPolynomial (P⊔J),le_rfl,le_rfl,?_⟩
 filter_upwards [eventually_eval_affineHilbertPolynomial (P⊔J)] with n hn
 rw[hn]
 exact_mod_cast local_hilbert (P⊔J) x n
end Aster71
end
end
/- AsterSpot71 -/
section
/-! Simultaneous separation by a finite-dimensional space of forms. -/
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
variable{ι:Type}{T:Finset ι}{u:ι→σ→E}{V:Submodule E (MvPolynomial σ E)}
def lands(P J:Ideal (MvPolynomial σ E))(x:σ→E)(t:ℕ):=
 P⊔thick x t*J
def spot(P J:Ideal (MvPolynomial σ E))(V:Submodule E (MvPolynomial σ E))
  (x:σ→E)(t:ℕ):=
 (Ideal.Quotient.mkₐ E (lands P J x t)).toLinearMap.domRestrict V
def spotRank(P J:Ideal (MvPolynomial σ E))(V:Submodule E (MvPolynomial σ E))
  (x:σ→E)(t:ℕ):=
 Module.finrank E (LinearMap.range (spot P J V x t))
structure Separates(P J:Ideal (MvPolynomial σ E))
  (V:Submodule E (MvPolynomial σ E))(T:Finset ι)(u:ι→σ→E)(t:ℕ):Prop where
 included:V≤J.restrictScalars E
 split:∀z∈T,∀p∈J,∃v∈V,p-v∈lands P J (u z) t ∧
  ∀y∈T,y≠z→v∈lands P J (u y) t
variable[FiniteDimensional E V]
theorem Separates.total(h:Separates P J V T u t):
  (∑z∈T,spotRank P J V (u z) t)≤Module.finrank E V:=by
 let f (z:T):=spot P J V (u z) t
 let F:=LinearMap.pi fun z=>(f z).rangeRestrict
 have hs:Function.Surjective F:=by
  intro a
  have he (z:T):∃v:V,(f z).rangeRestrict v=a z ∧
    ∀y:T,y≠z→(f y).rangeRestrict v=0:=by
   obtain⟨p,hp'⟩:=(a z).property
   have hp:(f z).rangeRestrict p=a z:=Subtype.ext hp'
   obtain⟨v,hv,hz,hy⟩:=h.split z z.property p (h.included p.property)
   refine⟨⟨v,hv⟩,?_,?_⟩
   · rw[←hp]
     exact Subtype.ext (Ideal.Quotient.eq.mpr hz).symm
   · intro y hn
     exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr
      (hy y y.property (fun hh=>hn (Subtype.ext hh))))
  choose v hv hw using he
  refine⟨∑z:T,v z,?_⟩
  funext z
  change (f z).rangeRestrict _=_
  rw[map_sum,sum_eq_single z]
  · exact hv _
  · exact fun y _ hn=>hw _ _ (Ne.symm hn)
  · simp
 let _:∀z:T,Module.Free E (LinearMap.range (f z)):=fun z=>inferInstance
 let _:∀z:T,Module.Finite E (LinearMap.range (f z)):=fun z=>inferInstance
 have hh:=LinearMap.finrank_le_finrank_of_surjective hs
 rw[Module.finrank_pi_fintype] at hh
 rw[←sum_coe_sort]
 exact hh
theorem Separates.one(h:Separates P J V T u t){z:ι}(hz:z∈T)
  (hi:lands P J (u z) t≤I⊔thick (u z) (n+1)):
  jetLength I J (u z) n≤ spotRank P J V (u z) t:=by
 let A:=spot P J V (u z) t
 let B:=(Ideal.Quotient.factorₐ E hi).toLinearMap.domRestrict (LinearMap.range A)
 have he:slot I J (u z) n≤LinearMap.range B:=by
  intro y hy
  obtain⟨p,hp,rfl⟩:=Submodule.mem_map.mp hy
  obtain⟨v,hv,he,_⟩:=h.split z hz p hp
  exact⟨A.rangeRestrict ⟨v,hv⟩,(Ideal.Quotient.eq.mpr (hi he)).symm⟩
 exact(Submodule.finrank_mono he).trans B.finrank_range_le
end Aster71
end
end
/- AsterSpotCost71 -/
section
/-! A local parameter estimate for simultaneous point conditions. -/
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
variable{ι:Type}{T:Finset ι}{u:ι→σ→E}{V:Submodule E (MvPolynomial σ E)}
def Sourced(P:Ideal (MvPolynomial σ E))(x:σ→E)(d q t:ℕ):Prop:=
 ∃L:List (MvPolynomial σ E),L.length=d ∧
  (∀g∈L,g∈thick x q)∧ ∀n,thick x t≤P⊔cutList L⊔thick x (n+1)
theorem cap_load{a:ι→ℚ}(h:∀z∈T,Cap (localSize P (u z)) d (a z)):
  Cap (load P T u (fun _=>1)) d (∑z∈T,a z):=by
 induction T using Finset.induction_on with
 | empty=>
  refine⟨0,by simp,by simp,?_⟩
  simp[load]
 | @insert z T hz ih=>
  rw[sum_insert hz]
  exact Cap.plus (fun n=>by simp[load,hz]) (h z (mem_insert_self ..))
   (ih fun y hy=>h y (mem_insert_of_mem hy)) le_rfl
variable[FiniteDimensional E V]
theorem Separates.cost(h:Separates P J V T u t)
  (hp:P.IsPrime)(hd:dim P=d)(hd':0<d)(hJ:¬ J≤P)(hq:0<q)
  (hs:∀z∈T,Sourced P (u z) d q t):
  Cap (load P T u (fun _=>1)) d
   (Module.finrank E V/((q:ℚ)^d*(Nat.factorial d:ℚ))):=by
 let c (z:ι):=(spotRank P J V (u z) t:ℚ)/(q^d*(Nat.factorial d:ℚ))
 have hb:(∑z∈T,c z) ≤
   Module.finrank E V/((q:ℚ)^d*(Nat.factorial d:ℚ)):=by
  unfold c
  rw[←sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h.total
 refine cap_mono (cap_load ?_) (fun _=>le_rfl) hb
 intro z hz
 obtain⟨L,hl,hg,he⟩:=hs z hz
 apply jet_parameters_full hp hd hJ hd' hq L hl hg
 refine⟨Polynomial.C (spotRank P J V (u z) t:ℚ),by simp,by simp,?_⟩
 filter_upwards with n
 rw[Polynomial.eval_C]
 apply Nat.cast_le.mpr
 apply h.one hz
 refine sup_le (le_sup_left.trans le_sup_left) ?_
 have hh:=Ideal.mul_mono (he n) (le_refl J)
 rw[Ideal.sup_mul,Ideal.sup_mul] at hh
 exact hh.trans (sup_le_sup (sup_le_sup Ideal.mul_le_left le_rfl) Ideal.mul_le_left)
end Aster71
end
end
/- AsterReduced71 -/
section
/-! Reduction of powers of a point ideal by a list of linear forms. -/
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
theorem cutList_power{L:List (MvPolynomial σ E)}(h:0<L.length)(q:ℕ):
  cutList L^(L.length*q)≤cutList (L.map (fun g=>g^q)):=by
 induction L with
 | nil=>simp at h
 | cons g L ih=>
  rw[List.map_cons,List.length_cons,Nat.succ_mul,add_comm,cutList,cutList]
  by_cases h':L.length=0
  · have hL:=List.length_eq_zero_iff.mp h'
    subst L
    simp[cutList,Ideal.span_singleton_pow]
  refine Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le_sup ?_ (ih (by omega)))
  rw[Ideal.span_singleton_pow]
theorem reduced_once(hA:A≤D)(h:D^(t+1)≤P⊔A*D^t⊔D^(t+2))(i:ℕ):
  D^(t+i)≤P⊔A^i⊔D^(t+i+1):=by
 induction i with
 | zero=>simp
 | succ i ih=>
  have he:D^(t+i.succ)=D^(t+1)*D^i:=by rw[←pow_add];congr 1;omega
  rw[he]
  have hh:=Ideal.mul_mono h (le_refl (D^i))
  rw[Ideal.sup_mul,Ideal.sup_mul,mul_assoc,←pow_add D t i,←pow_add D (t+2) i] at hh
  refine hh.trans (sup_le (sup_le (Ideal.mul_le_left.trans
   (le_sup_left.trans le_sup_left)) ?_) ?_)
  · have hu:=Ideal.mul_mono (le_refl A) ih
    rw[Ideal.mul_sup,Ideal.mul_sup,←pow_succ'] at hu
    refine hu.trans (sup_le (sup_le (Ideal.mul_le_right.trans
     (le_sup_left.trans le_sup_left)) (le_sup_right.trans le_sup_left)) ?_)
    exact(Ideal.mul_mono hA (le_refl (D^(t+i+1)))).trans (by
     rw[←pow_succ',show t+i+1+1=t+i.succ+1 by omega];exact le_sup_right)
  · rw[show t+2+i=t+i.succ+1 by omega];exact le_sup_right
theorem thicken_lift(h:D^t≤A⊔D^(t+1))(i:ℕ):D^t≤A⊔D^i:=by
 by_cases hi:i≤t
 · exact(Ideal.pow_le_pow_right hi).trans le_sup_right
 suffices ∀j,D^t≤A⊔D^(t+j) from by simpa[Nat.add_sub_cancel' ((lt_of_not_ge hi).le)] using this (i-t)
 intro j
 induction j with
 | zero=>simp
 | succ j ih=>
  have hh:=Ideal.mul_mono h (le_refl (D^j))
  rw[Ideal.sup_mul,←pow_add,←pow_add] at hh
  refine ih.trans (sup_le le_sup_left (hh.trans ?_))
  rw[show t+1+j=t+j.succ by omega]
  exact sup_le_sup Ideal.mul_le_left le_rfl
end Aster71
end
end
/- AsterReducedBy71 -/
section
/-! The parameter property used for a point of a component. -/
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
def ReducedBy(P:Ideal (MvPolynomial σ E))(x:σ→E)(d t:ℕ):Prop:=
 ∃L:List (MvPolynomial σ E),L.length=d∧cutList L≤thick x 1 ∧
  (thick x 1)^(t+1)≤P⊔cutList L*(thick x 1)^t⊔(thick x 1)^(t+2)
theorem cutList_sub{L:List (MvPolynomial σ E)}(h:cutList L≤A)
  {g:MvPolynomial σ E}(hg:g∈L):g∈A:=by
 induction L with
 | nil=>simp at hg
 | cons g' L ih=>
  rw[cutList,sup_le_iff] at h
  rcases List.mem_cons.mp hg with he|hh
  · subst g'
    exact h.1 (Ideal.mem_span_singleton_self _)
  · exact ih h.2 hh
theorem ReducedBy.sourced(h:ReducedBy P x d t)(hd:0<d)
  (q:ℕ){m:ℕ}(hm:t+d*q≤ m):Sourced P x d q m:=by
 obtain⟨L,rfl,hl,hred⟩:=h
 refine⟨L.map (fun g=>g^q),List.length_map _,?_,?_⟩
 · intro g hg
   obtain⟨f,hf,rfl⟩:=List.mem_map.mp hg
   exact thick_pow x q (Ideal.pow_mem_pow (cutList_sub hl hf) _)
 intro n
 have hh:=reduced_once hl hred (L.length*q)
 rw[thick_eq_pow x m,thick_eq_pow x (n+1)]
 exact(Ideal.pow_le_pow_right hm).trans ((thicken_lift hh (n+1)).trans
  (sup_le_sup (sup_le_sup le_rfl (cutList_power hd q)) le_rfl))
end Aster71
end
end
/- AsterSmaller71 -/
section
/-! The rank price depends only on the image in the fraction field.
Polynomial lifts of products can have many unnecessary relations. -/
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
variable{ι:Type}{T:Finset ι}{u:ι→σ→E}{V:Submodule E (MvPolynomial σ E)}
variable{F:Type} [AddCommGroup F][Module E F]{U:Submodule E F}
 [FiniteDimensional E U]{π:MvPolynomial σ E →ₗ[E] F}
theorem Separates.smaller(h:Separates P J V T u t)
  (hπ:LinearMap.ker π≤P.restrictScalars E)
  (hv:∀p∈V,π p∈U):
  ∃W:Submodule E (MvPolynomial σ E),FiniteDimensional E W ∧
   Module.finrank E W≤Module.finrank E U∧Separates P J W T u t:=by
 let f:=π.domRestrict V
 let hU:LinearMap.range f≤U:=by
  rintro _ ⟨p,rfl⟩
  exact hv p p.property
 let _:=Submodule.finiteDimensional_of_le hU
 obtain⟨g,hg⟩:=f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
 let w:=V.subtype.comp g
 refine⟨LinearMap.range w,inferInstance,w.finrank_range_le.trans
  (Submodule.finrank_mono hU),?_,?_⟩
 · rintro _ ⟨p,rfl⟩
   exact h.included (g p).property
 intro z hz p hp
 obtain⟨v,hv,hz',hy⟩:=h.split z hz p hp
 let y:=f.rangeRestrict ⟨v,hv⟩
 have hw:v-w y∈P:=by
  apply hπ
  rw[LinearMap.mem_ker,map_sub,sub_eq_zero]
  have he:f.rangeRestrict (g y)=y:=DFunLike.congr_fun hg y
  exact congrArg Subtype.val he.symm
 refine⟨w y,LinearMap.mem_range_self _ _,?_,?_⟩
 · have hh:=Ideal.add_mem (lands P J (u z) t) hz' (Ideal.mem_sup_left hw)
   rwa[sub_add_sub_cancel] at hh
 · intro z' hz' hn
   have hh:=Ideal.sub_mem (lands P J (u z') t) (hy _ hz' hn) (Ideal.mem_sup_left hw)
   rwa[sub_sub_cancel] at hh
end Aster71
end
end
/- AsterDensity71 -/
section
/-! Local density consequence of degree-bounded separation. -/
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
variable{ι:Type}{T:Finset ι}{u:ι→σ→E}{V:Submodule E (MvPolynomial σ E)}
def Covered(P:Ideal (MvPolynomial σ E))(T:Finset ι)(u:ι→σ→E)
  (F:ℕ→ℕ):Prop:=
 ∃l:ℕ,∀t n:ℕ,7*t+l≤n →
  ∃(J:Ideal (MvPolynomial σ E)) (V:Submodule E (MvPolynomial σ E)),
   ¬ J≤P∧FiniteDimensional E V∧Module.finrank E V≤F n∧Separates P J V T u t
theorem Covered.mass{F:ℕ→ℕ}(h:Covered P T u F)
  (hp:P.IsPrime)(hd:dim P=d)(hd':0<d)
  (hs:∀z∈T,∃t,ReducedBy P (u z) d t)
  (hF:Cap F d a)(hb:a*((7*d+1:ℕ):ℚ)^d<b*(d.factorial:ℚ)):
  Cap (load P T u (fun _=>1)) d b:=by
 obtain⟨l,hl⟩:=h
 let r:=7*d+1
 let c:ℚ:=b*(d.factorial:ℚ)/(r:ℚ)^d
 have hr:0<r:=Nat.succ_pos _
 have hc:a<c:=(lt_div_iff₀ (by positivity:0<(r:ℚ)^d)).mpr hb
 obtain⟨N,hN⟩:=eventually_atTop.mp (hF.strict hc)
 choose! m hm using hs
 let L:=T.sup m
 let q:=7*L+l+N+1
 have hq:0<q:=Nat.succ_pos _
 have hq':N≤r*q:=(show N≤q by unfold q;omega).trans (Nat.le_mul_of_pos_left _ hr)
 have hq'':7*(L+d*q)+l≤r*q:=by
  unfold r
  rw[add_mul,one_mul,mul_add,mul_assoc]
  unfold q
  omega
 obtain⟨J,V,hJ,hV,hw,hsep⟩:=hl _ _ hq''
 have hrank:=(hsep.cost hp hd hd' hJ hq (fun z hz=>
  (hm z hz).sourced hd' q (Nat.add_le_add_right (le_sup hz) _)))
 refine cap_mono hrank (fun _=>le_rfl) ?_
 rw[div_le_iff₀ (by positivity:0<(q:ℚ)^d*d.factorial)]
 refine(show(Module.finrank E V:ℚ)≤F (r*q) by exact_mod_cast hw).trans
  ((hN _ hq').le.trans (le_of_eq ?_))
 rw[Nat.cast_mul,mul_pow]
 unfold c
 have hR:(r:ℚ)^d≠0:=by positivity
 field_simp
end Aster71
end
end
/- AsterDelta71 -/
section
/-! Differentiation on the coefficient field lifted to multivariate
polynomials with arbitrary polynomial velocities. -/
set_option maxHeartbeats 800000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable{E σ:Type} [Field E](d:Derivation ℤ E E)
 {w:σ→ℕ}{n c:ℕ}{P:MvPolynomial σ E}
def cdiff(P:MvPolynomial σ E):MvPolynomial σ E:=
 ∑i∈P.support,monomial i (d (P.coeff i))
theorem cdiff_coeff(P:MvPolynomial σ E)(i:σ →₀ ℕ):
  (cdiff d P).coeff i=d (P.coeff i):=by
 rw[cdiff,coeff_sum]
 by_cases h:i∈P.support
 · simp[coeff_monomial,h]
 have hh:=not_not.mp (mt (mem_support_iff.mpr) h)
 simp[coeff_monomial,h,hh]
def coeffMap:MvPolynomial σ E →+ MvPolynomial σ E where
 toFun:=cdiff d
 map_zero':=by ext;simp[cdiff_coeff]
 map_add' p q:=by
  ext i
  change (cdiff d (p+q)).coeff i=(cdiff d p).coeff i+(cdiff d q).coeff i
  rw[cdiff_coeff,cdiff_coeff,cdiff_coeff]
  exact map_add d (p.coeff i) (q.coeff i)
def shift:Derivation ℤ (MvPolynomial σ E) (MvPolynomial σ E):=
 Derivation.mk' (coeffMap d).toIntLinearMap (by
  intro P Q
  change cdiff d (P*Q)=P*cdiff d Q+Q*cdiff d P
  ext i
  change (cdiff d (P*Q)).coeff i=(P*cdiff d Q).coeff i+(Q*cdiff d P).coeff i
  rw[cdiff_coeff,coeff_mul,coeff_mul,mul_comm Q,coeff_mul,map_sum,←sum_add_distrib]
  exact sum_congr rfl fun j _=>by
   rw[d.leibniz,smul_eq_mul,smul_eq_mul,cdiff_coeff,cdiff_coeff,mul_comm (d _)])
theorem shift_coeff(P:MvPolynomial σ E)(i:σ →₀ ℕ):
  (shift d P).coeff i=d (P.coeff i):=cdiff_coeff d P i
theorem shift_C(c:E):shift d (C c:MvPolynomial σ E)=C (d c):=by
 ext i
 rw[shift_coeff,coeff_C,coeff_C]
 split_ifs<;>simp
theorem shift_X(i:σ):shift d (MvPolynomial.X i)=0:=by
 ext j
 rw[shift_coeff,coeff_X]
 split_ifs<;>simp
theorem shift_cap(h:WeightCap w n P):WeightCap w n (shift d P):=by
 refine h.via fun i hi=> ?_
 rw[mem_support_iff,shift_coeff] at hi
 exact mem_support_iff.mpr (fun hh=>hi (by rw[hh,map_zero]))
variable[Fintype σ](D:MvPolynomial σ E)(v:σ→MvPolynomial σ E)
def dr:Derivation ℤ (MvPolynomial σ E) (MvPolynomial σ E):=
 D•shift d + ∑i,v i•(pderiv i).restrictScalars ℤ
theorem dr_apply(P:MvPolynomial σ E):
  dr d D v P=D*shift d P + ∑i,v i*pderiv i P:=by
 simp[dr,smul_eq_mul]
theorem dr_C(c:E):dr d D v (C c)=D*C (d c):=by
 simp[dr_apply,shift_C]
theorem dr_X(i:σ):dr d D v (MvPolynomial.X i)=v i:=by
 simp[dr_apply,shift_X,pderiv_X,Pi.single_apply,mul_ite]
theorem dr_cap(hD:WeightCap w c D)(hv:∀i,WeightCap w (w i+c) (v i))
  (h:WeightCap w n P):WeightCap w (n+c) (dr d D v P):=by
 rw[dr_apply,mul_comm D]
 refine((shift_cap d h).mul hD).add (WeightCap.sum fun i _=> ?_)
 rw[mul_comm]
 exact h.pd_mul i (hv i)
theorem dr_eval(x:σ→E)(hx:∀i,eval x (v i)=eval x D*d (x i))
  (P:MvPolynomial σ E):
  eval x (dr d D v P)=eval x D*d (eval x P):=by
 induction P using MvPolynomial.induction_on with
 | C c=>rw[dr_C,eval_mul,eval_C,eval_C]
 | add p q hp hq=>rw[map_add,eval_add,eval_add,map_add,hp,hq,mul_add]
 | mul_X p i hp=>
  rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul,dr_X,eval_add,eval_mul,eval_mul,eval_X,
   hp,eval_mul,eval_X,hx,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring
end Aster71
end
end
/- AsterTaylor71 -/
section
/-! The derivative on the coefficient field differentiates the translated
polynomial stream in the center variable. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Koala73.Protocol
open scoped Classical
variable{E:Type} [Field E]{d:Derivation ℤ E E}{ι:K →+* E}{u:E}
theorem translate_add(ι:K →+* E)(u:E)(p q:Polynomial K):
  translate ι u (p+q)=translate ι u p+translate ι u q:=by
 rw[translate,Polynomial.map_add,map_add];rfl
theorem translate_const(ι:K →+* E)(u:E)(a:K):
  translate ι u (C a)=C (ι a):=by rw[translate,Polynomial.map_C,taylor_C]
theorem translate_variable(ι:K →+* E)(u:E):
  translate ι u Polynomial.X=Polynomial.X+C u:=by
 rw[translate,Polynomial.map_X,taylor_X]
theorem mono_next{A:Type} [Field A](a:A)(n:ℕ):
  monomial (n+1) a=monomial n a*Polynomial.X:=by
 rw[←C_mul_X_pow_eq_monomial,pow_succ,←mul_assoc,C_mul_X_pow_eq_monomial]
theorem translated_derivative(hd:∀c,d (ι c)=0)(hu:d u=1)
  (p:Polynomial K)(i:ℕ):
  d ((translate ι u p).coeff i) =
   (i+1:E)*(translate ι u p).coeff (i+1):=by
 induction p using Polynomial.induction_on' generalizing i with
 | add p q hp hq=>
  rw[translate_add,coeff_add,coeff_add,map_add,hp,hq,mul_add]
 | monomial n a=>
  induction n generalizing i with
  | zero=>
   rw[←C_mul_X_pow_eq_monomial,pow_zero,mul_one,translate_const]
   cases i<;>simp[hd]
  | succ n ih=>
   rw[mono_next,
    translate_mul,translate_variable,mul_add,coeff_add,coeff_add,coeff_mul_C,
    coeff_mul_C,coeff_mul_X]
   cases i with
   | zero=>
    rw[coeff_mul_X_zero,zero_add,d.leibniz,smul_eq_mul,smul_eq_mul,ih,hu]
    simp;ring
   | succ i=>
    rw[coeff_mul_X,map_add,d.leibniz,smul_eq_mul,smul_eq_mul,ih,ih,hu]
    push_cast
    ring
theorem advance(d:Derivation ℤ E E)(a z y:E)(i:ℕ)
  (hi:(i+1:E)≠0)(hd:d z=(i+1:E)*y):
  (i+1:E)⁻¹*(a*d (a^i*z)-(i:E)*(d a)*(a^i*z))=a^(i+1)*y:=by
 rw[d.leibniz,smul_eq_mul,smul_eq_mul,d.leibniz_pow,nsmul_eq_mul,smul_eq_mul,hd]
 apply mul_left_cancel₀ hi
 rw[←mul_assoc,mul_inv_cancel₀ hi,one_mul]
 cases i with
 | zero=>simp
 | succ i=>
  rw[Nat.succ_sub_one,pow_succ,pow_succ]
  ring
end Aster71
end
end
/- AsterBox71 -/
section
/-! Monomial embeddings for two weights with integral decomposition. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable{E σ:Type} [Field E][Fintype σ]{n a b c l:ℕ}
def inside(S T:σ→ℕ)(a b n:ℕ)(x:σ →₀ ℕ):=
 Finsupp.weight S x≤a*n∧Finsupp.weight T x≤b*n
structure Box(σ:Type) where
 S:σ→ℕ
 T:σ→ℕ
 a:ℕ
 b:ℕ
 positive:∀i,1≤S i
 first:∀i,S i≤a
 second:∀i,T i≤b
 split:∀{n x},inside S T a b (n+1) x →
  ∃u v,x=u+v∧inside S T a b n u∧inside S T a b 1 v
namespace Box
variable(p:Box σ)
def mem(n:ℕ):=inside p.S p.T p.a p.b n
abbrev Exps(n:ℕ):={x:σ →₀ ℕ // p.mem n x}
theorem degree{x:σ →₀ ℕ}(hx:p.mem n x):x.degree≤p.a*n:=by
 rw[Finsupp.degree_eq_weight_one]
 refine le_trans ?_ hx.1
 rw[Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
 exact sum_le_sum fun i _=>Nat.mul_le_mul_left _ (p.positive i)
instance (p:Box σ) (n:ℕ):Fintype (p.Exps n):=by
 let f:p.Exps n→ ↥(Finsupp.degreeLEFinset σ (p.a*n)):=
  fun x=>⟨x.val,Finsupp.mem_degreeLEFinset.mpr (p.degree x.property)⟩
 exact Fintype.ofInjective f (fun _ _ h=>Subtype.ext (congrArg (fun y=>(y.1:σ →₀ ℕ)) h))
def single(i:σ):p.Exps 1:=
 ⟨Finsupp.single i 1,by
  rw[mem,inside,Finsupp.weight_single,Finsupp.weight_single,one_smul,one_smul,mul_one,mul_one]
  exact⟨p.first _,p.second _⟩⟩
def chart(E:Type)[Field E]:Embedding E σ (p.Exps 1) where
 tile:=aeval (fun a=>monomial a.val 1)
 slot:=p.single
 unit:=by
  intro i
  rw[aeval_X]
  rfl
theorem tile_var(i:p.Exps 1):(p.chart E).tile (MvPolynomial.X i)=monomial i.val 1:=
 by simp[chart]
theorem tile_monomial{x:σ →₀ ℕ}(hx:p.mem n x)(c:E):
  (p.chart E).lifts (monomial x c) n:=by
 induction n generalizing x with
 | zero=>
  have he:x=0:=(Finsupp.degree_eq_zero_iff _).mp
   (Nat.eq_zero_of_le_zero (by simpa using p.degree hx))
  subst x
  exact⟨C c,by simp,by rw[monomial_zero'];exact(p.chart E).tile.commutes _⟩
 | succ n ih=>
  obtain⟨u,v,rfl,hu,hv⟩:=p.split hx
  obtain⟨Q,hQ,e⟩:=ih hu
  refine⟨Q*MvPolynomial.X ⟨v,hv⟩,(totalDegree_mul _ _).trans
   (Nat.add_le_add hQ (totalDegree_X _).le),?_⟩
  rw[map_mul,p.tile_var,e,monomial_mul_monomial,mul_one]
theorem lift{R:MvPolynomial σ E}(hS:WeightCap p.S (p.a*n) R)
  (hT:WeightCap p.T (p.b*n) R):
  (p.chart E).lifts R n:=by
 choose Q hQ e using fun x: ↥R.support=>p.tile_monomial (n:=n) (x:=x.val)
  ⟨hS x.val x.property,hT x.val x.property⟩ (R.coeff x.val)
 refine⟨∑x,Q x,totalDegree_finsetSum_le fun i _=>hQ i,?_⟩
 rw[map_sum]
 simp_rw [e]
 exact(sum_attach R.support (fun x=>monomial x (R.coeff x))).trans (as_sum R).symm
theorem power{R:MvPolynomial σ E}(hS:WeightCap p.S (n*a) R)
  (hT:WeightCap p.T (n*b) R)(ha:l*a≤p.a)(hb:l*b≤p.b):
  (p.chart E).lifts (R^l) n:=by
 exact p.lift ((hS.pow l).mono (by rw[mul_left_comm,mul_comm n];exact Nat.mul_le_mul_right _ ha))
  ((hT.pow l).mono (by rw[mul_left_comm,mul_comm n];exact Nat.mul_le_mul_right _ hb))
theorem realizes{f:Family}(B:f.Basis)(ι:Koala73.Protocol.K →+* E)
  (u:E){D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
  (ha:l*a≤p.a)(hb:l*b≤p.b)
  (h₁:WeightCap p.S a D)(h₂:WeightCap p.T b D)
  (h₃:∀i<n,WeightCap p.S (i*a+a) (G i))
  (h₄:∀i<n,WeightCap p.T (i*b+b) (G i)):
  (p.chart E).Realizes D (B.sourceL ι u D G n) (B.sourceR ι u D G n) n l:=by
 intro R h hR
 exact p.power (hR _ _ h₁ (B.source_budget ι u h₁ h₃))
  (hR _ _ h₂ (B.source_budget ι u h₂ h₄)) ha hb
end Box
end Aster71
end
end
/- AsterPortion71 -/
section
/-! Packing derivative indices 1,2,3 into bins of capacity divisible by six.
For a graph coordinate with the entire undoubled cost, use doubled bins. -/
set_option maxHeartbeats 800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Koala73.Geometry.Halyard71
open scoped Classical
variable{a b c d u v n s t:ℕ}
theorem apportion(h:b+2*c+3*d≤6*(u+v)):
  ∃r s t:ℕ,r≤b∧s≤c∧t≤d∧r+2*s+3*t≤6*v ∧
   b-r+2*(c-s)+3*(d-t)≤6*u:=by
 induction v generalizing b c d with
 | zero=>exact⟨0,0,0,by omega⟩
 | succ v ih=>
  obtain⟨r,s,t,hr,hs,ht,h₁,h₂⟩:=portion (n:=u+v) (b:=b) (c:=c) (d:=d) h
  obtain⟨r',s',t',hr',hs',ht',h₁',h₂'⟩:=ih h₂
  exact⟨r+r',s+s',t+t',by clear * - hr hs ht h₁ hr' hs' ht' h₁' h₂'; omega⟩
theorem scalar_bin(hs:6*v≤ s)
  (h:a+b+c+d≤ s*(n+1))(h':b+2*c+3*d≤6*v*(n+1)):
  ∃q r u t:ℕ,q≤a∧r≤b∧u≤c∧t≤d ∧
   q+r+u+t≤ s∧r+2*u+3*t≤6*v ∧
   a-q+(b-r)+(c-u)+(d-t)≤ s*n ∧
   b-r+2*(c-u)+3*(d-t)≤6*v*n:=by
 rw[Nat.mul_succ] at h
 rw[mul_assoc,Nat.mul_succ] at h'
 obtain⟨r,u,t,hr,hu,ht,h₁,h₂⟩:=apportion h'
 rw[←mul_assoc] at h₂
 have hv:=Nat.mul_le_mul_right n hs
 exact⟨min a (s-r-u-t),r,u,t,by clear * - hs h hr hu ht h₁ h₂ hv; omega⟩
theorem graph_bin(hs:v≤ s)
  (h:a+b+c+s*d≤2*s*(n+1))(h':b+2*c+v*d≤2*v*(n+1)):
  ∃q r u t:ℕ,q≤a∧r≤b∧u≤c∧t≤d ∧
   q+r+u+s*t≤2*s∧r+2*u+v*t≤2*v ∧
   a-q+(b-r)+(c-u)+s*(d-t)≤2*s*n ∧
   b-r+2*(c-u)+v*(d-t)≤2*v*n:=by
 rw[Nat.mul_succ] at h h'
 by_cases hd:2≤d
 · refine⟨0,0,0,2,?_⟩
   have h₁:s*(d-2)+2*s=s*d:=by
    rw[mul_comm 2,←mul_add,Nat.sub_add_cancel hd]
   have h₂:v*(d-2)+2*v=v*d:=by
    rw[mul_comm 2,←mul_add,Nat.sub_add_cancel hd]
   rw[mul_comm s 2,mul_comm v 2]
   clear * - h h' hd h₁ h₂; omega
 by_cases hn:n=0
 · subst n
   exact⟨a,b,c,d,by simpa using (And.intro h h')⟩
 have hr:2*v*n+s*d≤2*s*n+v*d:=by
  have h₁:=Nat.mul_le_mul_left (s-v) (show d≤2*n by omega)
  rw[Nat.sub_mul,Nat.sub_mul] at h₁
  have h₂:v*d≤ s*d:=Nat.mul_le_mul_right _ hs
  have h₃:v*(2*n)≤ s*(2*n):=Nat.mul_le_mul_right _ hs
  rw[mul_left_comm s 2,mul_left_comm v 2] at h₁ h₃
  rw[mul_assoc,mul_assoc]
  clear * - h₁ h₂ h₃; omega
 have hvd:v*d≤2*v*n:=by
  rw[mul_assoc,mul_left_comm]
  exact Nat.mul_le_mul_left _ (by omega)
 have hsd:s*d≤2*s*n:=by
  rw[mul_assoc,mul_left_comm]
  exact Nat.mul_le_mul_left _ (by omega)
 let u:=min c v
 let r:=min b (2*v-2*u)
 refine⟨min a (2*s-r-u),r,u,0,?_⟩
 simp only[mul_zero,Nat.sub_zero]
 unfold r u
 clear * - hs h h' hd hr hvd hsd; omega
end Aster71
end
end
/- AsterTile71 -/
section
/-! The common four-coordinate exponent charts, including the graph
coordinate whose weights are one full undoubled unit. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry.Halyard71
open scoped Classical
variable{u v s t n:ℕ}{x:Vec}
def four(u:ℕ):J→ℕ:= ![1,1,1,u]
def three(v:ℕ):J→ℕ:= ![0,1,2,v]
theorem four_fee(u:ℕ)(x:Vec):
  Finsupp.weight (four u) x=x 0+x 1+x 2+u*x 3:=by
 rw[Finsupp.weight_eq_sum]
 simp[J,Fin.sum_univ_succ,four,smul_eq_mul]
 ring
theorem three_fee(v:ℕ)(x:Vec):
  Finsupp.weight (three v) x=x 1+2*x 2+v*x 3:=by
 rw[Finsupp.weight_eq_sum]
 simp[J,Fin.sum_univ_succ,three,smul_eq_mul]
 ring
def can_pack(s t u v:ℕ):Prop:=
 ∀{a b c d n:ℕ},a+b+c+u*d≤ s*(n+1)→ b+2*c+v*d≤t*(n+1) →
  ∃q r j k:ℕ,q≤a∧r≤b∧j≤c∧k≤d ∧
   q+r+j+u*k≤ s∧r+2*j+v*k≤t ∧
   a-q+(b-r)+(c-j)+u*(d-k)≤ s*n ∧
   b-r+2*(c-j)+v*(d-k)≤t*n
theorem split_fee(h:can_pack s t u v)
  (hx:inside (four u) (three v) s t (n+1) x):
  ∃y z,x=y+z∧inside (four u) (three v) s t n y ∧
   inside (four u) (three v) s t 1 z:=by
 rw[inside,four_fee,three_fee] at hx
 obtain⟨q,r,j,k,hq,hr,hj,hk,h₁,h₂,h₃,h₄⟩:=h hx.1 hx.2
 refine⟨vec (x 0-q) (x 1-r) (x 2-j) (x 3-k),vec q r j k,?_,?_,?_⟩
 · ext i
   fin_cases i
   · exact(Nat.sub_add_cancel hq).symm
   · exact(Nat.sub_add_cancel hr).symm
   · exact(Nat.sub_add_cancel hj).symm
   · exact(Nat.sub_add_cancel hk).symm
 · rw[inside,four_fee,three_fee]
   exact⟨h₃,h₄⟩
 rw[inside,four_fee,three_fee,mul_one,mul_one]
 exact⟨h₁,h₂⟩
def jetBox(s t u v:ℕ)(h:can_pack s t u v)
  (hu:0<u)(hs:u≤ s)(hv:v≤t)(ht:2≤t):Box J where
 S:=four u
 T:=three v
 a:=s
 b:=t
 positive:=by intro i;fin_cases i<;>simp[four]<;>omega
 first:=by intro i;fin_cases i<;>simp[four]<;>omega
 second:=by intro i;fin_cases i<;>simp[three]<;>omega
 split:=split_fee h
def scalarBox(s v:ℕ)(hv:0<v)(hs:6*v≤ s):=
 jetBox s (6*v) 1 3 (by
  intro a b c d n h h'
  simp only[one_mul] at h ⊢
  exact scalar_bin hs h h') (by decide) (by omega) (by omega) (by omega)
def graphBox(s v:ℕ)(hv:0<v)(hs:v≤ s):=
 jetBox (2*s) (2*v) s v (fun h h'=>graph_bin hs h h')
  (by omega) (by omega) (by omega) (by omega)
end Aster71
end
end
/- AsterBound71 -/
section
/-! Weighted curve bound for any ambient number of variables. The hypotheses
use only the Taylor recurrence at regular polynomial samples. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F][Fintype σ]
 {f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{ρ:E →+* F}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}
 {φ:MvPolynomial σ E →+* F}{n a c l:ℕ}{r:Rate}
 {T:Finset K}{j:K→σ→E}{B:Box σ}
structure OnCurve(f:Family) (ι:K →+* E) (u:E) (j:K→σ→E)
  (T:Finset K)(B:Box σ)(l n:ℕ)
  (D:MvPolynomial σ E)(G:ℕ→MvPolynomial σ E):Prop where
 scale:0<l
 fresh:∀i,nodeAt ι u i≠0
 inside:T⊆f.labels
 inj:Set.InjOn j (T:Set K)
 unit:∀z∈T,eval (j z) D≠0
 motion:∀z∈T, ∀i<n,eval (j z) (G i) =
   (eval (j z) D)^i*(translate ι u (f.g z)).coeff i
 first:∃a,l*a≤B.a∧WeightCap B.S a D ∧
  ∀i<n,WeightCap B.S (i*a+a) (G i)
 second:∃c,l*c≤B.b∧WeightCap B.T c D ∧
  ∀i<n,WeightCap B.T (i*c+c) (G i)
def leading(B:Box σ)(P:Ideal (MvPolynomial σ E)):=
 (affineHilbertPolynomial ((B.chart E).pull P)).leadingCoeff
attribute [-instance] Fintype.decidablePiFintype in
theorem OnCurve.cap(h:OnCurve f ι u j T B l n D G)
  (hr:r.Valid b.d)(hn:2*r.beta≤n)
  (hφ:∀c,φ (MvPolynomial.C c)=ρ c)
  (hD:φ D≠0)(hm:∀c,φ (G 0)≠ρ c)
  (hd:dim (RingHom.ker φ)=1):
  Cap (volume (RingHom.ker φ) (T.image j)) 1
   (((r.c:ℚ)*leading B (RingHom.ker φ))/l):=by
 obtain⟨a,ha,h₁,h₃⟩:=h.first
 obtain⟨c,hc,h₂,h₄⟩:=h.second
 have H:(B.chart E).Realizes D (b.sourceL ι u D G n) (b.sourceR ι u D G n) n l:=
  B.realizes b ι u ha hc h₁ h₂ h₃ h₄
 have he:=(B.chart E).curve hr hn h.scale h.fresh hφ hD hm H
  (((B.chart E).dimension _).trans hd) h.inside h.inj h.unit h.motion
 rw[←Finset.image_image,(B.chart E).volume_eq] at he
 exact he
end Aster71
end
end
/- AsterMotion71 -/
section
/-! Denominator-cleared Taylor recurrence from a polynomial vector field. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
variable{E σ:Type} [Field E][Fintype σ]{d:Derivation ℤ E E}
 {w:σ→ℕ}{n c:ℕ}{P:MvPolynomial σ E}
structure Motion(E σ:Type) [Field E] where
 D:MvPolynomial σ E
 R:MvPolynomial σ E
 v:σ→MvPolynomial σ E
 value:σ
namespace Motion
variable(m:Motion E σ)
def step(d:Derivation ℤ E E)(i:ℕ)(P:MvPolynomial σ E):=
 C (i+1:E)⁻¹*(dr d m.D m.v P-C (i:E)*(m.R*P))
def flow(d:Derivation ℤ E E):ℕ→MvPolynomial σ E
 | 0=>MvPolynomial.X m.value
 | i+1=>m.step d i (flow d i)
structure Small(m:Motion E σ) (w:σ→ℕ) (c:ℕ):Prop where
 denom:WeightCap w c m.D
 rate:WeightCap w c m.R
 velocity:∀i,WeightCap w (w i+c) (m.v i)
 start:w m.value≤c
theorem Small.flow{m:Motion E σ}(h:m.Small w c)(d:Derivation ℤ E E)(i:ℕ):
  WeightCap w (i*c+c) (m.flow d i):=by
 induction i with
 | zero=>
  rw[Motion.flow,zero_mul,zero_add]
  exact(WeightCap.var _).mono h.start
 | succ i ih=>
  rw[Motion.flow,step,Nat.succ_mul]
  apply WeightCap.scal
  refine(dr_cap d _ _ h.denom h.velocity ih).sub ?_
  rw[mul_comm m.R]
  exact(ih.mul h.rate).scal _
structure Regular(m:Motion E σ) (d:Derivation ℤ E E) (x:σ→E):Prop where
 unit:eval x m.D≠0
 rate:eval x m.R=d (eval x m.D)
 velocity:∀i,eval x (m.v i)=eval x m.D*d (x i)
theorem Regular.run{m:Motion E σ}{x:σ→E}(h:m.Regular d x)
  (q:ℕ→E)(h0:x m.value=q 0)
  (hq:∀i,d (q i)=(i+1:E)*q (i+1))
  (hc:∀i,i+1<n→(i+1:E)≠0)
  (i:ℕ)(hi:i<n):
  eval x (m.flow d i)=(eval x m.D)^i*q i:=by
 induction i with
 | zero=>rw[flow,eval_X,h0,pow_zero,one_mul]
 | succ i ih=>
  rw[flow,step,eval_mul,eval_C,eval_sub,dr_eval _ _ _ _ h.velocity,eval_mul,eval_C,
   eval_mul,h.rate,ih (by omega),←mul_assoc (i:E)]
  exact advance d _ _ _ i (hc i hi) (hq i)
variable{f:Family}{ι:K →+* E}{u:E}{j:K→σ→E}
 {T:Finset K}{B:Box σ}{a l:ℕ}
theorem sample_stream(h:∀z∈T,m.Regular d (j z))
  (h₀:∀z∈T,j z m.value=(translate ι u (f.g z)).coeff 0)
  (hd:∀c,d (ι c)=0)(hu:d u=1)
  (hc:∀i,i+1<n→(i+1:E)≠0)
  (z:K)(hz:z∈T)(i:ℕ)(hi:i<n):
  eval (j z) (m.flow d i) =
   (eval (j z) m.D)^i*(translate ι u (f.g z)).coeff i:=
 (h z hz).run (fun i=>(translate ι u (f.g z)).coeff i)
  (h₀ z hz) (translated_derivative hd hu (f.g z)) hc i hi
theorem onCurve(h:∀z∈T,m.Regular d (j z))
  (h₀:∀z∈T,j z m.value=(translate ι u (f.g z)).coeff 0)
  (hd:∀c,d (ι c)=0)(hu:d u=1)
  (hc:∀i,i+1<n→(i+1:E)≠0)
  (hf:∀i,nodeAt ι u i≠0)(ht:T⊆f.labels)
  (hj:Set.InjOn j (T:Set K))(hl:0<l)
  (h₁:m.Small B.S a)(h₂:m.Small B.T c)
  (ha:l*a≤B.a)(hb:l*c≤B.b):
  OnCurve f ι u j T B l n m.D (m.flow d):=
 ⟨hl,hf,ht,hj,fun z hz=>(h z hz).unit,m.sample_stream h h₀ hd hu hc,
  ⟨a,ha,h₁.denom,fun i _=>h₁.flow d i⟩,
  ⟨c,hb,h₂.denom,fun i _=>h₂.flow d i⟩⟩
end Motion
end Aster71
end
end
/- AsterImplicit71 -/
section
/-! On a hypersurface Q with nonzero derivative in one chosen coordinate,
implicit differentiation realizes its Taylor trajectory at weight growth
twice the weight of the partial plus the shift speed. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable{E σ:Type} [Field E][Fintype σ]{w:σ→ℕ}{n t c:ℕ}
 {Q:MvPolynomial σ E}{x:σ→E}{i:σ}
namespace Implicit
variable(d:Derivation ℤ E E)(nextJet:σ→MvPolynomial σ E)
 (Q:MvPolynomial σ E)(i:σ)
def W(j:σ):=
 pderiv i Q*nextJet j-if j=i then dr d 1 nextJet Q else 0
def delta:=dr d (pderiv i Q) (W d nextJet Q i)
def motion(head:σ):Motion E σ where
 D:=pderiv i Q*pderiv i Q
 R:=delta d nextJet Q i (pderiv i Q)+delta d nextJet Q i (pderiv i Q)
 v:=fun j=>pderiv i Q*W d nextJet Q i j
 value:=head
theorem delta_formula(P:MvPolynomial σ E):
  delta d nextJet Q i P=pderiv i Q*dr d 1 nextJet P-dr d 1 nextJet Q*pderiv i P:=by
 rw[delta,dr_apply,dr_apply d 1 nextJet P,one_mul,mul_add,mul_sum]
 simp only[W,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',
  mem_univ,if_true,mul_assoc]
 ring
theorem delta_Q:delta d nextJet Q i Q=0:=by
 rw[delta_formula,mul_comm,sub_self]
theorem weight_W(hY:∀j,WeightCap w (w j+t) (nextJet j))
  (hQ:WeightCap w n Q)(j:σ):
  WeightCap w (w j+(n-w i+t)) (W d nextJet Q i j):=by
 apply WeightCap.sub ((hQ.pd i |>.mul (hY j)).mono (by omega))
 split
 · subst j
   exact(dr_cap d _ _ (WeightCap.one.mono (Nat.zero_le _)) hY hQ).mono (by omega)
 exact WeightCap.zero
theorem weight_delta(hY:∀j,WeightCap w (w j+t) (nextJet j))
  (hQ:WeightCap w n Q){P:MvPolynomial σ E}(hP:WeightCap w c P):
  WeightCap w (c+(n-w i+t)) (delta d nextJet Q i P):=
 dr_cap d _ _ ((hQ.pd i).mono (by omega)) (weight_W d nextJet Q i hY hQ) hP
theorem small(head:σ)(hY:∀j,WeightCap w (w j+t) (nextJet j))
  (hQ:WeightCap w n Q)(hh:w head≤c)(hc:2*(n-w i)+t≤c):
  (motion d nextJet Q i head).Small w c:=by
 have h:=hQ.pd i
 have hk:=(weight_delta d nextJet Q i hY hQ h).mono (show _≤c by omega)
 exact⟨(h.mul h).mono (by omega),hk.add hk,fun j=>
  (h.mul (weight_W d nextJet Q i hY hQ j)).mono (by omega),hh⟩
theorem correction(x:σ→E)(hY:∀j,j≠i→eval x (nextJet j)=d (x j))
  (hQ:eval x Q=0):
  eval x (dr d 1 nextJet Q)=(eval x (nextJet i)-d (x i))*eval x (pderiv i Q):=by
 let V:σ→MvPolynomial σ E:=
  fun j=>nextJet j-if j=i then C (eval x (nextJet i)-d (x i)) else 0
 have hh (j:σ):eval x (V j)=eval x (1: MvPolynomial σ E)*d (x j):=by
  by_cases e:j=i
  · simp[V,e]
  simp[V,e,hY j e]
 have h:=dr_eval d _ _ x hh Q
 rw[hQ,map_zero,mul_zero,dr_apply] at h
 simp only[V,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,if_true] at h
 rw[dr_apply]
 rw[←add_sub_assoc,map_sub,eval_mul,eval_C] at h
 exact sub_eq_zero.mp h
theorem regular(head:σ)(x:σ→E)
  (hY:∀j,j≠i→eval x (nextJet j)=d (x j))
  (hQ:eval x Q=0)(hu:eval x (pderiv i Q)≠0):
  (motion d nextJet Q i head).Regular d x:=by
 have hW (j:σ):eval x (W d nextJet Q i j)=eval x (pderiv i Q)*d (x j):=by
  by_cases e:j=i
  · subst j
    rw[W,if_pos rfl,eval_sub,eval_mul,correction d nextJet Q i x hY hQ]
    ring
  rw[W,if_neg e,sub_zero,eval_mul,hY j e]
 refine⟨?_,?_,?_⟩
 · simpa only[motion,eval_mul] using mul_ne_zero hu hu
 · simp only[motion,delta,eval_add,dr_eval d _ _ x hW,eval_mul,Derivation.leibniz,smul_eq_mul]
 intro j
 simp only[motion,eval_mul,hW,mul_assoc]
end Implicit
end Aster71
end
end
/- AsterTrim71 -/
section
/-! A velocity for an implicit equation involving only the lower jets.
Unused coordinates are set to zero internally, and never enter any
coefficient of the Taylor trajectory. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n t c:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i j:Coord}
def active(Q:MvPolynomial Coord E)(i:Coord):Prop:=
 ∀j∈Q.vars,j≤ i
def mask(i j:Coord):=if j≤ i then 0 else 1
def freeze(i:Coord)(x:Coord→E)(j:Coord):=if j≤ i then x j else 0
def after(i j:Coord):MvPolynomial Coord E:=
 if h:j< i then MvPolynomial.X ⟨j.val+1,by omega⟩ else 0
theorem kept_iff:WeightCap (mask i) 0 Q↔active Q i:=by
 constructor
 · intro h j hj
   obtain⟨a,ha,hj⟩:=coord_term hj
   obtain⟨u,rfl⟩:=lower_term hj
   have hh:=h _ ha
   rw[map_add,Finsupp.weight_single,one_smul,mask] at hh
   split at hh<;>omega
 intro h a ha
 rw[Finsupp.weight_eq_sum]
 have he (j:Coord):a j•mask i j=0:=by
  by_cases hj:a j=0
  · simp[hj]
  have h':=h _ ((mem_vars_iff_mem_support j).mpr ⟨a,ha,Finsupp.mem_support_iff.mpr hj⟩)
  simp[mask,h']
 exact(sum_eq_zero fun j _=>he j).le
theorem kept_value(h:WeightCap (mask i) 0 Q)(x:Coord→E):
  eval (freeze i x) Q=eval x Q:=by
 apply hom_congr_vars _ _ rfl
 · ext a;simp
 intro j hj _
 rw[eval_X,eval_X,freeze,ite_eq_left (kept_iff.mp h j hj)]
theorem active_pd(h:active Q i):active (pderiv j Q) i:=
 kept_iff.mp ((kept_iff.mpr h).pd j |>.mono (by omega))
theorem mask_after (i j : Coord) : WeightCap (mask i) (mask i j+0) (after i j : MvPolynomial Coord E) := by
  unfold after
  split
  · rename_i h
    exact (WeightCap.var _).mono (by
      simp only [mask,ite_eq_left (show (⟨j.val+1,by omega⟩ : Coord) ≤ i from h),Nat.zero_le])
  exact WeightCap.zero
theorem small_mask(h:active Q i):
  (Implicit.motion d (after i) Q i 0).Small (mask i) 0:=
 Implicit.small _ _ _ _ _ (mask_after i) (kept_iff.mpr h) (by simp[mask]) (by simp)
theorem flow_value(h:active Q i)(d:Derivation ℤ E E)(x:Coord→E)(n:ℕ):
  eval (freeze i x) ((Implicit.motion d (after i) Q i 0).flow d n) =
  eval x ((Implicit.motion d (after i) Q i 0).flow d n):=
 kept_value (by simpa using (small_mask (d:=d) h).flow d n) x
def Aligned(d:Derivation ℤ E E)(x:Coord→E)(i:Coord):Prop:=
 ∀j:Coord, ∀h:j< i,d (x j)=x ⟨j.val+1,by omega⟩
theorem Aligned.sub(h:Aligned d x i)(hj:j≤ i):Aligned d x j:=
 fun _ h'=>h _ (h'.trans_le hj)
theorem Aligned.trimmed(h:Aligned d x i)(j:Coord)(hj:j≠i):
  eval (freeze i x) (after i j)=d (freeze i x j):=by
 unfold after
 split
 · rename_i hj'
   rw[eval_X,freeze,freeze,ite_eq_left (show(⟨j.val+1,by omega⟩:Coord)≤ i from hj'),
    ite_eq_left hj'.le,h _ hj']
 rw[map_zero,freeze,ite_eq_right (by omega),map_zero]
theorem Aligned.regular(ha:Aligned d x i)(h:active Q i)
  (hQ:eval x Q=0)(hA:eval x (pderiv i Q)≠0):
  (Implicit.motion d (after i) Q i 0).Regular d (freeze i x):=
 Implicit.regular d _ _ _ _ _ ha.trimmed
  ((kept_value (kept_iff.mpr h) _).trans hQ)
  (by rwa[kept_value (kept_iff.mpr (active_pd h))])
end Aster71
end
end
/- AsterPower71 -/
section
/-! Powers remove all rounding from the ratio of the two monomial
weights. The colon calculation is in the original coordinate ring. -/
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
omit [Finite σ] in
theorem colon_span_power(hp:P.IsPrime)(hg:g∉P)(n:ℕ):
  (P⊔Ideal.span {g^(n+1)}).colon {g}=P⊔Ideal.span {g^n}:=by
 ext f
 rw[Submodule.mem_colon_singleton,smul_eq_mul]
 constructor
 · intro h
   obtain⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp h
   obtain⟨a,rfl⟩:=Ideal.mem_span_singleton.mp hv
   have h:(f-g^n*a)*g∈P:=by
    rw[sub_mul,←he,pow_succ,mul_right_comm (g^n) g a,add_sub_cancel_right]
    exact hu
   exact Submodule.mem_sup.mpr ⟨_,(hp.mem_or_mem h).resolve_right hg,
    _,Ideal.mem_span_singleton.mpr ⟨a,rfl⟩,sub_add_cancel _ _⟩
 intro h
 obtain⟨u,hu,v,hv,rfl⟩:=Submodule.mem_sup.mp h
 obtain⟨a,rfl⟩:=Ideal.mem_span_singleton.mp hv
 rw[add_mul]
 exact Submodule.add_mem_sup (Ideal.mul_mem_right _ _ hu)
  (Ideal.mem_span_singleton.mpr ⟨a,by rw[pow_succ,mul_right_comm]⟩)
omit [Finite σ] in
theorem span_sup_power(P:Ideal (MvPolynomial σ E))(g:MvPolynomial σ E)(n:ℕ):
  P⊔Ideal.span {g^(n+1)}⊔Ideal.span {g}=P⊔Ideal.span {g}:=by
 rw[sup_assoc,sup_eq_right.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
  (Ideal.mem_span_singleton.mpr (dvd_pow_self g (by omega)))))]
theorem coeff_power(hp:P.IsPrime)(hd:dim P=d)(hg:g∉P)(n:ℕ):
  n*coeff B (P⊔Ideal.span {g}) (d-1)≤coeff B (P⊔Ideal.span {g^n}) (d-1):=by
 have he (m:ℕ):dim (P⊔Ideal.span {g^m})≤d-1:=
  (cut_drop hp (fun h=>hg (hp.mem_of_pow_mem _ h))).trans_eq (by rw[hd])
 induction n with
 | zero=>rw[Nat.cast_zero,zero_mul];exact coeff_nonneg (he _)
 | succ n ih=>
  have h:=coeff_step (B:=B) (he (n+1)) g
  rw[colon_span_power hp hg,span_sup_power] at h
  rw[Nat.cast_succ,add_mul,one_mul,add_comm]
  exact(add_le_add_right ih _).trans h
def Allowed(B:Embedding E σ τ)(g:MvPolynomial σ E)(c:ℚ):=
 ∃n l:ℕ,0<n∧B.lifts (g^n) l∧(l:ℚ)≤n*c
theorem coeff_allowed(hp:P.IsPrime)(hd:dim P=d)(hg:g∉P)
  (h:Allowed B g c):
  coeff B (P⊔Ideal.span {g}) (d-1)≤c*d*coeff B P d:=by
 obtain⟨n,l,hn,hl,h⟩:=h
 apply le_of_mul_le_mul_left _ (show 0<(n:ℚ) by positivity)
 have hk:=coeff_principal hp hd (g:=g^n) (fun h=>hg (hp.mem_of_pow_mem _ h)) hl
 rw[←mul_assoc,←mul_assoc]
 exact(coeff_power hp hd hg n).trans (hk.trans
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
   (coeff_nonneg hd.le)))
theorem RateCap.cut(h:RateCap B I T u w (d-1) b)(hb:0≤b)(hd:1<d)
  (hP:I≤P)(hp:P.IsPrime)(he:dim P=d)
  (hg:g∉P)(hl:Allowed B g c)
  (hv:∀z∈T,g∈P⊔thick (u z) (v z)):
  Cap (load P T u (fun z=>w z*v z)) d (b*c*coeff B P d):=by
 refine load_cut hv (by omega) (h.bound hb (by omega)
  (hP.trans le_sup_left) ((cut_drop hp hg).trans_eq (by rw[he])) le_rfl) ?_
 exact(mul_le_mul_of_nonneg_left (coeff_allowed hp he hg hl) hb).trans_eq (by ring)
end Aster71
end
end
/- AsterIncident71 -/
section
/-! Restriction to incident points, and a single point estimate that
does not assume any unramifiedness of the sample. -/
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
def incident(P:Ideal (MvPolynomial σ E))(T:Finset J)(u:J→σ→E):=
 T.filter fun z=>u z∈zeroLocus E P
omit [Finite σ] in
theorem mem_incident{z:J}:
  z∈incident P T u↔z∈T∧u z∈zeroLocus E P:=mem_filter
omit [Finite σ] in
theorem incident_sub:incident P T u⊆T:=filter_subset _ _
omit [Finite σ] in
theorem incident_eval{z:J}(h:z∈incident P T u)(hg:g∈P):
  eval (u z) g=0:=by
 rw[←aeval_eq_eval]
 exact(mem_incident.mp h).2 g hg
omit [Finite σ] in
theorem load_incident(P:Ideal (MvPolynomial σ E))(T:Finset J)
  (u:J→σ→E)(w:J→ℕ):
  load P (incident P T u) u w=load P T u w:=by
 funext n
 apply sum_subset incident_sub
 intro z hz h
 rw[localSize_off _ _ n (fun h'=>h (mem_incident.mpr ⟨hz,h'⟩)),mul_zero]
omit [Finite σ] in
theorem load_sub(S:Finset J)(h:S⊆T):
  ∀n,load P S u w n≤load P T u w n:=fun _=>sum_le_sum_of_subset h
theorem RateCap.sub(h:RateCap B I T u w d b){S:Finset J}(hs:S⊆T):
  RateCap B I S u w d b:=by
 intro P hi hp hd
 exact cap_mono (h P hi hp hd) (load_sub S hs) le_rfl
theorem RateCap.mono(h:RateCap B I T u w d b)(hb:b≤c):
  RateCap B I T u w d c:=by
 intro P hi hp hd
 exact cap_mono (h P hi hp hd) (fun _=>le_rfl)
  (mul_le_mul_of_nonneg_right hb (coeff_nonneg hd.le))
theorem load_upper(hd:dim P=d)(hb:(∑z∈T,w z:ℕ)≤b):
  Cap (load P T u w) d (b*coeff B P d):=by
 have h:=load_hilbert (B.pull P) T (B.image ∘ u) w
 have h':(affineHilbertPolynomial (B.pull P)).natDegree=d:=
  (B.dimension P).trans hd
 rw[B.dimension P,hd,Polynomial.leadingCoeff,h'] at h
 refine cap_mono h (fun n=> ?_) (mul_le_mul_of_nonneg_right hb (coeff_nonneg hd.le))
 rw[load,load]
 simp only[Function.comp_apply,B.local_eq,le_refl]
theorem load_unit(hd:dim P=d)(hb:(T.card:ℚ)≤b):
  Cap (load P T u (fun _=>1)) d (b*coeff B P d):=
 load_upper hd (by simpa using hb)
omit [Finite σ] in
theorem prime_map(hp:P.IsPrime):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial σ E →+* F),P=RingHom.ker φ:=by
 let _:=hp
 let R:=MvPolynomial σ E ⧸ P
 let F:=FractionRing R
 let ρ:=algebraMap R F
 refine⟨F,inferInstance,ρ.comp (Ideal.Quotient.mk P),?_⟩
 ext g
 rw[RingHom.mem_ker,RingHom.comp_apply,map_eq_zero_iff ρ (IsFractionRing.injective R F),
  Ideal.Quotient.eq_zero_iff_mem]
end Aster71
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
/- AsterRich71 -/
section
/-! Imposing simultaneous orders with respect to the local rings of a
prime. Only a single chosen affine embedding is used. -/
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
theorem interpolate_thick(N n:ℕ)
  (h:load P T u (fun _=>1) n<affineHilbertFunction (B.pull P) N):
  ∃g,g∉P∧B.lifts g N∧ ∀z∈T,g∈P⊔thick (u z) (n+1):=by
 let R:=MvPolynomial σ E
 let A:=quotientDegreeLE (B.pull P) N
 let U (z:T):=P⊔thick (u z.val) (n+1)
 have hu (z:T):P≤U z:=le_sup_left
 let F:A →ₗ[E] ((z:T)→R ⧸ U z):=
  LinearMap.pi fun z=>((Ideal.Quotient.factorₐ E (hu z)).toLinearMap.comp
   (B.factor P).toLinearMap).domRestrict A
 let _:∀z:T,Module.Finite E (R ⧸ U z):=fun z=>thick_finite P (u z.val) n
 have hn:¬ Function.Injective F:=by
  intro hF
  have hb:=LinearMap.finrank_le_finrank_of_injective hF
  rw[Module.finrank_pi_fintype] at hb
  rw[load,←sum_coe_sort] at h
  simp only[one_mul] at h
  exact h.not_ge hb
 rw[injective_iff_map_eq_zero] at hn
 push Not at hn
 obtain⟨⟨x,hx⟩,he,hne⟩:=hn
 obtain⟨p,hp,rfl⟩:=mem_quotientDegreeLE.mp hx
 refine⟨B.tile p,?_,⟨p,hp,rfl⟩,?_⟩
 · intro hm
   exact hne (Subtype.ext ((Ideal.Quotient.eq_zero_iff_mem).mpr hm))
 intro z hz
 exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun he ⟨z,hz⟩)
omit [Finite σ] in
theorem lower_eventual{Q:Ideal (MvPolynomial τ E)}(hd:dim Q=d)
  (hc:c<(affineHilbertPolynomial Q).coeff d):
  ∀ᶠ n:ℕ in atTop,c*(n:ℚ)^d<affineHilbertFunction Q n:=by
 have hl:(Polynomial.monomial d c).natDegree≤d:=Polynomial.natDegree_monomial_le c
 have hh:(Polynomial.monomial d c).coeff d<(affineHilbertPolynomial Q).coeff d:=by
  simpa using hc
 filter_upwards [cap_lower hl hd.le hh,eventually_eval_affineHilbertPolynomial Q] with n hn he
 rwa[Polynomial.eval_monomial,he] at hn
theorem rich(h:Cap (load P T u (fun _=>1)) d c)
  (hd:dim P=d){a:ℕ}(ha:0<a)(hl:0<l)
  (hc:c*(l:ℚ)^d<coeff B P d*(a:ℚ)^d):
  ∃n:ℕ,0<n∧ ∃g,g∉P∧B.lifts g (a*n) ∧
   ∀z∈T,g∈P⊔thick (u z) (l*n):=by
 have ha':0<(a:ℚ)^d:=by positivity
 have hl':0<(l:ℚ)^d:=by positivity
 obtain⟨x,hx,hx'⟩:=exists_between hc
 have hv:=h.strict ((lt_div_iff₀ hl').mpr hx)
 have hh:=lower_eventual ((B.dimension P).trans hd) ((div_lt_iff₀ ha').mpr hx')
 obtain⟨N,hN⟩:=eventually_atTop.mp hv
 obtain⟨M,hM⟩:=eventually_atTop.mp hh
 let n:=N+M+1
 have hn:0<n:=by unfold n;omega
 have h₁:=hN (l*n) ((show N≤n by unfold n;omega).trans (Nat.le_mul_of_pos_left _ hl))
 have h₂:=hM (a*n) ((show M≤n by unfold n;omega).trans (Nat.le_mul_of_pos_left _ ha))
 rw[Nat.cast_mul,mul_pow,←mul_assoc,div_mul_cancel₀ _ hl'.ne'] at h₁
 rw[Nat.cast_mul,mul_pow,←mul_assoc,div_mul_cancel₀ _ ha'.ne'] at h₂
 have h₃:load P T u (fun _=>1) (l*n)<affineHilbertFunction (B.pull P) (a*n):=
  by exact_mod_cast h₁.trans h₂
 obtain⟨g,hg,hg',hv⟩:=interpolate_thick _ _ h₃
 exact⟨n,hn,g,hg,hg',fun z hz=>(sup_le_sup_left (thick_anti _ (Nat.le_succ _)) _) (hv z hz)⟩
end Aster71
end
end
/- AsterSurface71 -/
section
/-! Passing from a uniform curve tariff to the square tariff for surfaces.
The descent parameter is integral. This avoids a limiting argument
at the price of one unit of the denominator. -/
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
theorem RateCap.uniform(h:RateCap B I T u (fun _=>1) (d-1) b)(hb:0≤b)
  (hd:1<d)(hP:I≤P)(hp:P.IsPrime)(he:dim P=d)
  (hg:g∉P){a:ℚ}(ha:Allowed B g a)
  (hv:∀z∈T,g∈P⊔thick (u z) l)(hl:0<l)
  (hc:b*a≤l*c):
  Cap (load P T u (fun _=>1)) d (c*coeff B P d):=by
 have H:=h.cut hb hd hP hp he hg ha (v:=fun _=>l) hv
 have hw:(fun _:J=>1*l)=fun _=>l*1:=by simp
 rw[hw,load_scale (w:=fun _=>1)] at H
 refine cap_cancel H hl ?_
 rw[←mul_assoc]
 exact mul_le_mul_of_nonneg_right hc (coeff_nonneg he.le)
omit [Finite σ] [Finite τ] in
theorem lift_allowed{n:ℕ}(h:B.lifts g n):Allowed B g n:=
 ⟨1,n,by decide,by simpa using h,by simp⟩
theorem reduce_step{a m:ℕ}(ha:a< m)(hl:0<l):
  ((a:ℚ)/l*((m+1:ℚ)/l))*l^2<(m:ℚ)^2:=by
 have hx:(a:ℚ)+1≤(m:ℚ):=by exact_mod_cast ha
 have h:=mul_le_mul_of_nonneg_right hx (show 0≤(m:ℚ)+1 by positivity)
 have h':(a:ℚ)*(m+1)<(m:ℚ)^2:=by linarith only [h]
 convert h' using 1
 field_simp
theorem RateCap.reduce{a m:ℕ}
  (h:RateCap B I T u (fun _=>1) 1 ((a:ℚ)/l))
  (hP:I≤P)(hp:P.IsPrime)(hd:dim P=2)
  (ha:a< m)(hl:0<l)
  (hcap:Cap (load P T u (fun _=>1)) 2
   ((a:ℚ)/l*((m+1:ℚ)/l)*coeff B P 2)):
  Cap (load P T u (fun _=>1)) 2 ((a:ℚ)/l*((m:ℚ)/l)*coeff B P 2):=by
 have hc:=mul_lt_mul_of_pos_left (reduce_step ha hl) (coeff_pos (B:=B) hp.ne_top hd)
 rw[←mul_assoc,mul_comm (coeff B P 2)] at hc
 obtain⟨n,hn,g,hg,hg',hv⟩:=rich hcap hd (Nat.zero_lt_of_lt ha) hl hc
 refine h.uniform (d:=2) (by positivity) (by decide) hP hp hd hg (lift_allowed hg') hv
  (by positivity) ?_
 rw[Nat.cast_mul,Nat.cast_mul]
 exact le_of_eq (by field_simp)
theorem RateCap.surface{a:ℕ}(h:RateCap B I T u (fun _=>1) 1 ((a:ℚ)/l))
  (ha:0<a)(hl:0<l):
  RateCap B I T u (fun _=>1) 2 ((a:ℚ)/l*((a+1:ℚ)/l)):=by
 intro P hP hp hd
 let H (m:ℕ):=Cap (load P T u (fun _=>1)) 2
  ((a:ℚ)/l*((m:ℚ)/l)*coeff B P 2)
 have hex:∃m,a< m∧H m:=by
  obtain⟨n,hn⟩:=exists_nat_gt ((T.card:ℚ)*l/((a:ℚ)/l))
  refine⟨n+a+1,by omega,load_unit hd ?_⟩
  rw[div_lt_iff₀ (by positivity),mul_comm (n:ℚ)] at hn
  rw[←mul_div_assoc,le_div_iff₀ (by positivity)]
  exact hn.le.trans (mul_le_mul_of_nonneg_left
   (Nat.cast_le.mpr (by omega)) (by positivity))
 obtain⟨m,hm,hm'⟩:=hex
 have aux (n:ℕ) (hn:a<n) (hn':H n):H (a+1):=by
  induction n using Nat.strong_induction_on with
  | ind n ih=>
   by_cases he:n=a+1
   · rwa[←he]
   cases n with
   | zero=>omega
   | succ n=>
    have hc:H n:=h.reduce hP hp hd (by omega) hl (by simpa[H] using hn')
    exact ih n (by omega) (by omega) hc
 simpa[H] using aux m hm hm'
end Aster71
end
end
/- AsterSampled71 -/
section
/-! The curve price at arbitrary primes, including primes with at most one
sample. Values in the ground field are automatically accounted for. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable{E σ τ J:Type} [Field E][Fintype σ]
 {P I:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{w v:J→ℕ}
 {d l:ℕ}{c b:ℚ}
open Koala73.Protocol
variable{f:Family}{basis:f.Basis}{ι:K →+* E}{X₀:E}
 {D:MvPolynomial σ E}{G:ℕ→MvPolynomial σ E}{n:ℕ}{r:Rate}
 {U S:Finset K}{j:K→σ→E}{B:Box σ}
omit [Fintype σ] in
theorem OnCurve.sub(h:OnCurve f ι X₀ j U B l n D G)(hs:S⊆U):
  OnCurve f ι X₀ j S B l n D G:=
 ⟨h.scale,h.fresh,Subset.trans hs h.inside,h.inj.mono hs,
  fun z hz=>h.unit z (hs hz),fun z hz=>h.motion z (hs hz),h.first,h.second⟩
attribute [-instance] Fintype.decidablePiFintype in
theorem OnCurve.onPrime (h : OnCurve f ι X₀ j U B l n D G)
    (hr : r.Valid basis.d) (hn : 2*r.beta ≤ n) (hl : l ≤ r.c)
    (hv : Set.InjOn (fun z => eval (j z) (G 0)) (U : Set K))
    (hp : P.IsPrime) (hd : dim P = 1) (hs : ∀ z ∈ U, j z ∈ zeroLocus E P) :
    Cap (load P U j (fun _ => 1)) 1 (((r.c:ℚ)/l)*coeff (B.chart E) P 1) := by
  by_cases hu : U.card ≤ 1
  · refine load_unit hd ?_
    rw [le_div_iff₀ (Nat.cast_pos.mpr h.scale)]
    exact_mod_cast (Nat.mul_le_mul_right l hu).trans (by simpa using hl)
  obtain ⟨z,hz,z',hz',hne⟩ := Finset.one_lt_card.mp (lt_of_not_ge hu)
  obtain ⟨F,inst,φ,rfl⟩ := prime_map hp
  let ρ : E →+* F := φ.comp MvPolynomial.C
  have he {p : MvPolynomial σ E} (a : K) (ha : a ∈ U) (h₀ : φ p = 0) :
      eval (j a) p = 0 := by
    rw [←aeval_eq_eval]
    exact hs a ha p h₀
  have hD : φ D ≠ 0 := fun h₀ => h.unit z hz (he z hz h₀)
  have hm (c : E) : φ (G 0) ≠ ρ c := by
    intro h₀
    have h₁ : φ (G 0 - MvPolynomial.C c) = 0 := by rw [map_sub];exact sub_eq_zero.mpr h₀
    have h₂ (a : K) (ha : a ∈ U) : eval (j a) (G 0) = c := by
      have h₃ := he a ha h₁
      rwa [eval_sub,eval_C,sub_eq_zero] at h₃
    exact hne (hv hz hz' ((h₂ z hz).trans (h₂ z' hz').symm))
  have hh := h.cap hr hn (ρ:=ρ) (fun _ => rfl) hD hm hd
  have hq : leading B (RingHom.ker φ) = coeff (B.chart E) (RingHom.ker φ) 1 := by
    rw [leading,Polynomial.leadingCoeff,coeff]
    exact congrArg _ (((B.chart E).dimension _).trans hd)
  rw [load_one h.inj,div_mul_eq_mul_div,←hq]
  exact hh
theorem OnCurve.all (h : OnCurve f ι X₀ j U B l n D G)
    (hr : r.Valid basis.d) (hn : 2*r.beta ≤ n) (hl : l ≤ r.c)
    (hv : Set.InjOn (fun z => eval (j z) (G 0)) (U : Set K)) :
    RateCap (B.chart E) I U j (fun _ => 1) 1 ((r.c:ℚ)/l) := by
  intro P _ hp hd
  rw [←load_incident]
  exact (h.sub incident_sub).onPrime hr hn hl (hv.mono incident_sub) hp hd
    (fun _ hz => (mem_incident.mp hz).2)
end Aster71
end
end
/- AsterDiscard71 -/
section
/-! Discarding the samples on a proper closed subset. -/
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
theorem points_bound(hu:Set.InjOn u (T:Set J))(hd:dim P=0):
  Cap (load P T u (fun _=>1)) 0 (coeff B P 0):=by
 refine⟨Polynomial.C (coeff B P 0),by simp,by simp,?_⟩
 filter_upwards with n
 rw[Polynomial.eval_C,load_one hu]
 have h:=volume_dim_zero (B.pull P) ((B.dimension P).trans hd)
  ((T.image u).image B.image) n
 rw[B.volume_eq] at h
 exact h
theorem curve_cut(hu:Set.InjOn u (T:Set J))(hp:P.IsPrime)
  (hd:dim P=1)(hg:g∉P)(hc:Allowed B g c)
  (hv:∀z∈T,g∈P⊔thick (u z) (v z)):
  Cap (load P T u v) 1 (c*coeff B P 1):=by
 have h₁:=cut_drop hp hg
 rw[hd] at h₁
 have h₂:=points_bound (B:=B) hu (Nat.eq_zero_of_le_zero h₁)
 have h₃:=coeff_allowed hp hd hg hc
 have h₄:coeff B (P⊔Ideal.span {g}) (1-1)≤(1:ℕ)*(c*coeff B P 1):=by
  simpa using h₃
 simpa using load_cut hv (d:=1) (by decide) h₂ h₄
omit [Finite σ] in
theorem split_load{J:Type}(p:J→ Prop)[DecidablePred p]{T:Finset J}
  {u:J→σ→E}{w:J→ℕ}{a:ℚ}
  (ha:Cap (load P (T.filter p) u w) d a)
  (hb:Cap (load P (T.filter (fun z=> ¬p z)) u w) d b)
  (hc:a+b≤c):Cap (load P T u w) d c:=by
 exact Cap.plus (fun n=>(sum_filter_add_sum_filter_not T p
  (fun z=>w z*localSize P (u z) n)).ge) ha hb hc
omit [Finite σ] in
theorem vanish_filter(g:MvPolynomial σ E)(P:Ideal (MvPolynomial σ E))
  (T:Finset J)(u:J→σ→E):
  ∀z∈T.filter (fun z=>eval (u z) g=0),g∈P⊔thick (u z) 1:=by
 intro z hz
 apply Ideal.mem_sup_right
 rw[thick_one,aeval_eq_eval]
 exact(mem_filter.mp hz).2
theorem discard_one(hu:Set.InjOn u (T:Set J))(hp:P.IsPrime)
  (hd:dim P=1)(hg:g∉P)(hc:Allowed B g c)
  (h:Cap (load P (T.filter (fun z=>eval (u z) g≠0)) u (fun _=>1))
   1 (b*coeff B P 1)):
  Cap (load P T u (fun _=>1)) 1 ((b+c)*coeff B P 1):=
 split_load (fun z=>eval (u z) g=0)
  (curve_cut (hu.mono (filter_subset _ _)) hp hd hg hc (vanish_filter g P T u)) h
  (by exact le_of_eq (by ring))
theorem RateCap.discard(h:RateCap B I T u (fun _=>1) (d-1) b)(hb:0≤b)
  (hd:1<d)(hP:I≤P)(hp:P.IsPrime)(he:dim P=d)
  (hg:g∉P)(hc:Allowed B g c){a:ℚ}
  (ha:Cap (load P (T.filter (fun z=>eval (u z) g≠0)) u (fun _=>1))
   d (a*coeff B P d)):
  Cap (load P T u (fun _=>1)) d ((a+b*c)*coeff B P d):=
 split_load (fun z=>eval (u z) g=0)
  ((h.sub (filter_subset _ _)).uniform hb hd hP hp he hg hc (vanish_filter g P T u)
   (by decide) (c:=b*c) (by simp)) ha (by exact le_of_eq (by ring))
end Aster71
end
end
/- AsterValue71 -/
section
/-! A law involving only the value coordinate bounds the number of
distinct samples by its ordinary degree. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable{E σ:Type} [Field E]{w:σ→ℕ}{n t c:ℕ}
 {Q:MvPolynomial σ E}{x:σ→E}{i:σ}
def diagonal:MvPolynomial σ E →ₐ[E] Polynomial E:=
 aeval fun _=>Polynomial.X
theorem diagonal_degree(Q:MvPolynomial σ E):(diagonal Q).natDegree≤Q.totalDegree:=by
 conv_lhs=>rw[as_sum Q,map_sum]
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro a ha
 rw[diagonal,aeval_monomial,Finsupp.prod,Finset.prod_pow_eq_pow_sum,Polynomial.algebraMap_eq]
 refine(Polynomial.natDegree_C_mul_le ..).trans ?_
 rw[Polynomial.natDegree_X_pow]
 exact le_totalDegree ha
theorem diagonal_only(h:∀j∈Q.vars,j=i):
  Polynomial.aeval (R:=E) (MvPolynomial.X (R:=E) i) (diagonal Q)=Q:=by
 let φ:=(Polynomial.aeval (R:=E) (MvPolynomial.X (R:=E) i)).comp
  (diagonal:MvPolynomial σ E →ₐ[E] Polynomial E)
 change φ.toRingHom Q=(RingHom.id _ ) Q
 apply hom_congr_vars _ _ rfl
 · ext c
   simp[φ,diagonal]
 intro j hj _
 simp[φ,diagonal,h j hj]
theorem diagonal_zero(h:∀j∈Q.vars,j=i)(hx:eval x Q=0):
  Polynomial.eval (x i) (diagonal Q)=0:=by
 let φ:=(aeval (R:=E) x).comp (Polynomial.aeval (R:=E) (MvPolynomial.X (R:=E) i))
 have hh:φ=Polynomial.aeval (x i):=by
  ext
  simp[φ]
 rw[←Polynomial.coe_aeval_eq_eval,←hh]
 rw[show φ (diagonal Q)=aeval x (Polynomial.aeval (R:=E) (MvPolynomial.X (R:=E) i) (diagonal Q)) from rfl,
  diagonal_only h,aeval_eq_eval,hx]
theorem value_bound {J : Type} {T : Finset J} {u : J → σ → E}
    (h : ∀ j ∈ Q.vars, j = i) (hQ : Q ≠ 0)
    (hi : Set.InjOn (fun z => u z i) (T : Set J))
    (hx : ∀ z ∈ T, eval (u z) Q = 0) : T.card ≤ Q.totalDegree := by
  have hD : diagonal Q ≠ 0 := by
    intro he
    exact hQ ((diagonal_only h).symm.trans (by rw [he,map_zero]))
  rw [←card_image_of_injOn hi]
  refine (Polynomial.card_le_degree_of_subset_roots (p:=diagonal Q) ?_).trans (diagonal_degree Q)
  intro a ha
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
  exact (Polynomial.mem_roots hD).mpr (diagonal_zero h (hx z hz))
end Aster71
end
end
/- AsterJets71 -/
section
/-! A family of jets and compatible affine weights. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
structure JetData(f:Family) (ι:K →+* E) (u:E) (d:Derivation ℤ E E)
  (j:K→ Coord→E)(T:Finset K)(i:Coord)(n:ℕ):Prop where
 constant:∀c,d (ι c)=0
 unit:d u=1
 char:∀m,m+1<n→(m+1:E)≠0
 fresh:∀a,nodeAt ι u a≠0
 inside:T⊆f.labels
 values:Set.InjOn (fun z=>j z 0) (T:Set K)
 init:∀z∈T,j z 0=(translate ι u (f.g z)).coeff 0
 aligned:∀z∈T,Aligned d (j z) i
theorem JetData.inj(h:JetData f ι u d j T i n):Set.InjOn j (T:Set K):=
 fun _ hz _ hy h'=>h.values hz hy (congrFun h' 0)
theorem JetData.sub{a:Coord}(h:JetData f ι u d j T i n)
  (hs:S⊆T)(ha:a≤ i):JetData f ι u d j S a n:=
 ⟨h.constant,h.unit,h.char,h.fresh,Subset.trans hs h.inside,h.values.mono hs,
  fun z hz=>h.init z (hs hz),fun z hz=>(h.aligned z (hs hz)).sub ha⟩
structure Speeds(B:Box Coord) (l s v:ℕ):Prop where
 first:B.S=fun _=>1
 second:B.T=Fin.val
 pos:0<l
 ordinary:0<s
 index:0<v
 horizontal:l*s≤B.a
 vertical:l*v≤B.b
theorem after_one(i j:Coord):
  WeightCap (fun _=>1) (1+0) (after i j:MvPolynomial Coord E):=by
 unfold after
 split
 · exact WeightCap.var _
 exact WeightCap.zero
theorem after_index(i j:Coord):
  WeightCap Fin.val (j.val+1) (after i j:MvPolynomial Coord E):=by
 unfold after
 split
 · exact WeightCap.var _
 exact WeightCap.zero
structure Law(Q:MvPolynomial Coord E) (i:Coord) (b w:ℕ):Prop where
 ordinary:Q.totalDegree≤b
 index:WeightCap Fin.val w Q
 upper:active Q i
theorem Law.first(h:Law Q i b w)(hs:0<s)(hb:2*(b-1)≤ s):
  (Implicit.motion d (after i) Q i 0).Small (fun _=>1) s:=
 Implicit.small _ _ _ _ _ (after_one i) (WeightCap.of_total h.ordinary) hs hb
theorem Law.second(h:Law Q i b w)(hw:2*(w-i.val)+1≤v):
  (Implicit.motion d (after i) Q i 0).Small Fin.val v:=
 Implicit.small _ _ _ _ _ (after_index i) h.index (Nat.zero_le _) hw
theorem Law.allowed(h:Law Q i b w)(hc:Speeds B l s v)(hb:2*(b-1)≤ s)
  (hw:2*(w-i.val)+1≤v):
  Allowed (B.chart E) (pderiv i Q) (1/(l:ℚ)):=by
 have hl:=hc.pos
 refine⟨l,1,hl,B.power (a:=s) (b:=v) ?_ ?_ hc.horizontal hc.vertical,?_⟩
 · rw[hc.first,one_mul]
   exact((WeightCap.of_total h.ordinary).pd i).mono (by omega)
 · rw[hc.second,one_mul]
   exact(h.index.pd i).mono (by omega)
 rw[Nat.cast_one,mul_one_div,div_self (by positivity)]
theorem JetData.onCurve(h:JetData f ι u d j T i n)
  (hQ:Law Q i b w)(hc:Speeds B l s v)(hb:2*(b-1)≤ s)
  (hw:2*(w-i.val)+1≤v)(hv:∀z∈T,eval (j z) Q=0)
  (ha:∀z∈T,eval (j z) (pderiv i Q)≠0):
  let m:=Implicit.motion d (after i) Q i 0
  OnCurve f ι u j T B l n m.D (m.flow d):=by
 intro m
 have hs:m.Small B.S s:=hc.first.symm ▸ hQ.first hc.ordinary hb
 have ht:m.Small B.T v:=hc.second.symm ▸ hQ.second hw
 refine⟨hc.pos,h.fresh,h.inside,h.inj,fun z hz=> ?_,?_,
  ⟨s,hc.horizontal,hs.denom,fun _ _=>hs.flow _ _⟩,
  ⟨v,hc.vertical,ht.denom,fun _ _=>ht.flow _ _⟩⟩
 · simpa only[m,Implicit.motion,eval_mul] using mul_ne_zero (ha z hz) (ha z hz)
 intro z hz a hₐ
 have hr:=(h.aligned z hz).regular hQ.upper (hv z hz) (ha z hz)
 have he:freeze i (j z) 0=(translate ι u (f.g z)).coeff 0:=by
  simpa[freeze] using h.init z hz
 have hh:=hr.run (fun t=>(translate ι u (f.g z)).coeff t) he
  (translated_derivative h.constant h.unit (f.g z)) h.char a hₐ
 rw[flow_value hQ.upper,kept_value (small_mask (d:=d) hQ.upper).denom] at hh
 exact hh
end Aster71
end
end
/- AsterDescend71 -/
section
/-! Any prime over a scalar equation admits a first nonzero partial.
One can descend past the last jet without changing the two speed caps. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
theorem total_of_cap{σ:Type}{H:MvPolynomial σ E}
  (h:WeightCap (fun _=>1) b H):H.totalDegree≤b:=by
 apply Finset.sup_le
 intro a ha
 change Finsupp.degree a≤_
 rw[Finsupp.degree_eq_weight_one]
 exact h a ha
theorem ordinary_partial(Q:MvPolynomial Coord E)(i:Coord):
  (pderiv i Q).totalDegree≤Q.totalDegree-1:=
 total_of_cap ((WeightCap.of_total le_rfl).pd i)
theorem has_variable(hP:P≠ ⊤)(h:Q∈P)(hne:Q≠0):Q.vars.Nonempty:=by
 by_contra hn
 have he:=vars_eq_empty_iff_eq_C.mp (not_nonempty_iff_eq_empty.mp hn)
 have h₀:Q.coeff 0≠0:=fun h=>hne (he.trans (by rw[h,map_zero]))
 apply hP
 rw[Ideal.eq_top_iff_one]
 rw[he] at h
 have h':=Ideal.mul_mem_left P (C (Q.coeff 0)⁻¹) h
 rwa[←map_mul,inv_mul_cancel₀ h₀,map_one] at h'
theorem Law.descend[CharP E p](h:Law Q i b w)(hi:i∈Q.vars)
  (hp:b<p)(hP:P≠ ⊤)(hq:Q∈P):
  ∃F k a,Law F k b a∧k≤ i∧a-k.val≤w-i.val∧F∈P∧pderiv k F∉P:=by
 induction b using Nat.strong_induction_on generalizing Q i w with
 | ind b ih=>
  by_cases hd:pderiv i Q∈P
  · have hz:=active_partial (h.ordinary.trans_lt hp) hi
    have hv:=has_variable hP hd hz
    let k:=(pderiv i Q).vars.max' hv
    have hk:k∈(pderiv i Q).vars:=max'_mem _ _
    have hl:Law (pderiv i Q) k (b-1) (w-i.val):=
     ⟨total_of_cap ((WeightCap.of_total h.ordinary).pd i),h.index.pd i,
      fun _ ha=>le_max' _ _ ha⟩
    have hb:0<b:=by
     have hi':Q.degreeOf i≠0:=mem_vars_iff_degreeOf_ne_zero.mp hi
     exact(Nat.pos_of_ne_zero hi').trans_le ((degreeOf_le_totalDegree Q _).trans h.ordinary)
    obtain⟨F,m,t,hf,hm,ht,h₁,h₂⟩:=ih (b-1) (by omega) hl hk (by omega) hd
    exact⟨F,m,t,⟨hf.ordinary.trans (by omega),hf.index,hf.upper⟩,
     hm.trans (active_pd h.upper _ hk),ht.trans (Nat.sub_le _ _),h₁,h₂⟩
  exact⟨Q,i,w,h,le_rfl,le_rfl,hq,hd⟩
end Aster71
end
end
/- AsterScalar71 -/
section
/-! Unconditional affine curve and surface tariffs on a scalar equation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n b s v l w p:ℕ}{Q:MvPolynomial Coord E}{x:Coord→E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T S:Finset K}{B:Box Coord}{r:Rate}{basis:f.Basis}
 {P:Ideal (MvPolynomial Coord E)}
theorem JetData.onPrime(h:JetData f ι u d j T i n)
  (hQ:Law Q i b w)(hc:Speeds B l s v)(hb:2*(b-1)≤ s)
  (hw:2*(w-i.val)+1≤v)(hr:r.Valid basis.d)(hn:2*r.beta≤n)(hl:l≤r.c)
  (hp:P.IsPrime)(hd:dim P=1)
  (hs:∀z∈T,j z∈zeroLocus E P)(hq:Q∈P)(ha:pderiv i Q∉P):
  Cap (load P T j (fun _=>1)) 1 (((r.c+1:ℚ)/l)*coeff (B.chart E) P 1):=by
 rw[add_div]
 apply discard_one h.inj hp hd ha (hQ.allowed hc hb hw)
 let S:=T.filter fun z=>eval (j z) (pderiv i Q)≠0
 have hs':S⊆T:=filter_subset _ _
 have H:=h.sub hs' (le_refl i)
 have hv (z:K) (hz:z∈S):eval (j z) Q=0:=by
  rw[←aeval_eq_eval]
  exact hs _ (hs' hz) Q hq
 have hon:=H.onCurve hQ hc hb hw hv (fun z hz=>(mem_filter.mp hz).2)
 refine hon.onPrime hr hn hl ?_ hp hd (fun z hz=>hs z (hs' hz))
 simpa only[Motion.flow,eval_X,Implicit.motion] using H.values
theorem JetData.curve[CharP E p](h:JetData f ι u d j T i n)
  (hQ:Law Q i b w)(hi:i∈Q.vars)(hchar:b<p)
  (hc:Speeds B l s v)(hb:2*(b-1)≤ s)(hw:2*(w-i.val)+1≤v)
  (hr:r.Valid basis.d)(hn:2*r.beta≤n)(hl:l≤r.c):
  RateCap (B.chart E) (Ideal.span {Q}) T j (fun _=>1) 1 ((r.c+1:ℚ)/l):=by
 intro P hP hp hd
 obtain⟨F,k,a,H,hk,ha,h₁,h₂⟩:=hQ.descend hi hchar hp.ne_top
  (hP (Ideal.mem_span_singleton_self Q))
 rw[←load_incident]
 exact(h.sub incident_sub hk).onPrime H hc hb (by clear * - hw ha; omega) hr hn hl hp hd
  (fun _ hz=>(mem_incident.mp hz).2) h₁ h₂
theorem JetData.surface[CharP E p](h:JetData f ι u d j T i n)
  (hQ:Law Q i b w)(hi:i∈Q.vars)(hchar:b<p)
  (hc:Speeds B l s v)(hb:2*(b-1)≤ s)(hw:2*(w-i.val)+1≤v)
  (hr:r.Valid basis.d)(hn:2*r.beta≤n)(hl:l≤r.c):
  RateCap (B.chart E) (Ideal.span {Q}) T j (fun _=>1) 2 (((117717:ℚ)/l)^2):=by
 have h₁:RateCap (B.chart E) (Ideal.span {Q}) T j (fun _=>1) 1 (↑(r.c+1:ℕ)/(l:ℚ)):=
  by simpa using h.curve hQ hi hchar hc hb hw hr hn hl
 refine(h₁.surface (by omega) hc.pos).mono ?_
 have h₂:=hr.bounds
 have h₃:(r.c:ℚ)+1≤117717:=by exact_mod_cast h₂.2.2.2.2.1
 rw[Nat.cast_add,Nat.cast_one,pow_two,div_mul_div_comm,div_mul_div_comm]
 apply div_le_div_of_nonneg_right _ (by positivity)
 have h₄:(r.c:ℚ)+2≤117717:=by
  exact_mod_cast hr.tight
 exact mul_le_mul h₃ (by linarith only [h₄]) (by positivity) (by positivity)
end Aster71
end
end
/- AsterStill71 -/
section
/-! Vanishing to high order for a derivation at a prime. A transverse
element must lower the order by exactly one below the characteristic. -/
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable{R:Type} [CommRing R]{P:Ideal R}{D:Derivation ℤ R R}
 {f g:R}{m n:ℕ}
def Still(D:Derivation ℤ R R)(P:Ideal R)(n:ℕ)(f:R):=
 ∀i<n,D^[i] f∈P
def Tangent(D:Derivation ℤ R R)(P:Ideal R):= ∀f∈P,D f∈P
theorem Tangent.still(h:Tangent D P)(hf:f∈P)(n:ℕ):Still D P n f:=by
 intro i hi
 clear hi
 induction i with
 | zero=>exact hf
 | succ i ih=>
  rw[Function.iterate_succ_apply']
  exact h _ ih
theorem iter_add(D:Derivation ℤ R R)(n:ℕ)(f g:R):
  D^[n] (f+g)=D^[n] f+D^[n] g:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw[Function.iterate_succ_apply',ih,map_add,
   Function.iterate_succ_apply',Function.iterate_succ_apply']
theorem iter_product(D:Derivation ℤ R R)(n:ℕ)(f g:R):
  D^[n+1] (f*g)=D^[n] (D f*g)+D^[n] (f*D g):=by
 rw[Function.iterate_succ_apply,Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_comm,mul_comm g,
  iter_add]
namespace Still
theorem mono(h:Still D P n f)(hm:m≤n):Still D P m f:=
 fun i hi=>h i (hi.trans_le hm)
theorem now(h:Still D P (n+1) f):f∈P:=h 0 (by omega)
theorem step(h:Still D P (n+1) f):Still D P n (D f):=
 fun i hi=>h (i+1) (by omega)
theorem mul(h:Still D P n f)(g:R):Still D P n (f*g):=by
 induction n generalizing f g with
 | zero=>intro _ hi;omega
 | succ n ih=>
  rintro (_|i) hi
  · exact Ideal.mul_mem_right _ _ h.now
  rw[iter_product]
  exact P.add_mem (ih h.step _ i (by omega)) (ih (h.mono (Nat.le_succ _)) _ i (by omega))
theorem leading(h:Still D P n f)(g:R):
  D^[n] (f*g)-D^[n] f*g∈P:=by
 induction n generalizing f with
 | zero=>simp
 | succ n ih=>
  rw[iter_product,Function.iterate_succ_apply,add_sub_right_comm]
  exact P.add_mem (ih h.step) (h.mul (D g) n (Nat.lt_succ_self _))
theorem next(h:Still D P n f)(g:R):
  D^[n+1] (f*g)-D^[n+1] f*g-(n+1:R)*D^[n] f*D g∈P:=by
 induction n generalizing f with
 | zero=>
  rw[iter_product]
  simp
 | succ n ih=>
  have h₁:=ih h.step
  have h₂:=h.leading (D g)
  convert P.add_mem h₁ h₂ using 1
  rw[iter_product,Function.iterate_succ_apply (n:=n+1),
   Function.iterate_succ_apply (n:=n) D f,Nat.cast_add_one]
  ring
def ideal(D:Derivation ℤ R R)(P:Ideal R)(n:ℕ):Ideal R where
 carrier:={f | Still D P n f}
 zero_mem':=by
  intro i hi
  clear hi
  have he:D^[i] 0=0:=by
   induction i with
   | zero=>rfl
   | succ i ih=>rw[Function.iterate_succ_apply',ih,map_zero]
  rw[he]
  exact P.zero_mem
 add_mem':=by
  intro f g hf hg i hi
  rw[iter_add]
  exact P.add_mem (hf i hi) (hg i hi)
 smul_mem':=by
  intro r f hf
  rw[smul_eq_mul,mul_comm]
  exact Still.mul hf r
theorem mem_ideal:f∈ideal D P n↔Still D P n f:=Iff.rfl
theorem cancel(hp:P.IsPrime)(hg:g∈P)(ht:D g∉P)
  (hc:∀i:ℕ,i<n→(i+1:R)∉P)(h:Still D P (n+1) (f*g)):
  Still D P n f:=by
 intro i hi
 induction i using Nat.strong_induction_on with
 | ind i ih=>
  have hh:Still D P i f:=fun j hj=>ih j hj (hj.trans hi)
  have h₁:=P.sub_mem (h (i+1) (by omega)) (Ideal.mul_mem_left P (D^[i+1] f) hg)
  have h₂:=P.sub_mem h₁ (hh.next g)
  rw[sub_sub_cancel] at h₂
  exact(hp.mem_or_mem ((hp.mem_or_mem h₂).resolve_right ht)).resolve_left (hc i hi)
end Still
end Aster71
end
end
/- AsterTransverse71 -/
section
/-! A non-tangent derivation compresses repeated vanishing into a degree
comparison. Iterating ideal quotients by one transverse element avoids
smoothness or local uniformizer hypotheses. -/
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
variable{D:Derivation ℤ (MvPolynomial σ E) (MvPolynomial σ E)}
 {n p:ℕ}
theorem coeff_mono(hi:I≤P)(hd:dim I≤d):
  coeff B P d≤coeff B I d:=by
 have h:B.pull I≤B.pull P:=Ideal.comap_mono hi
 have h₁:=(B.dimension I).trans_le hd
 exact Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le
  ((natDegree_affineHilbertPolynomial_le_of_le h).trans h₁) h₁
   (eventually_eval_affineHilbertPolynomial_le_of_le h)
theorem Still.coefficient(hp:P.IsPrime)(hg:g∈P)(ht:D g∉P)
  (hc:∀i:ℕ,i<n→(i+1:MvPolynomial σ E)∉P)
  (hd:dim I≤d)(h:I≤Still.ideal D P n):
  n*coeff B P d≤coeff B I d:=by
 induction n generalizing I with
 | zero=>
  rw[Nat.cast_zero,zero_mul]
  exact coeff_nonneg hd
 | succ n ih=>
  have h₁:I⊔Ideal.span {g}≤P:=
   sup_le (fun f hf=>Still.now (mem_ideal.mp (h hf))) ((Ideal.span_singleton_le_iff_mem _).mpr hg)
  have h₂:I.colon {g}≤Still.ideal D P n:=by
   intro f hf
   have hfg:=Submodule.mem_colon_singleton.mp hf
   rw[smul_eq_mul] at hfg
   exact Still.cancel hp hg ht (fun i hi=>hc i (by omega)) (mem_ideal.mp (h hfg))
  have h₃:=ih (fun i hi=>hc i (by omega))
   ((natDegree_affineHilbertPolynomial_le_of_le (I:=I) (show I≤I.colon {g} from Ideal.le_colon)).trans hd) h₂
  have h₄:=coeff_mono (B:=B) h₁ ((natDegree_affineHilbertPolynomial_le_of_le le_sup_left).trans hd)
  rw[Nat.cast_succ,add_mul,one_mul,add_comm]
  exact(add_le_add h₄ h₃).trans (coeff_step hd g)
omit [Finite σ] in
theorem excludes_cast[CharP E p](hp:P.IsPrime)(hn:n<p):
  ∀i:ℕ,i<n→(i+1:MvPolynomial σ E)∉P:=by
 intro i hi ht
 have hc:(↑(i+1:ℕ):E)≠0:=
  fun h=>Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((CharP.cast_eq_zero_iff E p _).mp h)
 have he:=Ideal.mul_mem_left P (C ((↑(i+1:ℕ):E)⁻¹)) ht
 rw[←Nat.cast_add_one,←map_natCast (MvPolynomial.C (σ:=σ) (R:=E)),←map_mul,
  inv_mul_cancel₀ hc,map_one] at he
 exact hp.ne_top ((Ideal.eq_top_iff_one _).mpr he)
theorem Tangent.of_budget[CharP E p](hp:P.IsPrime)
  (hn:n<p)(hd:dim I≤d)(h:I≤Still.ideal D P n)
  (hc:coeff B I d<n*coeff B P d):Tangent D P:=by
 intro g hg
 by_contra ht
 exact hc.not_ge (Still.coefficient hp hg ht (excludes_cast hp hn) hd h)
end Aster71
end
end
/- AsterVary71 -/
section
/-! Projection to the first three coordinates. Adjoining one free
coordinate defines a cylinder, with an explicit interpolation proof
for its Hilbert bound in the next file. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Projection
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable{E F:Type} [Field E][Field F]{n:ℕ}
 {P:Ideal (MvPolynomial (Fin 4) E)}{H:MvPolynomial (Fin 4) E}
 {φ:MvPolynomial (Fin 4) E →+* F}
def lower(E:Type)[Field E]:MvPolynomial (Fin 3) E →ₐ[E] MvPolynomial (Fin 4) E:=
 rename Fin.castSucc
def base(P:Ideal (MvPolynomial (Fin 4) E)):=P.comap (lower E)
def sectionAt(c:E):MvPolynomial (Fin 4) E →ₐ[E] MvPolynomial (Fin 3) E:=
 aeval ![MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2,C c]
theorem section_degree(c:E)(H:MvPolynomial (Fin 4) E):
  (sectionAt c H).totalDegree≤H.totalDegree:=by
 apply mapped_price _ (WeightCap.of_total le_rfl)
 intro i
 fin_cases i<;>simp
variable(φ)
def line(i:Fin 4):Polynomial F:=
 if i=3 then Polynomial.X else Polynomial.C (φ (MvPolynomial.X i))
def vary:MvPolynomial (Fin 4) E →+* Polynomial F:=
 eval₂Hom (Polynomial.C.comp (φ.comp MvPolynomial.C)) (line φ)
theorem vary_C(c:E):vary φ (C c)=Polynomial.C (φ (C c)):=eval₂Hom_C ..
theorem vary_X(i:Fin 4):vary φ (MvPolynomial.X i)=line φ i:=
 eval₂Hom_X' ..
theorem vary_degree(H:MvPolynomial (Fin 4) E):
  (vary φ H).natDegree≤H.totalDegree:=by
 conv_lhs=>rw[as_sum H,map_sum]
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro a ha
 rw[vary,eval₂Hom_monomial,RingHom.comp_apply,Finsupp.prod]
 refine(Polynomial.natDegree_C_mul_le ..).trans
  ((Polynomial.natDegree_prod_le _ _).trans (le_trans ?_ (le_totalDegree ha)))
 change _≤ ∑j∈a.support,a j
 refine sum_le_sum fun j _=> ?_
 have hj:(line φ j).natDegree≤1:=by unfold line;split<;>simp
 simpa using Polynomial.natDegree_pow_le_of_le (a j) hj
theorem recover(H:MvPolynomial (Fin 4) E):
  Polynomial.eval (φ (MvPolynomial.X 3)) (vary φ H)=φ H:=by
 induction H using MvPolynomial.induction_on with
 | C r=>rw[vary_C,Polynomial.eval_C]
 | add p q hp hq=>rw[map_add,Polynomial.eval_add,hp,hq,map_add]
 | mul_X p i hp=>
  rw[map_mul,Polynomial.eval_mul,hp,map_mul,vary_X,line]
  split
  · subst i;rw[Polynomial.eval_X]
  rw[Polynomial.eval_C]
theorem slice(c:E)(H:MvPolynomial (Fin 4) E):
  Polynomial.eval (φ (C c)) (vary φ H)=φ (lower E (sectionAt c H)):=by
 induction H using MvPolynomial.induction_on with
 | C r=>simp[sectionAt,lower,vary_C]
 | add p q hp hq=>rw[map_add,Polynomial.eval_add,hp,hq,map_add,map_add,map_add]
 | mul_X p i hp=>
  rw[map_mul,Polynomial.eval_mul,hp,map_mul,map_mul,map_mul,vary_X]
  congr 1
  fin_cases i<;>simp[line,sectionAt,lower,Fin.castSucc]
theorem diff(H:MvPolynomial (Fin 4) E):
  Polynomial.derivative (vary φ H)=vary φ (pderiv 3 H):=by
 induction H using MvPolynomial.induction_on with
 | C r=>simp[vary_C]
 | add p q hp hq=>rw[map_add,map_add,hp,hq,map_add,map_add]
 | mul_X p i hp=>
  rw[map_mul,Polynomial.derivative_mul,hp,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
   map_add,map_mul,map_mul]
  rw[vary_X,pderiv_X,Pi.single_apply]
  by_cases e:i=3
  · subst i;simp[line];ring
  simp[line,e,Ne.symm e,mul_comm]
theorem cylinder_le:RingHom.ker (vary φ)≤RingHom.ker φ:=by
 intro p hp
 rw[RingHom.mem_ker,←recover φ p,(RingHom.mem_ker.mp hp),Polynomial.eval_zero]
theorem proper(h:pderiv 3 H∉RingHom.ker φ):H∉RingHom.ker (vary φ):=by
 intro he
 apply h
 apply cylinder_le
 rw[RingHom.mem_ker,←diff,RingHom.mem_ker.mp he,map_zero]
end Aster71.Projection
end
end
/- AsterCylinder71 -/
section
/-! Bounding the Hilbert function of a cylinder by evaluating the last
variable at N+1 distinct points. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Projection
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable{E F:Type} [Field E][Field F]{n:ℕ}
 {P:Ideal (MvPolynomial (Fin 4) E)}{H:MvPolynomial (Fin 4) E}
 {φ:MvPolynomial (Fin 4) E →+* F}
variable(φ)
theorem section_le(c:E):
  RingHom.ker (vary φ)≤(base (RingHom.ker φ)).comap (sectionAt c):=by
 intro p h
 change φ (lower E (sectionAt c p))=0
 rw[←slice,RingHom.mem_ker.mp h,Polynomial.eval_zero]
def projected(c:E):
  (MvPolynomial (Fin 4) E ⧸ RingHom.ker (vary φ)) →ₐ[E]
   (MvPolynomial (Fin 3) E ⧸ base (RingHom.ker φ)):=
 Ideal.quotientMapₐ _ (sectionAt c) (section_le φ c)
def sectionLinear(c:E)(n:ℕ):quotientDegreeLE (RingHom.ker (vary φ)) n →ₗ[E]
  quotientDegreeLE (base (RingHom.ker φ)) n:=
 ((projected φ c).toLinearMap.domRestrict _).codRestrict _ (by
  rintro ⟨x,hx⟩
  obtain⟨H,hH,rfl⟩:=mem_quotientDegreeLE.mp hx
  exact mk_mem_quotientDegreeLE ((section_degree c H).trans hH))
theorem cylinder_bound[Infinite E](n:ℕ):
  affineHilbertFunction (RingHom.ker (vary φ)) n ≤
   (n+1)*affineHilbertFunction (base (RingHom.ker φ)) n:=by
 obtain⟨T,hT⟩:=Infinite.exists_subset_card_eq E (n+1)
 let L:=LinearMap.pi (fun c:T=>sectionLinear φ c.val n)
 have hi:Function.Injective L:=by
  apply(injective_iff_map_eq_zero L).mpr
  rintro ⟨x,hx⟩ h
  obtain⟨H,hH,rfl⟩:=mem_quotientDegreeLE.mp hx
  apply Subtype.ext
  change Ideal.Quotient.mk _ H=0
  rw[Ideal.Quotient.eq_zero_iff_mem,RingHom.mem_ker]
  by_contra hn
  let ρ:=φ.comp MvPolynomial.C
  have hh:(T.image ρ).card≤(vary φ H).natDegree:=by
   apply Polynomial.card_le_degree_of_subset_roots
   intro a ha
   obtain⟨c,hc,rfl⟩:=mem_image.mp ha
   apply(Polynomial.mem_roots hn).mpr
   change Polynomial.eval (φ (C c)) (vary φ H)=0
   rw[slice]
   have hz:=congrArg Subtype.val (congrFun h ⟨c,hc⟩)
   change Ideal.Quotient.mk (base (RingHom.ker φ)) (sectionAt c H)=0 at hz
   exact Ideal.Quotient.eq_zero_iff_mem.mp hz
  rw[card_image_of_injective _ ρ.injective,hT] at hh
  exact(Nat.lt_irrefl n) (hh.trans ((vary_degree φ H).trans hH))
 have hb:=LinearMap.finrank_le_finrank_of_injective hi
 simpa[Module.finrank_pi_fintype,hT,affineHilbertFunction] using hb
theorem cylinder_dim[Infinite E]:
  dim (RingHom.ker (vary φ))≤1+dim (base (RingHom.ker φ)):=by
 let L:=RingHom.ker (vary φ)
 let U:=base (RingHom.ker φ)
 let M:=(Polynomial.X+1)*affineHilbertPolynomial U
 have he:∀ᶠ n:ℕ in atTop,(affineHilbertPolynomial L).eval (n:ℚ)≤M.eval (n:ℚ):=by
  filter_upwards [eventually_eval_affineHilbertPolynomial L,
   eventually_eval_affineHilbertPolynomial U] with n hl hu
  unfold M
  rw[hl,Polynomial.eval_mul,Polynomial.eval_add,
   Polynomial.eval_X,Polynomial.eval_one,hu]
  exact_mod_cast cylinder_bound φ n
 have h:=(Polynomial.natDegree_le_of_eventually_eval_natCast_le
  (eventually_eval_affineHilbertPolynomial_nonneg L) he).1
 exact h.trans ((Polynomial.natDegree_mul_le ..).trans
  (Nat.add_le_add_right (by simp) _))
theorem base_lower[Infinite E](h:H∈RingHom.ker φ)(h':pderiv 3 H∉RingHom.ker φ)
  (hd:dim (RingHom.ker φ)=2):2≤dim (base (RingHom.ker φ)):=by
 have hv:=cylinder_dim φ
 have hp:(RingHom.ker (vary φ)).IsPrime:=RingHom.ker_isPrime _
 have hi:RingHom.ker (vary φ)⊔Ideal.span {H}≤RingHom.ker φ:=
  sup_le (cylinder_le φ) ((Ideal.span_singleton_le_iff_mem _).mpr h)
 have h₁:dim (RingHom.ker φ)≤dim (RingHom.ker (vary φ))-1:=
  (natDegree_affineHilbertPolynomial_le_of_le hi).trans (cut_drop hp (proper φ h'))
 clear * - hd hv h₁; omega
end Aster71.Projection
end
end
/- AsterProjection71 -/
section
/-! A two-dimensional prime in four variables at which the last partial
of H is nonzero has a second equation of degree at most its affine degree.
The equation is independent of the last variable. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Projection
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable{E F:Type} [Field E][Field F]{n:ℕ}
 {P:Ideal (MvPolynomial (Fin 4) E)}{H:MvPolynomial (Fin 4) E}
 {φ:MvPolynomial (Fin 4) E →+* F}
def inclusion(P:Ideal (MvPolynomial (Fin 4) E)):
  (MvPolynomial (Fin 3) E ⧸ base P) →ₐ[E] (MvPolynomial (Fin 4) E ⧸ P):=
 Ideal.quotientMapₐ _ (lower E) le_rfl
theorem inclusion_inj(P:Ideal (MvPolynomial (Fin 4) E)):
  Function.Injective (inclusion P):=by
 intro x y h
 obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
 obtain⟨b,rfl⟩:=Ideal.Quotient.mk_surjective y
 change Ideal.Quotient.mk P (lower E a)=Ideal.Quotient.mk P (lower E b) at h
 rw[Ideal.Quotient.eq,←map_sub] at h
 exact Ideal.Quotient.eq.mpr h
theorem base_bound(P:Ideal (MvPolynomial (Fin 4) E))(n:ℕ):
  affineHilbertFunction (base P) n≤affineHilbertFunction P n:=by
 have h (i:Fin 3):inclusion P (Ideal.Quotient.mk (base P) (MvPolynomial.X i)) ∈
   quotientDegreeLE P 1:=by
  change Ideal.Quotient.mk P (lower E (MvPolynomial.X i))∈_
  exact mk_mem_quotientDegreeLE (by simp[lower])
 simpa using affineHilbertFunction_le_of_injective _ (inclusion_inj P) h n
theorem base_dim[Infinite E](hp:P.IsPrime)(hd:dim P=2)
  (h:H∈P)(h':pderiv 3 H∉P):
  dim (base P)=2:=by
 refine le_antisymm ?_ ?_
 · rw[←hd]
   exact natDegree_affineHilbertPolynomial_le_of_injective _ (inclusion_inj P)
 obtain⟨F,inst,φ,rfl⟩:=prime_map hp
 exact base_lower φ h h' hd
theorem base_degree(hd:dim P=2)(he:dim (base P)=2):
  affineDegree (base P)≤affineDegree P:=by
 have h:=affineDegree_le_of_eventually_affineHilbertFunction_le he hd.le
  (by
   filter_upwards [eventually_eval_affineHilbertPolynomial P] with n hn
   rw[hn]
   exact_mod_cast base_bound P n)
 conv_rhs=>rw[affineDegree,Polynomial.leadingCoeff,
  show(affineHilbertPolynomial P).natDegree=2 from hd]
 exact h
theorem prime_surface{I:Ideal (MvPolynomial (Fin 3) E)}(hp:I.IsPrime)
  (hd:dim I=2):∃f,Prime f∧I=Ideal.span {f}:=by
 have hn:I≠ ⊥ := by
  rintro rfl
  rw[dim,natDegree_affineHilbertPolynomial_bot] at hd
  simp at hd
 obtain⟨g,hg,he⟩:=hp.exists_mem_prime_of_ne_bot hn
 have hi:Ideal.span {g}≤I:=(Ideal.span_singleton_le_iff_mem _).mpr hg
 have hp':=Ideal.isPrime_span_singleton_of_prime he
 have h₂:=natDegree_affineHilbertPolynomial_span_singleton_add_one he.ne_zero hp'.ne_top
 rw[Nat.card_eq_fintype_card,Fintype.card_fin] at h₂
 refine⟨g,he,le_antisymm ?_ hi⟩
 intro a ha
 by_contra hf
 have h₃:Ideal.span {g}⊔Ideal.span {a}≤I:=
  sup_le hi ((Ideal.span_singleton_le_iff_mem _).mpr ha)
 have hl:dim I≤dim (Ideal.span {g})-1:=
  (natDegree_affineHilbertPolynomial_le_of_le h₃).trans (cut_drop hp' hf)
 unfold dim at hl hd
 omega
theorem lower_degree3(f:MvPolynomial (Fin 3) E):
  (lower E f).degreeOf 3=0:=by
 by_contra hn
 have hv:=mem_vars_iff_degreeOf_ne_zero.mpr hn
 obtain⟨i,_,hi⟩:=mem_vars_rename Fin.castSucc f hv
 fin_cases i<;>simp[Fin.castSucc] at hi
theorem projected_equation[Infinite E](hp:P.IsPrime)(hd:dim P=2)
  (h:H∈P)(h':pderiv 3 H∉P):
  ∃F∈P,F≠0∧F.degreeOf 3=0∧(F.totalDegree:ℚ)≤affineDegree P:=by
 have he:=base_dim hp hd h h'
 have hb:(base P).IsPrime:=Ideal.comap_isPrime _ _
 have ha:=base_degree hd he
 obtain⟨f,hf,heq⟩:=prime_surface hb he
 rw[heq,affineDegree_span_singleton hf.ne_zero] at ha
 have hmem:f∈base P:=heq.symm ▸ Ideal.mem_span_singleton_self f
 refine⟨lower E f,hmem,?_,lower_degree3 _,?_⟩
 · exact(map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr hf.ne_zero
 exact(Nat.cast_le.mpr (totalDegree_rename_le _ _)).trans ha
theorem independent{F:MvPolynomial (Fin 4) E}(hf:F≠0)(hd:F.degreeOf 3=0)
  (h:pderiv 3 H≠0):F∉Ideal.span {H}:=by
 intro hm
 obtain⟨g,rfl⟩:=Ideal.mem_span_singleton.mp hm
 obtain⟨h₁,h₂⟩:=mul_ne_zero_iff.mp hf
 have hh:H.degreeOf 3≠0:=mem_vars_iff_degreeOf_ne_zero.mp
  (by by_contra e;exact h (pderiv_eq_zero_of_notMem_vars e))
 rw[degreeOf_mul_eq h₁ h₂] at hd
 omega
end Aster71.Projection
end
end
/- AsterCoordinates71 -/
section
/-! A separant eliminates one generator of the point ideal in
degree one, uniformly over singular lower-dimensional components. -/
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
def offset (x : σ → E) (i : σ) := MvPolynomial.X i - C (x i)
theorem offset_mem(x:σ→E)(i:σ):offset x i∈thick x 1:=by
 rw[thick_one]
 simp[offset]
theorem point_le(h:∀i,offset x i∈A):thick x 1≤A:=by
 have he (p:MvPolynomial σ E):p-C (eval x p)∈A:=by
  induction p using MvPolynomial.induction_on with
  | C c=>simp
  | add p q hp hq=>
   rw[map_add,map_add,add_sub_add_comm]
   exact Ideal.add_mem _ hp hq
  | mul_X p i hp=>
   rw[map_mul,eval_X,map_mul,show p*MvPolynomial.X i-C (eval x p)*C (x i) =
    (p-C (eval x p))*MvPolynomial.X i+C (eval x p)*offset x i by unfold offset;ring]
   exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ (h i))
 intro p hp
 rw[thick_one,aeval_eq_eval] at hp
 simpa[hp] using he p
theorem linear_point(j:σ)(h:∀i,i≠j→ offset x i∈A)
  (h₂:(thick x 1)^2≤A)(p:MvPolynomial σ E):
  p-C (eval x p)-C (eval x (pderiv j p))*offset x j∈A:=by
 induction p using MvPolynomial.induction_on with
 | C c=>simp
 | add p q hp hq=>
  rw[map_add,map_add,map_add,map_add,map_add,add_mul,add_sub_add_comm,
   add_sub_add_comm]
  exact Ideal.add_mem _ hp hq
 | mul_X p i hp=>
  have hx:offset x j*offset x i∈A:=by
   apply h₂
   rw[sq]
   exact Ideal.mul_mem_mul (offset_mem _ _) (offset_mem _ _)
  have h':(p-C (eval x p))*MvPolynomial.X i -
    C (eval x (pderiv j p))*C (x i)*offset x j∈A:=by
   have hh:=Ideal.add_mem _ (Ideal.mul_mem_right (MvPolynomial.X i) _ hp)
    (Ideal.mul_mem_left _ (C (eval x (pderiv j p))) hx)
   convert hh using 1
   unfold offset
   ring
  rw[map_mul,eval_X,map_mul,pderiv_mul]
  by_cases hi:i=j
  · subst i
    simpa only[pderiv_X_self,mul_one,map_add,map_mul,eval_X,
     add_mul,sub_mul] using (show
     p*MvPolynomial.X j-C (eval x p)*C (x j)-
      (C (eval x (pderiv j p))*C (x j)+C (eval x p))*offset x j∈A by
      convert h' using 1;unfold offset;ring)
  · rw[pderiv_X_of_ne hi,mul_zero,add_zero,map_mul,eval_X,map_mul]
    convert Ideal.add_mem _ h' (Ideal.mul_mem_left _ (C (eval x p)) (h i hi)) using 1
    unfold offset
    ring
end Aster71
end
end
/- AsterSmooth71 -/
section
/-! Three lower coordinates serve as parameters on a smooth hypersurface. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable{E:Type} [Field E]
 {P I J D A:Ideal (MvPolynomial (Fin 4) E)}{g:MvPolynomial (Fin 4) E}
 {x:Fin 4→E}{q t n d:ℕ}{a b:ℚ}
variable{H:MvPolynomial (Fin 4) E}
theorem regular_point(hx:x∈zeroLocus E P)(hH:H∈P)
  (hs:eval x (pderiv 3 H)≠0)(hp:P≤A)(h₂:(thick x 1)^2≤A)
  (ha:∀i:Fin 3,offset x i.castSucc∈A):thick x 1≤A:=by
 have hv:eval x H=0:=by rw[←aeval_eq_eval];exact hx H hH
 have he (i:Fin 4) (hi:i≠3):offset x i∈A:=by
  have hi':i.val<3:=by omega
  exact ha ⟨i.val,hi'⟩
 apply point_le
 intro i
 by_cases hi:i=3
 · subst i
   have hl:=linear_point 3 he h₂ H
   rw[hv,map_zero,sub_zero] at hl
   have hh:=Ideal.sub_mem _ (hp hH) hl
   rw[sub_sub_cancel] at hh
   have hd:=Ideal.mul_mem_left _ (C ((eval x (pderiv 3 H))⁻¹)) hh
   rwa[←mul_assoc,←map_mul,inv_mul_cancel₀ hs,map_one,one_mul] at hd
 · exact he i hi
theorem regular_three(hx:x∈zeroLocus E P)(hH:H∈P)
  (hs:eval x (pderiv 3 H)≠0):ReducedBy P x 3 0:=by
 let L:=[offset x 0,offset x 1,offset x 2]
 have hg:∀i:Fin 3,offset x i.castSucc∈cutList L:=by
  intro i
  apply cutList_sub le_rfl
  fin_cases i<;>simp[L,Fin.castSucc]
 refine⟨L,rfl,?_,?_⟩
 · simp only[L,cutList,sup_le_iff,Ideal.span_singleton_le_iff_mem]
   exact⟨offset_mem _ _,offset_mem _ _,offset_mem _ _,bot_le⟩
 rw[pow_zero,mul_one,pow_one]
 exact regular_point hx hH hs (le_sup_left.trans le_sup_left) le_sup_right
  (fun i=>Ideal.mem_sup_left (Ideal.mem_sup_right (hg i)))
end Aster71
end
end
/- AsterInitial71 -/
section
/-! The first nonzero homogeneous component detects an admissible
direction avoiding any specified coordinate hyperplane. -/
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
variable{p:MvPolynomial σ E}{τ:Type}
theorem initial_form[Infinite E](hp:p≠0)(h0:p.coeff 0=0)(i:σ):
  ∃(e:ℕ) (v:σ→E),v i≠0 ∧
   eval v (homogeneousComponent (e+1) p)≠0 ∧
   p∈idealOfVars σ E^(e+1) ∧
   p-homogeneousComponent (e+1) p∈idealOfVars σ E^(e+2):=by
 obtain⟨a,ha,he⟩:=Finset.exists_min_image p.support Finsupp.degree (support_nonempty.mpr hp)
 have h:a.degree≠0:=fun hh=>
  (mem_support_iff.mp ha) (by rwa[(Finsupp.degree_eq_zero_iff a).mp hh])
 obtain⟨e,he'⟩:=Nat.exists_eq_succ_of_ne_zero h
 have hn:homogeneousComponent (e+1) p≠0:=by
  intro h'
  have hh:=coeff_homogeneousComponent (e+1) p a
  simp only[h',if_pos he'] at hh
  exact mem_support_iff.mp ha hh.symm
 obtain⟨v,hv⟩:∃v:σ→E,eval v (MvPolynomial.X i*homogeneousComponent (e+1) p)≠0:=by
  by_contra! h'
  apply mul_ne_zero (X_ne_zero i) hn
  exact MvPolynomial.funext fun v=>(h' v).trans (map_zero _).symm
 rw[map_mul,eval_X] at hv
 refine⟨e,v,left_ne_zero_of_mul hv,right_ne_zero_of_mul hv,?_,?_⟩
 · rw[mem_pow_idealOfVars_iff]
   exact fun x hx=>he'.symm.trans_le (he x hx)
 rw[mem_pow_idealOfVars_iff']
 intro b hb
 rw[coeff_sub,coeff_homogeneousComponent]
 split_ifs with h'
 · simp
 · have hh:p.coeff b=0:=by
    by_contra hn'
    have hl:=he b (mem_support_iff.mpr hn')
    omega
   rw[hh,sub_zero]
theorem component_line(n:ℕ)(p:MvPolynomial σ E)(v:σ→E)
  (z:MvPolynomial τ E):
  aeval (fun i=>z*C (v i)) (homogeneousComponent n p) =
   z^n*C (eval v (homogeneousComponent n p)):=by
 let _:=Fintype.ofFinite σ
 rw[homogeneousComponent_apply,map_sum,map_sum,map_sum,mul_sum]
 refine sum_congr rfl fun a ha=> ?_
 have hh:a.degree=n:=(mem_filter.mp ha).2
 rw[aeval_monomial,eval_monomial,Finsupp.prod_pow,Finsupp.prod_pow,
  ←hh,Finsupp.degree_eq_sum,map_mul,map_prod]
 simp only[mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,map_pow,MvPolynomial.algebraMap_eq]
 ring
end Aster71
end
end
/- AsterDifference71 -/
section
/-! Divided differences of products at nearby points. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable{E σ:Type} [Field E]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{τ:Type}{F G:MvPolynomial τ E →ₐ[E] MvPolynomial σ E}
theorem map_origin{p:MvPolynomial τ E}
  (hF:∀i,F (MvPolynomial.X i)∈D)(hp:p∈idealOfVars τ E^n):
  F p∈D^n:=by
 have he:(idealOfVars τ E).map F≤D:=by
  rw[Ideal.map_le_iff_le_comap,idealOfVars,Ideal.span_le]
  rintro _ ⟨i,rfl⟩
  exact hF i
 have hh:=Ideal.pow_right_mono (n:=n) he
 rw[←Ideal.map_pow] at hh
 exact hh (Ideal.mem_map_of_mem _ hp)
theorem map_difference(h:∀i,F (MvPolynomial.X i)-G (MvPolynomial.X i)∈A)
  (p:MvPolynomial τ E):F p-G p∈A:=by
 have he:(Ideal.Quotient.mkₐ E A).comp F=(Ideal.Quotient.mkₐ E A).comp G:=by
  ext i
  exact Ideal.Quotient.eq.mpr (h i)
 exact Ideal.Quotient.eq.mp (DFunLike.congr_fun he p)
theorem power_difference(h:∀i,F (MvPolynomial.X i)-G (MvPolynomial.X i)∈A)
  (hF:∀i,F (MvPolynomial.X i)∈D)(hG:∀i,G (MvPolynomial.X i)∈D)
  {p:MvPolynomial τ E}(hp:p∈idealOfVars τ E^(n+1)):
  F p-G p∈A*D^n:=by
 induction n generalizing p with
 | zero=>
  rw[pow_zero,mul_one]
  exact map_difference h p
 | succ n ih=>
  rw[pow_succ] at hp
  refine Submodule.mul_induction_on hp (fun u hu v hv=> ?_) (fun u v hu hv=> ?_)
  · rw[map_mul,map_mul,show F u*F v-G u*G v =
     (F u-G u)*G v+(F v-G v)*F u by ring]
    apply Ideal.add_mem
    · have hv':G v∈D:=by
       simpa using map_origin (n:=1) hG (show v∈idealOfVars τ E^1 by simpa using hv)
      rw[pow_succ,←mul_assoc]
      exact Ideal.mul_mem_mul (ih hu) hv'
    · exact Ideal.mul_mem_mul (map_difference h v) (map_origin hF hu)
  · rw[map_add,map_add,add_sub_add_comm]
    exact Ideal.add_mem _ hu hv
end Aster71
end
end
/- AsterForce71 -/
section
/-! Compare a homogeneous component on a line with its value along
the actual lower coordinates. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable{E σ:Type} [Field E]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
variable{τ:Type} [Finite τ]{F:MvPolynomial τ E →ₐ[E] MvPolynomial σ E}
 {p:MvPolynomial τ E}{v:τ→E}{z:MvPolynomial σ E}
theorem direction_force(hF:∀i,F (MvPolynomial.X i)∈D)(hp:F p∈P)
  (hz:z∈D)(ha:∀i,F (MvPolynomial.X i)-z*C (v i)∈A)
  (h:eval v (homogeneousComponent (n+1) p)≠0)
  (hp':p∈idealOfVars τ E^(n+1))
  (hr:p-homogeneousComponent (n+1) p∈idealOfVars τ E^(n+2)):
  z^(n+1)∈P⊔A*D^n⊔D^(n+2):=by
 let G:MvPolynomial τ E →ₐ[E] MvPolynomial σ E:=aeval (fun i=>z*C (v i))
 let H:=homogeneousComponent (n+1) p
 let L:=P⊔A*D^n⊔D^(n+2)
 have hG (i:τ):G (MvPolynomial.X i)∈D:=by
  rw[show G (MvPolynomial.X i)=z*C (v i) by simp[G]]
  exact Ideal.mul_mem_right _ _ hz
 have hm:F p-G p∈L:=Ideal.mem_sup_left (Ideal.mem_sup_right
  (power_difference (fun i=>by simpa[G] using ha i) hF hG hp'))
 have hk:G (p-H)∈L:=Ideal.mem_sup_right (map_origin hG hr)
 rw[map_sub] at hk
 have hh:=Ideal.sub_mem L (Ideal.mem_sup_left (Ideal.mem_sup_left hp))
  (Ideal.add_mem L hm hk)
 rw[sub_add_sub_cancel,sub_sub_cancel] at hh
 have he:G H=z^(n+1)*C (eval v H):=component_line ..
 rw[he] at hh
 have hv:=Ideal.mul_mem_right (C ((eval v H)⁻¹)) L hh
 rwa[mul_assoc,←map_mul,mul_inv_cancel₀ h,map_one,mul_one] at hv
end Aster71
end
end
/- AsterLastPower71 -/
section
/-! A single remaining direction satisfies an initial-form equation.
This yields the reduction of powers required by the length argument. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable{E σ:Type} [Field E]
 {P I J D A:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {x:σ→E}{q t n d:ℕ}{a b:ℚ}
theorem one_direction(hZ:I≤D)(h:D≤P⊔A⊔I⊔D^2)(n:ℕ):
  D^(n+1)≤P⊔A*D^n⊔I^(n+1)⊔D^(n+2):=by
 induction n with
 | zero=>simpa using h
 | succ n ih=>
  have h1:=Ideal.mul_mono ih (le_refl D)
  rw[Ideal.sup_mul,Ideal.sup_mul,Ideal.sup_mul,mul_assoc,
   ←pow_succ D,←pow_succ D,←pow_succ D] at h1
  refine h1.trans (sup_le (sup_le (sup_le
   (Ideal.mul_le_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
   (le_sup_right.trans (le_sup_left.trans le_sup_left))) ?_) le_sup_right)
  have h2:=Ideal.mul_mono (le_refl (I^(n+1))) h
  rw[Ideal.mul_sup,Ideal.mul_sup,Ideal.mul_sup,←pow_succ,mul_comm _ A] at h2
  have hu:I^(n+1)≤D^(n+1):=Ideal.pow_right_mono hZ _
  refine h2.trans (sup_le_sup (sup_le_sup (sup_le_sup Ideal.mul_le_right
   (Ideal.mul_mono le_rfl hu)) le_rfl) ?_)
  rw[show n.succ+2=n+1+2 by omega,pow_add D (n+1) 2]
  exact Ideal.mul_mono hu le_rfl
theorem remove_direction(hZ:g∈D)(h:D≤P⊔A⊔Ideal.span {g}⊔D^2)
  (h':g^(n+1)∈P⊔A*D^n⊔D^(n+2)):
  D^(n+1)≤P⊔A*D^n⊔D^(n+2):=by
 refine(one_direction ((Ideal.span_singleton_le_iff_mem _).mpr hZ) h n).trans
  (sup_le (sup_le le_sup_left ?_) le_sup_right)
 rw[Ideal.span_singleton_pow,Ideal.span_singleton_le_iff_mem]
 exact h'
end Aster71
end
end
end
end

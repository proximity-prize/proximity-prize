import ProximityPrize.SubmissionLower.Gate7101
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
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.ToLin

section PackP16Tiny7101
set_option linter.all false
set_option Elab.async false

section UnitTiny7101
/- The order-three pivot is shared by both interpolation problems. -/
set_option linter.unusedSectionVars false
/- PivotCount71 -/
section
set_option autoImplicit false
namespace Koala73.PinePivot16
open Finset
def gap (W b c d : ℕ) : ℕ :=
  let s := W-(b+2*c+3*d)
  min (3*s) (min (s+b+c) ((6*s+3*b)/4))
def count (W m a b c d : ℕ) : ℕ :=
  m-(a+min (3*a) (gap W b c d))
def bill (W m : ℕ) : ℕ :=
  ∑ d ∈ range (W+1), ∑ c ∈ range (W+1), ∑ b ∈ range (W+1),
    if b+2*c+3*d ≤ W then ∑ a ∈ range m, count W m a b c d else 0
end Koala73.PinePivot16
end

/- PivotUnit71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.PinePivot16
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
structure Jet (R : Type*) where
  t : R
  u : R
  v : R
  w : R
  z : R
namespace Jet
variable (J : Jet R)
def raw (h a b c d : ℕ) : R := J.t^h * J.u^a * J.v^b * J.w^c * J.z^d
def L := J.u-J.t*J.v
def M := J.L + J.t^2*J.w
def N := J.M - J.t^3*J.z
structure Hit (J : Jet R) : Prop where
  first : J.t ∣ J.u
  next : J.t^2 ∣ J.L
  third : J.t^3 ∣ J.M
  fourth : J.t^4 ∣ J.N
inductive Window (l r e : ℕ) : R → Prop where
  | base (h a b c d : ℕ) (hl : l ≤ b+2*c+3*d) (hr : b+2*c+3*d ≤ r)
      (he : l = b+2*c+3*d → e ≤ c) : Window l r e (J.raw h a b c d)
  | zero : Window l r e 0
  | add {x y : R} : Window l r e x → Window l r e y → Window l r e (x+y)
  | sub {x y : R} : Window l r e x → Window l r e y → Window l r e (x-y)
theorem raw_mul (h a b c d k e f g l : ℕ) :
    J.raw h a b c d * J.raw k e f g l = J.raw (h+k) (a+e) (b+f) (c+g) (d+l) := by
  simp only [raw,pow_add]
  ring
variable {J} {l r e l' r' e' : ℕ} {x y : R}
theorem Window.mul (hx : J.Window l r e x) (hy : J.Window l' r' e' y) :
    J.Window (l+l') (r+r') (e+e') (x*y) := by
  induction hx with
  | zero => rw [zero_mul];exact .zero
  | add _ _ hx hy => rw [add_mul]; exact .add hx hy
  | sub _ _ hx hy => rw [sub_mul]; exact .sub hx hy
  | base h a b c d h₁ h₂ h₃ =>
    induction hy with
    | zero => rw [mul_zero];exact .zero
    | add _ _ hx hy => rw [mul_add]; exact .add hx hy
    | sub _ _ hx hy => rw [mul_sub]; exact .sub hx hy
    | base k p q s u h₄ h₅ h₆ =>
      rw [raw_mul]
      exact .base _ _ _ _ _ (by omega) (by omega) (by omega)
theorem Window.expand (hx : J.Window l r e x) (hr : r ≤ r') (he : e' ≤ e) :
    J.Window l r' e' x := by
  induction hx with
  | zero => exact .zero
  | add _ _ hx hy => exact .add hx hy
  | sub _ _ hx hy => exact .sub hx hy
  | base h a b c d h₁ h₂ h₃ =>
    exact .base _ _ _ _ _ h₁ (h₂.trans hr) (fun h => he.trans (h₃ h))
def Cert (J : Jet R) (a b c s k : ℕ) : Prop :=
  ∃ x, J.t^(a+k) ∣ x ∧ J.Window (b+2*c) (b+2*c+s) (c+1) (x-J.raw 0 a b c 0)
theorem Cert.mul {p q v w f : ℕ} (hu : J.Cert a b c s k) (hv : J.Cert p q v w f) :
    J.Cert (a+p) (b+q) (c+v) (s+w) (k+f) := by
  obtain ⟨x,hd,hx⟩ := hu
  obtain ⟨y,hg,hy⟩ := hv
  refine ⟨x*y,?_,?_⟩
  · rw [show a+p+(k+f)=a+k+(p+f) by omega,pow_add]
    exact mul_dvd_mul hd hg
  have hr : J.Window (b+2*c) (b+2*c+s) c (J.raw 0 a b c 0) :=
    .base _ _ _ _ _ (by omega) (by omega) (by omega)
  have hq : J.Window (q+2*v) (q+2*v+w) v y := by
    have ht : J.Window (q+2*v) (q+2*v+w) v (J.raw 0 p q v 0) :=
      .base _ _ _ _ _ (by omega) (by omega) (by omega)
    simpa only [sub_add_cancel] using (hy.expand le_rfl (Nat.le_succ _)).add ht
  have h₁ := hx.mul hq
  have h₂ := hr.mul hy
  rw [show c+1+v=c+(v+1) by omega] at h₁
  have h₃ := h₁.add h₂
  rw [sub_mul,mul_sub,sub_add_sub_cancel,raw_mul] at h₃
  rw [show b+q+2*(c+v)=b+2*c+(q+2*v) by omega,
    show b+2*c+(q+2*v)+(s+w)=b+2*c+s+(q+2*v+w) by omega,add_assoc c v 1]
  exact h₃
theorem Cert.spare (hu : J.Cert a b c s k) (hs : s ≤ i) : J.Cert a b c i k := by
  obtain ⟨x,hd,hx⟩ := hu
  exact ⟨x,hd,hx.expand (by omega) le_rfl⟩
end Jet
end Koala73.PinePivot16
end
end

/- PivotSteps71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.PinePivot16
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
namespace Jet
variable {J : Jet R}
theorem Hit.one (hp : J.Hit) : J.Cert 1 0 0 1 1 := by
  refine ⟨J.L,?_,?_⟩
  · exact hp.next
  rw [show (J.L) - J.raw 0 1 0 0 0 =
      0 - J.raw 1 0 1 0 0 by
    unfold L raw
    ring]
  exact .sub (.zero) (.base 1 0 1 0 0 (by decide) (by decide) (by decide))
theorem Hit.two (hp : J.Hit) : J.Cert 1 0 0 2 2 := by
  refine ⟨J.M,?_,?_⟩
  · exact hp.third
  rw [show (J.M) - J.raw 0 1 0 0 0 =
      0 - J.raw 1 0 1 0 0 + J.raw 2 0 0 1 0 by
    unfold M L raw
    ring]
  exact .add (.sub (.zero) (.base 1 0 1 0 0 (by decide) (by decide) (by decide))) (.base 2 0 0 1 0 (by decide) (by decide) (by decide))
theorem Hit.three (hp : J.Hit) : J.Cert 1 0 0 3 3 := by
  refine ⟨J.N,?_,?_⟩
  · exact hp.fourth
  rw [show (J.N) - J.raw 0 1 0 0 0 =
      0 - J.raw 1 0 1 0 0 + J.raw 2 0 0 1 0 - J.raw 3 0 0 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.sub (.zero) (.base 1 0 1 0 0 (by decide) (by decide) (by decide))) (.base 2 0 0 1 0 (by decide) (by decide) (by decide))) (.base 3 0 0 0 1 (by decide) (by decide) (by decide))
theorem Hit.cross (hp : J.Hit) : J.Cert 1 1 0 1 2 := by
  refine ⟨J.v*J.M+J.t*J.L*J.w,?_,?_⟩
  · exact dvd_add (dvd_mul_of_dvd_right hp.third _) (dvd_mul_of_dvd_left (by rw [pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.next) _)
  rw [show (J.v*J.M+J.t*J.L*J.w) - J.raw 0 1 1 0 0 =
      0 - J.raw 1 0 2 0 0 + J.raw 1 1 0 1 0 by
    unfold M L raw
    ring]
  exact .add (.sub (.zero) (.base 1 0 2 0 0 (by decide) (by decide) (by decide))) (.base 1 1 0 1 0 (by decide) (by decide) (by decide))
theorem Hit.tall (hp : J.Hit) : J.Cert 1 1 0 2 3 := by
  refine ⟨J.v*J.N-J.t^2*J.L*J.z,?_,?_⟩
  · exact dvd_sub (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_left (by rw [show 1+3=2+2 by rfl,pow_add];exact mul_dvd_mul dvd_rfl hp.next) _)
  rw [show (J.v*J.N-J.t^2*J.L*J.z) - J.raw 0 1 1 0 0 =
      0 - J.raw 1 0 2 0 0 + J.raw 2 0 1 1 0 - J.raw 2 1 0 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.sub (.zero) (.base 1 0 2 0 0 (by decide) (by decide) (by decide))) (.base 2 0 1 1 0 (by decide) (by decide) (by decide))) (.base 2 1 0 0 1 (by decide) (by decide) (by decide))
theorem Hit.high (hp : J.Hit) : J.Cert 1 0 1 2 3 := by
  refine ⟨J.w*J.N+J.t*J.M*J.z,?_,?_⟩
  · exact dvd_add (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_left (by rw [pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.third) _)
  rw [show (J.w*J.N+J.t*J.M*J.z) - J.raw 0 1 0 1 0 =
      0 - J.raw 1 0 1 1 0 + J.raw 2 0 0 2 0 + J.raw 1 1 0 0 1 - J.raw 2 0 1 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.add (.sub (.zero) (.base 1 0 1 1 0 (by decide) (by decide) (by decide))) (.base 2 0 0 2 0 (by decide) (by decide) (by decide))) (.base 1 1 0 0 1 (by decide) (by decide) (by decide))) (.base 2 0 1 0 1 (by decide) (by decide) (by decide))
theorem Hit.cubic (hp : J.Hit) : J.Cert 1 2 0 1 3 := by
  refine ⟨J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v),?_,?_⟩
  · exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_right (by rw [show 1+3 = 2*2 by rfl,pow_mul]; exact pow_dvd_pow_of_dvd hp.next 2) _)) (by rw [show 1+3=1+2+1 by rfl,pow_add,pow_add,pow_one]; exact mul_dvd_mul (mul_dvd_mul (dvd_mul_right _ _) hp.next) (dvd_add hp.first (dvd_mul_right _ _)))
  rw [show (J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v)) - J.raw 0 1 2 0 0 =
      0 - J.raw 1 0 3 0 0 - J.raw 0 2 0 1 0 + J.raw 1 1 1 1 0 + J.raw 1 1 1 1 0 - J.raw 1 2 0 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.add (.sub (.sub (.zero) (.base 1 0 3 0 0 (by decide) (by decide) (by decide))) (.base 0 2 0 1 0 (by decide) (by decide) (by decide))) (.base 1 1 1 1 0 (by decide) (by decide) (by decide))) (.base 1 1 1 1 0 (by decide) (by decide) (by decide))) (.base 1 2 0 0 1 (by decide) (by decide) (by decide))
end Jet
end Koala73.PinePivot16
end
end

/- PivotPack71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.PinePivot16
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
namespace Jet
variable {J : Jet R}
theorem Hit.plain (hp : J.Hit) (a b c s : ℕ) : J.Cert a b c s 0 := by
  refine ⟨J.raw 0 a b c 0,?_,by rw [sub_self];exact .zero⟩
  simp only [raw,pow_zero,one_mul,mul_one,Nat.add_zero]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hp.first _) _) _
theorem Cert.join {p q v w x y z i j : ℕ}
    (h₁ : J.Cert 1 p q v w) (h₂ : J.Cert a b c s k)
    (hb : b+p=x) (hc : c+q=y) (hs : s+v ≤ z) (hk : k+w=i) (ha : a+1=j) :
    J.Cert j x y z i := by
  subst x y i j
  exact (h₂.mul h₁).spare hs
theorem Hit.pack (hp : J.Hit) (ha : k ≤ 3*a) (hs : k ≤ 3*s)
    (hb : k ≤ s+b+c) (hc : 4*k ≤ 6*s+3*b) : J.Cert a b c s k := by
  induction a generalizing b c s k with
  | zero =>
    rw [show k=0 by omega]
    exact hp.plain _ _ _ _
  | succ a ih =>
    by_cases h : k < 3
    · interval_cases k
      · exact hp.plain _ _ _ _
      · exact hp.one.join (hp.plain a b c 0) rfl rfl (by omega) rfl rfl
      · by_cases h₂ : 2 ≤ s
        · exact hp.two.join (hp.plain a b c 0) rfl rfl h₂ rfl rfl
        exact hp.cross.join (hp.plain a (b-1) c 0) (by omega) rfl (by omega) rfl rfl
    by_cases h₂ : 2 ≤ b
    · exact hp.cubic.join (ih (b:=b-2) (c:=c) (k:=k-3) (s:=s-1)
        (by omega) (by omega) (by omega) (by omega))
        (by omega) rfl (by omega) (by omega) rfl
    by_cases h₁ : 1 ≤ c
    · exact hp.high.join (ih (b:=b) (c:=c-1) (k:=k-3) (s:=s-2)
        (by omega) (by omega) (by omega) (by omega))
        rfl (by omega) (by omega) (by omega) rfl
    by_cases h₀ : 1 ≤ b
    · exact hp.tall.join (ih (b:=b-1) (c:=c) (k:=k-3) (s:=s-2)
        (by omega) (by omega) (by omega) (by omega))
        (by omega) rfl (by omega) (by omega) rfl
    exact hp.three.join (ih (b:=b) (c:=c) (k:=k-3) (s:=s-3)
      (by omega) (by omega) (by omega) (by omega))
      rfl rfl (by omega) (by omega) rfl
end Jet
end Koala73.PinePivot16
end
end

/- PivotExchange71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.PinePivot16
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
namespace Jet
variable {J : Jet R} {F : Type*} [Field F] [Algebra F R]
variable (S : Submodule F R)
theorem Window.mem {l r e : ℕ} {x : R} (hx : J.Window l r e x)
    (hs : ∀ h a b c d, l ≤ b+2*c+3*d → b+2*c+3*d ≤ r →
      (l = b+2*c+3*d → e ≤ c) → J.raw h a b c d ∈ S) : x ∈ S := by
  induction hx with
  | zero => exact S.zero_mem
  | add _ _ hx hy => exact S.add_mem hx hy
  | sub _ _ hx hy => exact S.sub_mem hx hy
  | base h a b c d h₁ h₂ h₃ => exact hs h a b c d h₁ h₂ h₃
theorem Hit.exchange (hp : J.Hit) (hw : b+2*c+3*d ≤ W)
    (hh : count W m a b c d ≤ h)
    (hz : ∀ r, J.t^m ∣ r → r ∈ S)
    (hs : ∀ h' a' b' c' d', b+2*c+3*d ≤ b'+2*c'+3*d' → b'+2*c'+3*d' ≤ W →
      (b+2*c+3*d = b'+2*c'+3*d' → c < c') → J.raw h' a' b' c' d' ∈ S) :
    J.raw h a b c d ∈ S := by
  let k := min (3*a) (gap W b c d)
  let s := W-(b+2*c+3*d)
  have hk : k ≤ 3*a ∧ k ≤ 3*s ∧ k ≤ s+b+c ∧ 4*k ≤ 6*s+3*b := by
    simp only [k,gap,s]
    omega
  obtain ⟨x,hx,he⟩ := hp.pack hk.1 hk.2.1 hk.2.2.1 hk.2.2.2
  have ht : J.Window (3*d) (3*d) 0 (J.raw h 0 0 0 d) :=
    .base _ _ _ _ _ (by omega) (by omega) (by omega)
  have hm := he.mul ht
  rw [sub_mul,raw_mul,zero_add,zero_add] at hm
  have hd : x*J.raw h 0 0 0 d ∈ S := by
    apply hz
    have hu : m ≤ a+k+h := by
      unfold count at hh
      unfold k
      omega
    refine (pow_dvd_pow _ hu).trans ?_
    rw [pow_add,raw]
    exact mul_dvd_mul hx (by simp)
  have hn := hm.mem S (fun _ _ _ _ _ h₁ h₂ h₃ => hs _ _ _ _ _ h₁ (by unfold s at h₂;omega) h₃)
  simpa only [sub_sub_cancel,Nat.add_zero] using S.sub_mem hd hn
theorem Hit.reduce (hp : J.Hit)
    (hz : ∀ r, J.t^m ∣ r → r ∈ S)
    (hs : ∀ h a b c d, b+2*c+3*d ≤ W → h < count W m a b c d → J.raw h a b c d ∈ S)
    (hw : b+2*c+3*d ≤ W) : J.raw h a b c d ∈ S := by
  suffices ∀ i j h a b c d, b+2*c+3*d ≤ W → W-(b+2*c+3*d) < i → W-c < j →
      J.raw h a b c d ∈ S from this (W+1) (W+1) _ _ _ _ _ hw (by omega) (by omega)
  intro i
  induction i with
  | zero => intros;omega
  | succ i ih =>
    intro j
    induction j with
    | zero => intros;omega
    | succ j jh =>
      intro h a b c d h₁ h₂ h₃
      by_cases hh : h < count W m a b c d
      · exact hs _ _ _ _ _ h₁ hh
      apply hp.exchange S h₁ (le_of_not_gt hh) hz
      intro h' a' b' c' d' h₄ h₅ h₆
      by_cases h₇ : b+2*c+3*d = b'+2*c'+3*d'
      · exact jh _ _ _ _ _ h₅ (by omega) (by omega)
      exact ih (W+1) _ _ _ _ _ h₅ (by omega) (by omega)
end Jet
end Koala73.PinePivot16
end
end

/- PivotPull71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.PinePivot16
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
variable {F : Type*} [Field F]
def shift (e : OutExp 3) : OutExp 3 :=
  e + Finsupp.single (localT 3) (3*e (localE 3))
theorem shift_inj : Function.Injective shift := by
  intro e f he
  have ha := congrArg (fun a : OutExp 3 => a (localE 3)) he
  simp [shift, localE, localT, localAux] at ha
  unfold shift at he
  rw [show e (localE 3) = f (localE 3) from ha] at he
  exact add_right_cancel he
theorem shift_monomial (e : OutExp 3) (x : F) :
    normalizeError 3 (monomial e x) = monomial (shift e) x := by
  conv_rhs => rw [shift,show x=x*1 by simp,← monomial_mul_monomial,← X_pow_eq_monomial]
  rw [monomial_eq,e.prod_fintype _ (fun _ => pow_zero _)]
  simp only [Fintype.prod_option,map_mul,algHom_C,map_pow,map_prod]
  change C x * (normalizeError 3 (MvPolynomial.X (localT 3)) ^ e (localT 3) *
    (normalizeError 3 (MvPolynomial.X (localE 3)) ^ e (localE 3) *
      ∏ j : Fin 3, normalizeError 3 (MvPolynomial.X (localY j)) ^ e (localY j))) =
    C x * (MvPolynomial.X (localT 3) ^ e (localT 3) * (MvPolynomial.X (localE 3) ^ e (localE 3) *
      ∏ j : Fin 3, MvPolynomial.X (localY j) ^ e (localY j))) * MvPolynomial.X (localT 3) ^ (3*e (localE 3))
  simp only [normalizeError_T,normalizeError_E,normalizeError_Y,mul_pow,pow_mul]
  ring
def pull (F : Type*) [Field F] (m : ℕ) :
    LocalPolynomial F 3 →ₗ[F] (LowContactIndex 3 m → F) :=
  LinearMap.pi fun e => lcoeff F (shift e.val)
theorem pull_normalize (Q : LocalPolynomial F 3) (m : ℕ) :
    pull F m (normalizeError 3 Q) = lowContactCoefficients m Q := by
  classical
  rw [as_sum Q,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [shift_monomial]
  ext i
  change (monomial (shift e) (Q.coeff e)).coeff (shift i.val) = (monomial e (Q.coeff e)).coeff i.val
  simp only [coeff_monomial,shift_inj.eq_iff]
theorem pull_eq (x y : F) (P : DifferentialPolynomial F 3) (m : ℕ) :
    pull F m (normalizedLocalSubstitution 3 x y P) = localConstraintCoordinatesAt m x y P := by
  rw [normalizedLocalSubstitution_eq_normalize_comp_unscaled,AlgHom.comp_apply,pull_normalize]
  rfl
theorem pull_kill {P : LocalPolynomial F 3} (h : MvPolynomial.X (localT 3) ^ m ∣ P) :
    pull F m P = 0 := by
  obtain ⟨Q,rfl⟩ := h
  ext i
  change (MvPolynomial.X (localT 3)^m*Q).coeff (shift i.val) = 0
  rw [MvPolynomial.X_pow_eq_monomial,coeff_monomial_mul',ite_eq_right]
  intro he
  have hz := Finsupp.single_le_iff.mp he
  have ht := i.property
  rw [localContactOrder_eq] at ht
  simp [shift] at hz
  omega
end Koala73.PinePivot16
end
end

/- PivotHit71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.PinePivot16
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
variable {F : Type*} [Field F]
def here (F : Type*) [Field F] : Jet (LocalPolynomial F 3) :=
  ⟨MvPolynomial.X (localT 3),localCorrection 3 + MvPolynomial.X (localT 3) ^ 4 * MvPolynomial.X (localE 3),
   MvPolynomial.X (localY (0 : Fin 3)),MvPolynomial.X (localY (1 : Fin 3)),MvPolynomial.X (localY (2 : Fin 3))⟩
theorem here_hit (F : Type*) [Field F] : (here F).Hit := by
  have hu : (here F).u = (here F).t * (here F).v - (here F).t^2 * (here F).w +
      (here F).t^3 * (here F).z + (here F).t^4 * MvPolynomial.X (localE 3) := by
    simp [here,localCorrection,Fin.sum_univ_succ]
    ring
  constructor
  · refine ⟨(here F).v-(here F).t*(here F).w+(here F).t^2*(here F).z+
      (here F).t^3*MvPolynomial.X (localE 3),?_⟩
    rw [hu];ring
  · refine ⟨-(here F).w+(here F).t*(here F).z+(here F).t^2*MvPolynomial.X (localE 3),?_⟩
    rw [Jet.L,hu];ring
  · refine ⟨(here F).z+(here F).t*MvPolynomial.X (localE 3),?_⟩
    rw [Jet.M,Jet.L,hu];ring
  · refine ⟨MvPolynomial.X (localE 3),?_⟩
    rw [Jet.N,Jet.M,Jet.L,hu];ring
theorem weight_eq (e : InExp 3) : fullDerivativeJetWeight e =
    e (some 1)+2*e (some 2)+3*e (some 3) := by
  rw [← weight_in]
  simp [wt,inJet,Fin.sum_univ_succ]
  omega
theorem normalized (e : InExp 3) (c : F) :
    normalizedLocalSubstitution 3 0 0 (monomial e c) =
      c • (here F).raw (e none) (e (some 0)) (e (some 1)) (e (some 2)) (e (some 3)) := by
  rw [monomial_eq,e.prod_fintype _ (fun _ => pow_zero _)]
  simp only [Fintype.prod_option,Fin.prod_univ_succ,
    map_mul,algHom_C,map_pow,normalizedLocalSubstitution_X,normalizedLocalSubstitution_Y_zero,
    map_zero,zero_add,normalizedLocalSubstitution_Y_succ,Algebra.smul_def,algebraMap_eq,Jet.raw]
  simp [here,mul_assoc]
end Koala73.PinePivot16
end
end

/- PivotRows71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.PinePivot16
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative Module
open scoped Classical
variable {F : Type*} [Field F]
abbrev Row := Σ _d : ℕ, Σ _c : ℕ, Σ _b : ℕ, Σ _a : ℕ, ℕ
def keys (W m : ℕ) : Finset Row :=
  (range (W+1)).sigma fun d => (range (W+1)).sigma fun c =>
    (range (W+1)).sigma fun b => if b+2*c+3*d ≤ W then
      (range m).sigma fun a => range (count W m a b c d) else ∅
theorem card_keys (W m : ℕ) : (keys W m).card = bill W m := by
  simp [keys,bill,card_sigma,apply_ite Finset.card]
theorem key (hw : b+2*c+3*d ≤ W) (hh : h < count W m a b c d) :
    (⟨d,c,b,a,h⟩ : Row) ∈ keys W m := by
  simp only [keys,mem_sigma,mem_range,ite_eq_left hw]
  unfold count at *
  omega
def rowValue (F : Type*) [Field F] (m : ℕ) (i : Row) : LowContactIndex 3 m → F :=
  pull F m ((here F).raw i.2.2.2.2 i.2.2.2.1 i.2.2.1 i.2.1 i.1)
def hull (F : Type*) [Field F] (W m : ℕ) :=
  Submodule.span F (Set.range (fun i : ↥(keys W m) => rowValue F m i.val))
instance (F : Type*) [Field F] (W m : ℕ) : Module.Finite F (hull F W m) :=
  Module.Finite.span_of_finite F (Set.finite_range _)
theorem reach (hw : b+2*c+3*d ≤ W) :
    pull F m ((here F).raw h a b c d) ∈ hull F W m := by
  let S := (hull F W m).comap (pull F m)
  change (here F).raw h a b c d ∈ S
  refine (here_hit F).reduce (m:=m) S ?_ ?_ hw
  · intro r hr
    change pull F m r ∈ hull F W m
    rw [pull_kill hr]
    exact Submodule.zero_mem _
  intro h a b c d hw hh
  exact Submodule.subset_span (s:=Set.range (fun i : ↥(keys W m) => rowValue F m i.val))
    ⟨⟨_,key hw hh⟩,rfl⟩
end Koala73.PinePivot16
end
end

/- PivotRank71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.PinePivot16
open Finset
variable {m B W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative Module
variable {F : Type*} [Field F] {ι κ : Type*} [Fintype κ]
theorem at_zero (Q : DifferentialPolynomial F 3)
    (hw : ∀ u ∈ Q.support, fullDerivativeJetWeight u ≤ W) :
    localConstraintCoordinatesAt m 0 0 Q ∈ hull F W m := by
  rw [←pull_eq,as_sum Q,map_sum,map_sum]
  apply Submodule.sum_mem
  intro e he
  rw [normalized,map_smul]
  apply Submodule.smul_mem
  apply reach
  rw [← weight_eq]
  exact hw _ he
theorem translate (x y : F) (Q : DifferentialPolynomial F 3) :
    localConstraintCoordinatesAt m x y Q =
      localConstraintCoordinatesAt m 0 0 (globalPointTranslation x y Q) := by
  have hc (a b : F) (P : DifferentialPolynomial F 3) :
      localConstraintCoordinatesAt m a b P =
      lowContactCoefficients m (localConstraintAt m a b P) := by
    ext r
    change (unscaledLocalSubstitution 3 a b P).coeff r.val =
      (projectLowContact m (unscaledLocalSubstitution 3 a b P)).coeff r.val
    simp [coeff_projectLowContact,r.property]
  rw [hc,localConstraintAt_eq_zero_globalPointTranslation,hc]
open Filtration
variable {x : ι ↪ F} {y : ι → F} {a : F} {g D : ℕ}
end Koala73.PinePivot16
end
end
end UnitTiny7101
end PackP16Tiny7101

section PackP16Arc064
set_option linter.all false
set_option Elab.async false

-- ArcCurve
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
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
namespace Pine71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

variable {E σ J : Type} [Field E] [Finite σ] {x : σ → E} {n t L : ℕ}
  {P : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}

theorem local_near (h : g ∈ P ⊔ thick x t) (n : ℕ) :
    localSize P x (n+t) ≤ localSize (P ⊔ Ideal.span {g}) x (n+t) + localSize P x n := by
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp h
  have hv' : v ∈ P ⊔ Ideal.span {g} := by
    have hh := (P ⊔ Ideal.span {g}).sub_mem (Ideal.mem_sup_right
      (Ideal.mem_span_singleton_self g)) (Ideal.mem_sup_left hu)
    rwa [←he,add_sub_cancel_left,he] at hh
  have heq : P ⊔ Ideal.span {v} = P ⊔ Ideal.span {g} := by
    apply le_antisymm
    · exact sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv'))
    refine sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    rw [←he]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hu) (Ideal.mem_sup_right
      (Ideal.mem_span_singleton_self v))
  rw [←heq]
  exact local_step P P v x n t Ideal.le_colon hv

theorem local_small (h : g ∈ P ⊔ thick x t) (hn : n < t) :
    localSize P x n = localSize (P ⊔ Ideal.span {g}) x n := by
  have hh : g ∈ P ⊔ thick x (n+1) := (sup_le_sup_left (thick_anti x hn) _) h
  have he : P ⊔ Ideal.span {g} ⊔ thick x (n+1) = P ⊔ thick x (n+1) := by
    rw [sup_right_comm]
    exact sup_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hh))
  rw [localSize,localSize,he]

theorem local_product (h : g ∈ P ⊔ thick x t) (n : ℕ) :
    localSize P x n * t ≤ (n+t)*localSize (P ⊔ Ideal.span {g}) x n := by
  by_cases ht : t = 0
  · rw [ht,mul_zero]
    exact Nat.zero_le _
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < t
    · rw [local_small h hn,mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    have hu := ih (n-t) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hu
    have hw := hu.trans (Nat.mul_le_mul_left n
      (local_mono (P ⊔ Ideal.span {g}) x (Nat.sub_le _ _)))
    have hh := local_near h (n-t)
    rw [Nat.sub_add_cancel (by omega)] at hh
    apply (Nat.mul_le_mul_right t hh).trans
    rw [add_mul,add_mul,mul_comm _ t,add_comm]
    exact Nat.add_le_add_right hw _

theorem site_sum {T : Finset J} {u : J → σ → E} {ord : J → ℕ}
    (hu : Set.InjOn u (T : Set J)) (hv : ∀ z ∈ T, g ∈ P ⊔ thick (u z) (ord z))
    (hl : ∀ z ∈ T, ord z ≤ L) (n : ℕ) :
    (∑ z ∈ T, localSize P (u z) n * ord z) ≤
      (n+L) * volume (P ⊔ Ideal.span {g}) (T.image u) n := by
  rw [volume,sum_image hu,mul_sum]
  refine sum_le_sum fun z hz => ?_
  exact (local_product (hv z hz) n).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left (hl z hz) n))

theorem site_degree {T : Finset J} {u : J → σ → E} {ord : J → ℕ}
    (hu : Set.InjOn u (T : Set J)) (hp : P.IsPrime) (hd : dim P = 1)
    (hg : g ∉ P) (hv : ∀ z ∈ T, g ∈ P ⊔ thick (u z) (ord z))
    (hl : ∀ z ∈ T, ord z ≤ L) (n : ℕ) :
    (∑ z ∈ T, (localSize P (u z) n : ℚ)*ord z) ≤
      ((n:ℚ)+L)*g.totalDegree*(affineHilbertPolynomial P).leadingCoeff := by
  have h₁ : (∑ z ∈ T, (localSize P (u z) n : ℚ)*ord z) ≤
      ((n:ℚ)+L)*volume (P ⊔ Ideal.span {g}) (T.image u) n := by
    exact_mod_cast site_sum hu hv hl n
  obtain ⟨h₂,h₃⟩ := principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime hp hg
    le_rfl
  rw [show (affineHilbertPolynomial P).natDegree = 1 from hd] at h₂ h₃
  have h₄ := volume_dim_zero _ (show dim (P ⊔ Ideal.span {g}) = 0 by exact Nat.eq_zero_of_le_zero h₂)
    (T.image u) n
  rw [mul_assoc]
  refine h₁.trans (mul_le_mul_of_nonneg_left (h₄.trans ?_) (by positivity))
  simpa [Polynomial.leadingCoeff,show (affineHilbertPolynomial P).natDegree = 1 from hd] using h₃

end Pine71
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
namespace Pine71
open Polynomial Filter Koala73.Geometry
open scoped Classical

variable {d t : ℕ} {V F : ℕ → ℕ} {q c : ℚ}

theorem top_difference (m : ℕ) (t c : ℚ) :
    (backwardDifference t (monomial (m+1) c)).coeff m = t*(m+1:ℕ)*c := by
  by_cases h : c = 0
  · simp [h,backwardDifference]
  have H := coeff_backwardDifference_natDegree_sub_one t (monomial (m+1) c)
  simpa only [natDegree_monomial_eq _ h,Nat.succ_sub_one,leadingCoeff_monomial] using H

theorem summation (t : ℚ) (ht : t ≠ 0) (d : ℕ)
    (P : ℚ[X]) (hp : P.natDegree ≤ d) :
    ∃ Q : ℚ[X], Q.natDegree ≤ d+1 ∧ backwardDifference t Q = P ∧
      Q.coeff (d+1) = P.coeff d / (t*(d+1:ℕ)) := by
  induction d using Nat.strong_induction_on generalizing P with
  | ind d ih =>
    let c := P.coeff d / (t*(d+1:ℕ))
    let M := monomial (d+1) c
    let R := P-backwardDifference t M
    have hm : M.natDegree ≤ d+1 := by unfold M; rw [natDegree_monomial];split <;> omega
    have hr : R.natDegree ≤ d :=
      (natDegree_sub_le ..).trans (max_le hp ((natDegree_backwardDifference_le ..).trans (by omega)))
    have hc : R.coeff d = 0 := by
      unfold R M c
      rw [coeff_sub,top_difference,mul_div_cancel₀ _ (mul_ne_zero ht (by positivity)),sub_self]
    by_cases hz : R = 0
    · refine ⟨M,hm,(sub_eq_zero.mp hz).symm,by simp [M,c]⟩
    have hh : R.natDegree < d := lt_of_le_of_ne hr fun e =>
      leadingCoeff_ne_zero.mpr hz (by rw [leadingCoeff,e,hc])
    obtain ⟨L,hL,he,_⟩ := ih (d-1) (by omega) R (by omega)
    refine ⟨M+L,natDegree_add_le_of_degree_le hm (by omega),?_,?_⟩
    · rw [backwardDifference,map_add,add_sub_add_comm,←backwardDifference,←backwardDifference,he]
      exact add_sub_cancel _ _
    rw [coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : L.natDegree < d+1),add_zero]
    simp [M,c]

theorem accumulate (hv : ∀ n, V (n+t) ≤ F (n+t) + V n)
    (hf : Cap F (d-1) c) (ht : 0 < t) (hd : 0 < d)
    (he : c ≤ t * (d:ℚ) * q) : Cap V d q := by
  obtain ⟨Q,hq,hc,hf⟩ := hf
  obtain ⟨P,hp,hP,hP'⟩ := summation t (by positivity) (d-1) Q hq
  rw [Nat.sub_add_cancel hd] at hp hP'
  obtain ⟨N,hN⟩ := eventually_atTop.mp hf
  let diff := fun n : ℕ => (V n : ℚ) - P.eval (n:ℚ)
  obtain ⟨M,hM⟩ := ((Set.finite_Iic (N+t)).image diff).bddAbove
  have hbd (n : ℕ) : diff n ≤ M := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases le_or_gt n (N+t) with hn|hn
      · exact hM (Set.mem_image_of_mem _ (Set.mem_Iic.mpr hn))
      have hvt : (V n:ℚ) ≤ F n + (V (n-t):ℚ) := by
        have a := hv (n-t)
        rw [Nat.sub_add_cancel (by omega : t ≤ n)] at a
        exact_mod_cast a
      have h₁ := hN n (by omega)
      have hh := ih (n-t) (by omega)
      rw [←hP,eval_backwardDifference,←Nat.cast_sub (by omega : t ≤ n)] at h₁
      unfold diff at hh ⊢
      linarith only [hvt,h₁,hh]
  refine ⟨P+C M,natDegree_add_le_of_degree_le hp (by simp),?_,?_⟩
  · rw [coeff_add,coeff_C_of_ne_zero hd.ne',add_zero,hP',div_le_iff₀ (by positivity),mul_comm q]
    exact hc.trans he
  filter_upwards with n
  rw [eval_add,eval_C,add_comm]
  exact sub_le_iff_le_add.mp (hbd n)

end Pine71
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
namespace Pine71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical

variable {E σ J : Type} [Field E] [Finite σ]
  {P : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ} {F G : ℕ → ℕ}

theorem cap_mono (h : Cap F d c) (hg : ∀ n, G n ≤ F n) (hb : c ≤ b) : Cap G d b := by
  obtain ⟨Q,hq,hc,he⟩ := h
  refine ⟨Q,hq,hc.trans hb,?_⟩
  filter_upwards [he] with n hn
  exact (show (G n:ℚ) ≤ F n by exact_mod_cast hg n).trans hn

theorem cap_scale (h : Cap F d c) (l : ℕ) :
    Cap (fun n => l*F n) d (l*c) := by
  obtain ⟨Q,hq,hc,he⟩ := h
  refine ⟨Polynomial.C (l:ℚ) * Q,(Polynomial.natDegree_C_mul_le _ _).trans hq,?_,?_⟩
  · rw [Polynomial.coeff_C_mul]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  filter_upwards [he] with n hn
  rw [Polynomial.eval_mul,Polynomial.eval_C,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

theorem cap_cancel (h : Cap (fun n => l*F n) d c) (hl : 0 < l) (hb : c ≤ l*b) :
    Cap F d b := by
  obtain ⟨Q,hq,hc,he⟩ := h
  refine ⟨Polynomial.C (l:ℚ)⁻¹ * Q,(Polynomial.natDegree_C_mul_le _ _).trans hq,?_,?_⟩
  · rw [Polynomial.coeff_C_mul,inv_mul_le_iff₀ (by positivity)]
    exact hc.trans hb
  filter_upwards [he] with n hn
  rw [Polynomial.eval_mul,Polynomial.eval_C,le_inv_mul_iff₀ (by positivity)]
  rwa [Nat.cast_mul] at hn

def load (P : Ideal (MvPolynomial σ E)) (T : Finset J) (u : J → σ → E)
    (w : J → ℕ) (n : ℕ) := ∑ z ∈ T, w z * localSize P (u z) n

def band (P : Ideal (MvPolynomial σ E)) (T : Finset J) (u : J → σ → E)
    (w v : J → ℕ) (n : ℕ) :=
  ∑ z ∈ T, w z * ∑ i ∈ range (v z), localSize P (u z) (n+i)

omit [Finite σ] in
theorem load_one (h : Set.InjOn u (T : Set J)) :
    load P T u (fun _ => 1) = volume P (T.image u) := by
  funext n
  rw [load,volume,sum_image h]
  simp

omit [Finite σ] in
theorem load_scale (l : ℕ) :
    load P T u (fun z => l*w z) = fun n => l*load P T u w n := by
  funext n
  rw [load,load,mul_sum]
  simp only [mul_assoc]

omit [Finite σ] in
theorem load_mono (hw : ∀ z ∈ T, w z ≤ v z) (n : ℕ) : load P T u w n ≤ load P T u v n :=
  sum_le_sum fun z hz => Nat.mul_le_mul_right _ (hw z hz)

theorem load_subadd (g : MvPolynomial σ E) (n : ℕ) :
    load P T u w n ≤ load (P ⊔ Ideal.span {g}) T u w n + load (P.colon {g}) T u w n := by
  rw [load,load,load,←sum_add_distrib]
  apply sum_le_sum
  intro z _
  rw [←mul_add]
  exact Nat.mul_le_mul_left _ (by
    simpa [volume] using volume_subadd P g {u z} n)

theorem band_ge (n : ℕ) : load P T u (fun z => w z * v z) n ≤ band P T u w v n := by
  apply sum_le_sum
  intro z _
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  have he := sum_le_sum (s := range (v z)) (f := fun _ => localSize P (u z) n)
    (g := fun i => localSize P (u z) (n+i)) (fun i _ => local_mono P (u z) (by omega))
  simpa only [sum_const,card_range,smul_eq_mul] using he

theorem band_step (hv : ∀ z ∈ T, g ∈ P ⊔ thick (u z) (v z)) (hl : ∀ z ∈ T, v z ≤ l)
    (n : ℕ) : band P T u w v (n+1) ≤
      load (P ⊔ Ideal.span {g}) T u w (n+1+l) + band P T u w v n := by
  rw [band,load,band,←sum_add_distrib]
  apply sum_le_sum
  intro z hz
  rw [←mul_add]
  apply Nat.mul_le_mul_left
  have he := sum_range_succ' (fun i => localSize P (u z) (n+i)) (v z)
  rw [sum_range_succ] at he
  have heq : (fun i => localSize P (u z) (n+(i+1))) = (fun i => localSize P (u z) (n+1+i)) := by
    funext i
    rw [show n + (i+1) = n+1+i by omega]
  rw [heq] at he
  simp only [Nat.add_zero] at he
  have hi := local_near (hv z hz) n
  have ht := local_mono (P ⊔ Ideal.span {g}) (u z)
    (show n+v z ≤ n+1+l by have := hl z hz; omega)
  refine Nat.add_le_add_iff_right.mp (show _ + localSize P (u z) n ≤ _ from ?_)
  rw [← he]
  omega

theorem load_cut (hv : ∀ z ∈ T, g ∈ P ⊔ thick (u z) (v z))
    (hd : 0 < d) (h : Cap (load (P ⊔ Ideal.span {g}) T u w) (d-1) c)
    (hb : c ≤ d * b) : Cap (load P T u (fun z => w z * v z)) d b := by
  let l := T.sup v
  have hh : ∀ z ∈ T, v z ≤ l := fun z hz => le_sup hz
  have ha : Cap (band P T u w v) d b :=
    accumulate (t := 1) (F := fun n => load (P ⊔ Ideal.span {g}) T u w (n+l))
      (band_step hv hh) (h.shift l) (by decide) hd (by simpa using hb)
  exact cap_mono ha band_ge le_rfl

end Pine71
end
end

end
end PackP16Arc064

section PackP16Bentcrop6_14
set_option linter.all false
set_option Elab.async false

section UnitBentcrop6_14
-- ArcOrigin
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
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
namespace Pine71
open Finset Polynomial ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open Koala73.Slices.Orbit
open scoped Classical

structure Family where
  r : I → K
  g : Decoders
  labels : Finset K
  many : 1 < labels.card
  mass : ∀ z ∈ labels, 178305 ≤ (marks r (g z)).card
  degree : ∀ {z}, z ∈ labels → (g z).natDegree ≤ 132102
  inj : Set.InjOn g (labels : Set K)

namespace Family
variable (f : Family) {z y : K} {i : I}

theorem distinct (hz : z ∈ f.labels) (hy : y ∈ f.labels) (hne : z ≠ y) :
    f.g z ≠ f.g y := fun h => hne (f.inj hz hy h)

def hits (z : K) := marks f.r (f.g z)
def misses (z : K) := (f.hits z)ᶜ

theorem mem_hits : i ∈ f.hits z ↔ eval (P1.node i) (f.g z) = f.r i := by
  simp only [hits, marks, mem_filter, mem_univ, true_and]

theorem mem_misses : i ∈ f.misses z ↔ eval (P1.node i) (f.g z) ≠ f.r i := by
  rw [misses, mem_compl, mem_hits]

theorem size_misses (hz : z ∈ f.labels) : (f.misses z).card ≤ 83839 := by
  have hh : 178305 ≤ (f.hits z).card := f.mass z hz
  rw [misses, card_compl, IRSProfile.card_index]
  omega

theorem choose_hits (hz : z ∈ f.labels) :
    ∃ s ⊆ f.hits z, s.card = 178305 :=
  exists_subset_card_eq (f.mass z hz)

theorem pair_hits (hz : z ∈ f.labels) (hy : y ∈ f.labels) (hne : z ≠ y) :
    (f.hits z ∩ f.hits y).card ≤ 132102 := by
  have h : (f.hits z ∩ f.hits y).card ≤ (f.g z - f.g y).natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (sub_ne_zero.mpr (f.distinct hz hy hne)) P1.node.injective.injOn
    intro i hi
    rw [eval_sub, f.mem_hits.mp (mem_inter.mp hi).1,
      f.mem_hits.mp (mem_inter.mp hi).2, sub_self]
  exact h.trans ((natDegree_sub_le ..).trans (max_le (f.degree hz) (f.degree hy)))

theorem pair_misses (hz : z ∈ f.labels) (hy : y ∈ f.labels) (hne : z ≠ y) :
    130042 ≤ (f.misses z ∪ f.misses y).card := by
  have h := f.pair_hits hz hy hne
  rw [misses, misses, ← compl_inter, card_compl, IRSProfile.card_index]
  omega

theorem outside_misses (hz : z ∈ f.labels) (hy : y ∈ f.labels) (hne : z ≠ y)
    {zeros : Finset I} (hzero : f.misses y ⊆ zeros) (hsmall : zeros.card ≤ 102342) :
    27692 ≤ (f.misses z \ zeros).card := by
  have h := f.pair_misses hz hy hne
  have sub : f.misses z ∪ f.misses y ⊆ f.misses z \ zeros ∪ zeros := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · by_cases he : i ∈ zeros
      · exact mem_union_right _ he
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,he⟩)
    · exact mem_union_right _ (hzero hi)
  have ht := (card_le_card sub).trans (card_union_le ..)
  omega

theorem pair : ∃ z ∈ f.labels, ∃ y ∈ f.labels, z ≠ y := by
  exact Finset.one_lt_card.mp f.many

end Family

section SiteProduct

variable {E J : Type} [Field E] (x : J → E) (s : Finset J)

def locator : Polynomial E := ∏ i ∈ s, (Polynomial.X - C (x i))

theorem locator_monic : (locator x s).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

theorem locator_ne : locator x s ≠ 0 := (locator_monic x s).ne_zero

theorem locator_degree : (locator x s).natDegree = s.card := by
  unfold locator
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp

theorem locator_eval (hx : Function.Injective x) (i : J) :
    eval (x i) (locator x s) = 0 ↔ i ∈ s := by
  simp [locator, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, hx.eq_iff]

theorem locator_dvd (hx : Function.Injective x) {P : Polynomial E} :
    locator x s ∣ P ↔ ∀ i ∈ s, eval (x i) P = 0 := by
  constructor
  · rintro ⟨F,rfl⟩ i hi
    rw [eval_mul, (locator_eval x s hx i).mpr hi, zero_mul]
  intro h
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    exact pairwise_coprime_X_sub_C hx hij
  intro i hi
  exact dvd_iff_isRoot.mpr (h i hi)

end SiteProduct

namespace Family

variable (f : Family) {z : K}

def missLoc (z : K) : Polynomial K := locator P1.node (f.misses z)

theorem miss_ne (z : K) : f.missLoc z ≠ 0 := locator_ne _ _

theorem miss_eval (z : K) (i : I) :
    eval (P1.node i) (f.missLoc z) = 0 ↔ i ∈ f.misses z :=
  locator_eval P1.node _ P1.node.injective i

theorem miss_degree (hz : z ∈ f.labels) : (f.missLoc z).natDegree ≤ 83839 := by
  rw [missLoc, locator_degree]
  exact f.size_misses hz

theorem interpolate (z : K) (i : I) :
    eval (P1.node i) (f.g z * f.missLoc z) = f.r i * eval (P1.node i) (f.missLoc z) := by
  rw [eval_mul]
  by_cases h : i ∈ f.misses z
  · rw [(f.miss_eval z i).mpr h, mul_zero, mul_zero]
  · rw [not_not.mp (mt f.mem_misses.mpr h)]

end Family

end Pine71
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
namespace Pine71
open Finset Polynomial
open scoped Classical

variable {E J : Type} [Field E] {D a b n : ℕ}
variable {P Q R S : Polynomial E}

/-- The two component weights are zero and D. -/
structure Fit (D n : ℕ) (P Q : Polynomial E) : Prop where
  num : P.natDegree ≤ n
  den : Q = 0 ∨ Q.natDegree + D ≤ n

namespace Fit

theorem mono (h : Fit D a P Q) (hab : a ≤ b) : Fit D b P Q :=
  ⟨h.num.trans hab, h.den.imp_right (fun x => x.trans hab)⟩

theorem neg (h : Fit D a P Q) : Fit D a (-P) (-Q) := by
  exact ⟨by simpa using h.num, by simpa using h.den⟩

theorem lower (h : Fit D a P Q) (hne : Q ≠ 0) : D ≤ a :=
  le_trans (Nat.le_add_left _ _) (h.den.resolve_left hne)

theorem scale (h : Fit D a P Q) (c : E) : Fit D a (C c * P) (C c * Q) := by
  refine ⟨(natDegree_C_mul_le ..).trans h.num, ?_⟩
  rcases h.den with hq|hq
  · exact Or.inl (by rw [hq,mul_zero])
  exact Or.inr (le_trans (Nat.add_le_add_right (natDegree_C_mul_le ..) _) hq)

theorem sub (h : Fit D a P Q) (g : Fit D a R S) : Fit D a (P-R) (Q-S) := by
  refine ⟨(natDegree_sub_le ..).trans (max_le h.num g.num), ?_⟩
  rcases h.den with hq|hq
  · rw [hq, zero_sub, natDegree_neg, neg_eq_zero]
    exact g.den
  rcases g.den with hs|hs
  · rw [hs, sub_zero]
    exact .inr hq
  right
  have h' := natDegree_sub_le Q S
  omega

theorem mul (h : Fit D a P Q) (A : Polynomial E) :
    Fit D (a+A.natDegree) (P*A) (Q*A) := by
  refine ⟨(natDegree_mul_le ..).trans (Nat.add_le_add_right h.num _), ?_⟩
  rcases h.den with hq | hq
  · exact Or.inl (by rw [hq,zero_mul])
  right
  have := show (Q*A).natDegree ≤ Q.natDegree + A.natDegree from natDegree_mul_le
  omega

theorem step (h : Fit D a P Q) (x : E) :
    Fit D (a+1) (P*(Polynomial.X-C x)) (Q*(Polynomial.X-C x)) := by
  have hg : (Polynomial.X-C x).natDegree = 1 := Polynomial.natDegree_X_sub_C x
  exact (h.mul _).mono (Nat.add_le_add_left hg.le _)

theorem det (h : Fit D a P Q) (g : Fit D b R S) (hne : P*S-Q*R ≠ 0) :
    (P*S-Q*R).natDegree + D ≤ a+b := by
  have hp := h.num
  have hr := g.num
  have ht := natDegree_sub_le (P*S) (Q*R)
  have h₁ := show (P*S).natDegree ≤ P.natDegree + S.natDegree from natDegree_mul_le
  have h₂ := show (Q*R).natDegree ≤ Q.natDegree + R.natDegree from natDegree_mul_le
  rcases h.den with hq | hq <;> rcases g.den with hs | hs
  · simp [hq,hs] at hne
  · rw [hq,zero_mul,sub_zero]
    omega
  · rw [hs,mul_zero,zero_sub,natDegree_neg]
    omega
  · omega

end Fit

def Matches (x w : J → E) (s : Finset J) (P Q : Polynomial E) : Prop :=
  ∀ i ∈ s, eval (x i) P = w i * eval (x i) Q

variable {x w : J → E} {s : Finset J}

structure Duo (x w : J → E) (s : Finset J) (D : ℕ) where
  P : Polynomial E
  Q : Polynomial E
  R : Polynomial E
  S : Polynomial E
  a : ℕ
  b : ℕ
  fitL : Fit D a P Q
  fitR : Fit D b R S
  sum : a+b = D+s.card
  det : P*S-Q*R = locator x s
  left : Matches x w s P Q
  right : Matches x w s R S

namespace Duo

variable (d : Duo x w s D)

def swap : Duo x w s D where
  P := d.R
  Q := d.S
  R := -d.P
  S := -d.Q
  a := d.b
  b := d.a
  fitL := d.fitR
  fitR := d.fitL.neg
  sum := (add_comm ..).trans d.sum
  det := by rw [← d.det]; ring
  left := d.right
  right := by
    intro i hi
    rw [eval_neg,eval_neg,d.left i hi,mul_neg]

def diff (x v : E) (P Q : Polynomial E) := eval x P - v * eval x Q

theorem diff_ne (hx : Function.Injective x) {i : J} (hi : i ∉ s) :
    diff (x i) (w i) d.P d.Q ≠ 0 ∨ diff (x i) (w i) d.R d.S ≠ 0 := by
  by_contra! h
  have h₁ := sub_eq_zero.mp h.1
  have h₂ := sub_eq_zero.mp h.2
  apply hi
  apply (locator_eval x s hx i).mp
  rw [← d.det, eval_sub, eval_mul, eval_mul, h₁, h₂]
  ring

def addLeft {i : J} (hi : i ∉ s) (c : E)
    (hc : diff (x i) (w i) d.R d.S = c * diff (x i) (w i) d.P d.Q)
    (hab : c = 0 ∨ d.a ≤ d.b) : Duo x w (insert i s) D where
  P := d.P * (Polynomial.X-C (x i))
  Q := d.Q * (Polynomial.X-C (x i))
  R := d.R-C c*d.P
  S := d.S-C c*d.Q
  a := d.a+1
  b := d.b
  fitL := d.fitL.step _
  fitR := by
    apply d.fitR.sub
    rcases hab with hc|hle
    · simp only [hc, map_zero, zero_mul]
      exact ⟨by simp, .inl rfl⟩
    · exact (d.fitL.scale _).mono hle
  sum := by
    rw [card_insert_of_notMem hi]
    have := d.sum
    omega
  det := by
    rw [locator,prod_insert hi,← locator,← d.det]
    ring
  left := by
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · simp
    · rw [eval_mul,eval_mul,d.left j hj,mul_assoc]
  right := by
    intro j hj
    rw [eval_sub,eval_sub,eval_mul,eval_mul,eval_C]
    rcases mem_insert.mp hj with rfl|hj
    · unfold diff at hc
      linear_combination hc
    · rw [d.right j hj,d.left j hj]
      ring

include d in
theorem extend {i : J} (hi : i ∉ s) :
    Nonempty (Duo x w (insert i s) D) := by
  let u := diff (x i) (w i) d.P d.Q
  let v := diff (x i) (w i) d.R d.S
  have neg : diff (x i) (w i) d.swap.R d.swap.S = -u := by
    simp only [swap, diff, u, eval_neg, mul_neg]
    ring
  by_cases hv : v = 0
  · exact ⟨d.addLeft hi 0 (by rw [zero_mul]; exact hv) (.inl rfl)⟩
  by_cases hu : u = 0
  · exact ⟨d.swap.addLeft hi 0 (by rw [neg, hu, neg_zero, zero_mul]) (.inl rfl)⟩
  rcases Nat.le_total d.a d.b with h|h
  · exact ⟨d.addLeft hi (v/u) (div_mul_cancel₀ v hu).symm (.inr h)⟩
  · exact ⟨d.swap.addLeft hi (-u/v) (neg.trans (div_mul_cancel₀ (-u) hv).symm) (.inr h)⟩

theorem exists_duo (x w : J → E) (s : Finset J) (D : ℕ) :
    Nonempty (Duo x w s D) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⟨1,0,0,1,0,D,⟨by simp, .inl rfl⟩, ⟨by simp, .inr (by simp)⟩,
      by simp, by simp [locator], ?_, ?_⟩⟩ <;> intro i hi <;> simp at hi
  | @insert i s hi ih =>
    obtain ⟨d⟩ := ih
    exact d.extend hi

theorem ordered (x w : J → E) (s : Finset J) (D : ℕ) :
    ∃ d : Duo x w s D, d.a ≤ d.b := by
  obtain ⟨d⟩ := exists_duo x w s D
  rcases Nat.le_total d.a d.b with h|h
  · exact ⟨d,h⟩
  · exact ⟨d.swap,h⟩

end Duo
end Pine71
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

namespace Pine71
open Finset Polynomial
open scoped Classical

variable {E J : Type} [Field E] {D a b n : ℕ} {x w : J → E} {s : Finset J}
variable {P Q R S A B : Polynomial E}

def Small (a n : ℕ) (P : Polynomial E) : Prop :=
  P = 0 ∨ P.natDegree + a ≤ n

theorem Small.le (h : Small a n P) (hp : P ≠ 0) : a ≤ n :=
  le_trans (Nat.le_add_left _ _) (h.resolve_left hp)

theorem Small.mul (h : Small a n P) (Q : Polynomial E) :
    Small a (n+Q.natDegree) (P*Q) := by
  rcases h with rfl|h
  · exact Or.inl (zero_mul _)
  right
  have hh : (P*Q).natDegree ≤ P.natDegree+Q.natDegree := natDegree_mul_le
  omega

theorem Matches.det_dvd (h : Matches x w s P Q) (g : Matches x w s R S)
    (hx : Function.Injective x) : locator x s ∣ P*S-Q*R := by
  apply (locator_dvd x s hx).mpr
  intro i hi
  rw [eval_sub,eval_mul,eval_mul,h i hi,g i hi]
  ring

namespace Duo

variable (d : Duo x w s D)

theorem det_ne : d.P*d.S-d.Q*d.R ≠ 0 := d.det.symm ▸ locator_ne x s

include d in
theorem clean (hx : Function.Injective x) {i : J} (hi : i ∈ s) :
    eval (x i) d.Q ≠ 0 ∨ eval (x i) d.S ≠ 0 := by
  by_contra! hn
  have hq := dvd_iff_isRoot.mpr (show IsRoot d.Q (x i) from hn.1)
  have hs := dvd_iff_isRoot.mpr (show IsRoot d.S (x i) from hn.2)
  have hp := dvd_iff_isRoot.mpr (show IsRoot d.P (x i) by
    rw [IsRoot,d.left i hi,hn.1,mul_zero])
  have hr := dvd_iff_isRoot.mpr (show IsRoot d.R (x i) by
    rw [IsRoot,d.right i hi,hn.2,mul_zero])
  have hd : (Polynomial.X-C (x i)) * (Polynomial.X-C (x i)) ∣ locator x s :=
    d.det ▸ dvd_sub (mul_dvd_mul hp hs) (mul_dvd_mul hq hr)
  have dec : locator x s = (Polynomial.X-C (x i))*locator x (s.erase i) :=
    (Finset.mul_prod_erase _ (fun j => Polynomial.X-C (x j)) hi).symm
  rw [dec,mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at hd
  exact notMem_erase i s ((locator_eval x (s.erase i) hx i).mp (dvd_iff_isRoot.mp hd))

theorem solve (hx : Function.Injective x)
    (h : Matches x w s P Q) (hn : Fit D n P Q) :
    ∃ A B : Polynomial E, Small d.a n A ∧ Small d.b n B ∧
      P = A*d.P+B*d.R ∧ Q = A*d.Q+B*d.S := by
  obtain ⟨A,hA⟩ := h.det_dvd d.right hx
  obtain ⟨B,hB⟩ := d.left.det_dvd h hx
  have h0 := locator_ne x s
  have ht := d.sum
  refine ⟨A,B,?_,?_,?_,?_⟩
  · by_cases ha : A = 0
    · exact .inl ha
    right
    have hc := hn.det d.fitR (by rw [hA]; exact mul_ne_zero h0 ha)
    rw [hA,natDegree_mul h0 ha,locator_degree] at hc
    omega
  · by_cases hb : B = 0
    · exact .inl hb
    right
    have hc := d.fitL.det hn (by rw [hB]; exact mul_ne_zero h0 hb)
    rw [hB,natDegree_mul h0 hb,locator_degree] at hc
    omega
  · apply mul_left_cancel₀ h0
    rw [mul_add,← mul_assoc,← mul_assoc _ B,← hA,← hB,← d.det]
    ring
  · apply mul_left_cancel₀ h0
    rw [mul_add,← mul_assoc,← mul_assoc _ B,← hA,← hB,← d.det]
    ring

theorem independent (hp : A*d.P+B*d.R = 0) (hq : A*d.Q+B*d.S = 0) :
    A = 0 ∧ B = 0 := by
  constructor
  · apply mul_right_cancel₀ d.det_ne
    rw [zero_mul]
    linear_combination d.S * hp - d.R * hq
  · apply mul_right_cancel₀ d.det_ne
    rw [zero_mul]
    linear_combination d.P * hq - d.Q * hp

theorem bound (hx : Function.Injective x)
    (hm : Matches x w s P Q) (hn : Fit D n P Q)
    (gm : Matches x w s R S) (gn : Fit D n R S) (hne : P*S-Q*R ≠ 0) :
    d.a ≤ n ∧ d.b ≤ n := by
  obtain ⟨A,B,ha,hb,hp,hq⟩ := d.solve hx hm hn
  obtain ⟨A',B',ha',hb',hr,hs⟩ := d.solve hx gm gn
  rw [hp,hq,hr,hs] at hne
  constructor
  · by_contra! hn'
    have h0 : A = 0 := Classical.byContradiction (fun h => hn'.not_ge (ha.le h))
    have h1 : A' = 0 := Classical.byContradiction (fun h => hn'.not_ge (ha'.le h))
    apply hne
    rw [h0,h1]
    ring
  · by_contra! hn'
    have h0 : B = 0 := Classical.byContradiction (fun h => hn'.not_ge (hb.le h))
    have h1 : B' = 0 := Classical.byContradiction (fun h => hn'.not_ge (hb'.le h))
    apply hne
    rw [h0,h1]
    ring

theorem restrict_bound (hx : Function.Injective x)
    {t : Finset J} (d' : Duo x w t D) (ht : t ⊆ s) :
    d'.a ≤ max d.a d.b ∧ d'.b ≤ max d.a d.b := by
  exact d'.bound hx (fun i hi => d.left i (ht hi)) (d.fitL.mono (le_max_left ..))
    (fun i hi => d.right i (ht hi)) (d.fitR.mono (le_max_right ..)) d.det_ne

end Duo
end Pine71
end
end

end
end UnitBentcrop6_14

section UnitArc178
-- ArcHeight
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
namespace Pine71
open Finset Polynomial ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

theorem locator_simple {E J : Type} [Field E] (x : J → E) (s : Finset J)
    (hx : Function.Injective x) {i : J} (hi : i ∈ s) :
    ¬ (Polynomial.X-C (x i))*(Polynomial.X-C (x i)) ∣ locator x s := by
  intro hd
  have dec : locator x s = (Polynomial.X-C (x i))*locator x (s.erase i) :=
    (Finset.mul_prod_erase _ (fun j => Polynomial.X-C (x j)) hi).symm
  rw [dec,mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at hd
  exact notMem_erase i s ((locator_eval x (s.erase i) hx i).mp (dvd_iff_isRoot.mp hd))

namespace Family

variable (f : Family) {z y : K}

theorem fits (hz : z ∈ f.labels) :
    Fit 132102 215941 (f.g z*f.missLoc z) (f.missLoc z) := by
  have h := f.miss_degree hz
  refine ⟨natDegree_mul_le.trans ?_, .inr (by omega)⟩
  have := f.degree hz
  omega

theorem fits_matches (z : K) :
    Matches P1.node f.r univ (f.g z*f.missLoc z) (f.missLoc z) :=
  fun i _ => f.interpolate z i

theorem independent (hz : z ∈ f.labels) (hy : y ∈ f.labels) (hne : z ≠ y) :
    f.g z*f.missLoc z * f.missLoc y - f.missLoc z * (f.g y*f.missLoc y) ≠ 0 := by
  rw [show f.g z*f.missLoc z * f.missLoc y - f.missLoc z * (f.g y*f.missLoc y) =
    (f.g z - f.g y)*f.missLoc z*f.missLoc y by ring]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (f.distinct hz hy hne)) (f.miss_ne z))
    (f.miss_ne y)

structure Basis extends Duo P1.node f.r univ 132102 where
  d : ℕ
  leftSize : a + d = 197123
  rightSize : b = 197123 + d
  range : d ≤ 18818

theorem basis : Nonempty f.Basis := by
  obtain ⟨b,hle⟩ := Duo.ordered P1.node f.r univ 132102
  obtain ⟨z,hz,y,hy,hne⟩ := f.pair
  have bound := b.bound P1.node.injective (f.fits_matches z) (f.fits hz)
    (f.fits_matches y) (f.fits hy) (f.independent hz hy hne)
  have ht := b.sum
  rw [card_univ, IRSProfile.card_index] at ht
  exact ⟨⟨b,b.b-197123,by omega,by omega, by omega⟩⟩

theorem one_simple_root {i : I} (hi : i ∈ f.misses z) :
    ¬ (Polynomial.X-C (P1.node i))*(Polynomial.X-C (P1.node i)) ∣ f.missLoc z := by
  exact locator_simple P1.node _ P1.node.injective hi

theorem simple_defect {i : I} (hi : i ∈ f.misses z) :
    ¬ (Polynomial.X-C (P1.node i))*(Polynomial.X-C (P1.node i)) ∣
      f.g z * f.missLoc z - C (f.r i) * f.missLoc z := by
  intro hd
  rw [← sub_mul] at hd
  have hpr := prime_X_sub_C (P1.node i)
  have hn : ¬ Polynomial.X-C (P1.node i) ∣ f.g z-C (f.r i) := by
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_C, sub_eq_zero]
    exact f.mem_misses.mp hi
  obtain ⟨T,hT⟩ := dvd_iff_isRoot.mpr ((f.miss_eval z i).mpr hi)
  rw [hT, mul_left_comm, mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at hd
  have hc := (hpr.dvd_or_dvd hd).resolve_left hn
  apply f.one_simple_root hi
  rw [hT]
  exact mul_dvd_mul_left _ hc

end Family

namespace Family.Basis

variable {f : Family} (b : f.Basis) {z : K}

structure Locator (z : K) where
  L : Polynomial K
  M : Polynomial K
  smallL : Small b.a 215941 L
  smallM : Small b.b 215941 M
  numerator : f.g z * f.missLoc z = L*b.P + M*b.R
  denominator : f.missLoc z = L*b.Q + M*b.S

theorem exists_locator (hz : z ∈ f.labels) : Nonempty (b.Locator z) := by
  obtain ⟨L,M,hL,hM,hp,hq⟩ :=
    b.solve P1.node.injective (f.fits_matches z) (f.fits hz)
  exact ⟨⟨L,M,hL,hM,hp,hq⟩⟩

namespace Locator
variable {b} (h : b.Locator z)

theorem ne : h.L ≠ 0 ∨ h.M ≠ 0 := by
  by_contra! hn
  exact f.miss_ne z (by rw [h.denominator, hn.1,hn.2,zero_mul,zero_add,zero_mul])

theorem at_miss {i : I} (hi : i ∈ f.misses z) :
    eval (P1.node i) h.L ≠ 0 ∨ eval (P1.node i) h.M ≠ 0 := by
  by_contra! hn
  have hl := dvd_iff_isRoot.mpr (show IsRoot h.L (P1.node i) from hn.1)
  have hm := dvd_iff_isRoot.mpr (show IsRoot h.M (P1.node i) from hn.2)
  have hb (P Q : Polynomial K) (hv : Matches P1.node f.r univ P Q) :
      (Polynomial.X-C (P1.node i)) ∣ P-C (f.r i)*Q := by
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_mul, eval_C, hv i (mem_univ _), sub_self]
  apply f.simple_defect hi
  rw [h.numerator,h.denominator, show h.L*b.P + h.M*b.R -
      C (f.r i)*(h.L*b.Q + h.M*b.S) =
      h.L*(b.P-C (f.r i)*b.Q)+h.M*(b.R-C (f.r i)*b.S) by ring]
  exact dvd_add (mul_dvd_mul hl (hb _ _ b.left)) (mul_dvd_mul hm (hb _ _ b.right))

end Locator
end Family.Basis
end Pine71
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
namespace Pine71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E : Type} [Field E] {f : Family} {z : K} {b : f.Basis}

def translate (ρ : K →+* E) (u : E) (P : Polynomial K) :=
  taylor u (P.map ρ)

variable (ρ : K →+* E) (u : E) (P Q : Polynomial K)

theorem translate_degree : (translate ρ u P).natDegree = P.natDegree := by
  rw [translate,natDegree_taylor,natDegree_map]

theorem translate_mul : translate ρ u (P*Q) = translate ρ u P * translate ρ u Q := by
  rw [translate,Polynomial.map_mul,taylor_mul]
  rfl

theorem translate_sub : translate ρ u (P-Q) = translate ρ u P - translate ρ u Q := by
  rw [translate,Polynomial.map_sub,map_sub]
  rfl

theorem translate_neg : translate ρ u (-P) = -translate ρ u P := by
  rw [translate,Polynomial.map_neg,map_neg]
  rfl

theorem translate_eval (v : K) :
    eval (ρ v-u) (translate ρ u P) = ρ (eval v P) := by
  rw [translate,taylor_apply, eval_comp,eval_add,eval_X,eval_C,sub_add_cancel,
    eval_map_apply]

namespace Family

def hitLoc (f : Family) (z : K) := locator P1.node (f.hits z)

theorem cover (f : Family) (z : K) :
    f.missLoc z * f.hitLoc z = locator P1.node univ := by
  unfold missLoc hitLoc locator misses
  rw [mul_comm]
  exact prod_mul_prod_compl _ _

namespace Basis.Locator

variable (l : b.Locator z)

theorem splitL : b.P - f.g z * b.Q = f.hitLoc z * l.M := by
  apply mul_left_cancel₀ (f.miss_ne z)
  rw [← mul_assoc,f.cover,← b.det]
  linear_combination b.P * l.denominator - b.Q * l.numerator

theorem splitR : b.R - f.g z * b.S = f.hitLoc z * (-l.L) := by
  apply mul_left_cancel₀ (f.miss_ne z)
  rw [← mul_assoc,f.cover,← b.det]
  linear_combination b.R * l.denominator - b.S * l.numerator

theorem heightM : l.M.natDegree + b.d ≤ 18818 := by
  have := b.rightSize
  rcases l.smallM with h|h
  · rw [h,natDegree_zero,zero_add]
    exact b.range
  omega

theorem heightL : l.L.natDegree ≤ 18818 + b.d := by
  have := b.leftSize
  rcases l.smallL with h|h
  · rw [h,natDegree_zero]
    omega
  omega

theorem miss_proportional {i : I} (hi : i ∈ f.misses z) :
    ∃ c : K, c ≠ 0 ∧ eval (P1.node i) l.M = c * eval (P1.node i) b.Q ∧
      -eval (P1.node i) l.L = c * eval (P1.node i) b.S := by
  let a := P1.node i
  have hid : eval a l.L * eval a b.Q + eval a l.M * eval a b.S = 0 := by
    have h := (f.miss_eval z i).mpr hi
    rw [l.denominator,eval_add,eval_mul,eval_mul] at h
    exact h
  have hne := l.at_miss hi
  rcases b.clean P1.node.injective (mem_univ i) with h|h
  · have hm : eval a l.M ≠ 0 := by
      intro h0
      rw [h0,zero_mul,add_zero] at hid
      exact hne.elim (fun h' => h' ((mul_eq_zero.mp hid).resolve_right h)) (fun h' => h' h0)
    refine ⟨eval a l.M / eval a b.Q,div_ne_zero hm h,(div_mul_cancel₀ _ h).symm,?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff h]
    rw [neg_mul]
    exact (eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hid)).symm
  · have hl : eval a l.L ≠ 0 := by
      intro h0
      rw [h0,zero_mul,zero_add] at hid
      exact hne.elim (fun h' => h' h0) (fun h' => h' ((mul_eq_zero.mp hid).resolve_right h))
    refine ⟨-eval a l.L / eval a b.S,div_ne_zero (neg_ne_zero.mpr hl) h,?_,
      (div_mul_cancel₀ _ h).symm⟩
    rw [div_mul_eq_mul_div,eq_div_iff h,neg_mul]
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hid)

end Basis.Locator
end Family
end Pine71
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
namespace Pine71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F J : Type} [Field E] [Field F] {x w : J → E} {s : Finset J}
  {D a b n : ℕ} {P Q R S : Polynomial E}

def nodeAt (ρ : K →+* E) (u : E) (i : I) := ρ (P1.node i)-u

theorem nodeAt_inj (ρ : K →+* E) (u : E) : Function.Injective (nodeAt ρ u) :=
  fun _ _ h => P1.node.injective (ρ.injective (sub_left_inj.mp h))

def move (ρ : K →+* E) (u : E) : Polynomial K →+* Polynomial E :=
  (taylorAlgHom u).toRingHom.comp (Polynomial.mapRingHom ρ)

theorem move_line (ρ : K →+* E) (u : E) (a : K) :
    move ρ u (Polynomial.X-C a) = Polynomial.X-C (ρ a-u) := by
  have hm : ∀ P, move ρ u P = translate ρ u P := fun _ => rfl
  rw [hm,translate,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,map_sub,
    taylor_X,taylor_C,map_sub]
  ring

namespace Duo

def rebase (d : Duo x w s D) (T : Polynomial E →+* Polynomial F)
    (ρ : E →+* F) (y : J → F)
    (hdeg : ∀ U, (T U).natDegree = U.natDegree)
    (hline : ∀ i, T (Polynomial.X-C (x i)) = Polynomial.X-C (y i))
    (heval : ∀ i U, eval (y i) (T U) = ρ (eval (x i) U)) :
    Duo y (ρ ∘ w) s D where
  P := T d.P
  Q := T d.Q
  R := T d.R
  S := T d.S
  a := d.a
  b := d.b
  fitL := by
    refine ⟨by rw [hdeg];exact d.fitL.num,?_⟩
    rw [hdeg]
    exact d.fitL.den.imp_left fun h => by rw [h,map_zero]
  fitR := by
    refine ⟨by rw [hdeg];exact d.fitR.num,?_⟩
    rw [hdeg]
    exact d.fitR.den.imp_left fun h => by rw [h,map_zero]
  sum := d.sum
  det := by
    rw [←map_mul,←map_mul,←map_sub,d.det,locator,locator,map_prod]
    exact prod_congr rfl fun i _ => hline i
  left := fun i hi => by rw [heval,heval,d.left i hi,map_mul,Function.comp_apply]
  right := fun i hi => by rw [heval,heval,d.right i hi,map_mul,Function.comp_apply]

def lift (d : Duo x w s D) (ρ : E →+* F) : Duo (ρ ∘ x) (ρ ∘ w) s D :=
  d.rebase (Polynomial.mapRingHom ρ) ρ (ρ ∘ x) (fun _ => natDegree_map ρ)
    (fun i => by
      change (Polynomial.X-C (x i)).map ρ = _
      rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,Function.comp_apply])
    (fun i _ => eval_map_apply ρ (x i))

def shift {w : I → K} {s : Finset I} (d : Duo P1.node w s D)
    (ρ : K →+* E) (u : E) : Duo (nodeAt ρ u) (ρ ∘ w) s D :=
  d.rebase (move ρ u) ρ (nodeAt ρ u) (translate_degree ρ u)
    (fun i => move_line ρ u (P1.node i)) (fun i U => translate_eval ρ u U (P1.node i))

end Duo

theorem Fit.combine (h : Fit D a P Q) (g : Fit D b R S) (A B : Polynomial E)
    (ha : a+A.natDegree ≤ n) (hb : b+B.natDegree ≤ n) :
    Fit D n (P*A+R*B) (Q*A+S*B) := by
  simpa only [sub_neg_eq_add] using ((h.mul A).mono ha).sub ((g.mul B).mono hb).neg

theorem Matches.combine (h : Matches x w s P Q) (g : Matches x w s R S)
    (A B : Polynomial E) :
    Matches x w s (P*A+R*B) (Q*A+S*B) := by
  intro i hi
  simp only [eval_add,eval_mul,h i hi,g i hi]
  ring

variable [Fintype J] [DecidableEq J]

theorem drop_sites (hx : Function.Injective x) (h : Matches x w univ P Q)
    (hg : Fit D n P Q) (hq : Q ≠ 0) (hs : ∀ i, i ∈ s ↔ eval (x i) Q ≠ 0) :
    ∃ U V, P = locator x sᶜ * U ∧ Q = locator x sᶜ * V ∧
      Matches x w s U V ∧ Fit D (n-sᶜ.card) U V ∧ sᶜ.card ≤ n := by
  obtain ⟨V,hV⟩ := (locator_dvd x sᶜ hx (P:=Q)).mpr (fun i hi =>
    not_not.mp (mt (hs i).mpr (mem_compl.mp hi)))
  obtain ⟨U,hU⟩ := (locator_dvd x sᶜ hx (P:=P)).mpr (fun i hi => by
    rw [h i (mem_univ i),hV,eval_mul,(locator_eval x sᶜ hx i).mpr hi,zero_mul,mul_zero])
  have hne : V ≠ 0 := fun hh => hq (by rw [hV,hh,mul_zero])
  have hb := hg.den.resolve_left hq
  rw [hV,natDegree_mul (locator_ne _ _) hne,locator_degree] at hb
  refine ⟨U,V,hU,hV,?_,⟨?_,.inr (by omega)⟩,by omega⟩
  · intro i hi
    have hn : eval (x i) (locator x sᶜ) ≠ 0 := fun e =>
      (mem_compl.mp ((locator_eval x sᶜ hx i).mp e)) hi
    apply mul_left_cancel₀ hn
    rw [←eval_mul,←hU,h i (mem_univ i),hV,eval_mul,mul_left_comm]
  · by_cases hu : U = 0
    · rw [hu,natDegree_zero];omega
    have h' := hg.num
    rw [hU,natDegree_mul (locator_ne _ _) hu,locator_degree] at h'
    omega

end Pine71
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
namespace Pine71
open Polynomial Finset
open scoped Classical

variable {E F J : Type} [Field E] [Field F] [Fintype J] [DecidableEq J] {x w : J → E}
  {s : Finset J} {D n t k : ℕ}

namespace Duo
variable (d : Duo x w univ D) (g : Duo x w s D) (ρ : E →+* F) (A B : Polynomial F)

def mixP : Polynomial F := d.P.map ρ*A+d.R.map ρ*B
def mixQ : Polynomial F := d.Q.map ρ*A+d.S.map ρ*B

def retained : Finset J := univ.filter fun i => eval (ρ (x i)) (d.mixQ ρ A B) ≠ 0

theorem mem_retained (i : J) : i ∈ d.retained ρ A B ↔
    eval (ρ (x i)) (d.mixQ ρ A B) ≠ 0 := by simp only [retained,mem_filter,mem_univ,true_and]

structure Residual (d : Duo x w univ D) (g : Duo x w s D) (ρ : E →+* F)
    (A B : Polynomial F) (t : ℕ) where
  L : Polynomial F
  M : Polynomial F
  capL : L.natDegree ≤ t
  capM : M.natDegree ≤ t
  num : d.mixP ρ A B = locator (ρ ∘ x) sᶜ * (L*g.P.map ρ + M*g.R.map ρ)
  den : d.mixQ ρ A B = locator (ρ ∘ x) sᶜ * (L*g.Q.map ρ + M*g.S.map ρ)
  sites : ∀ i ∈ s, eval (ρ (x i)) (d.mixQ ρ A B) ≠ 0

theorem residual (hx : Function.Injective x) (hg : g.a ≤ g.b)
    (ha : d.a+A.natDegree ≤ n) (hb : d.b+B.natDegree ≤ n)
    (hq : d.mixQ ρ A B ≠ 0) (hs : s = d.retained ρ A B) :
    ∃ t, t+g.a+sᶜ.card = n ∧ Nonempty (d.Residual g ρ A B t) := by
  have hin := ρ.injective.comp hx
  have htm : Matches (ρ ∘ x) (ρ ∘ w) univ (d.mixP ρ A B) (d.mixQ ρ A B) :=
    (d.lift ρ).left.combine (d.lift ρ).right A B
  have htf : Fit D n (d.mixP ρ A B) (d.mixQ ρ A B) :=
    (d.lift ρ).fitL.combine (d.lift ρ).fitR A B ha hb
  have hmem : ∀ i, i ∈ s ↔ eval ((ρ ∘ x) i) (d.mixQ ρ A B) ≠ 0 :=
    fun i => hs.symm ▸ d.mem_retained ρ A B i
  obtain ⟨U,V,hU,hV,hm,hf,hc⟩ := drop_sites hin htm htf hq hmem
  obtain ⟨L,M,hL,hM,hu,hv⟩ := (g.lift ρ).solve hin hm hf
  change Small g.a (n-sᶜ.card) L at hL
  change Small g.b (n-sᶜ.card) M at hM
  have hne : L ≠ 0 ∨ M ≠ 0 := by
    by_contra! hh
    apply hq
    rw [hV,hv,hh.1,hh.2,zero_mul,zero_mul,zero_add,mul_zero]
  have hc' : g.a ≤ n-sᶜ.card := hne.elim (fun h => hL.le h) (fun h => hg.trans (hM.le h))
  refine ⟨n-sᶜ.card-g.a,by omega,⟨⟨L,M,?_,?_,?_,?_,fun i hi => (hmem i).mp hi⟩⟩⟩
  · rcases hL with h|h
    · rw [h,natDegree_zero];omega
    omega
  · rcases hM with h|h
    · rw [h,natDegree_zero];omega
    omega
  · rw [hU,hu]
    rfl
  · rw [hV,hv]
    rfl

end Duo
end Pine71
end
end

end
end UnitArc178

section UnitBentcrop6_16
-- ArcTables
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
namespace Pine71

open Polynomial
open scoped Classical

variable {E : Type} [Field E] {a b d k m n y : ℕ}
variable {V W L M R S A B : Polynomial E}

def Approx (V W : Polynomial E) (d y : ℕ) (L M : Polynomial E) : Prop :=
  (L ≠ 0 ∨ M ≠ 0) ∧ L.natDegree < y+d ∧ M.natDegree+d < y ∧
    Polynomial.X^(2*y) ∣ V*L+W*M

theorem small_power {f : Polynomial E} (hd : f.natDegree < n)
    (h : Polynomial.X^n ∣ f) : f = 0 := by
  by_contra hn
  have he := Polynomial.natDegree_le_of_dvd h hn
  rw [natDegree_X_pow] at he
  exact hd.not_ge he

theorem order_cancel_degree {f g : Polynomial E} (hg : g ≠ 0)
    (hd : g.natDegree + m ≤ n) (h : Polynomial.X^n ∣ g*f) :
    Polynomial.X^m ∣ f := by
  by_cases hf : f = 0
  · rw [hf]; exact dvd_zero _
  have h₁ : n ≤ (g*f).rootMultiplicity 0 :=
    (le_rootMultiplicity_iff (mul_ne_zero hg hf)).mpr (by simpa using h)
  rw [rootMultiplicity_mul (mul_ne_zero hg hf)] at h₁
  have h₂ : g.rootMultiplicity 0 ≤ g.natDegree := by
    have hx : (Polynomial.X : Polynomial E)^(g.rootMultiplicity 0) ∣ g := by
      simpa using ((le_rootMultiplicity_iff hg (a := 0)).mp le_rfl)
    simpa only [natDegree_X_pow] using Polynomial.natDegree_le_of_dvd hx hg
  have h₃ : m ≤ f.rootMultiplicity 0 := by omega
  simpa using (le_rootMultiplicity_iff hf).mp h₃

theorem same_ray (hv : ¬ Polynomial.X ∣ V)
    (hL : Polynomial.X^n ∣ V*L+W*M) (hR : Polynomial.X^n ∣ V*R+W*S)
    (hs : L.natDegree+S.natDegree < n) (hr : M.natDegree+R.natDegree < n) :
    L*S = M*R := by
  apply sub_eq_zero.mp
  apply small_power (lt_of_le_of_lt (natDegree_sub_le _ _)
    (max_lt (natDegree_mul_le.trans_lt hs) (natDegree_mul_le.trans_lt hr)))
  apply prime_X.pow_dvd_of_dvd_mul_left n hv
  rw [show V * (L*S-M*R) = (V*L+W*M)*S-(V*R+W*S)*M by ring]
  exact dvd_sub (dvd_mul_of_dvd_left hL _) (dvd_mul_of_dvd_left hR _)

namespace Approx

theorem nonzero (h : Approx V W d y L M)
    (hv : ¬Polynomial.X ∣ V) (hw : ¬Polynomial.X ∣ W) :
    L ≠ 0 ∧ M ≠ 0 := by
  obtain ⟨hne,hl,hm,hf⟩ := h
  constructor
  · intro h
    have hM := hne.resolve_left (not_not.mpr h)
    rw [h,mul_zero,zero_add] at hf
    exact hM (small_power (by omega : M.natDegree < 2*y)
      (prime_X.pow_dvd_of_dvd_mul_left _ hw hf))
  · intro h
    have hL := hne.resolve_right (not_not.mpr h)
    rw [h,mul_zero,add_zero] at hf
    exact hL (small_power (by omega : L.natDegree < 2*y)
      (prime_X.pow_dvd_of_dvd_mul_left _ hv hf))

theorem next_ray (h : Approx V W d y L M) (h' : Approx V W d (y+1) R S)
    (hv : ¬Polynomial.X ∣ V) : L*S=M*R := by
  obtain ⟨_,hl,hm,h₀⟩ := h
  obtain ⟨_,hr,hs,h₁⟩ := h'
  exact same_ray hv h₀ ((pow_dvd_pow _ (by omega : 2*y ≤ 2*(y+1))).trans h₁)
    (by omega) (by omega)

theorem walk (h : Approx V W d a L M) (hv : ¬Polynomial.X ∣ V) (hw : ¬Polynomial.X ∣ W)
    (hab : a ≤ b) (all : ∀ y, a ≤ y → y ≤ b → ∃ U T, Approx V W d y U T) :
    ∃ U T, Approx V W d b U T ∧ L*T=M*U := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨L,M,h,mul_comm ..⟩
  | succ k ha ih =>
    obtain ⟨U,T,hk,he⟩ := ih (fun y hy hy' => all y hy (Nat.le_succ_of_le hy'))
    obtain ⟨U',T',h'⟩ := all (k+1) (Nat.le_succ_of_le ha) le_rfl
    have hf := hk.next_ray h' hv
    refine ⟨U',T',h',?_⟩
    apply mul_left_cancel₀ (hk.nonzero hv hw).1
    linear_combination L * hf + U' * he

end Approx

theorem coprime_pair {L M : Polynomial E} (hl : L ≠ 0) (hm : M ≠ 0) :
    ∃ C A B : Polynomial E, C ≠ 0 ∧ A ≠ 0 ∧ B ≠ 0 ∧
      IsCoprime A B ∧ L=C*A ∧ M=C*B := by
  let C := GCDMonoid.gcd L M
  have hc : C ≠ 0 := gcd_ne_zero_of_right hm
  refine ⟨C,L/C,M/C,hc,left_div_gcd_ne_zero hl,right_div_gcd_ne_zero hm,
    isCoprime_div_gcd_div_gcd hm,?_,?_⟩
  · exact (EuclideanDomain.mul_div_cancel' hc (GCDMonoid.gcd_dvd_left L M)).symm
  · exact (EuclideanDomain.mul_div_cancel' hc (GCDMonoid.gcd_dvd_right L M)).symm

theorem coprime_ray (hc : IsCoprime A B) (ha : A ≠ 0) (h : A*M=B*L) :
    ∃ C : Polynomial E, L=C*A ∧ M=C*B := by
  have hd : A ∣ L := hc.dvd_of_dvd_mul_left (by rw [← h]; exact dvd_mul_right _ _)
  obtain ⟨C,hC⟩ := hd
  refine ⟨C,hC.trans (mul_comm _ _),?_⟩
  apply mul_left_cancel₀ ha
  rw [h,hC]
  ring

structure Primitive (V W : Polynomial E) (d x n : ℕ) where
  A : Polynomial E
  B : Polynomial E
  nonzeroA : A ≠ 0
  nonzeroB : B ≠ 0
  gcd : IsCoprime A B
  capA : A.natDegree ≤ x+d
  capB : B.natDegree+d ≤ x
  full : A.natDegree = x+d ∨ B.natDegree+d = x
  contact : Polynomial.X^n ∣ V*A+W*B

theorem consecutive (hv : ¬Polynomial.X ∣ V) (hw : ¬Polynomial.X ∣ W)
    (hab : a ≤ b) (all : ∀ y, a ≤ y → y ≤ b → ∃ U T, Approx V W d y U T) :
    ∃ x, d ≤ x ∧ x < a ∧ Nonempty (Primitive V W d x (b+x)) := by
  obtain ⟨L,M,h⟩ := all a le_rfl hab
  obtain ⟨R,S,hb,he⟩ := h.walk hv hw hab all
  obtain ⟨hl,hm⟩ := h.nonzero hv hw
  obtain ⟨hr,hs⟩ := hb.nonzero hv hw
  obtain ⟨C,A,B,hc,ha,hb',cop,hL,hM⟩ := coprime_pair hl hm
  have h' : A*S=B*R := by
    apply mul_left_cancel₀ hc
    rw [← mul_assoc, ← mul_assoc, ← hL, ← hM]
    exact he
  obtain ⟨C',hR,hS⟩ := coprime_ray cop ha h'
  have hc' : C' ≠ 0 := by
    intro h0
    apply hr
    rw [hR,h0,zero_mul]
  obtain ⟨_,h₁,h₂,_⟩ := h
  obtain ⟨_,h₃,h₄,h₅⟩ := hb
  rw [hL,natDegree_mul hc ha] at h₁
  rw [hM,natDegree_mul hc hb'] at h₂
  rw [hR,natDegree_mul hc' ha] at h₃
  rw [hS,natDegree_mul hc' hb'] at h₄
  let x := max (A.natDegree-d) (B.natDegree+d)
  have hx : x = max (A.natDegree-d) (B.natDegree+d) := rfl
  refine ⟨x,by omega,by omega,⟨⟨A,B,ha,hb',cop,by omega,by omega,by omega,?_⟩⟩⟩
  apply order_cancel_degree hc' (by omega : C'.natDegree+(b+x) ≤ 2*b)
  rw [show C'*(V*A+W*B) = V*R+W*S by rw [hR,hS]; ring]
  exact h₅

namespace Primitive

variable {x : ℕ} (p : Primitive V W d x n)

theorem kernel (hv : ¬Polynomial.X ∣ V) (hprec : 2*x+k ≤ n) (hk : 0 < k) :
    (L.natDegree < x+d+k ∧ M.natDegree+d < x+k ∧
      Polynomial.X^(2*x+k) ∣ V*L+W*M) ↔
    ∃ C : Polynomial E, C.natDegree < k ∧ L=C*p.A ∧ M=C*p.B := by
  have hd := p.capB
  have ha := p.capA
  have hc := (pow_dvd_pow Polynomial.X hprec).trans p.contact
  constructor
  · rintro ⟨hl,hm,hf⟩
    have ray : p.A*M = p.B*L := same_ray hv hc hf (by omega) (by omega)
    obtain ⟨C,hL,hM⟩ := coprime_ray p.gcd p.nonzeroA ray
    refine ⟨C,?_,hL,hM⟩
    by_cases hC : C = 0
    · simpa [hC] using hk
    rw [hL,natDegree_mul hC p.nonzeroA] at hl
    rw [hM,natDegree_mul hC p.nonzeroB] at hm
    have := p.full
    omega
  · rintro ⟨C,hC,rfl,rfl⟩
    refine ⟨natDegree_mul_le.trans_lt (by omega),?_,?_⟩
    · have h' : (C*p.B).natDegree ≤ C.natDegree+p.B.natDegree := natDegree_mul_le
      omega
    · rw [show V*(C*p.A)+W*(C*p.B) = C*(V*p.A+W*p.B) by ring]
      exact dvd_mul_of_dvd_right hc _

end Primitive

end Pine71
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

namespace Pine71

open Polynomial Matrix Finset
open scoped Classical

abbrev Col (a b : ℕ) := Fin a ⊕ Fin b

def index {a b : ℕ} : Col a b → ℕ := Sum.elim Fin.val Fin.val

variable {R : Type} [CommRing R] {a b m k d n x : ℕ}

def shiftRow (V W : Polynomial R) (i : ℕ) : Col a b → R :=
  Sum.elim (fun j => (V * Polynomial.X^(j:ℕ)).coeff i)
    (fun j => (W * Polynomial.X^(j:ℕ)).coeff i)

def tableau (V W : Polynomial R) (a b m : ℕ) : Matrix (Fin m) (Col a b) R :=
  Matrix.of fun i => shiftRow V W i

def square (V W : Polynomial R) (a b : ℕ) : Matrix (Col a b) (Col a b) R :=
  Matrix.of fun i => shiftRow V W (finSumFinEquiv i)

def leftPoly (v : Col a b → R) := Polynomial.ofFn a (v ∘ Sum.inl)
def rightPoly (v : Col a b → R) := Polynomial.ofFn b (v ∘ Sum.inr)

theorem row_sum (V : Polynomial R) (i : ℕ) (v : Fin a → R) :
    ∑ j : Fin a, (V * Polynomial.X^(j:ℕ)).coeff i * v j =
      (V * Polynomial.ofFn a v).coeff i := by
  rw [ofFn_eq_sum_monomial, mul_sum, finsetSum_coeff]
  apply sum_congr rfl
  intro j _
  rw [← C_mul_X_pow_eq_monomial, mul_comm (C _), ← mul_assoc, coeff_mul_C]

theorem dot_row (V W : Polynomial R) (i : ℕ) (v : Col a b → R) :
    shiftRow V W i ⬝ᵥ v = (V*leftPoly v + W*rightPoly v).coeff i := by
  rw [dotProduct, Fintype.sum_sum_type, coeff_add]
  exact congrArg₂ (· + ·) (row_sum V i (v ∘ Sum.inl)) (row_sum W i (v ∘ Sum.inr))

theorem zero_pair {v : Col a b → R} (hl : leftPoly v = 0) (hr : rightPoly v = 0) :
    v = 0 := by
  have h₁ : v ∘ Sum.inl = 0 := injective_ofFn a (hl.trans (ofFn_zero a).symm)
  have h₂ : v ∘ Sum.inr = 0 := injective_ofFn b (hr.trans (ofFn_zero b).symm)
  funext j
  cases j with
  | inl j => exact congrFun h₁ j
  | inr j => exact congrFun h₂ j

theorem tableau_kernel (V W : Polynomial R) (v : Col a b → R) :
    tableau V W a b m *ᵥ v = 0 ↔
      Polynomial.X^m ∣ V*leftPoly v + W*rightPoly v := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h j hj
    rw [← dot_row]
    exact congrFun h (⟨j,hj⟩ : Fin m)
  intro h
  funext i
  exact (dot_row _ _ i _).trans (h i i.isLt)

theorem square_kernel (V W : Polynomial R) (v : Col a b → R) :
    square V W a b *ᵥ v = 0 ↔
      Polynomial.X^(a+b) ∣ V*leftPoly v + W*rightPoly v := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h j hj
    obtain ⟨i,hi⟩ := (finSumFinEquiv (m := a) (n := b)).surjective ⟨j,hj⟩
    have hh : shiftRow V W (finSumFinEquiv i) ⬝ᵥ v = 0 := congrFun h i
    rw [dot_row,hi] at hh
    exact hh
  intro h
  funext i
  exact (dot_row _ _ (finSumFinEquiv i) _).trans (h _ (finSumFinEquiv i).isLt)

theorem shifted_product (V : Polynomial R) (v : Fin k → R) :
    (Matrix.of (fun i : Fin a => fun j : Fin k =>
      (V * Polynomial.X^(j:ℕ)).coeff i)) *ᵥ v = toFn a (V*Polynomial.ofFn k v) := by
  funext i
  exact row_sum V i v

def shifts (A B : Polynomial R) (a b k : ℕ) : Matrix (Col a b) (Fin k) R :=
  Matrix.of (Sum.elim
    (fun i j => (A*Polynomial.X^(j:ℕ)).coeff i)
    (fun i j => (B*Polynomial.X^(j:ℕ)).coeff i))

theorem read_left (A B : Polynomial R) (v : Fin k → R) (h : A.natDegree+k ≤ a) :
    leftPoly (shifts A B a b k *ᵥ v) = A*Polynomial.ofFn k v := by
  by_cases hk : k = 0
  · subst k
    have hh : v = 0 := Subsingleton.elim _ _
    simp [hh,leftPoly]
  unfold leftPoly
  have hE : (shifts A B a b k *ᵥ v) ∘ Sum.inl = toFn a (A*Polynomial.ofFn k v) := by
    funext i
    exact row_sum A i v
  rw [hE]
  apply ofFn_comp_toFn_eq_id_of_natDegree_lt
  exact natDegree_mul_le.trans_lt (lt_of_lt_of_le
    (Nat.add_lt_add_left (ofFn_natDegree_lt (by omega) v) _) h)

theorem read_right (A B : Polynomial R) (v : Fin k → R) (h : B.natDegree+k ≤ b) :
    rightPoly (shifts A B a b k *ᵥ v) = B*Polynomial.ofFn k v := by
  by_cases hk : k = 0
  · subst k
    have hh : v = 0 := Subsingleton.elim _ _
    simp [hh,rightPoly]
  unfold rightPoly
  have hE : (shifts A B a b k *ᵥ v) ∘ Sum.inr = toFn b (B*Polynomial.ofFn k v) := by
    funext i
    exact row_sum B i v
  rw [hE]
  apply ofFn_comp_toFn_eq_id_of_natDegree_lt
  exact natDegree_mul_le.trans_lt (lt_of_lt_of_le
    (Nat.add_lt_add_left (ofFn_natDegree_lt (by omega) v) _) h)

section
variable {E : Type} [Field E] {V W : Polynomial E} {y : ℕ}

theorem approx_of_singular (hy : d < y) (hs : (square V W (y+d) (y-d)).det = 0) :
    ∃ L M, Approx V W d y L M := by
  obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  rw [square_kernel, show y+d+(y-d)=2*y by omega] at h
  refine ⟨leftPoly v,rightPoly v,?_,ofFn_natDegree_lt (by omega) _,?_,h⟩
  · by_contra! hn
    exact hv (zero_pair hn.1 hn.2)
  · have he : (rightPoly v).natDegree < y-d := ofFn_natDegree_lt (by omega) _
    omega

theorem jet_of_square_run {l u : ℕ} (hd : d < l) (h : l ≤ u)
    (hv : ¬Polynomial.X ∣ V) (hw : ¬Polynomial.X ∣ W)
    (hs : ∀ y, l ≤ y → y ≤ u → (square V W (y+d) (y-d)).det = 0) :
    ∃ x, d ≤ x ∧ x < l ∧ Nonempty (Primitive V W d x (u+x)) :=
  consecutive hv hw h (fun y hl hu =>
    approx_of_singular (hd.trans_le hl) (hs y hl hu))

end
end Pine71
end
end

/- AsterStack71 -/
section
/-! A rectangular system with prescribed kernel has a common nonzero multiplier
on all determinants obtained by adjoining exactly as many rows as its nullity. -/

set_option maxHeartbeats 700000
set_option maxRecDepth 13000

noncomputable section
namespace Pine71

open Matrix Module
open scoped Classical

variable {I J U E R : Type} [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [CommRing R] [Field E]

def stackDet (e : (I ⊕ J) ≃ U) (M : Matrix I U R) (N : Matrix J U R) : R :=
  ((fromRows M N).submatrix id e).det

theorem stack_factor (e : (I ⊕ J) ≃ U)
    (M : Matrix I U E) (A : Matrix U J E)
    (H : ∀ v, M *ᵥ v = 0 ↔ ∃ w, A *ᵥ w = v)
    (Hin : ∀ v, A *ᵥ v = 0 → v = 0) :
    ∃ c : E, c ≠ 0 ∧ ∀ N : Matrix J U E, stackDet e M N = c * (N*A).det := by
  have ker : LinearMap.ker M.mulVecLin = LinearMap.range A.mulVecLin := by
    ext v
    exact H v
  have surj : Function.Surjective M.mulVec := by
    change Function.Surjective M.mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    have hd := M.mulVecLin.finrank_range_add_finrank_ker
    have hp := A.mulVecLin.finrank_range_le
    have ht := Submodule.finrank_le (LinearMap.range M.mulVecLin)
    rw [ker,Module.finrank_pi] at hd
    rw [Module.finrank_pi] at hp ht ⊢
    have he := Fintype.card_congr e
    rw [Fintype.card_sum] at he
    omega
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp surj
  have hA : M * A = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [zero_mulVec,←mulVec_mulVec]
    exact (H _).mpr ⟨_,rfl⟩
  let T := (fromCols B A).submatrix e id
  have hT : T.det ≠ 0 := by
    intro hd
    obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    have hx : fromCols B A *ᵥ v = 0 := by
      funext i
      obtain ⟨j,rfl⟩ := e.surjective i
      exact congrFun h j
    rw [fromCols_mulVec] at hx
    have h1 := congrArg (fun z => M *ᵥ z) hx
    change M *ᵥ (_ + _) = M *ᵥ 0 at h1
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, hA, hB, one_mulVec,
      zero_mulVec, add_zero, mulVec_zero] at h1
    rw [h1,mulVec_zero,zero_add] at hx
    have h2 := Hin _ hx
    apply hv
    funext i
    cases i with
    | inl i => exact congrFun h1 i
    | inr j => exact congrFun h2 j
  refine ⟨T.det⁻¹,inv_ne_zero hT,fun N => ?_⟩
  apply mul_left_cancel₀ hT
  rw [← mul_assoc, mul_inv_cancel₀ hT, one_mul]
  rw [mul_comm,stackDet,← Matrix.det_mul]
  unfold T
  rw [submatrix_mul_equiv,submatrix_id_id,fromRows_mul_fromCols,hB,hA,
    det_fromBlocks_zero₁₂,det_one,one_mul]

end Pine71
end
end

end
end UnitBentcrop6_16

section UnitArc001

end UnitArc001
end PackP16Bentcrop6_14

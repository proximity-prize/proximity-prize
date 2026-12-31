import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import ProximityPrize.SubmissionLower.FS16FastScalar04
set_option Elab.async false

/- Arc009 -/
set_option linter.all false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.









set_option linter.all false
set_option Elab.async false
section JetPrelude
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot7101
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
namespace Jet
variable (J : Jet R)
inductive FS16Narrow (l r e H : ℕ) : R → Prop where
  | base (h a b c d : ℕ) (hl : l ≤ b+2*c+3*d) (hr : b+2*c+3*d ≤ r)
      (he : l = b+2*c+3*d → e ≤ c) (hz : d ≤ H) : FS16Narrow l r e H (J.raw h a b c d)
  | zero : FS16Narrow l r e H 0
  | add {x y : R} : FS16Narrow l r e H x → FS16Narrow l r e H y → FS16Narrow l r e H (x+y)
  | sub {x y : R} : FS16Narrow l r e H x → FS16Narrow l r e H y → FS16Narrow l r e H (x-y)
variable {J} {l r e l' r' e' H H' : ℕ} {x y : R}
theorem FS16Narrow.mul (hx : J.FS16Narrow l r e H x) (hy : J.FS16Narrow l' r' e' H' y) :
    J.FS16Narrow (l+l') (r+r') (e+e') (H+H') (x*y) := by
  induction hx with
  | zero => rw [zero_mul];exact .zero
  | add _ _ hx hy => rw [add_mul]; exact .add hx hy
  | sub _ _ hx hy => rw [sub_mul]; exact .sub hx hy
  | base h a b c d h₁ h₂ h₃ h₇ =>
    induction hy with
    | zero => rw [mul_zero];exact .zero
    | add _ _ hx hy => rw [mul_add]; exact .add hx hy
    | sub _ _ hx hy => rw [mul_sub]; exact .sub hx hy
    | base k p q s u h₄ h₅ h₆ h₈ =>
      rw [raw_mul]
      exact .base _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
theorem FS16Narrow.expand (hx : J.FS16Narrow l r e H x) (hr : r ≤ r') (he : e' ≤ e) (hh : H ≤ H') :
    J.FS16Narrow l r' e' H' x := by
  induction hx with
  | zero => exact .zero
  | add _ _ hx hy => exact .add hx hy
  | sub _ _ hx hy => exact .sub hx hy
  | base h a b c d h₁ h₂ h₃ h₇ =>
    exact .base _ _ _ _ _ h₁ (h₂.trans hr) (fun h => he.trans (h₃ h)) (h₇.trans hh)
def FS16Ticket (J : Jet R) (a b c s k H : ℕ) : Prop :=
  ∃ x, J.t^(a+k) ∣ x ∧ J.FS16Narrow (b+2*c) (b+2*c+s) (c+1) H (x-J.raw 0 a b c 0)
theorem FS16Ticket.mul {p q v w f : ℕ} (hu : J.FS16Ticket a b c s k H) (hv : J.FS16Ticket p q v w f H') :
    J.FS16Ticket (a+p) (b+q) (c+v) (s+w) (k+f) (H+H') := by
  obtain ⟨x,hd,hx⟩ := hu
  obtain ⟨y,hg,hy⟩ := hv
  refine ⟨x*y,?_,?_⟩
  · rw [show a+p+(k+f)=a+k+(p+f) by omega,pow_add]
    exact mul_dvd_mul hd hg
  have hr : J.FS16Narrow (b+2*c) (b+2*c+s) c H (J.raw 0 a b c 0) :=
    .base _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  have hq : J.FS16Narrow (q+2*v) (q+2*v+w) v H' y := by
    have ht : J.FS16Narrow (q+2*v) (q+2*v+w) v H' (J.raw 0 p q v 0) :=
      .base _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
    simpa only [sub_add_cancel] using (hy.expand le_rfl (Nat.le_succ _) le_rfl).add ht
  have h₁ := hx.mul hq
  have h₂ := hr.mul hy
  rw [show c+1+v=c+(v+1) by omega] at h₁
  have h₃ := h₁.add h₂
  rw [sub_mul,mul_sub,sub_add_sub_cancel,raw_mul] at h₃
  rw [show b+q+2*(c+v)=b+2*c+(q+2*v) by omega,
    show b+2*c+(q+2*v)+(s+w)=b+2*c+s+(q+2*v+w) by omega,add_assoc c v 1]
  exact h₃
theorem FS16Ticket.spare (hu : J.FS16Ticket a b c s k H) (hs : s ≤ i) (hh : H ≤ H') : J.FS16Ticket a b c i k H' := by
  obtain ⟨x,hd,hx⟩ := hu
  exact ⟨x,hd,hx.expand (by omega) le_rfl hh⟩
end Jet
end Koala73.Pivot7101
end
end JetPrelude

/- SlimSteps71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot7101
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
namespace Jet
variable {J : Jet R}
theorem Hit.fs16_slim_one (hp : J.Hit) : J.FS16Ticket 1 0 0 1 1 0 := by
  refine ⟨J.L,?_,?_⟩
  · exact hp.next
  rw [show (J.L) - J.raw 0 1 0 0 0 =
      0 - J.raw 1 0 1 0 0 by
    unfold L raw
    ring]
  exact .sub (.zero) (.base 1 0 1 0 0 (by decide) (by decide) (by decide) (by decide))
theorem Hit.fs16_slim_two (hp : J.Hit) : J.FS16Ticket 1 0 0 2 2 0 := by
  refine ⟨J.M,?_,?_⟩
  · exact hp.third
  rw [show (J.M) - J.raw 0 1 0 0 0 =
      0 - J.raw 1 0 1 0 0 + J.raw 2 0 0 1 0 by
    unfold M L raw
    ring]
  exact .add (.sub (.zero) (.base 1 0 1 0 0 (by decide) (by decide) (by decide) (by decide))) (.base 2 0 0 1 0 (by decide) (by decide) (by decide) (by decide))
theorem Hit.fs16_slim_three (hp : J.Hit) : J.FS16Ticket 1 0 0 3 3 1 := by
  refine ⟨J.N,?_,?_⟩
  · exact hp.fourth
  rw [show (J.N) - J.raw 0 1 0 0 0 =
      0 - J.raw 1 0 1 0 0 + J.raw 2 0 0 1 0 - J.raw 3 0 0 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.sub (.zero) (.base 1 0 1 0 0 (by decide) (by decide) (by decide) (by decide))) (.base 2 0 0 1 0 (by decide) (by decide) (by decide) (by decide))) (.base 3 0 0 0 1 (by decide) (by decide) (by decide) (by decide))
theorem Hit.fs16_slim_cross (hp : J.Hit) : J.FS16Ticket 1 1 0 1 2 0 := by
  refine ⟨J.v*J.M+J.t*J.L*J.w,?_,?_⟩
  · exact dvd_add (dvd_mul_of_dvd_right hp.third _) (dvd_mul_of_dvd_left (by rw [pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.next) _)
  rw [show (J.v*J.M+J.t*J.L*J.w) - J.raw 0 1 1 0 0 =
      0 - J.raw 1 0 2 0 0 + J.raw 1 1 0 1 0 by
    unfold M L raw
    ring]
  exact .add (.sub (.zero) (.base 1 0 2 0 0 (by decide) (by decide) (by decide) (by decide))) (.base 1 1 0 1 0 (by decide) (by decide) (by decide) (by decide))
theorem Hit.fs16_slim_tall (hp : J.Hit) : J.FS16Ticket 1 1 0 2 3 1 := by
  refine ⟨J.v*J.N-J.t^2*J.L*J.z,?_,?_⟩
  · exact dvd_sub (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_left (by rw [show 1+3=2+2 by rfl,pow_add];exact mul_dvd_mul dvd_rfl hp.next) _)
  rw [show (J.v*J.N-J.t^2*J.L*J.z) - J.raw 0 1 1 0 0 =
      0 - J.raw 1 0 2 0 0 + J.raw 2 0 1 1 0 - J.raw 2 1 0 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.sub (.zero) (.base 1 0 2 0 0 (by decide) (by decide) (by decide) (by decide))) (.base 2 0 1 1 0 (by decide) (by decide) (by decide) (by decide))) (.base 2 1 0 0 1 (by decide) (by decide) (by decide) (by decide))
theorem Hit.fs16_slim_high (hp : J.Hit) : J.FS16Ticket 1 0 1 2 3 1 := by
  refine ⟨J.w*J.N+J.t*J.M*J.z,?_,?_⟩
  · exact dvd_add (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_left (by rw [pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.third) _)
  rw [show (J.w*J.N+J.t*J.M*J.z) - J.raw 0 1 0 1 0 =
      0 - J.raw 1 0 1 1 0 + J.raw 2 0 0 2 0 + J.raw 1 1 0 0 1 - J.raw 2 0 1 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.add (.sub (.zero) (.base 1 0 1 1 0 (by decide) (by decide) (by decide) (by decide))) (.base 2 0 0 2 0 (by decide) (by decide) (by decide) (by decide))) (.base 1 1 0 0 1 (by decide) (by decide) (by decide) (by decide))) (.base 2 0 1 0 1 (by decide) (by decide) (by decide) (by decide))
theorem Hit.fs16_slim_cubic (hp : J.Hit) : J.FS16Ticket 1 2 0 1 3 1 := by
  refine ⟨J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v),?_,?_⟩
  · exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_right (by rw [show 1+3 = 2*2 by rfl,pow_mul]; exact pow_dvd_pow_of_dvd hp.next 2) _)) (by rw [show 1+3=1+2+1 by rfl,pow_add,pow_add,pow_one]; exact mul_dvd_mul (mul_dvd_mul (dvd_mul_right _ _) hp.next) (dvd_add hp.first (dvd_mul_right _ _)))
  rw [show (J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v)) - J.raw 0 1 2 0 0 =
      0 - J.raw 1 0 3 0 0 - J.raw 0 2 0 1 0 + J.raw 1 1 1 1 0 + J.raw 1 1 1 1 0 - J.raw 1 2 0 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.add (.sub (.sub (.zero) (.base 1 0 3 0 0 (by decide) (by decide) (by decide) (by decide))) (.base 0 2 0 1 0 (by decide) (by decide) (by decide) (by decide))) (.base 1 1 1 1 0 (by decide) (by decide) (by decide) (by decide))) (.base 1 1 1 1 0 (by decide) (by decide) (by decide) (by decide))) (.base 1 2 0 0 1 (by decide) (by decide) (by decide) (by decide))
end Jet
end Koala73.Pivot7101
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterPackTicket71 -/
section
/-! Multiply the selected identities and the unused factors to obtain a triangular replacement. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Tickets
open Koala73.Pivot7101 Finset
variable {a b c d e f h i j l k m n p q r s t u w x y z : ℕ}
  {R : Type*} [CommRing R] {J : Jet R}

theorem plain (h : J.Hit) (a b c : ℕ) : J.FS16Ticket a b c 0 0 0 := by
  refine ⟨J.raw 0 a b c 0,?_,by rw [sub_self];exact .zero⟩
  simp only [Jet.raw,pow_zero,one_mul,mul_one,Nat.add_zero]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h.first _) _) _

theorem multiple (ht : J.Hit) (h : J.FS16Ticket 1 b c s k e) (i : ℕ) :
    J.FS16Ticket i (i*b) (i*c) (i*s) (i*k) (i*e) := by
  induction i with
  | zero => simpa using plain ht 0 0 0
  | succ i ih =>
    simp only [Nat.succ_mul]
    exact ih.mul h

theorem pad (ht : J.Hit) (h : J.FS16Ticket i j l t k r)
    (ha : i ≤ a) (hb : j ≤ b) (hc : l ≤ c) (hs : t ≤ s) (he : r ≤ e) :
    J.FS16Ticket a b c s k e := by
  have hm := h.mul (plain ht (a-i) (b-j) (c-l))
  rw [Nat.add_sub_of_le ha,Nat.add_sub_of_le hb,Nat.add_sub_of_le hc,
    Nat.add_zero,Nat.add_zero,Nat.add_zero] at hm
  exact hm.spare hs he

theorem allocate (ht : J.Hit) (h : Fits a b c s e k) :
    J.FS16Ticket a b c s k e := by
  obtain ⟨j,n,l,u,hj,hp⟩ := slots h
  obtain ⟨r,x,y,g,z,hr,he,hb,hg,hu⟩ := distribute hp
  obtain ⟨hval,ha,hk,hs,_⟩ := hp
  have hp₁ := (multiple ht ht.fs16_slim_one l).mul (multiple ht ht.fs16_slim_two (n-r))
  have hp₂ := (multiple ht ht.fs16_slim_cross r).mul (multiple ht ht.fs16_slim_cubic x)
  have hp₃ := (multiple ht ht.fs16_slim_tall y).mul (multiple ht ht.fs16_slim_high g)
  have hp₄ := ((hp₁.mul hp₂).mul hp₃).mul (multiple ht ht.fs16_slim_three z)
  simp only [Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.zero_add] at hp₄
  rw [show l+(n-r)*2+(r*2+x*3)+(y*3+g*3)+z*3=k by omega] at hp₄
  exact pad ht hp₄ (by omega) (by omega) (by omega) (by omega) (by omega)

def limit (b c s e : ℕ) :=
  min (min (min (3*s) (2*s+e)) (min (s+b+c) (s+b+e)))
    (min ((6*s+3*b)/4) ((4*s+2*b+e)/3))

def gain (a b c s e : ℕ) :=
  min (min (3*a) (2*a+e)) (limit b c s e)

theorem gain_fits (a b c s e : ℕ) : Fits a b c s e (gain a b c s e) := by
  unfold gain limit
  constructor <;> omega

end FS16Aster71.Tickets
end
end

/- AsterTicketRows71 -/
section
/-! Eliminate the later rows in derivative-index order, breaking ties by the second-derivative exponent. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Tickets
open Koala73.Pivot7101 Finset
variable {a b c d e f h i j l k m n p q r s t u w x y z : ℕ}
  {R : Type*} [CommRing R] {J : Jet R}

variable {F : Type*} [Field F] [Algebra F R] {S : Submodule F R}

def saved (w l a b c d : ℕ) :=
  a+gain a b c (w-(b+2*c+3*d)) (l-d)

def fee (w l m a b c d : ℕ) := m-saved w l a b c d

theorem unbounded (hw : b+2*c+3*d ≤ w) :
    saved w w a b c d = a+min (3*a) (gap w b c d) := by
  unfold saved gain limit gap
  dsimp only
  omega

theorem narrow_mem {v : R} (h : J.FS16Narrow i w j l v)
    (hs : ∀ h a b c d, i ≤ b+2*c+3*d → b+2*c+3*d ≤ w →
      (i = b+2*c+3*d → j ≤ c) → d ≤ l → J.raw h a b c d ∈ S) : v ∈ S := by
  induction h with
  | zero => exact S.zero_mem
  | add _ _ hx hy => exact S.add_mem hx hy
  | sub _ _ hx hy => exact S.sub_mem hx hy
  | base h a b c d h₁ h₂ h₃ h₄ => exact hs h a b c d h₁ h₂ h₃ h₄

theorem exchange (hp : J.Hit) (hw : b+2*c+3*d ≤ w) (hd : d ≤ l)
    (hh : fee w l m a b c d ≤ h)
    (hz : ∀ v, J.t^m ∣ v → v ∈ S)
    (hs : ∀ h' a' b' c' d', b+2*c+3*d ≤ b'+2*c'+3*d' → b'+2*c'+3*d' ≤ w →
      (b+2*c+3*d = b'+2*c'+3*d' → c < c') → d' ≤ l → J.raw h' a' b' c' d' ∈ S) :
    J.raw h a b c d ∈ S := by
  let s := w-(b+2*c+3*d)
  obtain ⟨v,hv,he⟩ := allocate hp (gain_fits a b c s (l-d))
  have ht : J.FS16Narrow (3*d) (3*d) 0 d (J.raw h 0 0 0 d) :=
    .base _ _ _ _ _ (by omega) (by omega) (by omega) le_rfl
  have hm := he.mul ht
  rw [sub_mul,Jet.raw_mul,zero_add,zero_add] at hm
  have hx : v*J.raw h 0 0 0 d ∈ S := by
    apply hz
    have hu : m ≤ a+gain a b c s (l-d)+h := by
      unfold fee saved at hh
      unfold s
      omega
    refine (pow_dvd_pow _ hu).trans ?_
    rw [pow_add,Jet.raw]
    exact mul_dvd_mul hv (by simp)
  have hn := narrow_mem (S:=S) hm (fun _ _ _ _ _ h₁ h₂ h₃ h₄ =>
    hs _ _ _ _ _ h₁ (by unfold s at h₂;omega) h₃ (by omega))
  simpa only [sub_sub_cancel,Nat.add_zero] using S.sub_mem hx hn

theorem reduce (hp : J.Hit)
    (hz : ∀ v, J.t^m ∣ v → v ∈ S)
    (hs : ∀ h a b c d,b+2*c+3*d ≤ w → d ≤ l → h < fee w l m a b c d →
      J.raw h a b c d ∈ S)
    (hw : b+2*c+3*d ≤ w) (hd : d ≤ l) : J.raw h a b c d ∈ S := by
  suffices ∀ i j h a b c d, b+2*c+3*d ≤ w → d ≤ l → w-(b+2*c+3*d)< i → w-c<j →
      J.raw h a b c d ∈ S from this (w+1) (w+1) _ _ _ _ _ hw hd (by omega) (by omega)
  intro i
  induction i with
  | zero => intros;omega
  | succ i ih =>
    intro j
    induction j with
    | zero => intros;omega
    | succ j jh =>
      intro h a b c d h₁ h₂ h₃ h₄
      by_cases hh : h < fee w l m a b c d
      · exact hs _ _ _ _ _ h₁ h₂ hh
      apply exchange hp h₁ h₂ (le_of_not_gt hh) hz
      intro h' a' b' c' d' h₅ h₆ h₇ h₈
      by_cases h₉ : b+2*c+3*d = b'+2*c'+3*d'
      · exact jh _ _ _ _ _ h₆ h₈ (by omega) (by omega)
      exact ih (w+1) _ _ _ _ _ h₆ h₈ (by omega) (by omega)

end FS16Aster71.Tickets
end
end

/- AsterRees71 -/
section
/-! A finitely generated coefficient filtration and its algebra of homogeneous pieces. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}

theorem power_mul (hx : x ∈ V^m) (hy : y ∈ V^n) : x*y ∈ V^(m+n) := by
  rw [pow_add]
  exact Submodule.mul_mem_mul hx hy

theorem power_mono (h : 1 ∈ V) (hm : m ≤ n) : V^m ≤ V^n := by
  induction hm with
  | refl => exact le_rfl
  | @step l h' ih =>
    rw [pow_succ]
    exact fun x hx => by simpa using Submodule.mul_mem_mul (ih hx) h

def gradedSpan (E : Type) [Field E] [Algebra E F] (s : Set F) : Subalgebra E (Polynomial F) :=
  Algebra.adjoin E (monomial 1 '' s)

theorem graded_noetherian (E : Type) [Field E] [Algebra E F] (hs : s.Finite) :
    IsNoetherianRing (gradedSpan E s) :=
  isNoetherianRing_of_fg (Subalgebra.fg_def.mpr ⟨_,hs.image (monomial 1),rfl⟩)

theorem graded_coeff {p : Polynomial F} (hp : p ∈ gradedSpan E s) (i : ℕ) :
    p.coeff i ∈ (Submodule.span E s)^i := by
  induction hp using Algebra.adjoin_induction generalizing i with
  | mem p hp =>
    obtain ⟨y,hy,rfl⟩ := hp
    rw [coeff_monomial,Finsupp.single_apply]
    split_ifs with h
    · subst i
      rw [pow_one]
      exact Submodule.subset_span hy
    · exact Submodule.zero_mem _
  | algebraMap a =>
    rw [Polynomial.algebraMap_apply,coeff_C]
    split_ifs with h
    · subst i
      rw [pow_zero]
      exact Submodule.mem_one.mpr ⟨a,rfl⟩
    · exact Submodule.zero_mem _
  | add p q _ _ hp hq =>
    rw [coeff_add]
    exact Submodule.add_mem _ (hp i) (hq i)
  | mul p q _ _ hp hq =>
    rw [coeff_mul]
    apply Submodule.sum_mem
    rintro ⟨a,b⟩ h
    rw [←mem_antidiagonal.mp h]
    exact power_mul (hp a) (hq b)

theorem graded_monomial (hx : x ∈ (Submodule.span E s)^n) :
    monomial n x ∈ gradedSpan E s := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at hx
    obtain ⟨a,rfl⟩ := Submodule.mem_one.mp hx
    exact (gradedSpan E s).algebraMap_mem a
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on (C:=fun z => monomial (n+1) z ∈ gradedSpan E s) hx ?_ ?_
    · intro x hx y hy
      rw [←monomial_mul_monomial]
      refine Subalgebra.mul_mem _ (ih hx) ?_
      induction hy using Submodule.span_induction with
      | mem y hy => exact Algebra.subset_adjoin ⟨y,hy,rfl⟩
      | zero => rw [map_zero];exact Subalgebra.zero_mem _
      | add _ _ _ _ hu hv => rw [map_add];exact Subalgebra.add_mem _ hu hv
      | smul r y _ hy =>
        rw [Algebra.smul_def,←C_mul_monomial]
        exact Subalgebra.mul_mem _ ((gradedSpan E s).algebraMap_mem r) hy
    · intro _ _ hx hy; rw [map_add];exact Subalgebra.add_mem _ hx hy

end FS16Aster71
end
end

/- AsterDrop71 -/
section
/-! In large degree the coefficient filtration has no classes killed by every generator. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}

theorem power_drop_mul (h : ∀ z ∈ V, z*x ∈ V^m)
    (hy : y ∈ V^(n+1)) : y*x ∈ V^(n+m) := by
  rw [pow_succ] at hy
  refine Submodule.mul_induction_on (C:=fun z => z*x ∈ V^(n+m)) hy ?_ ?_
  · intro a ha b hb
    rw [mul_assoc]
    exact power_mul ha (h b hb)
  · intro _ _ ha hb;rw [add_mul];exact add_mem ha hb

def stuck (E : Type) [Field E] [Algebra E F] (s : Set F) : Set (gradedSpan E s) :=
  {p | ∃ m x, x ≠ 0 ∧ p.val = monomial m x ∧
    ∀ z ∈ Submodule.span E s,z*x ∈ (Submodule.span E s)^m}

theorem stuck_product {p q : gradedSpan E s} (hp : p ∈ stuck E s)
    (hn : p.val.natDegree ≤ n) :
    (q.val * p.val).coeff (n+1) ∈ (Submodule.span E s)^n := by
  obtain ⟨m,x,hx,he,hg⟩ := hp
  rw [he,natDegree_monomial_eq _ hx] at hn
  have ha := power_drop_mul hg (graded_coeff q.property (n-m+1))
  rw [Nat.sub_add_cancel hn] at ha
  change (q.val * p.val).coeff (n+1) ∈ _
  rw [he,show n+1=n-m+1+m by omega,coeff_mul_monomial]
  exact ha

theorem power_drop (E : Type) [Field E] [Algebra E F] (hs : s.Finite) :
    ∃ l : ℕ, ∀ n ≥ l, ∀ x ∈ (Submodule.span E s)^(n+1),
      (∀ z ∈ Submodule.span E s, z*x ∈ (Submodule.span E s)^(n+1)) →
      x ∈ (Submodule.span E s)^n := by
  letI := graded_noetherian E hs
  let R := gradedSpan E s
  obtain ⟨t,ht,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R:=R) (stuck E s)).mp
    (Ideal.fg_of_isNoetherianRing _)
  refine ⟨t.sup (fun p => p.val.natDegree),fun n hn x hx hz => ?_⟩
  by_cases h : x = 0
  · rw [h]; exact zero_mem _
  let p : R := ⟨_,graded_monomial hx⟩
  have hh : p ∈ Submodule.span R (t : Set R) := by
    rw [←he]
    exact Submodule.subset_span (show p ∈ stuck E s from ⟨n+1,x,h,rfl,hz⟩)
  have aux (g : R) (hg : g ∈ Submodule.span R (t : Set R)) :
      ∀ q : R, (q.val*g.val).coeff (n+1) ∈ (Submodule.span E s)^n := by
    induction hg using Submodule.span_induction with
    | mem g hg => exact fun q => stuck_product (ht hg) ((le_sup hg).trans hn)
    | zero =>
      intro q
      rw [Subalgebra.coe_zero,mul_zero,coeff_zero]
      exact zero_mem _
    | add g f _ _ hg hf =>
      intro q
      rw [Subalgebra.coe_add,mul_add,coeff_add]
      exact add_mem (hg q) (hf q)
    | smul r g _ hg =>
      intro q
      rw [smul_eq_mul,Subalgebra.coe_mul,←mul_assoc]
      exact hg (q*r)
  have hh' := aux p hh 1
  change (1 * monomial (n+1) x).coeff (n+1) ∈ _ at hh'
  rwa [one_mul,coeff_monomial,Finsupp.single_eq_same] at hh'

end FS16Aster71
end
end

/- AsterMcCoy71 -/
section
/-! A filtered version of the polynomial annihilator lemma. High layers
lose exactly one step when a primitive linear factor is divided out. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}

variable {G H : Polynomial F} {l : ℕ}

theorem diagonal_mem (hg : ∀ i, G.coeff i ∈ V)
    (hp : ∀ i, (G * H).coeff i ∈ V^(n+1))
    (hh : ∀ b, j < b → H.coeff b ∈ V^n)
    (hi : ∀ a, i < a → ∀ b, G.coeff a * H.coeff b ∈ V^(n+1)) :
    G.coeff i * H.coeff j ∈ V^(n+1) := by
  have hb := hp (i+j)
  rw [coeff_mul,←sum_erase_add _ _ (show (i,j) ∈ antidiagonal (i+j) from mem_antidiagonal.mpr rfl)] at hb
  suffices ∑ p ∈ (antidiagonal (i+j)).erase (i,j), G.coeff p.1 * H.coeff p.2 ∈ V^(n+1) by
    simpa only [add_sub_cancel_left] using sub_mem hb this
  apply Submodule.sum_mem
  rintro ⟨a,b⟩ h
  obtain ⟨hne,hab⟩ := mem_erase.mp h
  have he : a+b=i+j := mem_antidiagonal.mp hab
  rcases lt_or_ge i a with ha|ha
  · exact hi a ha b
  have hj : j < b := by
    by_contra! h
    exact hne (Prod.ext (by change a=i;omega) (by change b=j;omega))
  rw [mul_comm]
  have := power_mul (hh _ hj) (show G.coeff a ∈ V^1 by rw [pow_one];exact hg a)
  exact this

theorem filtration_divide (hg : ∀ i, G.coeff i ∈ V)
    (hd : ∀ n ≥ l, ∀ z : F, (∀ i, G.coeff i*z ∈ V^(n+1)) → z ∈ V^n)
    (hn : l ≤ n) (hp : ∀ i, (G * H).coeff i ∈ V^(n+1)) (j : ℕ) :
    H.coeff j ∈ V^n := by
  suffices h : ∀ t m, l ≤ m → ∀ P : Polynomial F,
      (∀ i, (G*P).coeff i ∈ V^(m+1)) →
      (∀ i ≥ t, P.coeff i ∈ V^m) → ∀ i,P.coeff i ∈ V^m by
    exact h (H.natDegree+1) n hn H hp
      (fun i hi => by rw [coeff_eq_zero_of_natDegree_lt hi];exact zero_mem _) j
  intro t
  induction t with
  | zero => exact fun _ _ _ _ h i => h i (Nat.zero_le i)
  | succ t ih =>
    intro m hm P hp hh
    refine ih m hm P hp ?_
    intro j hj
    rcases eq_or_lt_of_le hj with rfl|hj'
    · by_contra hne
      have hex : ∃ i, G.coeff i*P.coeff t ∉ V^(m+1) := by
        by_contra! h
        exact hne (hd _ hm _ h)
      let s := G.support.filter (fun a => ∃ b, G.coeff a * P.coeff b ∉ V^(m+1))
      have hs : s.Nonempty := by
        obtain ⟨i,hi⟩ := hex
        exact ⟨i,mem_filter.mpr ⟨mem_support_iff.mpr fun h =>
          hi (by rw [h,zero_mul];exact zero_mem _),t,hi⟩⟩
      let i := s.max' hs
      have hi (a : ℕ) (ha : i < a) (b : ℕ) : G.coeff a * P.coeff b ∈ V^(m+1) := by
        by_contra hn
        exact ha.not_ge (le_max' s _ (mem_filter.mpr ⟨mem_support_iff.mpr fun h =>
          hn (by rw [h,zero_mul];exact zero_mem _),b,hn⟩))
      have ht := diagonal_mem (i:=i) (j:=t) hg hp hh hi
      have hm' {b : F} {r : ℕ} (hb : b ∈ V^r) : G.coeff i * b ∈ V^(r+1) := by
        rw [pow_succ']
        exact Submodule.mul_mem_mul (hg i) hb
      have hp' (a : ℕ) : (G*(C (G.coeff i)*P)).coeff a ∈ V^(m+1+1) := by
        rw [mul_left_comm,coeff_C_mul]
        exact hm' (hp a)
      have hh' (a : ℕ) (ha : t ≤ a) : (C (G.coeff i)*P).coeff a ∈ V^(m+1) := by
        rw [coeff_C_mul]
        rcases eq_or_lt_of_le ha with rfl|ha'
        · exact ht
        exact hm' (hh _ ha')
      obtain ⟨b,hb⟩ := (mem_filter.mp (max'_mem s hs)).2
      have h' := ih (m+1) (Nat.le.step hm) _ hp' hh' b
      rw [coeff_C_mul] at h'
      exact hb h'
    · exact hh _ hj'

end FS16Aster71
end
end

/- AsterFold71 -/
section
/-! Separate two independent polynomial coordinates using distant powers of one indeterminate. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}

variable {P : Polynomial (Polynomial F)} {J : ℕ}

def folded (J : ℕ) : Polynomial (Polynomial F) →+* Polynomial F :=
  evalRingHom (Polynomial.X^J)

theorem folded_sum (J : ℕ) (hn : P.natDegree < n) :
    folded J P = ∑ i ∈ range n, P.coeff i * Polynomial.X ^ (J*i) := by
  change eval _ _ = _
  rw [eval_eq_sum_range' hn]
  simp_rw [pow_mul]

theorem folded_keep (J : ℕ) (h : ∀ i j,(P.coeff i).coeff j ∈ V) (l : ℕ) :
    (folded J P).coeff l ∈ V := by
  rw [folded_sum J (Nat.lt_succ_self _),finsetSum_coeff]
  apply Submodule.sum_mem
  intro i _
  rw [coeff_mul_X_pow']
  split_ifs
  · exact h i _
  · exact zero_mem _

theorem folded_read (h : ∀ i, (P.coeff i).natDegree < J) (i j : ℕ) (hj : j < J) :
    (folded J P).coeff (j+J*i) = (P.coeff i).coeff j := by
  rw [folded_sum J (show P.natDegree < P.natDegree+i+1 by omega),finsetSum_coeff,
    sum_eq_single i,coeff_mul_X_pow]
  · intro l _ hne
    rw [coeff_mul_X_pow']
    split_ifs with hl
    · have hlt : l < i := by
        by_contra! hn
        have h' := Nat.mul_le_mul_left J (show i+1 ≤ l by omega)
        rw [Nat.mul_succ] at h'
        omega
      have h' := Nat.mul_le_mul_left J hlt
      rw [Nat.mul_succ] at h'
      exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (h l) (by omega))
    · rfl
  · exact fun h' => (h' (mem_range.mpr (by omega))).elim

theorem folded_bound (P : Polynomial (Polynomial F)) :
    ∃ J : ℕ, ∀ i, (P.coeff i).natDegree < J := by
  refine ⟨(P.support.sup fun i => (P.coeff i).natDegree)+1,fun i => ?_⟩
  by_cases hi : i ∈ P.support
  · exact Nat.lt_succ_of_le (le_sup (f:=fun i => (P.coeff i).natDegree) hi)
  rw [notMem_support_iff.mp hi,natDegree_zero]
  omega

end FS16Aster71
end
end

/- AsterFiberLine71 -/
section
/-! The linear equation of the rational evaluation has the original coefficient generators. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}

variable {A B : Polynomial F} {J : ℕ}

def entries (A B : Polynomial F) : Set F :=
  Set.range A.coeff ∪ Set.range B.coeff

def tableSpace (E : Type) [Field E] [Algebra E F] (A B : Polynomial F) :=
  Submodule.span E (entries A B)

theorem finite_entries (A B : Polynomial F) : (entries A B).Finite := by
  have h (P : Polynomial F) : (Set.range P.coeff).Finite := by
    apply (Set.finite_singleton (0:F) |>.union (P.support.finite_toSet.image P.coeff)).subset
    rintro _ ⟨i,rfl⟩
    by_cases hi : i ∈ P.support
    · exact Or.inr ⟨i,hi,rfl⟩
    exact Or.inl (notMem_support_iff.mp hi)
  exact (h A).union (h B)

def fiberLine (A B : Polynomial F) : Polynomial (Polynomial F) :=
  C A - C B * Polynomial.X

theorem fold_line (A B : Polynomial F) (J : ℕ) :
    folded J (fiberLine A B) = A - B * Polynomial.X^J := by
  change eval _ _ = _
  rw [fiberLine,eval_sub,eval_C,eval_mul,eval_C,eval_X]

theorem fold_line_cap (E : Type) [Field E] [Algebra E F] (A B : Polynomial F) (J i : ℕ) :
    (folded J (fiberLine A B)).coeff i ∈ tableSpace E A B := by
  rw [fold_line,coeff_sub,coeff_mul_X_pow']
  refine sub_mem (Submodule.subset_span (Or.inl ⟨i,rfl⟩ : A.coeff i ∈ entries A B)) ?_
  split_ifs
  · exact Submodule.subset_span (Or.inr ⟨_,rfl⟩)
  · exact zero_mem _

theorem fold_line_generate (h : A.natDegree < J) (x : F)
    (hx : ∀ i,(folded J (fiberLine A B)).coeff i*x ∈ V) :
    ∀ z ∈ tableSpace E A B,z*x ∈ V := by
  intro z hz
  rw [fold_line] at hx
  induction hz using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨i,rfl⟩|⟨i,rfl⟩
    · rcases lt_or_ge i J with hi|hi
      · have hg := hx i
        rwa [coeff_sub,coeff_mul_X_pow',ite_eq_right (not_le.mpr hi),sub_zero] at hg
      rw [coeff_eq_zero_of_natDegree_lt (h.trans_le hi),zero_mul]
      exact zero_mem _
    · have hg := hx (i+J)
      rw [coeff_sub,coeff_mul_X_pow,coeff_eq_zero_of_natDegree_lt (h.trans_le (by omega)),
        zero_sub,neg_mul] at hg
      simpa using neg_mem hg
  | zero => rw [zero_mul];exact zero_mem _
  | add _ _ _ _ hu hv => rw [add_mul];exact add_mem hu hv
  | smul r u _ hu =>
    rw [smul_mul_assoc]
    exact V.smul_mem r hu

theorem fiber_divide (h1 : 1 ∈ tableSpace E A B) :
    ∃ l : ℕ, ∀ n ≥ l, ∀ P : Polynomial (Polynomial F),
    (∀ i j, ((fiberLine A B * P).coeff i).coeff j ∈ (tableSpace E A B)^(n+1)) →
      ∀ i j, (P.coeff i).coeff j ∈ (tableSpace E A B)^n := by
  obtain ⟨l,hl⟩ := power_drop E (finite_entries A B)
  refine ⟨l,fun n hn P hp i j => ?_⟩
  obtain ⟨L,hL⟩ := folded_bound P
  let J := L + A.natDegree + j + 1
  have hJ : A.natDegree < J := by unfold J;omega
  rw [←folded_read (J:=J) (P:=P) (fun i => by unfold J;have := hL i;omega) i j
    (by unfold J;omega)]
  refine filtration_divide (fold_line_cap E A B J) ?_ hn ?_ _
  · intro n hn x hx
    have hh := fold_line_generate (V:=(tableSpace E A B)^(n+1)) hJ _ hx
    apply hl n hn _ _ hh
    simpa [tableSpace] using hh _ h1
  · rw [←map_mul]
    exact folded_keep _ hp

end FS16Aster71
end
end

/- AsterFiberRoot71 -/
section
/-! Primitive evaluation relation and the leading coefficient after division. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}

variable {A B : Polynomial F} {P : Polynomial (Polynomial F)}

theorem line_primitive (h : IsCoprime A B) : (fiberLine A B).IsPrimitive := by
  intro r hr
  have ha := (C_dvd_iff_dvd_coeff _ _).mp hr 0
  have hb := (C_dvd_iff_dvd_coeff _ _).mp hr 1
  apply h.isUnit_of_dvd'
  · simpa [fiberLine] using ha
  · simpa [fiberLine] using hb

theorem line_factor {H : Type} [Field H] [Algebra (Polynomial F) H]
    [IsFractionRing (Polynomial F) H] {u : H}
    (h : IsCoprime A B) (hb : B ≠ 0)
    (hu : algebraMap (Polynomial F) H B*u = algebraMap (Polynomial F) H A)
    (hp : P.eval₂ (algebraMap (Polynomial F) H) u = 0) :
    fiberLine A B ∣ P := by
  let κ := algebraMap (Polynomial F) H
  have hz : κ B ≠ 0 := (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr hb
  have he : (fiberLine A B).map κ = C (-(κ B)) * (Polynomial.X-C u) := by
    rw [fiberLine,Polynomial.map_sub,map_C,Polynomial.map_mul,map_C,map_X,mul_sub,
      ←map_mul,neg_mul,hu,map_neg,map_neg]
    ring
  have hh : (Polynomial.X-C u) ∣ P.map κ :=
    dvd_iff_isRoot.mpr (show IsRoot (P.map κ) u by rw [eval₂_eq_eval_map] at hp;exact hp)
  apply (line_primitive h).dvd_of_fraction_map_dvd_fraction_map (K:=H)
  rw [he]
  obtain ⟨w,hw⟩ := (show C (-κ B) ∣ 1 from ((isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hz)).map (C (R:=H))).dvd)
  apply dvd_trans _ hh
  exact ⟨w,by rw [mul_right_comm,←hw,one_mul]⟩

theorem line_lead (hb : B ≠ 0) (hm : (fiberLine A B * P).natDegree ≤ m)
    (h : ∀ i j,(P.coeff i).coeff j ∈ V) :
    ∃ Q : Polynomial F, (∀ j,Q.coeff j ∈ V) ∧
      (fiberLine A B * P).coeff m = B * Q := by
  by_cases hp : P = 0
  · exact ⟨0,fun _ => by rw [coeff_zero];exact zero_mem _,by simp [hp]⟩
  have hB : (fiberLine A B).coeff 1 = -B := by simp [fiberLine]
  have he : 1 ≤ (fiberLine A B).natDegree :=
    le_natDegree_of_ne_zero (hB ▸ neg_ne_zero.mpr hb)
  have hg : fiberLine A B ≠ 0 := by
    intro hg
    exact (neg_ne_zero.mpr hb) (by rw [←hB,hg,coeff_zero])
  rw [natDegree_mul hg hp] at hm
  cases m with
  | zero => omega
  | succ m =>
    refine ⟨-P.coeff m,fun j => by rw [coeff_neg];exact neg_mem (h _ _),?_⟩
    rw [fiberLine,sub_mul,mul_right_comm (C B),coeff_sub,coeff_C_mul,coeff_mul_X,
      coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < m+1),
      mul_zero,zero_sub,mul_neg]

end FS16Aster71
end
end

/- AsterFresh71 -/
section
/-! Changing to an independent center preserves all ranks of constant tuples. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset Module
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}

variable {L H : Type} [Field L] [Field H] [Algebra (Polynomial E) L]
  [IsFractionRing (Polynomial E) L] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] [Algebra L H] {I J : Type}

abbrev lifted (H : Type) [Field H] [Algebra (Polynomial F) H] : F →+* H :=
  (algebraMap (Polynomial F) H).comp C

def Fresh (E F L H : Type) [Field E] [Field F] [Field L] [Field H]
    [Algebra E F] [Algebra (Polynomial E) L] [Algebra (Polynomial F) H]
    [Algebra L H] : Prop :=
  ∀ p : Polynomial E,
    algebraMap L H (algebraMap (Polynomial E) L p) =
      algebraMap (Polynomial F) H (p.map (algebraMap E F))

def stretch (L H : Type) [Field L] [Field H] [Algebra (Polynomial F) H] [Algebra L H]
    (V : Submodule E F) : Submodule L H :=
  Submodule.span L (lifted H '' (V : Set F))

local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H

theorem clear_scalar [Finite I] (f : I → L) :
    ∃ d : Polynomial E, ν d ≠ 0 ∧ ∃ p : I → Polynomial E, ∀ i,ν (p i) = ν d * f i := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Polynomial E)) f
  have h (i : I) : ∃ p : Polynomial E, ν p = ν d * f i := by
    obtain ⟨p,hp⟩ := hd i
    exact ⟨p,hp.trans (Algebra.smul_def ..)⟩
  choose p hp using h
  exact ⟨d,(map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr
    (nonZeroDivisors.ne_zero d.property),p,hp⟩

namespace Fresh
variable (h : Fresh E F L H)

include h in
theorem independent [Fintype I] {v : I → F} (hv : LinearIndependent E v) :
    LinearIndependent L (lifted H ∘ v) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro c hc i
  obtain ⟨d,hd,p,hp⟩ := clear_scalar (E:=E) c
  have hh : ∑ j, (p j).map (algebraMap E F)*C (v j) = 0 := by
    apply (IsFractionRing.injective (Polynomial F) H)
    rw [map_sum,map_zero]
    have he := congrArg (fun a : H => λ₀ (ν d)*a) hc
    simp only [mul_sum,mul_zero,Algebra.smul_def,Function.comp_apply] at he
    refine Eq.trans (sum_congr rfl fun j _ => ?_) he
    rw [map_mul,←h,hp,map_mul,mul_assoc]
    rfl
  have hp0 : p i = 0 := by
    ext l
    rw [coeff_zero]
    apply hv (fun i => (p i).coeff l) _ i
    have hs := congrArg (fun P : Polynomial F => P.coeff l) hh
    simp only [finsetSum_coeff,coeff_mul_C,coeff_map,coeff_zero] at hs
    simpa only [Algebra.smul_def] using hs
  exact (mul_eq_zero.mp ((hp i).symm.trans (by rw [hp0,map_zero]))).resolve_left hd

end Fresh
end FS16Aster71
end
end

/- AsterFraction71 -/
section
/-! Extending a tangent derivation along a map to the fraction field
of the quotient. Use explicit quotient-rule witnesses. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open scoped Classical

variable {R E F : Type} [CommRing R] [Field E] [Field F]
  {φ : R →+* F} {D : Derivation ℤ R R}

def Fractions (φ : R →+* F) : Prop :=
  ∀ x, ∃ a b, φ b ≠ 0 ∧ φ a = x * φ b

def DifferentialAt (φ : R →+* F) (D : Derivation ℤ R R) (x y : F) :=
  ∃ a b, φ b ≠ 0 ∧ φ a = x * φ b ∧ φ (D a) = y*φ b + x*φ (D b)

namespace DifferentialAt

variable {x y z w : F}

theorem mapped (φ : R →+* F) (D : Derivation ℤ R R) (a : R) :
    DifferentialAt φ D (φ a) (φ (D a)) :=
  ⟨a,1,by simp,by simp,by simp⟩

theorem exists_value (h : Fractions φ) (D : Derivation ℤ R R) (x : F) :
    ∃ y, DifferentialAt φ D x y := by
  obtain ⟨a,b,hb,he⟩ := h x
  refine ⟨(φ (D a) - x*φ (D b))/φ b,a,b,hb,he,?_⟩
  rw [div_mul_cancel₀ _ hb,sub_add_cancel]

theorem unique (ht : Tangent D (RingHom.ker φ))
    (h : DifferentialAt φ D x y) (h' : DifferentialAt φ D x z) : y = z := by
  obtain ⟨a,b,hb,ha,h₁⟩ := h
  obtain ⟨c,d,hd,hc,h₂⟩ := h'
  have h₀ : a*d-c*b ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker,map_sub,map_mul,map_mul,ha,hc]
    ring
  have he := RingHom.mem_ker.mp (ht _ h₀)
  rw [map_sub,Derivation.leibniz,Derivation.leibniz] at he
  simp only [smul_eq_mul,map_sub,map_add,map_mul,ha,hc,h₁,h₂] at he
  apply mul_left_cancel₀ hb
  apply mul_left_cancel₀ hd
  linear_combination he

theorem add (h : DifferentialAt φ D x y) (h' : DifferentialAt φ D z w) :
    DifferentialAt φ D (x+z) (y+w) := by
  obtain ⟨a,b,hb,ha,h₁⟩ := h
  obtain ⟨c,d,hd,hc,h₂⟩ := h'
  refine ⟨a*d+c*b,b*d,by rw [map_mul];exact mul_ne_zero hb hd,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,ha,hc];ring
  simp only [map_add,Derivation.leibniz,smul_eq_mul,map_mul,ha,hc,h₁,h₂]
  ring

theorem mul (h : DifferentialAt φ D x y) (h' : DifferentialAt φ D z w) :
    DifferentialAt φ D (x*z) (x*w+z*y) := by
  obtain ⟨a,b,hb,ha,h₁⟩ := h
  obtain ⟨c,d,hd,hc,h₂⟩ := h'
  refine ⟨a*c,b*d,by rw [map_mul];exact mul_ne_zero hb hd,?_,?_⟩
  · rw [map_mul,map_mul,ha,hc];ring
  simp only [map_add,Derivation.leibniz,smul_eq_mul,map_mul,ha,hc,h₁,h₂]
  ring

end DifferentialAt

theorem Fractions.extend (h : Fractions φ) (ht : Tangent D (RingHom.ker φ)) :
    ∃ d : Derivation ℤ F F, ∀ a, d (φ a) = φ (D a) := by
  choose g hg using DifferentialAt.exists_value h D
  let f : F →+ F :=
    { toFun := g
      map_zero' := (hg 0).unique ht (by simpa using DifferentialAt.mapped φ D 0)
      map_add' := fun x y => (hg _).unique ht ((hg x).add (hg y)) }
  let d : Derivation ℤ F F := Derivation.mk' f.toIntLinearMap (fun x y =>
    (hg _).unique ht ((hg x).mul (hg y)))
  exact ⟨d,fun a => (hg _).unique ht (DifferentialAt.mapped φ D a)⟩

theorem fraction_point (P : Ideal R) (hp : P.IsPrime) :
    ∃ (F : Type) (_ : Field F) (φ : R →+* F), P = RingHom.ker φ ∧ Fractions φ := by
  let _ := hp
  let A := R ⧸ P
  let F := FractionRing A
  let ρ := algebraMap A F
  refine ⟨F,inferInstance,ρ.comp (Ideal.Quotient.mk P),?_,?_⟩
  · ext a
    rw [RingHom.mem_ker,RingHom.comp_apply,map_eq_zero_iff ρ (IsFractionRing.injective A F),
      Ideal.Quotient.eq_zero_iff_mem]
  intro x
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (A:=A) x
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective b
  have hv : ρ (Ideal.Quotient.mk P v) ≠ 0 :=
    (map_ne_zero_iff ρ (IsFractionRing.injective A F)).mpr (nonZeroDivisors.ne_zero hb)
  exact ⟨u,v,hv,(div_eq_iff hv).mp he⟩

end FS16Aster71
end
end

/- AsterSweep71 -/
section
/-! Differentiation in a moving Taylor coordinate. A polynomial is
horizontal exactly when its coefficients solve the Taylor recurrence. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial
open scoped Classical

variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {a b k m n x : ℕ} {A B P Q V W : Polynomial E}

def sweep (d : Derivation ℤ E E) : Derivation ℤ (Polynomial E) (Polynomial E) :=
  PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs - derivative'.restrictScalars ℤ

theorem sweep_coeff (d : Derivation ℤ E E) (P : Polynomial E) (i : ℕ) :
    (sweep d P).coeff i = d (P.coeff i) - (i+1:E)*P.coeff (i+1) := by
  change (PolynomialModule.equivPolynomialSelf (d.mapCoeffs P) - derivative P).coeff i = _
  rw [coeff_sub,coeff_derivative,mul_comm]
  rfl

theorem sweep_C (d : Derivation ℤ E E) (a : E) : sweep d (C a) = C (d a) := by
  ext i
  rw [sweep_coeff,coeff_C,coeff_C,coeff_C]
  split_ifs <;> simp_all

theorem sweep_X (d : Derivation ℤ E E) : sweep d Polynomial.X = -1 := by
  ext i
  rw [sweep_coeff]
  cases i <;> simp [coeff_X,coeff_one]
  split <;> simp

theorem sweep_degree (d : Derivation ℤ E E) (A : Polynomial E) :
    (sweep d A).natDegree ≤ A.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [sweep_coeff,coeff_eq_zero_of_natDegree_lt hi,
    coeff_eq_zero_of_natDegree_lt (show A.natDegree < i+1 by omega),map_zero,mul_zero,sub_zero]

theorem sweep_last (d : Derivation ℤ E E) (A : Polynomial E) :
    (sweep d A).coeff A.natDegree = d A.leadingCoeff := by
  rw [sweep_coeff,coeff_eq_zero_of_natDegree_lt (lt_add_one A.natDegree),mul_zero,sub_zero]
  rfl

def Horizontal (d : Derivation ℤ E E) (n : ℕ) (A : Polynomial E) :=
  Polynomial.X^n ∣ sweep d A

namespace Horizontal

theorem of_zero (h : sweep d A = 0) : Horizontal d n A := by rw [Horizontal,h];exact dvd_zero _

theorem mono (h : Horizontal d n A) (hm : m ≤ n) : Horizontal d m A :=
  (pow_dvd_pow _ hm).trans h

theorem add (h : Horizontal d n A) (h' : Horizontal d n B) : Horizontal d n (A+B) := by
  rw [Horizontal,map_add];exact dvd_add h h'

theorem sub (h : Horizontal d n A) (h' : Horizontal d n B) : Horizontal d n (A-B) := by
  rw [Horizontal,map_sub];exact dvd_sub h h'

theorem mul (h : Horizontal d n A) (h' : Horizontal d n B) : Horizontal d n (A*B) := by
  rw [Horizontal,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  exact dvd_add (dvd_mul_of_dvd_right h' _) (dvd_mul_of_dvd_right h _)

theorem drop (h : Polynomial.X^(n+1) ∣ A) : Horizontal d n A := by
  rw [Horizontal,Polynomial.X_pow_dvd_iff]
  rw [Polynomial.X_pow_dvd_iff] at h
  intro i hi
  rw [sweep_coeff,h i (by omega),h (i+1) (by omega),map_zero,mul_zero,sub_zero]

theorem recurrence : Horizontal d n A ↔
    ∀ i < n, d (A.coeff i) = (i+1:E)*A.coeff (i+1) := by
  simp only [Horizontal,Polynomial.X_pow_dvd_iff,sweep_coeff,sub_eq_zero]

theorem extend_order (h : Horizontal d n A) (h₀ : A.coeff 0 = 0)
    (hc : ∀ i < n, (i+1:E) ≠ 0) : Polynomial.X^(n+1) ∣ A := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro i hi
  induction i with
  | zero => exact h₀
  | succ i ih =>
    exact (mul_eq_zero.mp (((recurrence.mp h _ (by omega)).symm).trans
      (by rw [ih (by omega),map_zero]))).resolve_left (hc i (by omega))

end Horizontal
end FS16Aster71
end
end

/- AsterHorizontal71 -/
section
/-! A single singular shifted determinant on an invariant component
already produces a coprime rational trajectory. Differentiating the
rectangular kernel replaces a separate Wronskian criterion. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial
open scoped Classical

variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {a b k m n x : ℕ} {A B P Q V W : Polynomial E}

theorem square_primitive (h : Approx V W k b A B)
    (hv : ¬ Polynomial.X ∣ V) (hw : ¬ Polynomial.X ∣ W) :
    ∃ x, k ≤ x ∧ x < b ∧ Nonempty (Primitive V W k x (2*x+2)) := by
  obtain ⟨hl,hm⟩ := h.nonzero hv hw
  obtain ⟨L,P,Q,hL,hP,hQ,hcop,rfl,rfl⟩ := coprime_pair hl hm
  obtain ⟨_,ha,hb,hc⟩ := h
  rw [natDegree_mul hL hP] at ha
  rw [natDegree_mul hL hQ] at hb
  let x := max (P.natDegree-k) (Q.natDegree+k)
  have hx : x = max (P.natDegree-k) (Q.natDegree+k) := rfl
  refine ⟨x,by omega,by omega,⟨⟨P,Q,hP,hQ,hcop,by omega,by omega,by omega,?_⟩⟩⟩
  apply order_cancel_degree hL (by omega : L.natDegree+(2*x+2) ≤ 2*b)
  rwa [show L*(V*P+W*Q) = V*(L*P)+W*(L*Q) by ring]

namespace Primitive
variable (p : Primitive V W k x (2*x+2))

theorem scalar_sweep (hv : ¬ Polynomial.X ∣ V)
    (h₁ : Horizontal d (2*x+1) V) (h₂ : Horizontal d (2*x+1) W) :
    ∃ z : E, sweep d p.A = C z*p.A ∧ sweep d p.B = C z*p.B := by
  obtain ⟨L,hL,hA,hB⟩ := (p.kernel (L:=sweep d p.A) (M:=sweep d p.B) (k:=1)
    hv (by omega) (by decide)).mp (by
      refine ⟨(sweep_degree _ _).trans_lt (Nat.lt_succ_of_le p.capA),
        (Nat.add_le_add_right (sweep_degree _ _) _).trans_lt (Nat.lt_succ_of_le p.capB),?_⟩
      have hh := Horizontal.drop (d:=d) (n:=2*x+1) p.contact
      have hh' := dvd_add (dvd_mul_of_dvd_right h₁ p.A) (dvd_mul_of_dvd_right h₂ p.B)
      have ht := dvd_sub hh hh'
      rw [map_add,Derivation.leibniz,Derivation.leibniz] at ht
      simp only [smul_eq_mul] at ht
      convert ht using 1
      ring)
  have he := eq_C_of_natDegree_eq_zero (show L.natDegree = 0 by omega)
  exact ⟨L.coeff 0,by rw [←he,hA],by rw [←he,hB]⟩

include p in
theorem normalized (hv : ¬ Polynomial.X ∣ V)
    (h₁ : Horizontal d (2*x+1) V) (h₂ : Horizontal d (2*x+1) W) :
    ∃ q : Primitive V W k x (2*x+2), sweep d q.A = 0 ∧ sweep d q.B = 0 := by
  obtain ⟨z,hA,hB⟩ := p.scalar_sweep hv h₁ h₂
  let a := p.A.leadingCoeff
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr p.nonzeroA
  have h₀ : d a = z*a := by
    rw [show a=p.A.leadingCoeff from rfl,←sweep_last,hA,coeff_C_mul]
    rfl
  have hi : d a⁻¹ + a⁻¹*z = 0 := by
    have ht := d.leibniz a a⁻¹
    rw [mul_inv_cancel₀ ha,Derivation.map_one_eq_zero,h₀,smul_eq_mul,smul_eq_mul] at ht
    apply mul_left_cancel₀ ha
    rw [mul_zero]
    linear_combination -ht
  have norm {T : Polynomial E} (hT : sweep d T = C z*T) :
      sweep d (C a⁻¹*T) = 0 := by
    rw [Derivation.leibniz,hT,sweep_C,smul_eq_mul,smul_eq_mul]
    calc
      _ = C (d a⁻¹ + a⁻¹*z)*T := by rw [map_add,map_mul];ring
      _ = 0 := by rw [hi,map_zero,zero_mul]
  have he : C a⁻¹ * C a = 1 := by rw [←map_mul,inv_mul_cancel₀ ha,map_one]
  have hu : C a⁻¹ ≠ (0:Polynomial E) := left_ne_zero_of_mul_eq_one he
  have hcop : IsCoprime (C a⁻¹*p.A) (C a⁻¹*p.B) := by
    obtain ⟨L,M,h⟩ := p.gcd
    refine ⟨C a*L,C a*M,?_⟩
    calc
      _ = (C a⁻¹*C a)*(L*p.A+M*p.B) := by ring
      _ = 1 := by rw [he,h,one_mul]
  have hd (T : Polynomial E) : (C a⁻¹*T).natDegree = T.natDegree :=
    natDegree_C_mul (inv_ne_zero ha)
  refine ⟨⟨_,_,mul_ne_zero hu p.nonzeroA,mul_ne_zero hu p.nonzeroB,hcop,
    (hd _).trans_le p.capA,by rw [hd];exact p.capB,by rw [hd,hd];exact p.full,?_⟩,
    norm hA,norm hB⟩
  rw [show V*(C a⁻¹*p.A) + W*(C a⁻¹*p.B) = C a⁻¹*(V*p.A+W*p.B) by ring]
  exact dvd_mul_of_dvd_right p.contact _

end Primitive
end FS16Aster71
end
end

/- AsterCenter71 -/
section
/-! Horizontal Taylor polynomials are translates of polynomials over the
constant field. In degree below the characteristic, specialization at
the moving center is injective on such polynomials. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial
open scoped Classical

variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {a b k m n x : ℕ} {A B P Q V W : Polynomial E}

variable {u : E}

def coeffDer (d : Derivation ℤ E E) : Derivation ℤ (Polynomial E) (Polynomial E) :=
  PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs

theorem coeffDer_coeff (d : Derivation ℤ E E) (P : Polynomial E) (i : ℕ) :
    (coeffDer d P).coeff i = d (P.coeff i) := rfl

theorem coeffDer_C (d : Derivation ℤ E E) (a : E) :
    coeffDer d (C a) = C (d a) := by
  ext i;rw [coeffDer_coeff,coeff_C,coeff_C];split <;> simp

theorem translate_sweep (hu : d u = 1) (P : Polynomial E) :
    sweep d (taylor u P) = taylor u (coeffDer d P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add _ p q,map_add,hp,hq,map_add,map_add]
  | monomial n a =>
    induction n with
    | zero =>
      rw [←C_mul_X_pow_eq_monomial,pow_zero,mul_one,taylor_C,sweep_C,coeffDer_C,taylor_C]
    | succ n ih =>
      have hX : coeffDer d Polynomial.X = 0 := by
        ext i;rw [coeffDer_coeff,coeff_X];split <;> simp
      rw [mono_next,taylor_mul,Derivation.leibniz,Derivation.leibniz,
        smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,ih,hX,
        taylor_X,map_add _ Polynomial.X,sweep_X,sweep_C,hu,map_one,neg_add_cancel,
        mul_zero,zero_add,mul_zero,zero_add,taylor_mul,taylor_X]

theorem sweep_back (hu : d u = 1) (hp : sweep d P = 0) :
    coeffDer d (taylor (-u) P) = 0 := by
  have hh := translate_sweep hu (taylor (-u) P)
  rw [taylor_taylor,add_neg_cancel,taylor_zero,hp] at hh
  have he := congrArg (taylor (-u)) hh.symm
  rwa [taylor_taylor,neg_add_cancel,taylor_zero,map_zero] at he

theorem const_zero (hu : d u = 1) (hp : coeffDer d P = 0)
    (hc : ∀ i < P.natDegree, (i+1:E) ≠ 0) (he : eval u P = 0) : P = 0 := by
  have hh : Horizontal d P.natDegree (taylor u P) :=
    Horizontal.of_zero (by rw [translate_sweep hu,hp,map_zero])
  have h0 : (taylor u P).coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero,taylor_eval,zero_add,he]
  have hs : (taylor u P).natDegree < P.natDegree+1 := by rw [natDegree_taylor];omega
  have h := small_power hs (hh.extend_order h0 hc)
  have he := congrArg (taylor (-u)) h
  rwa [taylor_taylor,neg_add_cancel,taylor_zero,map_zero] at he

theorem coeffDer_map (φ : F →+* E) (hd : ∀ x, d (φ x) = 0) (p : Polynomial F) :
    coeffDer d (p.map φ) = 0 := by
  ext i;rw [coeffDer_coeff,coeff_map,hd,coeff_zero]

end FS16Aster71
end
end

/- AsterFreshBase71 -/
section
/-! Derivations in the two rational function fields. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

def NaturalDeriv (k : Type) [Field k] [Algebra (Polynomial k) E]
    (d : Derivation ℤ E E) :=
  ∀ p : Polynomial k, d (algebraMap (Polynomial k) E p) = algebraMap (Polynomial k) E (derivative p)

theorem fractions_field (k E : Type) [Field k] [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] : Fractions (algebraMap (Polynomial k) E) := by
  intro z
  obtain ⟨p,q,hq,h⟩ := IsFractionRing.div_surjective (Polynomial k) z
  have hn : algebraMap (Polynomial k) E q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr (nonZeroDivisors.ne_zero hq)
  exact ⟨p,q,hn,(div_eq_iff hn).mp h⟩

theorem natural_exists (k E : Type) [Field k] [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] : ∃ d : Derivation ℤ E E,NaturalDeriv k d := by
  let D : Derivation ℤ (Polynomial k) (Polynomial k) := derivative'.restrictScalars ℤ
  apply (fractions_field k E).extend (D:=D)
  intro f hf
  have h0 := IsFractionRing.injective (Polynomial k) E
    ((RingHom.mem_ker.mp hf).trans (map_zero _).symm)
  rw [h0,map_zero]
  exact zero_mem _

theorem NaturalDeriv.var (h : NaturalDeriv k d) : d (ν Polynomial.X) = 1 := by
  rw [h,derivative_X,map_one]

theorem NaturalDeriv.constant (h : NaturalDeriv k d) (a : k) :
    d (lifted E a) = 0 := by
  change d (ν (C a)) = 0
  rw [h,derivative_C,map_zero]

variable [Algebra k F]

def freshMap (k E F H : Type) [Field k] [Field E] [Field F] [Field H]
    [Algebra k F] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
    [Algebra (Polynomial F) H] [IsFractionRing (Polynomial F) H] : E →+* H :=
  IsFractionRing.lift (g:=(algebraMap (Polynomial F) H).comp (mapRingHom (algebraMap k F)))
    ((IsFractionRing.injective ..).comp (Polynomial.map_injective _ (algebraMap k F).injective))

theorem freshMap_apply (p : Polynomial k) :
    freshMap k E F H (ν p) = κ (p.map (algebraMap k F)) :=
  IsFractionRing.lift_algebraMap _ p

variable [Algebra E H]

theorem Fresh.deriv (h : Fresh k F E H)
    (he : NaturalDeriv k d) (hf : NaturalDeriv F δ) (a : E) :
    δ (algebraMap E H a) = algebraMap E H (d a) := by
  let f := algebraMap E H
  have hp (p : Polynomial k) : δ (f (ν p)) = f (d (ν p)) := by
    unfold f
    rw [he,h,h,hf,derivative_map]
  obtain ⟨p,q,hq,h'⟩ := fractions_field k E a
  apply mul_left_cancel₀ ((map_ne_zero_iff f f.injective).mpr hq)
  have hh := hp p
  rw [h',map_mul,Derivation.leibniz,Derivation.leibniz,hp q,map_add,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,map_mul,map_mul] at hh
  exact add_left_cancel hh

end FS16Aster71
end
end

/- AsterSpecial71 -/
section
/-! Specialization of regular rational functions from the independent center. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Polynomial Finset
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F} {a b : H}
  {σ : Type} {φ : MvPolynomial σ E →+* F} {ψ : MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

def Same (v x : F) (a : H) :=
  ∃ p q : Polynomial F, eval v q ≠ 0 ∧ eval v p = x*eval v q ∧ κ p = a*κ q

theorem Same.add (h : Same v x a) (g : Same v y b) : Same v (x+y) (a+b) := by
  obtain ⟨p,q,hq,hp,hp'⟩ := h
  obtain ⟨r,s,hs,hr,hr'⟩ := g
  refine ⟨p*s+q*r,q*s,by rw [eval_mul];exact mul_ne_zero hq hs,?_,?_⟩
  · rw [eval_add,eval_mul,eval_mul,eval_mul,hp,hr];ring
  · rw [map_add,map_mul,map_mul,map_mul,hp',hr'];ring

theorem Same.mul (h : Same v x a) (g : Same v y b) : Same v (x*y) (a*b) := by
  obtain ⟨p,q,hq,hp,hp'⟩ := h
  obtain ⟨r,s,hs,hr,hr'⟩ := g
  refine ⟨p*r,q*s,by rw [eval_mul];exact mul_ne_zero hq hs,?_,?_⟩
  · rw [eval_mul,eval_mul,hp,hr];ring
  · rw [map_mul,map_mul,hp',hr'];ring

theorem Same.zero (h : Same v x a) (ha : a = 0) : x = 0 := by
  subst a
  obtain ⟨p,q,hq,hp,hp'⟩ := h
  rw [zero_mul] at hp'
  have he := (map_eq_zero_iff κ (IsFractionRing.injective ..)).mp hp'
  rw [he,eval_zero] at hp
  exact (mul_eq_zero.mp hp.symm).resolve_right hq

theorem same_map (ρ : E →+* F) [Algebra k F]
    (hc : ∀ a : k, ρ (lifted E a) = algebraMap k F a)
    (p : Polynomial k) :
    eval (ρ (ν Polynomial.X)) (p.map (algebraMap k F)) = ρ (ν p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add,eval_add,hp,hq,map_add,map_add]
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial,Polynomial.map_mul,map_C,Polynomial.map_pow,
      map_X,eval_mul,eval_C,eval_X_pow,map_mul,map_mul,map_pow,map_pow,←hc]
    rfl

variable [Algebra k F] [Algebra E H]

theorem Fresh.same (h : Fresh k F E H) (ρ : E →+* F)
    (hc : ∀ a : k, ρ (lifted E a) = algebraMap k F a) (w : E) :
    Same (ρ (ν Polynomial.X)) (ρ w) (algebraMap E H w) := by
  obtain ⟨p,q,hq,he⟩ := fractions_field k E w
  refine ⟨p.map (algebraMap k F),q.map (algebraMap k F),?_,?_,?_⟩
  · rw [same_map ρ hc]
    exact (map_ne_zero_iff _ ρ.injective).mpr hq
  · rw [same_map ρ hc,same_map ρ hc,he,map_mul]
  · rw [←h,←h,he,map_mul]

theorem same_polynomial (hc : ∀ a, Same v (φ (MvPolynomial.C a)) (ψ (MvPolynomial.C a)))
    (hv : ∀ i,Same v (φ (MvPolynomial.X i)) (ψ (MvPolynomial.X i))) (p : MvPolynomial σ E) :
    Same v (φ p) (ψ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact hc a
  | add _ _ h g => rw [map_add,map_add];exact h.add g
  | mul_X _ i h => rw [map_mul,map_mul];exact h.mul (hv i)

theorem same_prime (hc : ∀ a, Same v (φ (MvPolynomial.C a)) (ψ (MvPolynomial.C a)))
    (hv : ∀ i,Same v (φ (MvPolynomial.X i)) (ψ (MvPolynomial.X i))) :
    RingHom.ker ψ ≤ RingHom.ker φ :=
  fun p hp => (same_polynomial hc hv p).zero hp

end FS16Aster71
end
end

/- AsterMinor71 -/
section
/-! A common multiplier for all complementary minors of a shifted pair. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] {D : MvPolynomial σ E}
  {P Q : Polynomial (MvPolynomial σ E)} {V W A B : Polynomial F}
  {d x k a b m n t r c s : ℕ} {w : σ → ℕ}
  {φ : MvPolynomial σ E →+* F} {ρ : E →+* F}
  {e : (Fin m ⊕ Fin k) ≃ Col a b}

theorem price_pad {I : Type} [Fintype I] [DecidableEq I]
    {M : Matrix I I (MvPolynomial σ E)} {l q : ℕ}
    (u v h : I → ℕ)
    (hh : ∀ i j, Priced w c (h i) (u i) (v j) (M i j))
    (hu : l + (∑ i,u i) ≤ r + ∑ i,v i) (ht : (∑ i,h i) ≤ q)
    (hD : WeightCap w c D) :
    WeightCap w (r*c+q) (D^l * M.det) := by
  rw [det_apply',mul_sum]
  refine WeightCap.sum fun π _ => ?_
  rw [←map_intCast (MvPolynomial.C (σ:=σ) (R:=E)),mul_left_comm]
  refine WeightCap.scal ?_ _
  by_cases he : ∏ i, M (π i) i = 0
  · rw [he,mul_zero]
    exact WeightCap.zero
  have hc (i : I) := hh (π i) i (prod_ne_zero_iff.mp he i (mem_univ i))
  apply ((hD.pow l).mul (WeightCap.prod (fun i _ => (hc i).2))).mono
  rw [sum_add_distrib,←sum_mul,Equiv.sum_comp π h,←add_assoc,←add_mul]
  refine Nat.add_le_add (Nat.mul_le_mul_right c ?_) ht
  have hu' : l + ((∑ i,(u (π i)-v i))+(∑ i,v i)) ≤ r + ∑ i,v i := by
    rw [←sum_add_distrib]
    simp_rw [fun i => Nat.sub_add_cancel (hc i).1]
    rwa [Equiv.sum_comp π u]
  omega

def chooseRows (E : Type) [CommRing E] (f : Fin k → Col a b) :=
  (1 : Matrix (Col a b) (Col a b) E).submatrix f id

theorem chooseRows_map {R S : Type} [CommRing R] [CommRing S]
    (η : R →+* S) (f : Fin k → Col a b) :
    (chooseRows R f).map η = chooseRows S f := by
  ext i j : 1
  simp [chooseRows,Matrix.one_apply]

theorem chooseRows_mul {R : Type} [CommRing R]
    (f : Fin k → Col a b) (M : Matrix (Col a b) (Fin k) R) :
    (chooseRows R f) * M = M.submatrix f id := by
  ext i j : 1
  change ((1 : Matrix (Col a b) (Col a b) R) * M) (f i) j = M (f i) j
  exact congrArg (fun N : Matrix (Col a b) (Fin k) R => N (f i) j) (Matrix.one_mul M)

theorem chooseRows_scale {R : Type} [CommRing R] (e : (Fin m ⊕ Fin k) ≃ Col a b)
    (D : R) (P Q : Polynomial R) (f : Fin k → Col a b) :
    D^baseWeight a b * stackDet e (tableau P Q a b m) (chooseRows R f) =
    D^(∑ i, index (f i)) * stackDet e (panel D P Q a b m) (chooseRows R f) := by
  let g : Fin m ⊕ Fin k → R := Sum.elim (fun _ => 1) (fun i => D^index (f i))
  let h : Fin m ⊕ Fin k → R := fun i => D^index (e i)
  have hg : D^(∑ i, index (f i)) = ∏ i, g i := by
    simp [g,Fintype.prod_sum_type,prod_pow_eq_pow_sum]
  have hh : D^baseWeight a b = ∏ i,h i := by
    unfold h baseWeight
    rw [prod_pow_eq_pow_sum,Equiv.sum_comp e index]
  rw [hh,hg,stackDet,stackDet,←det_mul_row,←det_mul_column]
  congr 1
  ext i j
  cases i with
  | inl i =>
    change D^index (e j)*shiftRow P Q i (e j) = 1*(D^index (e j)*shiftRow P Q i (e j))
    rw [one_mul]
  | inr i =>
    change D^index (e j)*chooseRows R f i (e j) = D^index (f i)*chooseRows R f i (e j)
    simp only [chooseRows,submatrix_apply,id_eq,Matrix.one_apply]
    split_ifs with he
    · rw [he]
    · rw [mul_zero,mul_zero]

theorem Budget.minor (h : Budget w c s n P Q) (hD : WeightCap w c D)
    (e : (Fin m ⊕ Fin k) ≃ Col a b) (f : Fin k → Col a b)
    (ha : a=x+d+k) (hb : b+d=x+k) (hm : m=2*x+k) (hd : d ≤ x) (hn : m ≤ n)
    (hf : (∑ i,index (f i)) ≤ tailWeight t k) :
    WeightCap w (tariff d x k t*c+m*s)
      (D^(tailWeight t k - ∑ i,index (f i)) *
       stackDet e (tableau P Q a b m) (chooseRows _ f)) := by
  let L : Fin m ⊕ Fin k → ℕ := Sum.elim Fin.val (fun i => index (f i))
  let J : Fin m ⊕ Fin k → ℕ := Sum.elim (fun _ => s) (fun _ => 0)
  refine price_pad L (fun i => index (e i)) J ?_ ?_ ?_ hD
  · rintro (i|i) j
    · exact h.row (i.isLt.trans_le hn) (e j)
    · change Priced w c 0 (index (f i)) (index (e j)) (chooseRows _ f i (e j))
      simp only [chooseRows,submatrix_apply,id_eq,Matrix.one_apply]
      split_ifs with he
      · rw [he]
        exact fun _ => ⟨le_rfl,WeightCap.one.mono (Nat.zero_le _)⟩
      · exact fun h => (h rfl).elim
  · rw [Equiv.sum_comp e index,Fintype.sum_sum_type]
    change _ + (ladder m + (∑ i,index (f i))) ≤ _ + baseWeight a b
    have := price_identity ha hb hm hd t
    omega
  · simp [J,Fintype.sum_sum_type]

end FS16Aster71
end
end

/- AsterPlate71 -/
section
/-! All rectangular completions share the same normalization of their output. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] {D : MvPolynomial σ E}
  {P Q : Polynomial (MvPolynomial σ E)} {V W A B : Polynomial F}
  {d x k a b m n t r c s : ℕ} {w : σ → ℕ}
  {φ : MvPolynomial σ E →+* F} {ρ : E →+* F}
  {e : (Fin m ⊕ Fin k) ≃ Col a b}

theorem shift_limit (ha : A.natDegree ≤ t) (hb : B.natDegree ≤ t)
    {f : Fin k → Col a b} (hf : tailWeight t k < (∑ i,index (f i))) :
    (chooseRows F f * shifts A B a b k).det = 0 := by
  rw [chooseRows_mul,det_apply']
  refine sum_eq_zero fun π _ => ?_
  suffices H : ∏ i, (shifts A B a b k) (f (π i)) i = 0 from (mul_eq_zero_of_right _ H)
  by_contra he
  have hi (i : Fin k) : index (f (π i)) ≤ t+i.val := by
    have hn := prod_ne_zero_iff.mp he i (mem_univ i)
    by_contra! h
    apply hn
    cases hj : f (π i) with
    | inl j =>
      rw [hj] at h
      change (A * Polynomial.X^i.val).coeff j = 0
      exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt
        (by rw [natDegree_X_pow]; exact (Nat.add_le_add_right ha _).trans_lt h))
    | inr j =>
      rw [hj] at h
      change (B * Polynomial.X^i.val).coeff j = 0
      exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt
        (by rw [natDegree_X_pow]; exact (Nat.add_le_add_right hb _).trans_lt h))
  apply hf.not_ge
  have h := sum_le_sum (s:=univ) (fun i _ => hi i)
  rw [Equiv.sum_comp π (fun i => index (f i)),sum_add_distrib] at h
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,tailWeight,ladder] using h

def Fits (φ : MvPolynomial σ E →+* F) (w : σ → ℕ) (m : ℕ) (v : F) :=
  ∃ g, WeightCap w m g ∧ φ g = v

theorem Fits.zero : Fits φ w m 0 := ⟨0,WeightCap.zero,map_zero _⟩

theorem Fits.sum {ι : Type} {S : Finset ι} {v : ι → F}
    (h : ∀ i ∈ S, Fits φ w m (v i)) : Fits φ w m (∑ i ∈ S,v i) := by
  choose! g hc he using h
  exact ⟨_,WeightCap.sum hc,by rw [map_sum]; exact sum_congr rfl he⟩

theorem Fits.scal {v : F} (h : Fits φ w m v) (hc : ∀ y, φ (MvPolynomial.C y) = ρ y)
    (z : E) : Fits φ w m (ρ z * v) := by
  obtain ⟨g,hg,rfl⟩ := h
  exact ⟨_,hg.scal z,by rw [map_mul,hc]⟩

namespace Common
variable (H : Common φ ρ e D P Q A B)
include H

theorem minor (h : Budget w c s n P Q) (hD : WeightCap w c D)
    (ha : a=x+d+k) (hb : b+d=x+k) (hm : m=2*x+k) (hd : d ≤ x) (hn : m ≤ n)
    (f : Fin k → Col a b) :
    Fits φ w (tariff d x k (x+d)*c+m*s)
      (((φ D)^baseWeight a b)⁻¹ * ((φ D)^tailWeight (x+d) k *
        φ (stackDet e (panel D P Q a b m) (chooseRows _ f)))) := by
  rcases le_or_gt (∑ i,index (f i)) (tailWeight (x+d) k) with hf|hf
  · refine ⟨_,h.minor hD e f ha hb hm hd hn hf,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero (baseWeight a b) H.unit)
    rw [mul_inv_cancel_left₀ (pow_ne_zero _ H.unit)]
    rw [←map_pow,←map_mul,←map_pow,←map_mul]
    apply congrArg φ
    rw [mul_left_comm,chooseRows_scale,←mul_assoc,←pow_add,Nat.sub_add_cancel hf]
  have hc := H.mul (chooseRows E f)
  rw [chooseRows_map,chooseRows_map,shift_limit (A:=A) (B:=B)
    (by have := H.capA; omega) (by have := H.capB;omega) hf,mul_zero] at hc
  rw [hc,mul_zero,mul_zero]
  exact Fits.zero

theorem all (h : Budget w c s n P Q) (hD : WeightCap w c D)
    (ha : a=x+d+k) (hb : b+d=x+k) (hm : m=2*x+k) (hd : d ≤ x) (hn : m ≤ n)
    (N : Matrix (Fin k) (Col a b) E) :
    Fits φ w (tariff d x k (x+d)*c+m*s)
      ((((φ D)^baseWeight a b)⁻¹ * (φ D)^tailWeight (x+d) k * H.c) *
        (N.map ρ * shifts A B a b k).det) := by
  rw [mul_assoc,mul_assoc,←H.mul,← Matrix.mul_one (N.map MvPolynomial.C),
    stack_sum,map_sum,mul_sum,mul_sum]
  refine Fits.sum fun f _ => ?_
  have hh := (H.minor h hD ha hb hm hd hn f).scal H.coeff (∏ i,N i (f i))
  rw [map_mul,map_prod]
  simp_rw [Matrix.map_apply,H.coeff]
  rw [map_prod] at hh
  rw [mul_left_comm ((φ D)^tailWeight (x+d) k),mul_left_comm (((φ D)^baseWeight a b)⁻¹)]
  exact hh

end Common
end FS16Aster71
end
end

/- AsterVander71 -/
section
/-! Distinct evaluations recover degree-k products in the two blocks independently. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] {D : MvPolynomial σ E}
  {P Q : Polynomial (MvPolynomial σ E)} {V W A B : Polynomial F}
  {d x k a b m n t r c s : ℕ} {w : σ → ℕ}
  {φ : MvPolynomial σ E →+* F} {ρ : E →+* F}
  {e : (Fin m ⊕ Fin k) ≃ Col a b}

def readRow (u : Fin k → E) (y : Fin k → Bool) (a b : ℕ) : Matrix (Fin k) (Col a b) E :=
  Matrix.of fun i j => eval (u i) (pairColumns (if y i then 1 else 0) (if y i then 0 else 1) j)

theorem readRow_mul (ha : A.natDegree+k ≤ a) (hb : B.natDegree+k ≤ b)
    (u : Fin k → E) (y : Fin k → Bool) (ρ : E →+* F) (i j : Fin k) :
    ((readRow u y a b).map ρ * shifts A B a b k) i j =
      eval (ρ (u i)) (if y i then A else B) * ρ (u i ^ j.val) := by
  let U : Polynomial F := if y i then 1 else 0
  let V : Polynomial F := if y i then 0 else 1
  let L := fun i : Fin k => leval (ρ (u i))
  have hrow (l : Col a b) :
      (readRow u y a b).map ρ i l = completion U V L a b i l := by
    change ρ (eval (u i) (pairColumns _ _ l)) = eval (ρ (u i)) (pairColumns U V l)
    cases l <;> cases hy : y i <;> simp [pairColumns,U,V,hy]
  rw [Matrix.mul_apply]
  simp_rw [hrow]
  rw [←Matrix.mul_apply,completion_mul A B U V L ha hb i j]
  change eval _ _ = _
  cases hy : y i <;> simp [U,V,hy]

theorem readRow_det (ha : A.natDegree+k ≤ a) (hb : B.natDegree+k ≤ b)
    (u : Fin k → E) (y : Fin k → Bool) (ρ : E →+* F) :
    ((readRow u y a b).map ρ * shifts A B a b k).det =
      (∏ i,eval (ρ (u i)) (if y i then A else B)) * ρ (vandermonde u).det := by
  rw [RingHom.map_det,←det_mul_column]
  congr 1
  ext i j
  exact readRow_mul ha hb u y ρ i j

theorem Common.evals (H : Common φ ρ e D P Q A B)
    (h : Budget w c s n P Q) (hD : WeightCap w c D)
    (ha : a=x+d+k) (hb : b+d=x+k) (hm : m=2*x+k) (hd : d ≤ x) (hn : m ≤ n)
    (u : Fin k → E) (hu : Function.Injective u) (y : Fin k → Bool) :
    Fits φ w (tariff d x k (x+d)*c+m*s)
      ((((φ D)^baseWeight a b)⁻¹ * (φ D)^tailWeight (x+d) k * H.c) *
        ∏ i,eval (ρ (u i)) (if y i then A else B)) := by
  have hh := (H.all h hD ha hb hm hd hn (readRow u y a b)).scal H.coeff
    (vandermonde u).det⁻¹
  rw [readRow_det H.capA H.capB,map_inv₀,←mul_assoc _ _ (ρ (vandermonde u).det),
    mul_left_comm,inv_mul_cancel₀
      ((map_ne_zero_iff _ ρ.injective).mpr (det_vandermonde_ne_zero_iff.mpr hu)),mul_one] at hh
  exact hh

end FS16Aster71
end
end

end
end

/- JointSlots -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace FS16Aster71.Tickets
variable {a b c s e f k : ℕ}

/-- The extra cap is on the sum of the two highest jet exponents.
Only a double or a triple can require one unit of this cap. -/
def pairedGain (a b c s e f : ℕ) :=
  let r := min e f
  min (gain a b c s r)
    (min (min (a+f+r) (s+f+r)) ((2*s+b+f+r)/2))

theorem paired_slots (h : Fits a b c s (min e f) k)
    (hA : k ≤ a+f+min e f) (hS : k ≤ s+f+min e f)
    (hB : 2*k ≤ 2*s+b+f+min e f) :
    ∃ j n l u, j ≤ e ∧ j+n ≤ f ∧ Reserve a b c s k j n l u := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  let j := min (min e f) (k/3)
  have hj : j ≤ e := by unfold j; omega
  have hf : j ≤ f := by unfold j; omega
  have hg : 3*j ≤ k := by unfold j; omega
  have ha : k ≤ 2*a+j := by unfold j; omega
  have hs : k ≤ 2*s+j := by unfold j; omega
  have hb : k ≤ s+b+j := by unfold j; omega
  have hc : 3*k ≤ 4*s+2*b+j := by unfold j; omega
  have hx : k ≤ a+f+j := by unfold j; omega
  have hy : k ≤ s+f+j := by unfold j; omega
  have hz : 2*k ≤ 2*s+b+f+j := by unfold j; omega
  let n := min ((k-3*j)/2) (f-j)
  let l := k-3*j-2*n
  let u := k-s
  refine ⟨j,n,l,u,hj,by unfold n; omega,?_⟩
  constructor <;> simp only [u,l,n] <;> omega

theorem paired_gain_ok (a b c s e f : ℕ) :
    ∃ j n l u, j ≤ e ∧ j+n ≤ f ∧ Reserve a b c s (pairedGain a b c s e f) j n l u := by
  apply paired_slots
  · have ho : pairedGain a b c s e f ≤ gain a b c s (min e f) := min_le_left ..
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := gain_fits a b c s (min e f)
    constructor <;> omega
  all_goals unfold pairedGain; dsimp only; omega
end FS16Aster71.Tickets
end

/- HingeFrame -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section HingeFrame
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace FS16Aster71.Hinge
variable {C R E f B J i j t b : Nat}

def Seat (C R E f J i b j : Nat) : Prop :=
  let s := R+2*f-b
  let r := min E (J/2)
  j ≤ 3*i ∧ j ≤ 2*i+r ∧ j ≤ 3*s ∧ j ≤ 2*s+r ∧
  j ≤ s+b+(C-f) ∧ j ≤ s+b+r ∧ 4*j ≤ 6*s+3*b ∧
  3*j ≤ 4*s+2*b+r ∧ j ≤ i+J ∧ j ≤ s+J ∧ 2*j ≤ 2*s+b+J

structure Phase (C R E f J : Nat) : Prop where
  bound : R ≤ E
  less : E ≤ C
  set : f ≤ C
  pos : 0 < f
  first : f + min E (f-1) ≤ J
  last : J ≤ f + min E f

def brim (R f J t : Nat) := min (R+f-t) (2*R+2*f-J-2*t)

theorem advance (h : Phase C R E f J) (hb : b ≤ R+2*f)
    (hs : Seat C R E f J i b j) (hp : ¬ Seat C R E f (J-1) i b j) :
    f+J ≤ j := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  simp only [Seat] at hs hp
  apply Classical.byContradiction
  intro h
  apply hp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := hs
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega⟩

theorem Phase.steps (h : Phase C R E f J) :
    0 < J ∧ f ≤ J ∧ J ≤ 2*f ∧ f+min E (f-1) ≤ J ∧ f = max ((J+1)/2) (J-E) := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  omega

theorem Phase.lower (h : Phase C R E f J) (hb : b ≤ R+2*f)
    (hs : Seat C R E f J i b (f+J+t)) :
    t ≤ R ∧ J+t ≤ C+R ∧ f+t ≤ i ∧ b ≤ brim R f J t := by
  have hx := h.steps
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  simp only [Seat] at hs
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := hs
  unfold brim
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem Phase.accept (h : Phase C R E f J)
    (ht : t ≤ R) (hz : J+t ≤ C+R)
    (hi : f+t ≤ i) (hu : b ≤ brim R f J t) :
    Seat C R E f J i b (f+J+t) := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  unfold brim at hu
  unfold Seat
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega⟩

theorem Phase.previous (h : Phase C R E f J)
    (ht : t ≤ R) (hz : J+t ≤ C+R)
    (hi : f+t < i) (hu : b < brim R f J t) :
    Seat C R E f (J-1) i b (f+J+t) := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  unfold brim at hu
  unfold Seat
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega⟩

theorem edge (h : Phase C R E f J) (hb : b ≤ R+2*f) :
    Seat C R E f J i b j ∧ ¬ Seat C R E f (J-1) i b j ↔
      ∃ t, j=f+J+t ∧ t ≤ R ∧ J+t ≤ C+R ∧ f+t ≤ i ∧ b ≤ brim R f J t ∧
        (b = brim R f J t ∨ i=f+t) := by
  constructor
  · rintro ⟨hs,hp⟩
    have he := advance h hb hs hp
    obtain ⟨t,rfl⟩ : ∃ t, j=f+J+t := ⟨j-(f+J),by omega⟩
    obtain ⟨ht,hz,hi,hu⟩ := h.lower hb hs
    refine ⟨t,rfl,ht,hz,hi,hu,?_⟩
    apply Classical.byContradiction
    intro hn
    exact hp (h.previous ht hz (by omega) (by omega))
  · rintro ⟨t,rfl,ht,hz,hi,hu,he⟩
    refine ⟨h.accept ht hz hi hu,?_⟩
    intro hp
    have hx := h.steps
    simp only [Seat] at hp
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := hp
    unfold brim at he
    omega

theorem Phase.width (h : Phase C R E f J) (ht : t ≤ R) :
    brim R f J t ≤ R+2*f ∧
    brim R f J t + 2*t + 2*J = min (R+f+t+2*J) (2*R+2*f+J) := by
  have hx := h.steps
  unfold brim
  omega

theorem Phase.count (hC : 2 ≤ C) (h : Phase C R E f J) (ht : t ≤ R) (hz : J+t ≤ C+R) :
    2*(2*f+J+2*t) ≤ 3*(2*C+R) ∧
    brim R f J t + (C-f) + (f+t) ≤ 2*(2*C+R) := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  unfold brim
  omega

variable {m a d z : Nat}

def active (C R E f J b i : Nat) :=
  let s := R+2*f-b
  let r := min E (J/2)
  min (min (min (3*i) (2*i+r))
        (min (min (min (3*s) (2*s+r)) (min (s+b+(C-f)) (s+b+r)))
          (min ((6*s+3*b)/4) ((4*s+2*b+r)/3))))
    (min (min (i+J) (s+J)) ((2*s+b+J)/2))

theorem seats : j ≤ active C R E f J b i ↔ Seat C R E f J i b j := by
  unfold active Seat
  simp only [Nat.le_min, Nat.le_div_iff_mul_le (by decide : 0<2),
    Nat.le_div_iff_mul_le (by decide : 0<3), Nat.le_div_iff_mul_le (by decide : 0<4)]
  rw [Nat.mul_comm j 4,Nat.mul_comm j 3,Nat.mul_comm j 2]
  simp only [and_assoc]

theorem Seat.raise (h : Seat C R E f (J-1) i b j) : Seat C R E f J i b j := by
  simp only [Seat] at h ⊢
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := h
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega⟩

theorem Phase.either (h : Phase C R E f J) :
    f=(J+1)/2 ∨ R+f ≤ J := by
  have := h.steps
  have := h.bound
  omega

theorem tally_linear (ht : t≤R) (hb : J≤2*f)
    (hf : f=(J+1)/2 ∨ R+f ≤ J) :
    let B := brim R f J t
    (B=R+f-t ∧ f=(J+1)/2 ∧ J+2*t ≤ 2*R) ∨
    (B=2*R+2*f-J-2*t ∧ 2*R ≤ J+2*t) := by
  unfold brim
  omega

theorem tally_one (f J t R m B : Nat) (h1 : t ≤ R) (h2 : J ≤ 2*f)
    (h3 : f=(J+1)/2 ∨ R+f≤J) (h4 : 2*f+J+2*t ≤ m)
    (h5 : B = brim R f J t) :
    B+(m-(f+J+t)+1)-(f+t) =
     min (m+1+R-(3*(J+2*t)+1)/2) (m+1+2*R-2*(J+2*t)) := by
  rw [h5]
  rcases tally_linear h1 h2 h3 with h | h <;> omega

theorem tally_two (C d a f J m t B : Nat) (hf : f ≤ C)
    (hf' : B+(C-f)+d+(f+t) ≤ a) (hm : 2*f+J+2*t ≤ m) :
    B+((min (m-(f+J+t)) (a-B-(C-f)-d)+1)-(f+t)) =
      min (a+1-(C+d)-t) (B+(m-(f+J+t)+1)-(f+t)) := by
  omega

theorem cap_tally (h : Phase C R E f J)
    (ht : t ≤ R) (hz : J+t ≤ C+R) (ha : 2*(2*C+R+3*d) ≤ a)
    (hm : 3*(2*C+R+3*d) ≤ 2*m) (hC : 2 ≤ C) :
    brim R f J t +
        ((min (m-(f+J+t)) (a-brim R f J t-(C-f)-d)+1) - (f+t)) =
      min (a+1-(C+d)-t)
        (min (m+1+R-(3*(J+2*t)+1)/2) (m+1+2*R-2*(J+2*t))) := by
  have hy := h.count hC ht hz
  have h₁ : 2*f+J+2*t ≤ m := by omega
  have h₂ : brim R f J t+(C-f)+d+(f+t) ≤ a := by omega
  rw [tally_two C d a f J m t _ h.set h₂ h₁,
    tally_one f J t R m _ ht h.steps.2.2.1 h.either h₁ rfl]

theorem phase_chart (h : R≤E) (h' : E≤C) (hj : 1 ≤ J) (hj' : J ≤ C+R) :
    Phase C R E (max ((J+1)/2) (J-E)) J := by
  constructor <;> omega

end FS16Aster71.Hinge
end HingeFrame

section HingeEdges
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
namespace FS16Aster71.Hinge
open Finset
variable {a m C R E d f B J i j t b : ℕ}

def slice (a m C R E d f J : ℕ) :=
  ∑ b ∈ range (R+2*f+1), ∑ i ∈ range (a-b-(C-f)-d+1), (m-i-active C R E f J b i)

abbrev Point := Σ (_ : ℕ), Σ (_ : ℕ), ℕ

def stepsAt (a m C R E d f J : ℕ) : Finset Point :=
  (range (R+2*f+1)).sigma fun b => (range (a-b-(C-f)-d+1)).sigma fun i =>
    Ioc (active C R E f (J-1) b i) (min (active C R E f J b i) (m-i))

theorem in_steps :
    (⟨b,i,j⟩ : Point) ∈ stepsAt a m C R E d f J ↔
    b ≤ R+2*f ∧ i ≤ a-b-(C-f)-d ∧
      (Seat C R E f J i b j ∧ ¬ Seat C R E f (J-1) i b j) ∧ j ≤ m-i := by
  simp only [stepsAt,mem_sigma,mem_range,Nat.lt_succ_iff,mem_Ioc,Nat.le_min,seats,
    show active C R E f (J-1) b i < j ↔ ¬ Seat C R E f (J-1) i b j from
      lt_iff_not_ge.trans (not_congr seats)]
  tauto

theorem slice_step (a m C R E d f J : ℕ) :
    slice a m C R E d f (J-1) =
      slice a m C R E d f J + (stepsAt a m C R E d f J).card := by
  simp only [slice,stepsAt,card_sigma,Nat.card_Ioc,←sum_add_distrib]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro i _
  have ht : active C R E f (J-1) b i ≤ active C R E f J b i :=
    seats.mpr (Seat.raise (seats.mp le_rfl))
  omega

def rowTop (a m C R d f J t : ℕ) :=
  min (m-(f+J+t)) (a-brim R f J t-(C-f)-d)

def stair (B s n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range (B+1)).sigma fun b => Icc s (if b=B then n else s)

theorem stair_card (B s n : ℕ) : (stair B s n).card = B+(n+1-s) := by
  rw [stair,card_sigma,sum_range_succ]
  simp only [Nat.card_Icc,ite_true]
  have h : (∑ b ∈ range B, ((if b=B then n else s)+1-s)) = B := by
    rw [sum_congr rfl (g:=fun _ => 1) (by
      intro b hb
      rw [if_neg (mem_range.mp hb).ne];omega)]
    simp
  rw [h]

def wedge (a m C R d f J : ℕ) : Finset Point :=
  ((range (R+1)).filter (fun t => J+t≤C+R)).sigma fun t =>
    stair (brim R f J t) (f+t) (rowTop a m C R d f J t)

theorem in_wedge (h : Phase C R E f J) (hC : 2≤C)
    (ha : 2*(2*C+R+3*d) ≤ a) (hm : 3*(2*C+R+3*d) ≤ 2*m) :
    (⟨t,b,i⟩ : Point) ∈ wedge a m C R d f J ↔
      t≤R ∧ J+t≤C+R ∧ b ≤ brim R f J t ∧ f+t ≤ i ∧
      (b = brim R f J t ∨ i=f+t) ∧ i ≤ a-b-(C-f)-d ∧ i+(f+J+t)≤m := by
  simp only [wedge,stair,mem_sigma,mem_filter,mem_range,Nat.lt_succ_iff,mem_Icc,rowTop]
  by_cases ht : t≤R
  · by_cases hz : J+t≤C+R
    · have hx := h.count hC ht hz
      generalize brim R f J t = B at *
      split <;> omega
    · simp [hz]
  · simp [ht]

def toPoint (f J : ℕ) : Point → Point
  | ⟨t,b,i⟩ => ⟨b,i,f+J+t⟩

def fromPoint (f J : ℕ) : Point → Point
  | ⟨b,i,j⟩ => ⟨j-(f+J),b,i⟩

theorem steps_wedge (h : Phase C R E f J) (hC : 2≤C)
    (ha : 2*(2*C+R+3*d) ≤ a) (hm : 3*(2*C+R+3*d) ≤ 2*m) :
    (stepsAt a m C R E d f J).card = (wedge a m C R d f J).card := by
  symm
  refine card_nbij' (toPoint f J) (fromPoint f J) ?_ ?_ ?_ ?_
  · rintro ⟨t,b,i⟩ hx
    obtain ⟨ht,hz,hb,hi,he,h₁,h₂⟩ := (in_wedge h hC ha hm).mp hx
    have hb' := hb.trans (h.width ht).1
    exact in_steps.mpr ⟨hb',h₁,(edge h hb').mpr ⟨t,rfl,ht,hz,hi,hb,he⟩,by omega⟩
  · rintro ⟨b,i,j⟩ hx
    obtain ⟨hb,hi,hx,hj⟩ := in_steps.mp hx
    obtain ⟨t,rfl,ht,hz,hr,hu,he⟩ := (edge h hb).mp hx
    simp only [fromPoint,Nat.add_sub_cancel_left]
    have hpos := h.pos
    exact (in_wedge h hC ha hm).mpr ⟨ht,hz,hu,hr,he,hi,by omega⟩
  · rintro ⟨t,b,i⟩ _
    simp only [fromPoint,toPoint,Nat.add_sub_cancel_left]
  · rintro ⟨b,i,j⟩ hx
    obtain ⟨hb,_,hx,_⟩ := in_steps.mp hx
    obtain ⟨t,rfl,_⟩ := (edge h hb).mp hx
    simp only [fromPoint,toPoint,Nat.add_sub_cancel_left]

def payout (a m P R J t : ℕ) :=
  min (a+1-P-t) (min (m+1+R-(3*(J+2*t)+1)/2) (m+1+2*R-2*(J+2*t)))

def saving (a m P C R J : ℕ) :=
  ∑ t ∈ (range (R+1)).filter (fun t => J+t≤C+R), payout a m P R J t

theorem slice_fee (h : Phase C R E f J) (hC : 2≤C)
    (ha : 2*(2*C+R+3*d) ≤ a) (hm : 3*(2*C+R+3*d) ≤ 2*m) :
    slice a m C R E d f (J-1) =
      slice a m C R E d f J + saving a m (C+d) C R J := by
  rw [slice_step,steps_wedge h hC ha hm,wedge,card_sigma,saving]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hr,hz⟩ := mem_filter.mp ht
  rw [stair_card]
  exact cap_tally h (Nat.le_of_lt_succ (mem_range.mp hr)) hz ha hm hC

end FS16Aster71.Hinge
end HingeEdges

section HingeLayer
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace FS16Aster71.Hinge
open Finset
variable {a m C R E d f B J i j t b : ℕ}

def budget (E f : ℕ) := f+min E f

theorem active_eq (i b C R E f : ℕ) :
    active C R E f (budget E f) b i =
      Tickets.pairedGain i b (C-f) (R+2*f-b) E f := by
  have he : min E (budget E f/2) = min E f := by
    unfold budget;omega
  unfold active
  dsimp only
  rw [he]
  unfold budget Tickets.pairedGain Tickets.gain Tickets.limit
  dsimp only
  simp only [Nat.add_assoc]

theorem bump (hf : f<C) :
    slice a m (C-1) (R+2) E d f (budget E f) =
      slice a m C R E d (f+1) (budget E f) := by
  have e : R+2+2*f=R+2*(f+1) := by omega
  have g : C-1-f=C-(f+1) := by omega
  simp only [slice,active,e,g]

def before (a m P C R J : ℕ) :=
  ∑ j ∈ range J, saving a m P C R (j+1)

theorem bump_total (hC : 2≤C) (hr : R≤E) (he : E≤C)
    (ha : 2*(2*C+R+3*d) ≤ a) (hm : 3*(2*C+R+3*d) ≤ 2*m)
    (hf : f<C) :
    slice a m (C-1) (R+2) E d f (budget E f) + before a m (C+d) C R (budget E f) =
    slice a m C R E d (f+1) (budget E (f+1)) + before a m (C+d) C R (budget E (f+1)) := by
  rw [bump hf]
  have hj : ∀ j, budget E f≤j → j<budget E (f+1) →
      slice a m C R E d (f+1) j =
      slice a m C R E d (f+1) (j+1) + saving a m (C+d) C R (j+1) := by
    intro j hl hu
    have phase : Phase C R E (f+1) (j+1) := by
      unfold budget at hl hu
      exact ⟨hr,he,by omega,by omega,by omega,by omega⟩
    have hg := slice_fee phase hC ha hm
    rw [Nat.add_sub_cancel] at hg
    exact hg
  have hx := hj _ le_rfl (by unfold budget;omega)
  have hp : ∀ j, before a m (C+d) C R (j+1) =
      before a m (C+d) C R j + saving a m (C+d) C R (j+1) := fun j => sum_range_succ _ _
  have h₀ : budget E (f+1)=budget E f+1 ∨ budget E (f+1)=budget E f+2 := by
    unfold budget;omega
  rcases h₀ with h | h
  · rw [h,hp,hx];omega
  · have hy := hj (budget E f+1) (by omega) (by omega)
    rw [h,show budget E f+2=budget E f+1+1 by rfl,hp,hp,hx,hy];omega

def total (a m C R E d : ℕ) :=
  ∑ f ∈ range (C+1), slice a m C R E d f (budget E f)

theorem total_step (hC : 2≤C) (hr : R≤E) (he : E≤C)
    (ha : 2*(2*C+R+3*d) ≤ a) (hm : 3*(2*C+R+3*d) ≤ 2*m) :
    total a m C R E d + before a m (C+d) C R (budget E C) =
      total a m (C-1) (R+2) E d + slice a m C R E d 0 0 := by
  let G := fun j => before a m (C+d) C R (budget E j)
  let B := fun j => slice a m (C-1) (R+2) E d j (budget E j)
  let F := fun j => slice a m C R E d j (budget E j)
  have aux : ∀ n≤C, (∑ i ∈ range n, F (i+1)) + G n = ∑ i ∈ range n, B i := by
    intro n
    induction n with
    | zero => intro _;simp [G,budget,before]
    | succ n ih =>
      intro hn
      have hi : B n + G n = F (n+1) + G (n+1) := bump_total hC hr he ha hm hn
      specialize ih (by omega)
      rw [sum_range_succ,sum_range_succ]
      omega
  have h := aux C le_rfl
  have h0 : budget E 0=0 := by simp [budget]
  unfold total
  rw [sum_range_succ',show C-1+1=C by omega,h0]
  change (∑ i ∈ range C,F (i+1)) + _ + G C = (∑ i ∈ range C,B i) + _
  omega

theorem before_formula (hr : R ≤ E) (he : E ≤ C) (a m P : ℕ) :
    before a m P C R (budget E C) =
      ∑ t ∈ range (R+1), ∑ x ∈ range (C+R-t), payout a m P R (x+1) t := by
  unfold before saving
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro t ht
  rw [←sum_filter]
  have h : (range (budget E C)).filter (fun j => j+1+t ≤ C+R) = range (C+R-t) := by
    ext j
    simp only [mem_filter,mem_range,budget]
    omega
  rw [h]
end FS16Aster71.Hinge
end HingeLayer

section HingePulse
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace FS16Aster71.Hinge
open Finset

variable {a m P C R d t v w s i j k n : ℕ}

def drop (s i : ℕ) := max ((3*i+1)/2) (2*i-s)
def pulse (s v i : ℕ) : ℕ := (v-i)-(v-drop s i)
def loss (s v : ℕ) : ℕ := ∑ i ∈ range v,pulse s v (i+1)

theorem pulse_add (s v i : ℕ) : pulse s v i + (v-drop s i) = v-i := by
  unfold pulse drop
  omega

theorem pulse_mono (s i : ℕ) (h : w≤v) : pulse s w i ≤ pulse s v i := by
  unfold pulse drop
  omega

theorem extend (s v n : ℕ) (h : v≤n) :
    (∑ i ∈ range n,pulse s v (i+1)) = loss s v := by
  unfold loss
  symm
  refine sum_subset (range_mono h) ?_
  intro i _ hi
  simp only [mem_range] at hi
  unfold pulse
  omega

theorem loss_mono (s : ℕ) (h : w≤v) : loss s w ≤ loss s v := by
  rw [←extend s w v h,loss]
  exact sum_le_sum fun i _ => pulse_mono _ _ h

theorem loss_lip (s v w : ℕ) : loss s v ≤ loss s w + v*(v-w) := by
  by_cases hv : v≤w
  · exact (loss_mono s hv).trans (Nat.le_add_right _ _)
  rw [←extend s w v (by omega),loss]
  have h : v*(v-w) = ∑ _i ∈ range v,(v-w) := by simp
  rw [h,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold pulse drop
  omega

def triangle (v : ℕ) := ∑ i ∈ range v, (v-i)

theorem triangle_twice (v : ℕ) : 2 * triangle v = v*(v+1) := by
  induction v with
  | zero => simp [triangle]
  | succ v ih =>
    have h : triangle (v+1) = triangle v + (v+1) := by
      unfold triangle
      rw [sum_range_succ',Nat.add_comm _ (v+1-0),Nat.sub_zero,Nat.add_comm (v+1)]
      simp
    rw [h,Nat.mul_add,ih]
    ring

theorem budget_loss (s v : ℕ) : loss s v ≤ triangle (v-1) := by
  have h : (∑ i ∈ range v,(v-(i+1))) = triangle (v-1) := by
    cases v with
    | zero => simp [triangle]
    | succ v => rw [sum_range_succ];simp [triangle]
  rw [←h,loss]
  refine sum_le_sum fun i _ => ?_
  exact Nat.sub_le _ _

theorem loss_split (s v n : ℕ) (hn : v+s≤2*(n+1)) :
    loss s v + ∑ i ∈ range n,(v-drop s (i+1)) = triangle (v-1) := by
  have hh : (∑ i ∈ range n,(v-drop s (i+1))) =
      ∑ i ∈ range v,(v-drop s (i+1)) := by
    by_cases h : n ≤ v
    · refine sum_subset (range_mono h) ?_
      intro i _ hi
      simp only [mem_range] at hi
      unfold drop
      omega
    symm
    refine sum_subset (range_mono (show v≤n by omega)) ?_
    intro i _ hi
    simp only [mem_range] at hi
    unfold drop
    omega
  rw [hh,loss,←sum_add_distrib]
  simp only [pulse_add]
  cases v with
  | zero => simp [triangle]
  | succ v => rw [sum_range_succ];simp [triangle]

def gross (m R t x : ℕ) :=
  min (m+1+R-(3*(x+2*t)+1)/2) (m+1+2*R-2*(x+2*t))

theorem edge_adjust (ht : t≤R) (ha : P+t ≤ a) (x : ℕ) :
    payout a m P R x t + (m+P+R-(a+2*t)-drop (R-t) x) =
      gross m R t x := by
  unfold payout drop gross
  omega

theorem row_adjust (ht : t≤R) (ha : P+t ≤ a)
    (hn : m+P+R-(a+2*t)+(R-t)≤2*(C+R-t+1)) :
    (∑ i ∈ range (C+R-t),payout a m P R (i+1) t)
        + triangle (m+P+R-(a+2*t)-1) =
      (∑ i ∈ range (C+R-t),gross m R t (i+1)) + loss (R-t) (m+P+R-(a+2*t)) := by
  rw [←loss_split (R-t) (m+P+R-(a+2*t)) _ hn, Nat.add_comm (loss _ _),
    ←Nat.add_assoc,←sum_add_distrib]
  simp only [edge_adjust ht ha]

end FS16Aster71.Hinge
end HingePulse

section HingeBase
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace FS16Aster71.Hinge
open Finset
variable {a m C R E d f B J i j t b n v P : ℕ}

theorem sum_triangle (m n : ℕ) :
    (∑ i ∈ range n, (m-i)) + triangle (m-n) = triangle m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.add_assoc,←Nat.sub_sub]
    have h (x : ℕ) : x + triangle (x-1) = triangle x := by
      cases x with
      | zero => simp
      | succ x =>
        unfold triangle
        rw [Nat.succ_sub_one,sum_range_succ' (n:=x)]
        simp [Nat.add_comm]
    rw [h,ih]

theorem fixed_row (hm : 2*t≤m) (ht : t≤n) :
    (∑ i ∈ range (n+1),(m-i-min i t)) + triangle (m-t-(n+1)) =
      triangle (m-t) + triangle t := by
  have h : (∑ i ∈ range (n+1),(m-i-min i t)) =
      ∑ i ∈ range (n+1),(m-t-i+(t-i)) := by
    exact sum_congr rfl fun i _ => by omega
  have hx := sum_triangle t (n+1)
  rw [show t-(n+1)=0 by omega,show triangle 0=0 by simp [triangle],Nat.add_zero] at hx
  rw [h,sum_add_distrib,hx,add_right_comm,sum_triangle]

theorem origin_active (hb : b ≤ R) :
    active C R E 0 0 b i = min i (R-b) := by
  simp only [active,Nat.mul_zero,Nat.add_zero,Nat.zero_div,Nat.min_zero,
    Nat.sub_zero]
  omega

def head (a m P R t : ℕ) :=
  ∑ i ∈ range (a-(R-t)-P+1),(m-i-min i t)

theorem origin_total (a m C R E d : ℕ) :
    slice a m C R E d 0 0 = ∑ t ∈ range (R+1),head a m (C+d) R t := by
  simp only [slice,Nat.mul_zero,Nat.add_zero,Nat.sub_zero]
  refine sum_nbij' (fun b => R-b) (fun t => R-t) ?_ ?_ ?_ ?_ ?_
  · intro b _
    rw [mem_range];omega
  · intro t _
    rw [mem_range];omega
  · intro b hb
    rw [mem_range] at hb;omega
  · intro t ht
    rw [mem_range] at ht;omega
  · intro b hb
    rw [mem_range] at hb
    unfold head
    rw [show R-(R-b)=b by omega,←Nat.sub_sub]
    refine sum_congr rfl fun i _ => ?_
    rw [origin_active (by omega : b ≤ R)]

theorem first_row (ht : t≤R) (ha : R+P≤a) (hm : 2*R≤m) :
    head a m P R t + triangle (m+P+R-(a+2*t)-1) = triangle (m-t)+triangle t := by
  have h : m+P+R-(a+2*t)-1=m-t-(a-(R-t)-P+1) := by omega
  rw [h,head]
  exact fixed_row (by omega) (by omega)

def countAt (a m C R d : ℕ) :=
  ∑ t ∈ range (R+1), ∑ i ∈ range (C+R-t), payout a m (C+d) R (i+1) t

def unsigned (m C R : ℕ) :=
  ∑ t ∈ range (R+1), ∑ i ∈ range (C+R-t), gross m R t (i+1)

def whole (m R : ℕ) := ∑ t ∈ range (R+1), (triangle (m-t)+triangle t)

def tailLoss (a m P R : ℕ) := ∑ t ∈ range (R+1), loss (R-t) (m+P+R-(a+2*t))

theorem low_change (hC : 2 ≤ C) (hr : R≤E) (he : E≤C)
    (ha : 2*(2*C+R+3*d) ≤ a) (hm : 3*(2*C+R+3*d) ≤ 2*m)
    (h₀ : m+d≤a+C) :
    total a m C R E d + unsigned m C R + tailLoss a m (C+d) R =
      total a m (C-1) (R+2) E d + whole m R := by
  have h := total_step hC hr he ha hm
  rw [before_formula hr he,origin_total] at h
  let O := fun t => triangle (m+(C+d)+R-(a+2*t)-1)
  have h₁ : countAt a m C R d + (∑ t ∈ range (R+1),O t) =
      unsigned m C R + tailLoss a m (C+d) R := by
    unfold countAt unsigned tailLoss O
    rw [←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_range] at ht
    exact row_adjust (by omega) (by omega) (by omega)
  have h₂ : (∑ t ∈ range (R+1),head a m (C+d) R t) + (∑ t ∈ range (R+1),O t) =
      whole m R := by
    rw [←sum_add_distrib,whole]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_range] at ht
    exact first_row (by omega) (by omega) (by omega)
  unfold countAt at h₁
  rw [Nat.add_assoc,←h₁,←Nat.add_assoc,h,Nat.add_assoc,h₂]
end FS16Aster71.Hinge
end HingeBase

section HingeGross
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace FS16Aster71.Hinge
open Finset
variable {C R m n k t d P : ℕ}

theorem front_pairs (h : 3*(2*C+R)≤2*m) (hc : R≤C) (hk : k+t≤R) :
    (∑ i ∈ range (2*k), (gross m R t (i+1):ℤ)) =
      k*(2*(m:ℤ)+2*R-6*t-3*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ : (gross m R t (2*k+1):ℤ) = (m:ℤ)+1+R-(3*(k:ℤ)+2+3*t) := by
      unfold gross;omega
    have h₂ : (gross m R t (2*k+1+1):ℤ) = (m:ℤ)+1+R-(3*(k:ℤ)+3+3*t) := by
      unfold gross;omega
    rw [show 2*(k+1)=2*k+1+1 by omega,sum_range_succ,sum_range_succ,h₁,h₂,ih (by omega)]
    push_cast
    ring

theorem back_pairs (h : 3*(2*C+R)≤2*m) (hc : R≤C) (ht : t≤R) (hk : k+R≤C+t) :
    (∑ i ∈ range k, (gross m R t (2*(R-t)+i+1):ℤ)) =
      k*((m:ℤ)-2*R-k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ : (gross m R t (2*(R-t)+k+1):ℤ) = (m:ℤ)+1-2*R-2*(k+1:ℤ) := by
      unfold gross;omega
    rw [sum_range_succ,h₁,ih (by omega)]
    push_cast
    ring

def quad (m C R t : ℤ) : ℤ :=
  (R-t)*(2*m-R-3*t) + (C-R+t)*(m-C-R-t)

theorem gross_sum (hm : 3*(2*C+R)≤2*m) (hc : R≤C) (ht : t≤R) :
    (∑ i ∈ range (C+R-t), (gross m R t (i+1):ℤ)) = quad m C R t := by
  rw [show C+R-t=2*(R-t)+(C+t-R) by omega,sum_range_add,
    front_pairs hm hc (by omega),back_pairs hm hc ht (by omega)]
  rw [Nat.cast_sub ht,Nat.cast_sub (show R≤C+t by omega),Nat.cast_add,quad]
  ring

def sumPoly (m C R n : ℤ) : ℤ :=
  n*(3*(m^2 + m - 2*(R+C)*m + 2*C^2)
    + 6*(C+R)*(n-1) - (n-1)*(2*n-1))

theorem signed_sum (m C R n : ℕ) :
    6*(∑ i ∈ range n, (((m:ℤ)-i)*((m:ℤ)-i+1)+(i:ℤ)*(i+1)-2*quad m C R i)) =
      2*sumPoly m C R n := by
  induction n with
  | zero => simp [sumPoly]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    unfold sumPoly quad
    ring

theorem signed_layer (hm : 3*(2*C+R)≤2*m) (hc : R≤C) :
    6*((whole m R:ℤ)-unsigned m C R) = sumPoly m C R (R+1) := by
  have he := signed_sum m C R (R+1)
  have ht : 2*((whole m R:ℤ)-unsigned m C R) =
      ∑ i ∈ range (R+1), (((m:ℤ)-i)*((m:ℤ)-i+1)+(i:ℤ)*(i+1)-2*quad m C R i) := by
    unfold whole unsigned
    simp only [Nat.cast_sum,←sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hl : i≤m := by omega
    have hall (v : ℕ) : 2*(triangle v:ℤ)=(v:ℤ)*(v+1) := by
      exact_mod_cast triangle_twice v
    rw [gross_sum hm hc (by omega),Nat.cast_add,mul_sub,mul_add,hall,hall,Nat.cast_sub hl]
  rw [←ht,Nat.cast_add,Nat.cast_one] at he
  omega

def stepPoly (m P R : ℤ) : ℤ :=
  (R+1)*(R+2)*(2*R^2-2*R*m+2*R+3*m^2-6*m*P+3*m+6*P^2)

def partialPoly (m P R n : ℤ) : ℤ :=
  stepPoly m P R - stepPoly m (P-n) (R-n)

end FS16Aster71.Hinge
end HingeGross
end

/- JointReduce -/
set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
section JetPrelude
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot7101
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
namespace Jet
variable (J : Jet R)
inductive FS16JointNarrow (l r e H extraCap : ℕ) : R → Prop where
  | base (h a b c d : ℕ) (hl : l ≤ b+2*c+3*d) (hr : b+2*c+3*d ≤ r)
      (he : l = b+2*c+3*d → e ≤ c) (hz : d ≤ H) (hp : c+d ≤ extraCap) : FS16JointNarrow l r e H extraCap (J.raw h a b c d)
  | zero : FS16JointNarrow l r e H extraCap 0
  | add {x y : R} : FS16JointNarrow l r e H extraCap x → FS16JointNarrow l r e H extraCap y → FS16JointNarrow l r e H extraCap (x+y)
  | sub {x y : R} : FS16JointNarrow l r e H extraCap x → FS16JointNarrow l r e H extraCap y → FS16JointNarrow l r e H extraCap (x-y)
variable {J} {l r e l' r' e' H H' extraCap extraCap' : ℕ} {x y : R}
theorem FS16JointNarrow.mul (hx : J.FS16JointNarrow l r e H extraCap x) (hy : J.FS16JointNarrow l' r' e' H' extraCap' y) :
    J.FS16JointNarrow (l+l') (r+r') (e+e') (H+H') (extraCap+extraCap') (x*y) := by
  induction hx with
  | zero => rw [zero_mul];exact .zero
  | add _ _ hx hy => rw [add_mul]; exact .add hx hy
  | sub _ _ hx hy => rw [sub_mul]; exact .sub hx hy
  | base h a b c d h₁ h₂ h₃ h₇ h₉ =>
    induction hy with
    | zero => rw [mul_zero];exact .zero
    | add _ _ hx hy => rw [mul_add]; exact .add hx hy
    | sub _ _ hx hy => rw [mul_sub]; exact .sub hx hy
    | base k p q s u h₄ h₅ h₆ h₈ h₀ =>
      rw [raw_mul]
      exact .base _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
theorem FS16JointNarrow.expand (hx : J.FS16JointNarrow l r e H extraCap x) (hr : r ≤ r') (he : e' ≤ e) (hh : H ≤ H') (hp : extraCap ≤ extraCap') :
    J.FS16JointNarrow l r' e' H' extraCap' x := by
  induction hx with
  | zero => exact .zero
  | add _ _ hx hy => exact .add hx hy
  | sub _ _ hx hy => exact .sub hx hy
  | base h a b c d h₁ h₂ h₃ h₇ h₉ =>
    exact .base _ _ _ _ _ h₁ (h₂.trans hr) (fun h => he.trans (h₃ h)) (h₇.trans hh) (h₉.trans hp)
def FS16JointTicket (J : Jet R) (a b c s k H extraCap : ℕ) : Prop :=
  ∃ x, J.t^(a+k) ∣ x ∧ J.FS16JointNarrow (b+2*c) (b+2*c+s) (c+1) H (c+extraCap) (x-J.raw 0 a b c 0)
theorem FS16JointTicket.mul {p q v w f : ℕ} (hu : J.FS16JointTicket a b c s k H extraCap) (hv : J.FS16JointTicket p q v w f H' extraCap') :
    J.FS16JointTicket (a+p) (b+q) (c+v) (s+w) (k+f) (H+H') (extraCap+extraCap') := by
  obtain ⟨x,hd,hx⟩ := hu
  obtain ⟨y,hg,hy⟩ := hv
  refine ⟨x*y,?_,?_⟩
  · rw [show a+p+(k+f)=a+k+(p+f) by omega,pow_add]
    exact mul_dvd_mul hd hg
  have hr : J.FS16JointNarrow (b+2*c) (b+2*c+s) c H (c+extraCap) (J.raw 0 a b c 0) :=
    .base _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have hq : J.FS16JointNarrow (q+2*v) (q+2*v+w) v H' (v+extraCap') y := by
    have ht : J.FS16JointNarrow (q+2*v) (q+2*v+w) v H' (v+extraCap') (J.raw 0 p q v 0) :=
      .base _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa only [sub_add_cancel] using (hy.expand le_rfl (Nat.le_succ _) le_rfl le_rfl).add ht
  have h₁ := hx.mul hq
  have h₂ := hr.mul hy
  rw [show c+1+v=c+(v+1) by omega] at h₁
  have h₃ := h₁.add h₂
  rw [sub_mul,mul_sub,sub_add_sub_cancel,raw_mul] at h₃
  rw [show b+q+2*(c+v)=b+2*c+(q+2*v) by omega,
    show b+2*c+(q+2*v)+(s+w)=b+2*c+s+(q+2*v+w) by omega,add_assoc c v 1, show c+v+(extraCap+extraCap') = c+extraCap+(v+extraCap') by omega]
  exact h₃
theorem FS16JointTicket.spare (hu : J.FS16JointTicket a b c s k H extraCap) (hs : s ≤ i) (hh : H ≤ H') (hp : extraCap ≤ extraCap') : J.FS16JointTicket a b c i k H' extraCap' := by
  obtain ⟨x,hd,hx⟩ := hu
  exact ⟨x,hd,hx.expand (by omega) le_rfl hh (by omega)⟩
end Jet
end Koala73.Pivot7101
end
end JetPrelude

/- SlimSteps71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
noncomputable section
namespace Koala73.Pivot7101
open Finset
variable {m W a b c d i j h k s : ℕ}
variable {R : Type*} [CommRing R]
namespace Jet
variable {J : Jet R}
theorem Hit.fs16_joint_one (hp : J.Hit) : J.FS16JointTicket 1 0 0 1 1 0 0 := by
  refine ⟨J.L,?_,?_⟩
  · exact hp.next
  rw [show (J.L) - J.raw 0 1 0 0 0 =
      0 - J.raw 1 0 1 0 0 by
    unfold L raw
    ring]
  exact .sub (.zero) (.base 1 0 1 0 0 (by decide) (by decide) (by decide) (by decide) (by decide))
theorem Hit.fs16_joint_two (hp : J.Hit) : J.FS16JointTicket 1 0 0 2 2 0 1 := by
  refine ⟨J.M,?_,?_⟩
  · exact hp.third
  rw [show (J.M) - J.raw 0 1 0 0 0 =
      0 - J.raw 1 0 1 0 0 + J.raw 2 0 0 1 0 by
    unfold M L raw
    ring]
  exact .add (.sub (.zero) (.base 1 0 1 0 0 (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 2 0 0 1 0 (by decide) (by decide) (by decide) (by decide) (by decide))
theorem Hit.fs16_joint_three (hp : J.Hit) : J.FS16JointTicket 1 0 0 3 3 1 1 := by
  refine ⟨J.N,?_,?_⟩
  · exact hp.fourth
  rw [show (J.N) - J.raw 0 1 0 0 0 =
      0 - J.raw 1 0 1 0 0 + J.raw 2 0 0 1 0 - J.raw 3 0 0 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.sub (.zero) (.base 1 0 1 0 0 (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 2 0 0 1 0 (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 3 0 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide))
theorem Hit.fs16_joint_cross (hp : J.Hit) : J.FS16JointTicket 1 1 0 1 2 0 1 := by
  refine ⟨J.v*J.M+J.t*J.L*J.w,?_,?_⟩
  · exact dvd_add (dvd_mul_of_dvd_right hp.third _) (dvd_mul_of_dvd_left (by rw [pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.next) _)
  rw [show (J.v*J.M+J.t*J.L*J.w) - J.raw 0 1 1 0 0 =
      0 - J.raw 1 0 2 0 0 + J.raw 1 1 0 1 0 by
    unfold M L raw
    ring]
  exact .add (.sub (.zero) (.base 1 0 2 0 0 (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 1 1 0 1 0 (by decide) (by decide) (by decide) (by decide) (by decide))
theorem Hit.fs16_joint_tall (hp : J.Hit) : J.FS16JointTicket 1 1 0 2 3 1 1 := by
  refine ⟨J.v*J.N-J.t^2*J.L*J.z,?_,?_⟩
  · exact dvd_sub (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_left (by rw [show 1+3=2+2 by rfl,pow_add];exact mul_dvd_mul dvd_rfl hp.next) _)
  rw [show (J.v*J.N-J.t^2*J.L*J.z) - J.raw 0 1 1 0 0 =
      0 - J.raw 1 0 2 0 0 + J.raw 2 0 1 1 0 - J.raw 2 1 0 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.sub (.zero) (.base 1 0 2 0 0 (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 2 0 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 2 1 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide))
theorem Hit.fs16_joint_high (hp : J.Hit) : J.FS16JointTicket 1 0 1 2 3 1 1 := by
  refine ⟨J.w*J.N+J.t*J.M*J.z,?_,?_⟩
  · exact dvd_add (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_left (by rw [pow_add,pow_one];exact mul_dvd_mul dvd_rfl hp.third) _)
  rw [show (J.w*J.N+J.t*J.M*J.z) - J.raw 0 1 0 1 0 =
      0 - J.raw 1 0 1 1 0 + J.raw 2 0 0 2 0 + J.raw 1 1 0 0 1 - J.raw 2 0 1 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.add (.sub (.zero) (.base 1 0 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 2 0 0 2 0 (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 1 1 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 2 0 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide))
theorem Hit.fs16_joint_cubic (hp : J.Hit) : J.FS16JointTicket 1 2 0 1 3 1 1 := by
  refine ⟨J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v),?_,?_⟩
  · exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hp.fourth _) (dvd_mul_of_dvd_right (by rw [show 1+3 = 2*2 by rfl,pow_mul]; exact pow_dvd_pow_of_dvd hp.next 2) _)) (by rw [show 1+3=1+2+1 by rfl,pow_add,pow_add,pow_one]; exact mul_dvd_mul (mul_dvd_mul (dvd_mul_right _ _) hp.next) (dvd_add hp.first (dvd_mul_right _ _)))
  rw [show (J.v^2*J.N-J.w*J.L^2-J.t*J.z*J.L*(J.u+J.t*J.v)) - J.raw 0 1 2 0 0 =
      0 - J.raw 1 0 3 0 0 - J.raw 0 2 0 1 0 + J.raw 1 1 1 1 0 + J.raw 1 1 1 1 0 - J.raw 1 2 0 0 1 by
    unfold N M L raw
    ring]
  exact .sub (.add (.add (.sub (.sub (.zero) (.base 1 0 3 0 0 (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 0 2 0 1 0 (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 1 1 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 1 1 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 1 2 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide))
end Jet
end Koala73.Pivot7101
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterPackTicket71 -/
section
/-! Multiply the selected identities and the unused factors to obtain a triangular replacement. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Tickets.Joint
open Koala73.Pivot7101 Finset
variable {a b c d e f h i j l k m n p q r s t u w x y z : ℕ}
  {R : Type*} [CommRing R] {J : Jet R}

theorem plain (h : J.Hit) (a b c : ℕ) : J.FS16JointTicket a b c 0 0 0 0 := by
  refine ⟨J.raw 0 a b c 0,?_,by rw [sub_self];exact .zero⟩
  simp only [Jet.raw,pow_zero,one_mul,mul_one,Nat.add_zero]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h.first _) _) _

theorem multiple (ht : J.Hit) (h : J.FS16JointTicket 1 b c s k e f) (i : ℕ) :
    J.FS16JointTicket i (i*b) (i*c) (i*s) (i*k) (i*e) (i*f) := by
  induction i with
  | zero => simpa using plain ht 0 0 0
  | succ i ih =>
    simp only [Nat.succ_mul]
    exact ih.mul h

theorem pad (ht : J.Hit) (h : J.FS16JointTicket i j l t k r p)
    (ha : i ≤ a) (hb : j ≤ b) (hc : l ≤ c) (hs : t ≤ s) (he : r ≤ e) (hf : p ≤ f) :
    J.FS16JointTicket a b c s k e f := by
  have hm := h.mul (plain ht (a-i) (b-j) (c-l))
  rw [Nat.add_sub_of_le ha,Nat.add_sub_of_le hb,Nat.add_sub_of_le hc,
    Nat.add_zero,Nat.add_zero,Nat.add_zero,Nat.add_zero] at hm
  exact hm.spare hs he hf

theorem allocate (ht : J.Hit) (he : k = pairedGain a b c s e f) :
    J.FS16JointTicket a b c s k e f := by
  obtain ⟨j,n,l,u,hj,hf,hp⟩ := (show ∃ j n l u, j ≤ e ∧ j+n ≤ f ∧ Reserve a b c s k j n l u by rw [he];exact paired_gain_ok ..)
  obtain ⟨r,x,y,g,z,hr,he,hb,hg,hu⟩ := distribute hp
  obtain ⟨hval,ha,hk,hs,_⟩ := hp
  have hp₁ := (multiple ht ht.fs16_joint_one l).mul (multiple ht ht.fs16_joint_two (n-r))
  have hp₂ := (multiple ht ht.fs16_joint_cross r).mul (multiple ht ht.fs16_joint_cubic x)
  have hp₃ := (multiple ht ht.fs16_joint_tall y).mul (multiple ht ht.fs16_joint_high g)
  have hp₄ := ((hp₁.mul hp₂).mul hp₃).mul (multiple ht ht.fs16_joint_three z)
  simp only [Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.zero_add] at hp₄
  rw [show l+(n-r)*2+(r*2+x*3)+(y*3+g*3)+z*3=k by omega] at hp₄
  exact pad ht hp₄ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end FS16Aster71.Tickets.Joint
end
end

/- AsterTicketRows71 -/
section
/-! Eliminate the later rows in derivative-index order, breaking ties by the second-derivative exponent. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71.Tickets.Joint
open Koala73.Pivot7101 Finset
variable {a b c d e f h i j l k m n p q r s t u w x y z : ℕ}
  {R : Type*} [CommRing R] {J : Jet R}

variable {F : Type*} [Field F] [Algebra F R] {S : Submodule F R}

def saved (w l p a b c d : ℕ) :=
  a+pairedGain a b c (w-(b+2*c+3*d)) (l-d) (p-(c+d))

def fee (w l p m a b c d : ℕ) := m-saved w l p a b c d

theorem narrow_mem {v : R} (h : J.FS16JointNarrow i w j l p v)
    (hs : ∀ h a b c d, i ≤ b+2*c+3*d → b+2*c+3*d ≤ w →
      (i = b+2*c+3*d → j ≤ c) → d ≤ l → c+d ≤ p → J.raw h a b c d ∈ S) : v ∈ S := by
  induction h with
  | zero => exact S.zero_mem
  | add _ _ hx hy => exact S.add_mem hx hy
  | sub _ _ hx hy => exact S.sub_mem hx hy
  | base h a b c d h₁ h₂ h₃ h₄ h₅ => exact hs h a b c d h₁ h₂ h₃ h₄ h₅

theorem exchange (hp : J.Hit) (hw : b+2*c+3*d ≤ w) (hd : d ≤ l) (hc : c+d ≤ p)
    (hh : fee w l p m a b c d ≤ h)
    (hz : ∀ v, J.t^m ∣ v → v ∈ S)
    (hs : ∀ h' a' b' c' d', b+2*c+3*d ≤ b'+2*c'+3*d' → b'+2*c'+3*d' ≤ w →
      (b+2*c+3*d = b'+2*c'+3*d' → c < c') → d' ≤ l → c'+d' ≤ p → J.raw h' a' b' c' d' ∈ S) :
    J.raw h a b c d ∈ S := by
  let s := w-(b+2*c+3*d)
  obtain ⟨v,hv,he⟩ := allocate hp (show pairedGain a b c s (l-d) (p-(c+d)) = _ from rfl)
  have ht : J.FS16JointNarrow (3*d) (3*d) 0 d d (J.raw h 0 0 0 d) :=
    .base _ _ _ _ _ (by omega) (by omega) (by omega) le_rfl (by omega)
  have hm := he.mul ht
  rw [sub_mul,Jet.raw_mul,zero_add,zero_add] at hm
  have hx : v*J.raw h 0 0 0 d ∈ S := by
    apply hz
    have hu : m ≤ a+pairedGain a b c s (l-d) (p-(c+d))+h := by
      unfold fee saved at hh
      unfold s
      omega
    refine (pow_dvd_pow _ hu).trans ?_
    rw [pow_add,Jet.raw]
    exact mul_dvd_mul hv (by simp)
  have hn := narrow_mem (S:=S) hm (fun _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ =>
    hs _ _ _ _ _ h₁ (by unfold s at h₂;omega) h₃ (by omega) (by omega))
  simpa only [sub_sub_cancel,Nat.add_zero] using S.sub_mem hx hn

theorem reduce (hp : J.Hit)
    (hz : ∀ v, J.t^m ∣ v → v ∈ S)
    (hs : ∀ h a b c d,b+2*c+3*d ≤ w → d ≤ l → c+d ≤ p → h < fee w l p m a b c d →
      J.raw h a b c d ∈ S)
    (hw : b+2*c+3*d ≤ w) (hd : d ≤ l) (hc : c+d ≤ p) : J.raw h a b c d ∈ S := by
  suffices ∀ i j h a b c d, b+2*c+3*d ≤ w → d ≤ l → c+d ≤ p → w-(b+2*c+3*d)< i → w-c<j →
      J.raw h a b c d ∈ S from this (w+1) (w+1) _ _ _ _ _ hw hd hc (by omega) (by omega)
  intro i
  induction i with
  | zero => intros;omega
  | succ i ih =>
    intro j
    induction j with
    | zero => intros;omega
    | succ j jh =>
      intro h a b c d h₁ h₂ hct h₃ h₄
      by_cases hh : h < fee w l p m a b c d
      · exact hs _ _ _ _ _ h₁ h₂ hct hh
      apply exchange hp h₁ h₂ hct (le_of_not_gt hh) hz
      intro h' a' b' c' d' h₅ h₆ h₇ h₈ hct2
      by_cases h₉ : b+2*c+3*d = b'+2*c'+3*d'
      · exact jh _ _ _ _ _ h₆ h₈ hct2 (by omega) (by omega)
      exact ih (w+1) _ _ _ _ _ h₆ h₈ hct2 (by omega) (by omega)

end FS16Aster71.Tickets.Joint
end
end
end
end

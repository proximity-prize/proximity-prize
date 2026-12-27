import ProximityPrize.SubmissionLower.AffineClear
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
set_option linter.all false
set_option Elab.async false


set_option autoImplicit false
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}



variable {G A₀ P₀ Q₀ Δ W : MvPolynomial Coord E}

open GCDMonoid
variable {A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁ : MvPolynomial Coord E}

variable {D₁ L L' : Derivation ℤ Φ Φ}

variable {G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀ : Φ}

set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv

variable {R : MvPolynomial Coord E}

variable {U₂ V₂ J₂ : MvPolynomial Coord E}

namespace Conic
def oddSteps (j : ℕ) : ℕ → ℤ
  | 0 => 1
  | n+1 => (2*j+1-2*n)*oddSteps j n

theorem square_rate (h : Evaluates φ δ) (hp : active P 2)
    (hy : 2*φ P *δ y= (2*j+1)*δ (φ P)*y) (n : ℕ) :
    ∃ R : MvPolynomial Coord E, active R 2 ∧
      (2*φ P)^n * δ^[n] y = φ R * y ∧
      P ∣ R - C (oddSteps j n : E)*(pderiv 1 P)^n := by
  induction n with
  | zero => exact ⟨1,kept_iff.mp WeightCap.one,by simp,by simp [oddSteps]⟩
  | succ n ih =>
    obtain ⟨R,hr,he,hdiv⟩ := ih
    let B := C (2*j+1-2*(n:E)) * pderiv 1 P
    refine ⟨B*R+C 2*P*pderiv 1 R,?_,?_,?_⟩
    · have hB : active B 2 := mult_active (kept_iff.mp (WeightCap.const _)) (low_partial hp 1)
      exact kept_iff.mp ((kept_iff.mpr (mult_active hB hr)).add (kept_iff.mpr
        (mult_active (mult_active (kept_iff.mp (WeightCap.const _)) hp) (low_partial hr 1))))
    · have h₀ : (2*φ P)*δ ((2*φ P)^n) = n*(2*φ P)^n*(2*δ (φ P)) := by
        cases n with
        | zero => simp
        | succ k =>
          rw [δ.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.succ_sub_one,δ.leibniz,smul_eq_mul,smul_eq_mul]
          simp only [show δ 2=0 by rw [show (2:Φ)=1+1 by norm_num,map_add];simp, mul_zero,add_zero]
          rw [pow_succ];ring
      have hh := congrArg δ he
      rw [δ.leibniz,δ.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,h _ hr] at hh
      rw [Function.iterate_succ_apply',pow_succ,map_add,map_mul φ B R,
        show φ B=(2*j+1-2*(n:Φ))*δ (φ P) by
          unfold B
          rw [map_mul,h _ hp,← algebraMap_eq,φ.commutes];simp [map_ofNat]]
      rw [map_mul φ (C 2*P),map_mul φ (C 2),show φ (C 2)=2 by rw [← algebraMap_eq,φ.commutes];simp [map_ofNat]]
      linear_combination 2*φ P * hh - δ^[n] y * h₀ - n*(2*δ (φ P)) * he + φ R * hy
    · have he' : B * R + C 2 * P * pderiv 1 R - C (oddSteps j (n+1) : E) * (pderiv 1 P)^(n+1) =
          B*(R-C (oddSteps j n : E) * (pderiv 1 P)^n)+C 2 * P * pderiv 1 R := by
        unfold B
        rw [oddSteps,Int.cast_mul,map_mul,pow_succ]
        push_cast
        ring
      rw [he']
      exact dvd_add (dvd_mul_of_dvd_right hdiv _) (dvd_mul_of_dvd_left (dvd_mul_left ..) _)

theorem power_constraint (hj : j ≤ 11) [CharP E 2130706433]
    (hp : Banner.principal φ H) (hH : φ (pderiv 3 H) ≠ 0) (h : Evaluates φ δ)
    (hu : active P 2) (hy : 2*φ P *δ y= (2*j+1)*δ (φ P)*y) (hn : y ≠ 0) (hd : Drops δ 23 y) :
    P ∣ (pderiv 1 P)^24 := by
  obtain ⟨R,hr,he,hdiv⟩ := square_rate h hu hy 24
  have hh : φ R=0 := by
    have hz : δ^[24] y=0 := hd
    rw [hz,mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_right hn
  have hc : (oddSteps j 24 : E) ≠ 0 := by
    rw [Ne,CharP.intCast_eq_zero_iff E 2130706433]
    interval_cases j <;> decide
  have hi : IsUnit (C (oddSteps j 24 : E) : MvPolynomial Coord E) := (isUnit_iff_ne_zero.mpr hc).map C
  have he' : R=0 := by by_contra hf;exact low_ne hp hH hr hf hh
  rw [he',zero_sub,dvd_neg] at hdiv
  exact hi.dvd_mul_left.mp hdiv


variable {r₁ : Φ}
def shift (δ : Derivation ℤ Φ Φ) (c : Φ) : Φ →+ Φ where
  toFun := fun x => δ x - c*x
  map_zero' := by simp
  map_add' x y := by rw [map_add]; ring

theorem shift_apply (δ : Derivation ℤ Φ Φ) (c x : Φ) : shift δ c x = δ x - c*x := rfl

def Dies (δ : Derivation ℤ Φ Φ) (c : Φ) (n : ℕ) (x : Φ) := (shift δ c)^[n+1] x=0

namespace Dies
theorem zero (δ : Derivation ℤ Φ Φ) (c : Φ) (n : ℕ) : Dies δ c n 0 := by
  induction n with
  | zero => exact map_zero (shift δ c)
  | succ n ih => unfold Dies at *; rw [Function.iterate_succ_apply',ih,map_zero]

theorem step : Dies δ r₁ (n+1) x ↔ Dies δ r₁ n (shift δ r₁ x) :=
  by unfold Dies; rw [Function.iterate_succ_apply]

theorem add (h : Dies δ r₁ n x) (h' : Dies δ r₁ n y) : Dies δ r₁ n (x+y) := by
  induction n generalizing x y with
  | zero => exact (map_add (shift δ r₁) x y).trans (by rw [show shift δ r₁ x=0 from h,show shift δ r₁ y=0 from h',zero_add])
  | succ n ih =>
    rw [step,map_add]
    exact ih (step.mp h) (step.mp h')

theorem sub (h : Dies δ r₁ n x) (h' : Dies δ r₁ n y) : Dies δ r₁ n (x-y) := by
  induction n generalizing x y with
  | zero => exact (map_sub (shift δ r₁) x y).trans (by rw [show shift δ r₁ x=0 from h,show shift δ r₁ y=0 from h',sub_zero])
  | succ n ih =>
    rw [step,map_sub]
    exact ih (step.mp h) (step.mp h')

theorem mul {n m : ℕ} {x y : Φ} (h : Dies δ r₁ n x) (h' : Drops δ m y) : Dies δ r₁ (n+m) (x*y) := by
  have he (x y : Φ) : shift δ r₁ (x*y)=x*δ y+y*shift δ r₁ x := by
    rw [shift_apply,shift_apply,δ.leibniz,smul_eq_mul,smul_eq_mul];ring
  cases n with
  | zero =>
    rw [zero_add]
    have hx : shift δ r₁ x=0 := h
    induction m generalizing y with
    | zero =>
      change shift δ r₁ (x*y)=0
      rw [he,hx,show δ y=0 from h',mul_zero,mul_zero,add_zero]
    | succ m ih =>
      rw [step,he,hx,mul_zero,add_zero]
      exact ih (Drops.step.mp h')
  | succ n =>
    rw [Nat.succ_add,step,he,mul_comm y]
    refine add ?_ (mul (step.mp h) h')
    cases m with
    | zero => rw [show δ y=0 from h',mul_zero];exact zero ..
    | succ m =>
      rw [show n+(m+1)=n+1+m by omega]
      exact mul h (Drops.step.mp h')
termination_by n+m
decreasing_by all_goals omega
end Dies

theorem force [CharP E 2130706433]
    (hp : Banner.principal φ H) (hH : φ (pd 3 H) ≠ 0) (h : Evaluates φ δ)
    (hu : active P 2) (ha : Drops δ 2 (φ P))
    (he : (2*φ P)*r₁=δ (φ P)) (hy : y ≠ 0)
    (hd : Drops δ 12 y) (ht : Dies δ r₁ 11 y) :
    P ∣ (pd 1 P)^24 := by
  let f := shift δ r₁
  let F (i : ℕ) := (2*φ P)^i * f^[i] y
  have hr (i : ℕ) : F (i+1)=2*φ P*δ (F i) - (2*i+1)*δ (φ P)*F i := by
    have h₀ : (2*φ P)*δ ((2*φ P)^i) = i*(2*φ P)^i*(2*δ (φ P)) := by
      cases i with
      | zero => simp
      | succ k =>
        rw [δ.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.succ_sub_one,δ.leibniz,smul_eq_mul,smul_eq_mul]
        simp only [show δ 2=0 by rw [show (2:Φ)=1+1 by norm_num,map_add];simp,mul_zero,add_zero]
        rw [pow_succ];ring
    unfold F
    rw [Function.iterate_succ_apply',show f (f^[i] y)=δ (f^[i] y)-r₁*f^[i] y from rfl,
      δ.leibniz,smul_eq_mul,smul_eq_mul,pow_succ]
    linear_combination -(2*φ P)^i*f^[i] y * he - f^[i] y * h₀
  have hfd (i : ℕ) : Drops δ (12+i) (F i) := by
    induction i with
    | zero => simpa [F] using hd
    | succ i ih =>
      rw [hr]
      have h₂ : Drops δ 0 (2:Φ) := by change δ 2 = 0;rw [show (2:Φ)=1+1 by norm_num,map_add];simp
      have hi : Drops δ 0 (2*i+1:Φ) := by
        change δ (2*(i:Φ)+1)=0
        rw [show (2*(i:Φ)+1)=((2*i+1:ℕ):Φ) by push_cast;rfl];simp [show δ 2=0 from h₂]
      have hj : Drops δ (11+i) (δ (F i)) :=
        Drops.step.mp (by simpa only [show 11+i+1=12+i by omega] using ih)
      rw [show 12+i.succ=2+(11+i) by omega]
      refine Drops.sub ((h₂.left ha).mul hj) ?_
      rw [show 2+(11+i)=1+(12+i) by omega]
      exact (hi.left (Drops.step.mp ha)).mul ih
  have hall (i : ℕ) (hi : i ≤ 12) : F i ≠ 0 ∨ P ∣ (pd 1 P)^24 := by
    induction i with
    | zero => left;simpa [F] using hy
    | succ i ih =>
      rcases ih (by omega) with hn|hn
      · by_cases hf : F (i+1)=0
        · rw [hr,sub_eq_zero] at hf
          exact Or.inr (power_constraint (j:=i) (by omega) hp hH h hu hf hn ((hfd i).up (by omega)))
        exact Or.inl hf
      exact Or.inr hn
  have hf : F 12=0 := by unfold F;rw [show f^[12] y=0 from ht,mul_zero]
  exact (hall 12 le_rfl).resolve_left (not_not.mpr hf)

namespace Dies
theorem twisted {n m : ℕ} {x y : Φ} (h : Dies δ r₁ n x) (h' : Dies δ r₁ m y) :
    Dies δ (r₁+r₁) (n+m) (x*y) := by
  have he (x y : Φ) : shift δ (r₁+r₁) (x*y)=x*shift δ r₁ y+y*shift δ r₁ x := by
    rw [shift_apply,shift_apply,shift_apply,δ.leibniz,smul_eq_mul,smul_eq_mul];ring
  cases n with
  | zero =>
    rw [zero_add]
    have hx : shift δ r₁ x=0 := h
    induction m generalizing y with
    | zero =>
      change shift δ (r₁+r₁) (x*y)=0
      rw [he,hx,show shift δ r₁ y=0 from h',mul_zero,mul_zero,add_zero]
    | succ m ih =>
      rw [step,he,hx,mul_zero,add_zero]
      exact ih (step.mp h')
  | succ n =>
    rw [Nat.succ_add,step,he,mul_comm y]
    refine add ?_ (twisted (step.mp h) h')
    cases m with
    | zero => rw [show shift δ r₁ y=0 from h',mul_zero];exact zero ..
    | succ m =>
      rw [show n+(m+1)=n+1+m by omega]
      exact twisted h (step.mp h')
termination_by n+m
decreasing_by all_goals omega

theorem plain {A : Φ} (h : Dies δ r₁ n x) (ha : A ≠ 0) (hd : δ A=r₁*A) :
    Drops δ n (x/A) := by
  have he (x : Φ) : δ (x/A)=shift δ r₁ x/A := by
    rw [δ.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,hd,shift_apply]
    field_simp
  induction n generalizing x with
  | zero =>
    change δ (x/A)=0
    rw [he,show shift δ r₁ x=0 from h,zero_div]
  | succ n ih =>
    rw [Drops.step,he]
    exact ih (step.mp h)

theorem pair {A : Φ} (h : Dies δ r₁ n x) (h' : Dies δ r₁ n y)
    (ha : A ≠ 0) (hd : 2*A*r₁=δ A) (hl : Drops δ 2 A) :
    Drops δ (n+n+2) (x*y) := by
  have hh := ((h.twisted h').plain ha (by rw [←hd];ring)).mul hl
  rwa [div_mul_cancel₀ _ ha] at hh
end Dies

theorem sum_drops {I : Type} (s : Finset I) (f : I → Φ)
    (h : ∀ i, Drops δ n (f i)) : Drops δ n (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Drops.zero ..
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

end Conic

end Aster71.Plane
end
end


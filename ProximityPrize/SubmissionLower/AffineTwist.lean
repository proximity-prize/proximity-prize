import ProximityPrize.SubmissionLower.AffineClear
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

set_option linter.all false
set_option Elab.async false

section UnitAffineTwist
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
end UnitAffineTwist

section UnitAffineConic
set_option autoImplicit false
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Conic
open Polynomial
open scoped Classical

variable {K Φ : Type} [Field K] [Field Φ] [Algebra K Φ]
variable {z x y : Φ} {D : Derivation ℤ Φ Φ}
variable {P Q F G U V : Polynomial K}
variable {a b c d k r : K} {e M : Derivation ℤ K K}
variable {n : ℕ}
local notation "ι" => algebraMap K Φ


theorem degree_coeffDer (e : Derivation ℤ K K) (P : Polynomial K) :
    (coeffDer e P).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeffDer_coeff,coeff_eq_zero_of_natDegree_lt hi,map_zero]

theorem commute (he : coeffDer e Q=0) (h : Q ∣ P) : Q ∣ coeffDer e P := by
  obtain ⟨U,rfl⟩ := h
  rw [Derivation.leibniz,he,smul_zero,add_zero,smul_eq_mul]
  exact dvd_mul_right ..

theorem constant_coprime (Q : Polynomial K) (ha : a ≠ 0) : IsCoprime Q (C a) :=
  ⟨0,C a⁻¹,by rw [zero_mul,zero_add,←map_mul,inv_mul_cancel₀ ha,map_one]⟩

def vary (e : Derivation ℤ K K) (r : K) (P : Polynomial K) :=
  coeffDer e P-C r*P

theorem vary_coeff (e : Derivation ℤ K K) (r : K) (P : Polynomial K) (i : ℕ) :
    (vary e r P).coeff i = shift e r (P.coeff i) := by
  rw [vary,coeff_sub,coeffDer_coeff,coeff_C_mul];rfl

theorem vary_bound (e : Derivation ℤ K K) (r : K) (P : Polynomial K) :
    (vary e r P).natDegree ≤ P.natDegree :=
  (natDegree_sub_le ..).trans (max_le (degree_coeffDer e P) (natDegree_C_mul_le r P))

theorem tangent (he : coeffDer e Q=0) (hc : IsCoprime Q P)
    (ha : a ≠ 0) (h₂ : (2:K)≠0) (hr : 2*a*r=e a)
    (hs : Q ∣ G^2-C a*P^2) :
    Q ∣ P * vary e r G - G * coeffDer e P := by
  have hc' : IsCoprime Q (G^2) := by
    obtain ⟨f,hf⟩ := hs
    rw [sub_eq_iff_eq_add.mp hf,add_comm,mul_comm Q]
    exact ((constant_coprime Q ha).mul_right hc.pow_right).add_mul_right_right f
  have hd := commute he hs
  rw [sq,sq, map_sub,Derivation.leibniz,Derivation.leibniz,Derivation.leibniz,coeffDer_C,←hr] at hd
  simp only [smul_eq_mul,map_mul,map_ofNat] at hd
  apply ((constant_coprime Q h₂).mul_right ((IsCoprime.pow_right_iff (by decide : 0<2)).mp hc')).dvd_of_dvd_mul_left
  rw [map_ofNat]
  convert dvd_sub (dvd_mul_of_dvd_right hd P)
    (dvd_mul_of_dvd_right hs (2*(coeffDer e P+C r*P))) using 1
  unfold vary
  ring

theorem next (he : coeffDer e Q=0) (hc : IsCoprime Q P)
    (ht : Q ∣ P * vary e r G - G * coeffDer e P)
    (h : Q ∣ P * U - G * V) : Q ∣ P * vary e r U - G * coeffDer e V := by
  have hd := commute he h
  rw [map_sub,Derivation.leibniz,Derivation.leibniz] at hd
  simp only [smul_eq_mul] at hd
  apply hc.dvd_of_dvd_mul_left
  convert dvd_add (dvd_sub (dvd_mul_of_dvd_right hd P)
    (dvd_mul_of_dvd_right h (coeffDer e P+C r*P))) (dvd_mul_of_dvd_left ht V) using 1
  unfold vary
  ring

theorem vanish (he : coeffDer e Q=0) (hc : IsCoprime Q P)
    (ht : Q ∣ P * vary e r G - G * coeffDer e P)
    (h : Q ∣ P * U - G * V) (hu : U.natDegree < Q.natDegree)
    (hv : ∀ i, Drops e n (V.coeff i)) : ∀ i, Dies e r n (U.coeff i) := by
  induction n generalizing U V with
  | zero =>
    have hz : coeffDer e V=0 := by
      ext i
      exact hv i
    have hh := next he hc ht h
    rw [hz,mul_zero,sub_zero] at hh
    have hn := eq_zero_of_dvd_of_natDegree_lt (hc.dvd_of_dvd_mul_left hh)
      ((vary_bound ..).trans_lt hu)
    intro i
    change shift e r _=0
    rw [←vary_coeff,hn,coeff_zero]
  | succ n ih =>
    intro i
    rw [Dies.step,←vary_coeff]
    exact ih (next he hc ht h) ((vary_bound ..).trans_lt hu)
      (fun i => Drops.step.mp (hv i)) i

theorem fraction (ht : Transcendental K z) (hx : x∈IntermediateField.adjoin K {z}) :
    ∃ P Q : Polynomial K, IsCoprime Q P ∧ Q.Monic ∧ aeval z P=x * aeval z Q := by
  obtain ⟨R,hR⟩ := transfer_rat ht
  obtain ⟨u,v,hx⟩ := (IntermediateField.mem_adjoin_simple_iff K x).mp hx
  let f := aeval (RatFunc.X : RatFunc K) u / aeval (RatFunc.X : RatFunc K) v
  have hf : R f=x := by
    rw [hx,←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
  have h₁ : aeval z f.denom ≠ 0 :=
    (map_ne_zero_iff _ (transcendental_iff_injective.mp ht)).mpr f.denom_ne_zero
  have h₂ : x=aeval z f.num/aeval z f.denom := by
    rw [←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
    simpa only [RatFunc.aeval_X_left_eq_algebraMap,RatFunc.num_div_denom] using hf.symm
  exact ⟨_,_,f.isCoprime_num_denom.symm,f.monic_denom,((eq_div_iff h₁).mp h₂).symm⟩

theorem integral (ht : Transcendental K z) (hx : x∈IntermediateField.adjoin K {z})
    (h : x^2=aeval z F) : ∃ G : Polynomial K, aeval z G=x ∧ G^2=F := by
  obtain ⟨P,Q,hc,hm,he⟩ := fraction ht hx
  have hf : P^2=F*Q^2 := by
    apply transcendental_iff_injective.mp ht
    rw [map_mul,map_pow,map_pow,he,mul_pow,h]
  have hd : Q ∣ P^2 := by rw [hf];exact dvd_mul_of_dvd_right (dvd_pow_self Q (by decide)) _
  have hu : Q ∣ 1 := hc.pow_right.dvd_of_dvd_mul_left (by rw [mul_one];exact hd)
  obtain ⟨W,hw⟩ := hu
  have hval : aeval z (P*W)=x := by rw [map_mul,he,mul_assoc,←map_mul,←hw,map_one,mul_one]
  refine ⟨P*W,hval,transcendental_iff_injective.mp ht ?_⟩
  rw [map_pow,hval,h]

theorem root_pair (ht : Transcendental K z) (hx : x∈IntermediateField.adjoin K {z})
    (hy : y∈IntermediateField.adjoin K {z})
    (hs : y^2=ι a*x^2+ι b*x+ι c) :
    ∃ P Q G : Polynomial K, IsCoprime Q P ∧ Q.Monic ∧ aeval z P=x * aeval z Q ∧
      aeval z G=y * aeval z Q ∧ G^2=C a*P^2+C b*P*Q+C c*Q^2 := by
  obtain ⟨P,Q,hc,hm,he⟩ := fraction ht hx
  have hq : aeval z Q ∈ IntermediateField.adjoin K {z} :=
    (IntermediateField.mem_adjoin_simple_iff K _).mpr ⟨Q,1,by rw [map_one,div_one]⟩
  have hv : (y*aeval z Q)^2=aeval z (C a*P^2+C b*P*Q+C c*Q^2) := by
    simp only [map_add,map_mul,map_pow,aeval_C,he]
    rw [mul_pow,hs]
    ring
  obtain ⟨G,hg,hg'⟩ := integral ht (mul_mem hy hq) hv
  exact ⟨P,Q,G,hc,hm,he,hg,hg'⟩

theorem root_size (h : ∀ t : K, t^2≠a)
    (hs : G^2=C a*P^2+C b*P*Q+C c*Q^2) :
    P.natDegree ≤ Q.natDegree := by
  by_contra! hdeg
  have hn : P≠0 := by intro hf;rw [hf,natDegree_zero] at hdeg;omega
  have ha : a≠0 := by simpa using Ne.symm (h 0)
  have he : (C a*P^2).natDegree=2*P.natDegree := by
    rw [natDegree_C_mul ha,natDegree_pow]
  have h₀ : (C b*P*Q+C c*Q^2).natDegree < (C a*P^2).natDegree := by
    apply (natDegree_add_le ..).trans_lt
    have hu := natDegree_mul_le (p:=C b*P) (q:=Q)
    have h₁ := natDegree_C_mul_le b P
    have h₂ := natDegree_C_mul_le c (Q^2)
    rw [natDegree_pow] at h₂
    omega
  have hv : (C b*P*Q+C c*Q^2).degree < (C a*P^2).degree := by
    by_cases hz : C b*P*Q+C c*Q^2=0
    · rw [hz,degree_zero]
      exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr (mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero _ hn)))
    exact (natDegree_lt_natDegree_iff hz).mp h₀
  have hh := congrArg leadingCoeff hs
  rw [add_assoc,leadingCoeff_add_of_degree_lt' hv,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_pow,leadingCoeff_pow] at hh
  exact h (G.leadingCoeff/P.leadingCoeff) (by rw [div_pow,hh,mul_div_cancel_right₀ _ (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hn))])

theorem centered (hm : Q.Monic) (hd : P.natDegree ≤ Q.natDegree)
    (hp : 0 < Q.natDegree) :
    ∃ U : Polynomial K, ∃ t : K, P=U+C t*Q ∧ U.natDegree < Q.natDegree := by
  let t := P.coeff Q.natDegree
  refine ⟨P-C t*Q,t,by ring,?_⟩
  have hh := (natDegree_sub_le P (C t*Q)).trans (max_le hd (natDegree_C_mul_le _ _))
  by_contra! he
  have hv : (P-C t*Q).coeff Q.natDegree=0 := by
    rw [coeff_sub,coeff_C_mul,hm.coeff_natDegree,mul_one]; exact sub_self _
  rw [←Nat.le_antisymm hh he,coeff_natDegree,leadingCoeff_eq_zero] at hv
  rw [hv,natDegree_zero] at he
  omega

theorem monic_short (hm : Q.Monic) (hq : 0 < Q.natDegree) :
    (coeffDer M Q).natDegree < Q.natDegree := by
  have hl := degree_coeffDer M Q
  by_contra! h
  have hh : (coeffDer M Q).coeff Q.natDegree=0 := by
    rw [coeffDer_coeff,hm.coeff_natDegree,Derivation.map_one_eq_zero]
  rw [←Nat.le_antisymm hl h,coeff_natDegree,leadingCoeff_eq_zero] at hh
  rw [hh,natDegree_zero] at h
  omega

theorem eval_coeffs (hz : D z=0) (hd : ∀ t : K, D (ι t)=ι (M t)+x*ι (e t)) (P : Polynomial K) :
    D (aeval z P)=aeval z (coeffDer M P)+x*aeval z (coeffDer e P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,hp,hq];ring
  | monomial n t =>
    have hw (d : Derivation ℤ K K) : coeffDer d ((Polynomial.X : Polynomial K)^n) = 0 := by
      ext i
      rw [coeffDer_coeff,coeff_X_pow,coeff_zero]
      split <;> simp
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C,D.leibniz,hd,
      D.leibniz_pow,hz,smul_zero,nsmul_zero,smul_zero,zero_add,smul_eq_mul]
    rw [Derivation.leibniz,Derivation.leibniz,hw,hw,smul_zero,zero_add,
      zero_add,smul_eq_mul,smul_eq_mul,coeffDer_C,coeffDer_C,map_mul,map_mul,
      map_pow,aeval_X,aeval_C,aeval_C]
    ring

theorem velocity (ht : Transcendental K z) (hz : D z=0)
    (hd : ∀ t : K, D (ι t)=ι (M t)+x*ι (e t))
    (hv : y=ι d*D x+ι k*x+ι r)
    (hp : aeval z P=x * aeval z Q) (hg : aeval z G=y * aeval z Q) :
    G*Q^2=C d*((coeffDer M P*Q-P*coeffDer M Q)*Q+(coeffDer e P*Q-P*coeffDer e Q)*P)+
      (C k*P+C r*Q)*Q^2 := by
  have hh := congrArg D hp
  rw [eval_coeffs hz hd,D.leibniz,smul_eq_mul,smul_eq_mul,eval_coeffs hz hd] at hh
  apply transcendental_iff_injective.mp ht
  simp only [map_add,map_sub,map_mul,map_pow,aeval_C,hp,hg,hv]
  linear_combination -ι d * (aeval z Q)^2 * hh

theorem fixed_denominator (hm : Q.Monic) (hc : IsCoprime Q P)
    (hq : 0 < Q.natDegree) (hd : d≠0)
    (hv : G*Q^2=C d*((coeffDer M P*Q-P*coeffDer M Q)*Q+(coeffDer e P*Q-P*coeffDer e Q)*P)+
      (C k*P+C r*Q)*Q^2) :
    coeffDer e Q=0 := by
  have hdv : Q ∣ C d*P^2*coeffDer e Q := by
    refine ⟨C d*((coeffDer M P*Q-P*coeffDer M Q)+coeffDer e P*P)+(C k*P+C r*Q-G)*Q,?_⟩
    linear_combination hv
  have hh := ((constant_coprime Q hd).mul_right hc.pow_right).dvd_of_dvd_mul_left hdv
  exact eq_zero_of_dvd_of_natDegree_lt hh (monic_short hm hq)

theorem transverse {t : K} (hm : Q.Monic) (hc : IsCoprime Q P)
    (hd : d≠0) (hp : P=U+C t*Q) (hu : U.natDegree < Q.natDegree)
    (hv : G*Q^2=C d*((coeffDer M P*Q-P*coeffDer M Q)*Q+(coeffDer e P*Q-P*coeffDer e Q)*P)+
      (C k*P+C r*Q)*Q^2) :
    coeffDer e Q=0 ∧ coeffDer e U=coeffDer M Q ∧
      G=C d * (coeffDer M U+C t*coeffDer e U)+C (k+d*e t)*U+C (d*M t+(k+d*e t)*t+r)*Q := by
  have hq : 0 < Q.natDegree := by omega
  have he := fixed_denominator hm hc hq hd hv
  have h₁ : G*Q=C d*(coeffDer M P*Q+P*(coeffDer e U-coeffDer M Q)+P*C (e t)*Q)+
      (C k*P+C r*Q)*Q := by
    apply mul_right_cancel₀ hm.ne_zero
    have h₀ : coeffDer e P = coeffDer e U+Q*C (e t) := by
      rw [hp,map_add,Derivation.leibniz,he,smul_zero,zero_add,smul_eq_mul,coeffDer_C]
    rw [he,h₀] at hv
    linear_combination hv
  have hv' : Q ∣ C d*P*(coeffDer e U-coeffDer M Q) := by
    refine ⟨G-C d*(coeffDer M P+P*C (e t))-(C k*P+C r*Q),?_⟩
    linear_combination -h₁
  have hdiv := ((constant_coprime Q hd).mul_right hc).dvd_of_dvd_mul_left hv'
  have ht := sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hdiv
    ((natDegree_sub_le ..).trans_lt (max_lt ((degree_coeffDer _ _).trans_lt hu) (monic_short hm hq))))
  refine ⟨he,ht,mul_right_cancel₀ hm.ne_zero ?_⟩
  rw [hp,ht,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,coeffDer_C] at h₁
  rw [ht]
  simp only [map_add,map_mul]
  linear_combination h₁


theorem factor_drops (he : coeffDer e Q=0) (hn : Q≠0)
    (h : ∀ i, Drops e n ((Q*F).coeff i)) : ∀ i, Drops e n (F.coeff i) := by
  induction n generalizing F with
  | zero =>
    have hv : coeffDer e (Q*F)=0 := by ext i;exact h i
    rw [Derivation.leibniz,he,smul_zero,add_zero,smul_eq_mul] at hv
    have hh := (mul_eq_zero.mp hv).resolve_left hn
    intro i
    change e _=0
    rw [←coeffDer_coeff,hh,coeff_zero]
  | succ n ih =>
    have hh : coeffDer e (Q*F)=Q*coeffDer e F := by
      rw [Derivation.leibniz,he,smul_zero,add_zero,smul_eq_mul]
    intro i
    rw [Drops.step,←coeffDer_coeff]
    exact ih (by intro j;rw [←hh];exact Drops.step.mp (h j)) i

theorem remainder_drops (he : coeffDer e Q=0) (hn : Q≠0) (ha : a ≠ 0)
    (hr : 2*a*r=e a) (ha' : Drops e 2 a)
    (hg : ∀ i, Dies e r 2 (V.coeff i)) (hp : ∀ i, Drops e 2 (U.coeff i))
    (hf : Q*F=V^2-C a*U^2) : ∀ i, Drops e 6 (F.coeff i) := by
  apply factor_drops he hn
  intro i
  rw [hf,sq,sq,coeff_sub,coeff_C_mul,coeff_mul,coeff_mul]
  refine Drops.sub (sum_drops _ _ ?_) (Drops.mul (n:=2) (m:=4) ha' (sum_drops _ _ ?_))
  · intro j;exact (hg _).pair (hg _) ha hr ha'
  · intro j;exact (hp _).mul (hp _)

theorem minor_exists (hc : IsCoprime Q U) (hq : 0 < Q.natDegree)
    (hn : ∀ l : K, V ≠ C l*U) :
    ∃ i j, V.coeff i*U.coeff j-V.coeff j*U.coeff i≠0 := by
  by_contra! h
  have hpn : U≠0 := by
    intro hx
    rw [hx] at hc
    have hd : Q ∣ 1 := by
      obtain ⟨A,B,hb⟩ := hc
      rw [mul_zero,add_zero] at hb
      exact ⟨A,by rw [←hb,mul_comm]⟩
    have := natDegree_le_of_dvd hd one_ne_zero
    rw [natDegree_one] at this
    omega
  let j := U.natDegree
  have hj : U.coeff j ≠ 0 := by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hpn
  apply hn (V.coeff j / U.coeff j)
  ext i
  rw [coeff_C_mul,div_mul_eq_mul_div,eq_div_iff hj]
  exact sub_eq_zero.mp (h i j)


theorem mixed (hm : Q.Monic) (he : coeffDer e Q=0)
    (hu : U.natDegree < Q.natDegree) (hv : V.natDegree < Q.natDegree)
    (hf : F=C a * U-C b * V+C c * Q)
    (hd : ∀ i, Drops e 6 (F.coeff i)) :
    ∀ i, Drops e 6 (a*U.coeff i-b*V.coeff i) := by
  have hc : Drops e 6 c := by
    have hh := hd Q.natDegree
    rw [hf,coeff_add,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt hu,coeff_eq_zero_of_natDegree_lt hv,
      hm.coeff_natDegree,mul_zero,mul_zero,sub_zero,zero_add,mul_one] at hh
    exact hh
  intro i
  have hq : Drops e 0 (Q.coeff i) := by
    change e _=0
    rw [←coeffDer_coeff,he,coeff_zero]
  have hh := (hd i).sub (hc.mul hq)
  rw [hf,coeff_add,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_C_mul,add_sub_cancel_right] at hh
  exact hh

theorem eliminate {u v X₁ X₂ Y₁ Y₂ L t s : K}
    (h₂ : (2:K)≠0) (ha : a≠0) (ha' : Drops e 2 a) (hr : 2*a*r=e a)
    (hb : Drops e 4 b) (hd : Drops e 0 d)
    (h₁ : Dies e r 2 X₁) (h₂' : Dies e r 2 X₂)
    (hu : Drops e 2 u) (hv : Drops e 2 v)
    (hy₁ : Drops e 3 Y₁) (hy₂ : Drops e 3 Y₂)
    (he : X₁ = d*(Y₁+t*e u)+L*u) (hf : X₂ = d*(Y₂+t*e v)+L*v)
    (hm₁ : Drops e 6 ((2*a*t+b)*u-2*s*X₁))
    (hm₂ : Drops e 6 ((2*a*t+b)*v-2*s*X₂))
    (hn : X₁*v-X₂*u≠0) :
    ∃ w, w≠0 ∧ Dies e r 11 w ∧ Drops e 12 w := by
  let W := X₁*v-X₂*u
  have hw : Dies e r 4 W := (h₁.mul hv).sub (h₂'.mul hu)
  have hc : Drops e 0 (2:K) := by change e 2=0;rw [show (2:K)=1+1 by norm_num,map_add];simp
  have hA := hc.left ha'
  refine ⟨W*W*(2*a),mul_ne_zero (mul_ne_zero hn hn) (mul_ne_zero h₂ ha),?_,
    (hw.pair hw ha hr ha').mul hA⟩
  have hW : W = d*(Y₁*v-Y₂*u)+t*(d*(e u*v-e v*u)) := by
    unfold W; rw [he,hf];ring
  have hJ : X₁*((2*a*t+b)*v-2*s*X₂)-X₂*((2*a*t+b)*u-2*s*X₁)=(2*a*t+b)*W := by
    unfold W;ring
  have hj : Dies e r 8 ((2*a*t+b)*W) := by
    rw [←hJ]; exact (h₁.mul hm₂).sub (h₂'.mul hm₁)
  have hi : Drops e 3 (d*(e u*v-e v*u)) := hd.left
    (((Drops.step.mp hu).mul hv).sub ((Drops.step.mp hv).mul hu))
  have hl : Drops e 5 (d*(Y₁*v-Y₂*u)) := hd.left ((hy₁.mul hv).sub (hy₂.mul hu))
  convert (hw.mul ((hA.mul hl).sub (hb.mul hi))).add (hj.mul hi) using 1
  linear_combination W*(2*a)*hW


theorem conic_minor (ht : Transcendental K z) (hz : D z=0)
    (hd : ∀ t : K, D (ι t)=ι (M t)+x*ι (e t))
    (hM : ∀ t n, Drops e n t → Drops e (n+1) (M t))
    (hx : x∈IntermediateField.adjoin K {z}) (hy : y∈IntermediateField.adjoin K {z})
    (hx' : ∀ t : K, x≠ι t) (hy' : ∀ u v : K, y≠ι u*x+ι v)
    (h₂ : (2:K)≠0) (hn : ∀ t : K, t^2≠a)
    (hb : Drops e 4 b) (ha' : Drops e 2 a)
    (hs : y^2=ι a*x^2+ι b*x+ι c)
    (hv : y=ι d*D x+ι k*x+ι r)
    (hd₀ : d≠0) (he₀ : e d=0) :
    ∃ v, v ≠ 0 ∧ Dies e (e a/(2*a)) 11 v ∧ Drops e 12 v := by
  obtain ⟨P,Q,G,hc,hm,hp,hg,hs'⟩ := root_pair ht hx hy hs
  have he := velocity ht hz hd hv hp hg
  have hdeg := root_size hn hs'
  have ha : a≠0 := by simpa using Ne.symm (hn 0)
  have hnq : aeval z Q ≠ 0 := (map_ne_zero_iff _ (transcendental_iff_injective.mp ht)).mpr hm.ne_zero
  have hq : 0 < Q.natDegree := by
    by_contra! h
    have h₀ : P=C (P.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    have h₁ : Q=C (Q.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    rw [h₁,aeval_C] at hnq
    rw [h₀,h₁,aeval_C,aeval_C] at hp
    exact hx' (P.coeff 0/Q.coeff 0) (by rw [map_div₀,hp,mul_div_cancel_right₀ _ hnq])
  obtain ⟨U,t,hu,hl⟩ := centered hm hdeg hq
  obtain ⟨hq₀,h₁,h₂'⟩ := transverse hm hc hd₀ hu hl he
  let L := k+d*e t
  let J := d*M t+L*t+r
  let V := C d * (coeffDer M U+C t*coeffDer e U)+C L*U
  have hg' : G=V+C J*Q := h₂'
  have hc' : IsCoprime Q U := by
    rw [hu] at hc
    simpa [add_assoc] using hc.add_mul_right_right (-C t)
  let E₁ := C (2*a*t+b)*U-C (2*J)*V+C (a*t^2+b*t+c-J^2)*Q
  have he₁ : Q*E₁=V^2-C a*U^2 := by
    rw [hu,hg'] at hs'
    unfold E₁
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat]
    linear_combination -hs'
  have hs₀ : Q ∣ V^2-C a*U^2 := ⟨E₁,he₁.symm⟩
  have hdu (i : ℕ) : Drops e 2 (U.coeff i) := by
    have hh := congrArg (fun f : Polynomial K => f.coeff i) h₁
    change e (U.coeff i)=M (Q.coeff i) at hh
    rw [Drops.step,hh]
    have hq' : e (Q.coeff i)=0 := by rw [←coeffDer_coeff,hq₀,coeff_zero]
    exact hM _ 0 hq'
  have hdegV : V.natDegree < Q.natDegree := by
    refine (natDegree_add_le ..).trans_lt (max_lt ((natDegree_C_mul_le _ _).trans_lt ?_)
      ((natDegree_C_mul_le _ _).trans_lt hl))
    exact (natDegree_add_le ..).trans_lt (max_lt ((degree_coeffDer _ _).trans_lt hl)
      ((natDegree_C_mul_le _ _).trans_lt ((degree_coeffDer _ _).trans_lt hl)))
  have hLambda : 2*a*(e a/(2*a))=e a := by rw [mul_div_cancel₀ _ (mul_ne_zero h₂ ha)]
  have hgv := vanish hq₀ hc' (tangent hq₀ hc' ha h₂ hLambda hs₀)
    (U:=V) (V:=U) (by rw [mul_comm U,sub_self];exact dvd_zero _) hdegV hdu
  have hmix := mixed hm hq₀ hl hdegV (show E₁=C (2*a*t+b)*U-C (2*J)*V+C (a*t^2+b*t+c-J^2)*Q from rfl)
    (remainder_drops hq₀ hm.ne_zero ha hLambda ha' hgv hdu he₁)
  have hlv : ∀ l : K, V ≠ C l*U := by
    intro l hv'
    apply hy' l (J-l*t)
    apply mul_right_cancel₀ hnq
    rw [←hg,hg',hv',map_add,map_mul,map_mul,aeval_C,aeval_C,map_sub,map_mul]
    rw [hu,map_add,map_mul,aeval_C] at hp
    linear_combination ι l * hp
  obtain ⟨i,j,hij⟩ := minor_exists hc' hq hlv
  have hi (i : ℕ) : V.coeff i = d*(M (U.coeff i)+t*e (U.coeff i))+L*U.coeff i := by
    simp only [V,coeff_add,coeff_C_mul,coeffDer_coeff]
  exact eliminate h₂ ha ha' hLambda hb he₀ (hgv i) (hgv j) (hdu i) (hdu j)
    (hM _ 2 (hdu i)) (hM _ 2 (hdu j)) (hi i) (hi j) (hmix i) (hmix j) hij


end Aster71.Plane.Conic
end
end
end UnitAffineConic

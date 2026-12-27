import ProximityPrize.SubmissionLower.AffineCompare
set_option Elab.async false
set_option linter.all false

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

theorem short_root (hf : Flow φ d₀ D₀) (h : Partial φ 1 δ)
    (hZ : Z₀ ∈ base φ 2) (hv : v₀ ∈ base φ 2)
    (hn : u₀ ≠ 0) (hd' : G₁ ≠ 0)
    (ha : δ α₀=0) (hg₁ : Drops δ 4 G₁) (hg₂ : Drops δ 6 G₂)
    (h₁ : δ Z₀ = 0) (h₂ : 2*G₁*δ u₀=u₀*δ G₁)
    (h₃ : u₀^2*δ v₀=removeAxis φ D₀ δ Z₀*G₁)
    (h₄ : 2*α₀*(removeAxis φ D₀ δ Z₀*(G₂+u₀^2*v₀^2)-u₀^2*removeAxis φ D₀ δ v₀)=u₀*G₁) :
    Drops δ 9 (u₀ * G₁) := by
  let M := removeAxis φ D₀ δ
  have he : δ (u₀^2/G₁)=0 := by
    rw [δ.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,sq u₀,δ.leibniz,smul_eq_mul]
    suffices h : G₁ * (u₀ * δ u₀ + u₀ * δ u₀) - u₀ * u₀ * δ G₁=0 by rw [h,mul_zero]
    linear_combination u₀ * h₂
  have hi : Drops δ 4 (u₀^2) := by
    have hh := Drops.left (show Drops δ 0 (u₀^2/G₁) from he) hg₁
    rwa [div_mul_cancel₀ _ hd'] at hh
  have hz : Drops δ 1 (M Z₀) := hf.bound_remove h hZ (n:=0) h₁
  have ht : Drops δ 2 v₀ := by
    rw [Drops.step]
    have hb : Drops δ 0 (u₀^2/G₁)⁻¹ := by
      change δ ((u₀^2/G₁)⁻¹)=0
      rw [δ.leibniz_inv,he,smul_zero]
    have he' : (u₀^2/G₁)⁻¹ * M Z₀ = δ v₀ := by
      rw [inv_div,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero 2 hn),mul_comm G₁,←h₃,mul_comm]
    rw [←he']; exact hb.left hz
  have hu : Drops δ 3 (M v₀) := hf.bound_remove h hv ht
  have hr : Drops δ 0 (2*α₀) := by
    change δ (2*α₀)=0
    rw [δ.leibniz,ha,smul_zero,show (2:Φ)=1+1 by norm_num,map_add];simp
  rw [←h₄]
  have hx : Drops δ 8 (G₂+u₀^2*v₀^2) := (hg₂.up (by decide)).add (hi.mul (show Drops δ 4 (v₀^2) by rw [sq];exact ht.mul ht))
  exact hr.left ((hz.mul hx).sub ((hi.mul hu).up (by decide)))

def Evaluates (φ : MvPolynomial Coord E →ₐ[E] Φ) (δ : Derivation ℤ Φ Φ) :=
  ∀ R, active R 2 → δ (φ R) = φ (pderiv 1 R)

theorem low_partial (hp : active P 2) (ι : Coord) : active (pderiv ι P) 2 := by
  intro i hi
  apply hp i
  exact mem_vars_iff_degreeOf_ne_zero.mpr fun he =>
    (mem_vars_iff_degreeOf_ne_zero.mp hi)
      (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le ι i P).trans_eq he))

theorem vanish_rate (h : Evaluates φ δ) (hp : active P 2) (hd : P.degreeOf 1 ≤ n) :
    Drops δ n (φ P) := by
  induction n generalizing P with
  | zero =>
    change δ (φ P)=0
    rw [h _ hp,pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero hd),map_zero]
  | succ n ih =>
    rw [Drops.step,h _ hp]
    exact ih (low_partial hp 1) ((degreeOf_pderiv_le_sub_one ..).trans (by omega))

def oddSteps : ℕ → ℤ
  | 0 => 1
  | n+1 => (3-2*n)*oddSteps n

theorem square_rate (h : Evaluates φ δ) (hp : active P 2)
    (hy : 2*φ P *δ y=3*δ (φ P)*y) (n : ℕ) :
    ∃ R : MvPolynomial Coord E, active R 2 ∧
      (2*φ P)^n * δ^[n] y = φ R * y ∧
      P ∣ R - C (oddSteps n : E)*(pderiv 1 P)^n := by
  induction n with
  | zero => exact ⟨1,kept_iff.mp WeightCap.one,by simp,by simp [oddSteps]⟩
  | succ n ih =>
    obtain ⟨R,hr,he,hdiv⟩ := ih
    let B := C (3-2*(n:E)) * pderiv 1 P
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
        show φ B=(3-2*(n:Φ))*δ (φ P) by
          unfold B
          rw [map_mul,h _ hp,← algebraMap_eq,φ.commutes];simp [map_ofNat]]
      rw [map_mul φ (C 2*P),map_mul φ (C 2),show φ (C 2)=2 by rw [← algebraMap_eq,φ.commutes];simp [map_ofNat]]
      linear_combination 2*φ P * hh - δ^[n] y * h₀ - n*(2*δ (φ P)) * he + φ R * hy
    · have he' : B * R + C 2 * P * pderiv 1 R - C (oddSteps (n+1) : E) * (pderiv 1 P)^(n+1) =
          B*(R-C (oddSteps n : E) * (pderiv 1 P)^n)+C 2 * P * pderiv 1 R := by
        unfold B
        rw [oddSteps,Int.cast_mul,map_mul,pow_succ]
        push_cast
        ring
      rw [he']
      exact dvd_add (dvd_mul_of_dvd_right hdiv _) (dvd_mul_of_dvd_left (dvd_mul_left ..) _)

theorem power_constraint [CharP E 2130706433]
    (hp : Banner.principal φ H) (hH : φ (pderiv 3 H) ≠ 0) (h : Evaluates φ δ)
    (hu : active P 2) (hy : 2*φ P *δ y=3*δ (φ P)*y) (hn : y ≠ 0) (hd : Drops δ 9 y) :
    P ∣ (pderiv 1 P)^10 := by
  obtain ⟨R,hr,he,hdiv⟩ := square_rate h hu hy 10
  have hh : φ R=0 := by
    have hz : δ^[10] y=0 := hd
    rw [hz,mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_right hn
  have hc : (oddSteps 10 : E) ≠ 0 := by
    rw [show oddSteps 10 = (6081075:ℕ) by decide,Int.cast_natCast,Ne,CharP.cast_eq_zero_iff E 2130706433]
    decide
  have hi : IsUnit (C (oddSteps 10 : E) : MvPolynomial Coord E) := (isUnit_iff_ne_zero.mpr hc).map C
  have he' : R=0 := by by_contra hf;exact low_ne hp hH hr hf hh
  rw [he',zero_sub,dvd_neg] at hdiv
  exact hi.dvd_mul_left.mp hdiv

theorem Flow.linear_restriction [CharP Φ 2130706433] [CharP E 2130706433]
    (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom) (hH : φ (pderiv 3 H) ≠ 0)
    (hd : H.degreeOf 3 = 2) (hg : G.degreeOf 3 = 1)
    (hf : Flow φ d₀ D₀) (hz : D₀ z=0) (ht : Transcendental (base φ 2) z)
    (hs : axis φ 2 ∈ IntermediateField.adjoin (base φ 2) {z})
    (hall : z ∈ IntermediateField.adjoin (base φ 2) {φ G})
    (ha : active A₀ 0) (hb : β₀ ∈ base φ 2) (hc : γ₀ ∈ base φ 2)
    (hh : active P 1) (hh' : active Q 1)
    (ha' : φ A₀ ≠ 0) (hd' : φ P ≠ 0)
    (hl : P.degreeOf 1 ≤ 4) (hq : Q.degreeOf 1 ≤ 6)
    (h₁ : (φ G)^2 = φ Q + axis φ 2 * φ P)
    (h₂ : φ G = φ A₀ * D₀ (axis φ 2) + (β₀ + axis φ 2 * γ₀)) :
    P ∣ (pderiv 1 P)^10 := by
  obtain ⟨δ,h,hδ⟩ := first_partial hp hφ hH
  obtain ⟨Z₀,u₀,v₀,hZ,hu,hv,hn,he⟩ := normal_chart ht (quadratic_out hp hd hg) hz
    (hf.generated hφ hz hs (φ G)) hall
  have hx : Transcendental (base φ 2) (axis φ 2) := axis_trans (independent hp hH) 2
  obtain ⟨h₀,h₁',h₂',h₃'⟩ := compare_axes hp hd hg hx hf h (short_base φ (ha.weaken (by decide)))
    hb hc (short_base φ hh) (short_base φ hh') hZ hu hv hn ha' hd' h₁ h₂ he
  have hA : δ (φ A₀)=0 := by
    rw [hδ _ (ha.weaken (by decide)),ha.silent (by decide),map_zero]
  have h₄ := short_root hf h hZ hv hn hd' hA
    (vanish_rate hδ (hh.weaken (by decide)) hl) (vanish_rate hδ (hh'.weaken (by decide)) hq)
    h₀ h₁' h₂' h₃'
  apply power_constraint hp hH hδ (hh.weaken (by decide)) _ (mul_ne_zero hn hd') h₄
  rw [δ.leibniz,smul_eq_mul,smul_eq_mul]
  linear_combination φ P * h₁'

end Aster71.Plane
end
end


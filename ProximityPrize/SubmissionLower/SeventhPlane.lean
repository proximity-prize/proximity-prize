import ProximityPrize.SubmissionLower.LinearGraph
import ProximityPrize.SubmissionLower.Arc118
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


/-- In a linear equation of index seven, reaching width seven forces
the top coefficient to depend on the second derivative. -/
theorem full_seven [CharP E 2130706433] (hw : Banner.width H=7)
    (htop : Clipped.endWeight H ≤ 1) : pderiv 2 (pderiv 3 H)≠0 := by
  intro hd
  have ht : Banner.width H ≤ 6 := by
    refine Koala73.Loom.cap_equiv.mpr fun x hx => ?_
    have h₁ : Banner.tail x≤7 := (Koala73.Loom.highest Banner.scale H _ hx).trans hw.le
    have h₂ : Finsupp.weight Clipped.tag x≤1 := (Koala73.Loom.highest Clipped.tag H _ hx).trans htop
    rw [Clipped.tag_eq] at h₂
    change Banner.tail x ≤ 6
    rw [Banner.tail_eq] at h₁ ⊢
    by_contra! h
    obtain ⟨y,rfl⟩ := lower_term (show 0<x 3 by omega)
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne
      (show (2:Coord)≠3 by decide)] at h h₁ h₂
    obtain ⟨z,rfl⟩ := lower_term (show 0<y 2 by omega)
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne
      (show (3:Coord)≠2 by decide)] at h h₁ h₂
    have hz : z 2 = 1 := by omega
    have hz' : z 3 = 0 := by omega
    have hh := congrArg (fun f : MvPolynomial Coord E => f.coeff z) hd
    have htwo : (2:E)≠0 := by
      have hh' : (↑(2:ℕ) : E) ≠ 0 := by rw [Ne,CharP.cast_eq_zero_iff E 2130706433];decide
      simpa using hh'
    apply MvPolynomial.mem_support_iff.mp hx
    simpa [coeff_pderiv,Finsupp.single_apply,hz,hz',one_add_one_eq_two,htwo] using hh
  omega

theorem seven_axis (hp : Banner.principal φ H) (htop : Clipped.endWeight H≤1)
    (hn : φ (pderiv 3 H)≠0) : axis φ 3 ∈ roofField φ := by
  have he := (hp H).mpr (dvd_refl _)
  obtain ⟨ha,hb⟩ := split_linear htop
  have h₁ := floor_le (floor_active φ ha)
  have h₂ := floor_le (floor_active φ hb)
  rw [map_sub,map_mul,he,zero_sub] at h₂
  have hm := div_mem (neg_mem h₂) h₁
  rw [neg_neg,mul_div_cancel_left₀ _ hn] at hm
  exact hm

theorem seven_all (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 H)≠0) (htop : Clipped.endWeight H≤1) (z : Φ) : z∈roofField φ := by
  have hi (i : Coord) : axis φ i∈roofField φ := by
    by_cases h : i=3
    · subst i
      exact seven_axis hp htop hn
    exact floor_le (floor_axis φ (by omega))
  have hv (P : MvPolynomial Coord E) : φ P∈roofField φ := by
    induction P using MvPolynomial.induction_on with
    | C e => exact floor_le (floor_active φ (kept_iff.mp (WeightCap.const _)))
    | add P Q hP hQ => rw [map_add];exact add_mem hP hQ
    | mul_X P i hP => rw [map_mul];exact mul_mem hP (hi i)
  obtain ⟨P,Q,hq,he⟩ := hφ z
  exact ((eq_div_iff hq).mpr he.symm).symm ▸ div_mem (hv P) (hv Q)

theorem seven_multiplicity [CharP E 2130706433] (hp : Banner.principal φ H)
    (hφ : Fractions φ.toRingHom) (hn : φ (pderiv 3 H)≠0) (hd : Follows φ H d₀ δ)
    (hw : Banner.width H=7) (htop : Clipped.endWeight H ≤ 1) :
    Multiplicity φ δ 2 := by
  obtain ⟨D,hD,hf⟩ := has_flow hd hn
  have hx : Transcendental (base φ 2) (axis φ 2) := axis_trans (independent hp hn) 2
  refine double (fun z hz ht h => ?_)
  have hh := polynomial_motion hx ht h (seven_all hp hφ hn htop z) hD.polynomial (hf z hz)
  rw [hD.next 2 (by decide)] at hh
  exact proper_pole hp (full_seven hw htop) hh

end Aster71.Plane
end
end

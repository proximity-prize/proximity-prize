import ProximityPrize.SubmissionLower.Arc029
import ProximityPrize.SubmissionLower.BendStrip
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false
/- AsterPlaneGuard71 -/
section
/-! Guard the aggregate resultant argument with the weighted degree of the last two jets. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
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

theorem last_capLin (hp : h∈Banner.roofLin φ l a b (n+1)) :
    cloud E h≤sheet φ Banner.scaleLin Banner.scaleLin n n := by
  refine cloud_le.mpr fun i => ?_
  obtain ⟨P,hP,he⟩ := (Banner.mem_palette.mp hp).2 i
  have hv : WeightCap Banner.scaleLin n P := fun x hx =>
    Nat.le_of_lt_succ (Banner.strip_memLin.mp (Banner.tail_memLin.mp hP x hx)).2.2
  exact ⟨P,hv,hv,he⟩

theorem mixed_widthLin (hn : pderiv 2 (pderiv 3 H)≠0) : 3≤Banner.widthLin H := by
  have hi := mem_vars_iff_degreeOf_ne_zero.mpr (degree_if_partial hn)
  obtain ⟨ν,hν,h⟩ := (mem_vars_iff_mem_support 2).mp hi
  have hh : ν+Finsupp.single 3 1∈H.support := by
    rw [MvPolynomial.mem_support_iff] at hν ⊢
    rw [coeff_pderiv] at hν
    exact left_ne_zero_of_mul hν
  have ht : Banner.tailLin (ν+Finsupp.single 3 1)≤Banner.widthLin H :=
    Koala73.Loom.highest Banner.scaleLin H _ hh
  rw [Banner.tail_eqLin] at ht
  simp [Finsupp.single_apply] at ht
  have := Finsupp.mem_support_iff.mp h
  omega


theorem bend_full (hr : h ∈ Banner.roofLin φ r a b (n+1)) :
    h ∈ Banner.roof φ r a b (b+1) := by
  refine (Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hr
  intro F hF
  refine Banner.tail_mem.mpr fun x hx => ?_
  obtain ⟨h1,h2,_⟩ := Banner.strip_memLin.mp (Banner.tail_memLin.mp hF x hx)
  refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
  rw [Banner.tail_eq]
  rw [Contact.ord_eq] at h2
  omega

theorem guardLin [CharP Φ p] (hp : Banner.principal φ H)
    (hφ : Fractions φ.toRingHom) (hn : φ (pderiv 3 H)≠0)
    (hd : Follows φ H d₀ δ) (hv : H.totalDegree<p) (ht : H.totalDegree*a<p)
    (hm : Multiplicity φ δ l) (hu : Banner.widthLin H*n < 2*l*(k+1))
    (hh : h≠0) (hr : h∈Banner.roofLin φ r a b (n+1)) : Guarded E δ h k := by
  intro f hf he hk i
  have hz : δ (f.coeff i)=0 := by rw [←coeffDer_coeff,he,Polynomial.coeff_zero]
  refine constant_of_fixed hp hφ hn hd hv (ribbon_total hφ hh hf (bend_full hr) i) (copies_pos hf) ht ?_ hz
  by_contra hx
  obtain ⟨u,hi⟩ := hm _ hz hx
  have hc : Cut φ 2 Banner.scaleLin (Banner.widthLin H) :=
    make_cut (by decide) (by decide) (by decide) (Koala73.Loom.cap_equiv.mp le_rfl)
      ((hp H).mpr (dvd_refl _)) hn
  have hw := hc.width_bound hφ (ribbon_factor hφ hh hf (last_capLin hr) i) (trans_block hx hi)
  change l*copies h f*(1*2)≤_ at hw
  rw [show l*copies h f*(1*2)=2*l*copies h f by ring] at hw
  exact hu.not_ge ((Nat.mul_le_mul_left (2*l) hk).trans hw)

end Aster71.Plane
end
end

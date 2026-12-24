-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart073
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.FractionalIdeal.Operations

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open IsLocalRing IsDiscreteValuationRing
variable {A F L : Type*} [Field F] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra F A] [Field L] [Algebra A L] [IsFractionRing A L]
variable {π₀ : A}
local notation "ι" => algebraMap A L
local notation "ι₀" => algebraMap F A
variable {D R : Derivation ℤ L L} {a : A}
variable [Algebra.EssFiniteType ℤ A]
theorem denominator (D : Derivation ℤ L L) : hasDenom A D := by
  let d := D.compAlgebraMap A
  have hf := Submodule.fg_range d.liftKaehlerDifferential
  have he : IsFractional (nonZeroDivisors A) d.liftKaehlerDifferential.range :=
    FractionalIdeal.isFractional_of_fg hf
  obtain ⟨b,hb,h⟩ := he
  refine ⟨b,mem_nonZeroDivisors_iff_ne_zero.mp hb,fun x => ?_⟩
  have hm : d x ∈ d.liftKaehlerDifferential.range :=
    ⟨KaehlerDifferential.D ℤ A x,Derivation.liftKaehlerDifferential_comp_D _ _⟩
  have hr := h (d x) hm
  rw [Algebra.smul_def] at hr
  exact hr
theorem pivot (hπ : Irreducible π₀) (hc : ∀ c : F, D (ι (ι₀ c)) = 0)
    (hs : residueSimple F A) (hx : D (ι a) = 1) : D (ι π₀) ≠ 0 := by
  intro hz
  let E := (ι π₀)⁻¹ • D
  have ht : E (ι π₀) ∈ (ι).range := by
    simp only [E,smul_apply,hz,smul_zero]
    exact Subring.zero_mem _
  have hh (c : F) : E (ι (ι₀ c)) ∈ (ι).range := by
    simp only [E,smul_apply,hc,smul_zero]
    exact Subring.zero_mem _
  obtain ⟨b,hb⟩ := RingHom.mem_range.mp ((regular hπ (denominator E) hh ht hs) a)
  simp only [E,smul_apply,hx,smul_eq_mul,mul_one] at hb
  have hv : ι π₀ ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective A L)).mpr hπ.ne_zero
  have hu : π₀*b = 1 := IsFractionRing.injective A L (by rw [map_mul,hb,mul_inv_cancel₀ hv,map_one])
  exact hπ.not_isUnit ⟨⟨π₀,b,hu,(mul_comm ..).trans hu⟩,rfl⟩
theorem adapt_at (hc : ∀ c : F, D (ι (ι₀ c)) = 0)
    (hr : ∀ c : F, R (ι (ι₀ c)) ∈ (ι).range)
    (hs : residueSimple F A) (hx : D (ι a) = 1) :
    ∃ (c : L) (π₀ : A), Irreducible π₀ ∧ (R - c • D) (ι π₀) = 0 ∧ preserves A (R - c • D) := by
  obtain ⟨π₀,hπ⟩ := exists_irreducible A
  have hn := pivot hπ hc hs hx
  let c := R (ι π₀) / D (ι π₀)
  have ht : (R - c • D) (ι π₀) = 0 := by
    rw [sub_apply,smul_apply,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self]
  refine ⟨c,π₀,hπ,ht,regular hπ (denominator _) ?_ ?_ hs⟩
  · intro t
    rw [sub_apply,smul_apply,hc,smul_zero,sub_zero]
    exact hr t
  · rw [ht]
    exact Subring.zero_mem _
end Koala73.Polar
end
end

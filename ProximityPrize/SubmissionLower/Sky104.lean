-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky103

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasRadValue71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable {f q : MvPolynomial (Fin 2) Ω}
variable {m i j k n h d e : ℕ} {Δ Γ : Finset K}
variable {X₀ : K → Fin 2 → Ω} {z : K} {x : Fin 2 → Ω}
variable {g : Decoders} {w : K}
variable {a b u v r c : ℚ}
variable {μ : ℚ}
theorem samples (pk : Packet g w Γ h) (lo : 880 ≤ h) (hi : h ≤ 5310)
    (hs : Δ ⊆ Γ) : PointPrice (pair g w) Δ (weight h) := by
  intro f hf hl
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact simple_bound pk lo hi ((filter_subset _ _).trans hs) hf.ne_zero hl
    (fun z hz => (ord_pos hf.ne_zero).mp (mem_filter.mp hz).2)
theorem radial_value : ValuePrice := by
  intro g w t Γ h d e m f pk lo hi hs hp hl hf ha hd hv
  refine repeat_bound (pair_injective g w).injOn (samples pk lo hi hs)
    (weight_nn h) hp hl ?_ hf ha hd hv
  rw [radius_eq,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne')]
end Iris71.Geo.Radial
end
end

/- QuartzQuarticReady -/
section
namespace Quartz71
theorem quarticPrice : Iris71.Geo.Slope.QuarticPrice := by
  intro r g t B V F a w Γ H b h hΓ hn hx hv ha hw hb _ hc
  exact h.quartic hΓ hn hx.le hv ha hw hb hc
end Quartz71
end

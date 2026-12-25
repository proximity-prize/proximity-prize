import ProximityPrize.SubmissionLower.Arc035
set_option autoImplicit false
set_option Elab.async true
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def remaining (b u : ℕ) := possible broad b u ∧ u ≤ 11
end Aster71.Tests
end

section
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 900000
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Layers Koala73.Protocol Tests
open scoped Classical
local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {R H : MvPolynomial Coord (Polynomial k)}
  {f : Family} {y : K → Coord → E} [CharP E 2130706433] [Infinite E]

theorem First.remaining (hh : First f y R H) (_ : Seed f y R) (_ : Concrete k f y) :
    Tests.remaining H.totalDegree (index H) := by
  refine ⟨hh.cap, ?_⟩
  obtain ⟨_, hu, _, hb⟩ := hh.cap
  by_contra! hgt
  have hz : broad.limit (index H) = 0 := by
    have hl : 12 ≤ index H := hgt
    generalize index H = u at hl hu
    interval_cases u <;> decide +kernel
  omega
end Aster71.Raw
end
end

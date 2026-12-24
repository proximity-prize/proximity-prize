import ProximityPrize.SubmissionLower.DeepMass7101
import ProximityPrize.SubmissionLower.DeepSize7101
import ProximityPrize.SubmissionLower.DeepFee7101
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 99000000
set_option maxRecDepth 75000
noncomputable section
namespace Koala73.Pivot7101.Tail
open Finset
open scoped Classical
attribute [local irreducible] srcCost low
open Slices Slices.Orbit ProximityPrize.Benchmark Koala73.Protocol Filtration Geometry
theorem credit :
    Fintype.card I * (low 3300 6000 8082).card + 47388*(165*srcCost 3 3300 8082 1 0) <
      srcCost 3 3300 8082 (6000*178460) 131072 := by
  rw [show Fintype.card I = 262144 from IRSProfile.card_index, size, mass]
  have h := reduced
  omega
end Koala73.Pivot7101.Tail
end

noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third7101 Pivot7101.Tail
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a : ℕ}
theorem Sprig7101.deep_jet (hg : Sprig7101 r g t a) (hd : a ≤ 131072)
    (hm : ∀ z ∈ t, 178460 ≤ (marks r (g z)).card) :
    ∃ f : Forms, f ≠ 0 ∧ cap 3300 8082 f ∧ ∀ x ∈ strand 3 g '' (t : Set K), f ∈ thick x 166 :=
  deep_form (m:=6000) (B:=8082) (W:=3300) (M:=165) pins_away (hg.sample71 hd hm)
    (by decide : 178460 ≤ 131072+47388) credit
end Koala73.Slices.Orbit
end

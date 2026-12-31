import ProximityPrize.SubmissionLower.QuinticFlight
import ProximityPrize.SubmissionLower.RevisedPayment
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.ExtraJet
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Auction Settlement
open scoped Classical
variable {G C : ℕ} {N : Net Ω (Fin 5)} {rows : Layers (value 11912438)}
variable {pool : Finset (Ideal R)} {row : Ideal R → Dual.Entry} {b : Ideal R → Bool}
variable {i j : Bin} {l : List Bin} {fees : ℕ → ℕ → Prop} {rng : Range}

theorem trim0 (reg : Register N C (15959/1000) i pool b row)
    (sv : WindowSurvey N G C (15959/1000) rows)
    (loc : Located N C rows fees (lane 0) i j)
    (src : FourSources Interval.bill0 N C rows i pool row)
    (t : TagShadow N C (value (j.gap+215100)) (304/100)) (a : Lot) :
    a.Trim (group 0 i) pool row := by
  have h := loc.row
  simp [lane] at h
end Iris71.Certificate.Corridor.ExtraJet
end
end

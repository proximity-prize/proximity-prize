import ProximityPrize.SubmissionLower.SexticBooks
import ProximityPrize.SubmissionLower.QuinticBooks0
import ProximityPrize.SubmissionLower.QuinticBooks1
import ProximityPrize.SubmissionLower.QuinticBooks2
import ProximityPrize.SubmissionLower.QuinticBooks3
set_option linter.all false
set_option Elab.async false
namespace Iris71.Geo.Radial.Quintic.Catalog
theorem schedule : Schedule :=
  ⟨⟨col0_0,col1_0,col2_0,col3_0⟩,
   ⟨col0_1,col1_1,col2_1,col3_1⟩,
   ⟨col0_2,col1_2,col2_2,col3_2⟩,
   ⟨col0_3,col1_3,col2_3,col3_3⟩,
   ⟨col0_4,col1_4,col2_4,col3_4⟩⟩
end Iris71.Geo.Radial.Quintic.Catalog

section
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Catalog
open scoped Classical
variable {g : Decoders} {s : K} {U₀ : Finset K} {h : ℕ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}


/-- One motion index supplies both degree bounds. The sextic estimate is
only needed in the first height interval at the larger motion indices. -/
theorem joint_prices (hl : 1008 ≤ h) (hu : h ≤ 5464)
    (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178334 ≤ (marks r (g z)).card)
    (he : a+h = B₀.natDegree) :
    ∃ m ≤ h, Tight5 g s U₀ h m ∧
      (h ≤ 1081 → 883 ≤ m → Sextic.Catalog.Price6 g s U₀ h m) ∧
      ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C := by
  obtain ⟨m,hm,h5,lift⟩ := schedule.refined hl hu ch agree he
  exact ⟨m,hm,h5,fun ht hs => Sextic.Catalog.schedule.components hl ht hm hs ch agree he lift,lift⟩

/-- Price every light quintic in one chord, with the same motion index and price schedule. -/
theorem quintic_prices (hl : 1008 ≤ h) (hu : h ≤ 5464)
    (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178334 ≤ (marks r (g z)).card)
    (he : a+h = B₀.natDegree) :
    ∃ m ≤ h, Price5 g s U₀ h m ∧
      ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C := by
  obtain ⟨m,hm,h5,_,lift⟩ := joint_prices hl hu ch agree he
  exact ⟨m,hm,h5.relax,lift⟩
end Iris71.Geo.Radial.Quintic
end
end

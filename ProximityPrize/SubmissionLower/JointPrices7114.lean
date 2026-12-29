import ProximityPrize.SubmissionLower.UniformQuinticBooks
import ProximityPrize.SubmissionLower.UniformSexticBooks
import ProximityPrize.SubmissionLower.QuinticSmall
import ProximityPrize.SubmissionLower.WideBooks
import ProximityPrize.SubmissionLower.QuinticContact
import ProximityPrize.SubmissionLower.QuinticBooks0
import ProximityPrize.SubmissionLower.QuinticBooks1
import ProximityPrize.SubmissionLower.QuinticBooks2
import ProximityPrize.SubmissionLower.QuinticBooks3
set_option linter.all false
set_option Elab.async false
namespace Iris71.Geo.Radial.Quintic.Catalog
theorem schedule : Schedule :=
  ⟨⟨col0_3,col1_3,col2_3,col3_3⟩,
   ⟨col0_4,col1_4,col2_4,col3_4⟩⟩
end Iris71.Geo.Radial.Quintic.Catalog

section
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Catalog Atlas71.Physical.Mixed
open scoped Classical
variable {g : Decoders} {s : K} {U₀ : Finset K} {h : ℕ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}


theorem joint_prices (hl : 1127 ≤ h) (hu : h ≤ 5485)
    (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178324 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) :
    ∃ m ≤ h, Tight5 g s U₀ h m ∧
      (h ≤ 1126 → 0 ≤ m → Sextic.Catalog.Price6 g s U₀ h m) ∧
      ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C := by
  obtain ⟨m,hm,h5,lift⟩ := schedule.refined hl hu ch agree he
  have off : tightBand h m = priorBand h m := by
    unfold tightBand priorBand
    rw [decide_eq_false (show ¬ (h ≤ 1126 ∧ 0 ≤ m) by omega),
        decide_eq_false (show ¬ (h ≤ 1126 ∧ 883 ≤ m) by omega)]
  refine ⟨m,hm,?_,fun ht _ => False.elim (by omega),lift⟩
  unfold Tight5
  rw [off]
  exact h5

/-- Price every light quintic in one chord, with the same motion index and price schedule. -/
theorem quintic_prices (hl : 1127 ≤ h) (hu : h ≤ 5485)
    (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178324 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) :
    ∃ m ≤ h, Price5 g s U₀ h m ∧
      ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47284+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C := by
  obtain ⟨m,hm,h5,_,lift⟩ := joint_prices hl hu ch agree he
  exact ⟨m,hm,h5.relax,lift⟩
end Iris71.Geo.Radial.Quintic
end
end

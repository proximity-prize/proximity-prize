import ProximityPrize.SubmissionLower.Middle7117
import ProximityPrize.SubmissionLower.TopBooks5
import ProximityPrize.SubmissionLower.TopEdge
import ProximityPrize.SubmissionLower.TopSpurBooks

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Catalog Atlas71.Physical.Mixed
open scoped Classical
variable {g : Decoders} {s : K} {U₀ : Finset K} {h m : ℕ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

theorem ridge7117 (hl : 1032 ≤ h) (hu : h ≤ 1042) (low : 667 ≤ m) (hm : m ≤ h)
    (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he24 : (a+1024 ≤ B₀.natDegree ∧ 1024 ≤ B₀.natDegree+a) ∧
      h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h)
    (sharp : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47236+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C) :
    Tight5 g s U₀ h m ∧ Sextic.Catalog.Price6 g s U₀ h m := by
  by_cases far : m+51 ≤ h
  · exact middle7117 (by omega) hu low far ch agree he24 sharp
  have high : 982 ≤ m := by omega
  have he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧
      h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h := by omega
  have lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C :=
    fun C τ x y z => sharp C τ x y (by omega)
  refine ⟨?_, Sextic.six7117 (by omega) hu low (by omega) ch agree he24 sharp⟩
  intro P F H Γ d hs hx hy ha ha' hb hb' on₀ law graph light
  have hp := samples72 ch agree he (show 970 ≤ h by omega) (show h ≤ 5526 by omega) hs
  rw [show tightBand h m = true by unfold tightBand;exact decide_eq_true ⟨by omega,Nat.zero_le _⟩]
  by_cases big : 17 ≤ planeB F ∧ (3001 ≤ planeA F ∨ 18 ≤ planeB F)
  · exact Uniform.Terrace.Catalog.topLane.top hl hu high hm big.2 hx hy ha ha' big.1 hb' on₀ hp
      (weight_nn72 h) (weight_ceiling (by omega)) hs ch agree he lif law graph light (weight_rate h).le
  by_cases hor : Wide.Orthogonal F H
  · by_cases n : planeB F = 17
    · exact Spur.Catalog.edge_price hor hl hu high hm hx hy ha (by omega) hb n on₀ hp
        (weight_nn72 h) (weight_ceiling (by omega)) hs ch agree he sharp law graph light (weight_rate h).le
    exact Spur.Catalog.Lane.price hor Spur.Catalog.Top.schedule (by omega) hl hu high hm (by omega)
      hx hy ha ha' hb (by omega) on₀ hp (weight_nn72 h) (weight_ceiling (by omega))
      hs ch agree he sharp law graph light (weight_rate h).le
  have narrow := Wide.Catalog.small_price hor (by omega) (by omega) hx hy ha' (by omega) on₀ hs ch agree he24 law graph light
  refine lt_of_lt_of_le narrow (Nat.mul_le_mul_right _ ?_)
  unfold Catalog.charge
  split_ifs <;> omega

end Iris71.Geo.Radial.Quintic

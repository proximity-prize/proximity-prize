-- SpotClose
import ProximityPrize.SubmissionLower.Test963BevelComplete
import ProximityPrize.SubmissionLower.Test963Slateord7_10
import ProximityPrize.SubmissionLower.Test963Bentdouble6_9_2
import ProximityPrize.SubmissionLower.Test963Bentdouble6_10_2
import ProximityPrize.SubmissionLower.Test963Bentdouble6_10_3
import ProximityPrize.SubmissionLower.Test963Bentdouble6_11_2
import ProximityPrize.SubmissionLower.Test963Bentdouble6_11_3
import ProximityPrize.SubmissionLower.Test963Bentdouble6_12_2
import ProximityPrize.SubmissionLower.Test963Bentdouble6_12_3
set_option autoImplicit false
section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel


theorem paired_spot (hl : 6≤b) (hr : b≤14) :
    Bevel.Spot.PlanD b 6 2 ∧ (b≠6 → Bevel.Spot.PlanD b 6 3) := by
  interval_cases b
  · exact ⟨Bevel.Spot.plan_double6_6_2,fun h => (h rfl).elim⟩
  · exact ⟨Bevel.Spot.plan_double6_7_2,fun _ => Bevel.Spot.plan_double6_7_3⟩
  · exact ⟨Bevel.Spot.plan_double6_8_2,fun _ => Bevel.Spot.plan_double6_8_3⟩
  · exact ⟨Bevel.Spot.plan_double6_9_2,fun _ => Bevel.Spot.plan_double6_9_3⟩
  · exact ⟨Bevel.Spot.plan_double6_10_2,fun _ => Bevel.Spot.plan_double6_10_3⟩
  · exact ⟨Bevel.Spot.plan_double6_11_2,fun _ => Bevel.Spot.plan_double6_11_3⟩
  · exact ⟨Bevel.Spot.plan_double6_12_2,fun _ => Bevel.Spot.plan_double6_12_3⟩
  · exact ⟨Bevel.Spot.plan_double6_13_2,fun _ => Bevel.Spot.plan_double6_13_3⟩
  · exact ⟨Bevel.Spot.plan_double6_14_2,fun _ => Bevel.Spot.plan_double6_14_3⟩

theorem Trace.spot (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hsz : D.natDegree≤963)
    (hhi : 250490000000000000 < (hits fam jets H).card) : False := by
  obtain ⟨hi,hl,hr,htop,h6⟩ := τ.only_six g hh
  have hu := (bounds hh.band).2.2.2.1
  obtain ⟨h₂,h₃⟩ := paired_spot hl hr
  rcases topPair_cases hi htop with hv|hv
  · exact τ.spotD g hh hu hi htop hv hsz hhi (by rw [hi];exact h₂)
  exact τ.spotD g hh hu hi htop hv hsz hhi (by rw [hi];exact h₃ (fun h => by have := h6 h;omega))

end Aster71.Swell
end
end

#print axioms Aster71.Swell.Trace.spot_balance
#print axioms Aster71.Swell.Trace.spot

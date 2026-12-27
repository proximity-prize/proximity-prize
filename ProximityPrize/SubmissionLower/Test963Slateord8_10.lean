-- TiltClose
import ProximityPrize.SubmissionLower.Test963BevelComplete
import ProximityPrize.SubmissionLower.Test963Slateord8_13
import ProximityPrize.SubmissionLower.Test963Slateord8_20
import ProximityPrize.SubmissionLower.Test963Slateord8_21
import ProximityPrize.SubmissionLower.Test963Slateord8_22
import ProximityPrize.SubmissionLower.Test963Slateord8_23
import ProximityPrize.SubmissionLower.Test963Slateord8_18
import ProximityPrize.SubmissionLower.Test963Slateord8_19
import ProximityPrize.SubmissionLower.Test963Slateord9_11
import ProximityPrize.SubmissionLower.Test963Slateord9_12
import ProximityPrize.SubmissionLower.Test963Slateord8_24
import ProximityPrize.SubmissionLower.Test963Slateord8_3
import ProximityPrize.SubmissionLower.Test963Slateord8_6
import ProximityPrize.SubmissionLower.Test963Slateord8_7
import ProximityPrize.SubmissionLower.Test963Slateord8_8
import ProximityPrize.SubmissionLower.Test963Slateord8_9
import ProximityPrize.SubmissionLower.Test963Slateord9_10
import ProximityPrize.SubmissionLower.Test963Slateord8_4
import ProximityPrize.SubmissionLower.Test963Slateord8_5
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
section
set_option autoImplicit false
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


theorem paired_tilt (hl : 6≤b) (hr : b≤14) :
    (b≠12 → Bevel.Tilt.PlanD b 6 2) ∧ (b≠6 → Bevel.Tilt.PlanD b 6 3) := by
  interval_cases b
  · exact ⟨fun _ => Bevel.Tilt.plan_double6_6_2,fun h => (h rfl).elim⟩
  · exact ⟨fun _ => Bevel.Tilt.plan_double6_7_2,fun _ => Bevel.Tilt.plan_double6_7_3⟩
  · exact ⟨fun _ => Bevel.Tilt.plan_double6_8_2,fun _ => Bevel.Tilt.plan_double6_8_3⟩
  · exact ⟨fun _ => Bevel.Tilt.plan_double6_9_2,fun _ => Bevel.Tilt.plan_double6_9_3⟩
  · exact ⟨fun _ => Bevel.Tilt.plan_double6_10_2,fun _ => Bevel.Tilt.plan_double6_10_3⟩
  · exact ⟨fun _ => Bevel.Tilt.plan_double6_11_2,fun _ => Bevel.Tilt.plan_double6_11_3⟩
  · exact ⟨fun h => (h rfl).elim,fun _ => Bevel.Tilt.plan_double6_12_3⟩
  · exact ⟨fun _ => Bevel.Tilt.plan_double6_13_2,fun _ => Bevel.Tilt.plan_double6_13_3⟩
  · exact ⟨fun _ => Bevel.Tilt.plan_double6_14_2,fun _ => Bevel.Tilt.plan_double6_14_3⟩

theorem Trace.tilt (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hsz : D.natDegree≤963)
    (hm : ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0) : False := by
  obtain ⟨hi,hl,hr,htop,h6⟩ := τ.only_six g hh
  have hu := (bounds hh.band).2.2.2.1
  obtain ⟨h₂,h₃⟩ := paired_tilt hl hr
  rcases topPair_cases hi htop with hv|hv
  · by_cases hb : H.totalDegree=12
    · exact τ.tilt12 g hh hb hi htop hv hsz hm
    exact τ.tiltD g hh hu hi htop hv hsz hm (by rw [hi];exact h₂ hb)
  exact τ.tiltD g hh hu hi htop hv hsz hm (by rw [hi];exact h₃ (fun h => by have := h6 h;omega))

end Aster71.Swell
end
end

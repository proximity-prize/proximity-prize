import ProximityPrize.SubmissionLower.Slateord7_10
import ProximityPrize.SubmissionLower.QuadraticTwo
import ProximityPrize.SubmissionLower.QuadraticThree
import ProximityPrize.SubmissionLower.QuadraticFour
import ProximityPrize.SubmissionLower.QuadraticFive
import ProximityPrize.SubmissionLower.QuadraticSix
import ProximityPrize.SubmissionLower.QuadraticSeven
import ProximityPrize.SubmissionLower.QuadraticHigh
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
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


theorem small_cases (hc : 2≤b) (hr : b≤7) :
    Bevel.Spot.PlanD b 6 2 ∧ Bevel.Spot.PlanD b 6 3 := by
  interval_cases b
  · exact ⟨Bevel.Spot.plan_small6_2_2,Bevel.Spot.plan_small6_2_3⟩
  · exact ⟨Bevel.Spot.plan_small6_3_2,Bevel.Spot.plan_small6_3_3⟩
  · exact ⟨Bevel.Spot.plan_small6_4_2,Bevel.Spot.plan_small6_4_3⟩
  · exact ⟨Bevel.Spot.plan_small6_5_2,Bevel.Spot.plan_small6_5_3⟩
  · exact ⟨Bevel.Spot.plan_small6_6_2,Bevel.Spot.plan_small6_6_3⟩
  · exact ⟨Bevel.Spot.plan_small6_7_2,Bevel.Spot.plan_small6_7_3⟩

theorem Trace.quadratic_center (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) :
    Raw.index H=6 ∧ 8≤H.totalDegree ∧ H.totalDegree≤15 ∧ endWeight H=2 := by
  have hu := (bounds hh.band).2.2.2.1
  obtain ⟨hi,hb,hr,ht⟩ := τ.quadratic_six g hh
  refine ⟨hi,?_,?_,ht⟩
  · by_contra! hsmall
    obtain ⟨h₂,h₃⟩ := small_cases hb (by omega : H.totalDegree≤7)
    rcases topPair_cases hi ht with hv|hv
    · exact τ.spotD g hh hu hi ht hv (by rw [hi];exact h₂)
    exact τ.spotD g hh hu hi ht hv (by rw [hi];exact h₃)
  by_contra! hlarge
  obtain ⟨χ,hm,hinc,hg⟩ := τ.split_labels g hh (Or.inl hi)
  have hq : Banner.width (toE H)=Raw.index H := (top_width ht hi).trans hi.symm
  have he : H.totalDegree=16 := by omega
  refine τ.gapCrop g hh hu hq ht (Or.inl hi) (by omega) ?_ hm hinc hg ?_
  · rw [hi,he];decide
  rw [hi,he]
  have hχ : χ=30 ∨ χ=31 := by omega
  rcases hχ with rfl|rfl
  · exact plan_crop6_16_30
  · exact plan_crop6_16_31

end Aster71.Swell
end
end

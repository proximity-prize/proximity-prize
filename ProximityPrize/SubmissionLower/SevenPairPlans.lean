import ProximityPrize.SubmissionLower.SevenPages
import ProximityPrize.SubmissionLower.SevenRoute
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 26000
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


theorem Trace.seventhPair (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hi : Raw.index H=7)
    (hb : 11≤H.totalDegree ∧ H.totalDegree≤16)
    (hq : Banner.width (toE H)=7) (htop : Clipped.endWeight H=2)
    (hGate : floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H)) : False := by
  obtain ⟨χ,hm,hinc,hg⟩ := τ.split_labels g hh (Or.inr hi)
  by_cases hx : H.totalDegree=13 ∧ χ=32
  · refine τ.gapPolygon g hh (by omega) hq (seven_pair hi hq) htop hi
      (by omega) hGate hm hinc hg ?_
    rw [hx.1,hi,hx.2]
    exact plan_seven_13_32
  refine τ.gapSeven g hh (by omega) hq (seven_pair hi hq) htop (Or.inr hi)
    (by omega) hGate hm hinc hg ?_
  have hχ : χ=32 ∨ χ=33 := by omega
  rw [hi]
  obtain ⟨hb₀,hb₁⟩ := hb
  rcases hχ with rfl|rfl <;> interval_cases H.totalDegree
  · exact plan_seven_11_32
  · exact plan_seven_12_32
  · exfalso; omega
  · exact plan_seven_14_32
  · exact plan_seven_15_32
  · exact plan_seven_16_32
  · exact plan_seven_11_33
  · exact plan_seven_12_33
  · exact plan_seven_13_33
  · exact plan_seven_14_33
  · exact plan_seven_15_33
  · exact plan_seven_16_33

end Aster71.Swell

end

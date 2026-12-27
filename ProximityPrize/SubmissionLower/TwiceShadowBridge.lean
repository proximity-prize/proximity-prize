-- Adapted from Sky056 with separate hypotheses for scalar equations.
import ProximityPrize.SubmissionLower.TwiceShadowTight
set_option Elab.async false
set_option linter.all false

namespace Twice
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Iris71.Geo.DivisorBox
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
open scoped Classical
variable {G C h a₀ b₀ : ℕ} {N : Net Ω (Fin 5)} {F : R}
variable {t z μ : ℚ} {rows : Layers μ}
variable {P : Ideal R} {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
variable {loose : Bool}
theorem Early.priced_small (he : Early N t P) (th : PricedFactors N t G C loose)
    (h : P = Ideal.span {F}) : SmallFactor F := by
  obtain ⟨i,hi,hb,f,hf,hn,hs⟩ := th.rich
  have hm := N.vanish (I:=P) hi (Nat.cast_lt.mp (he.2.2.trans_lt hb)) hf
  rw [h,Ideal.mem_span_singleton] at hm
  exact factorBox hm hn hs
theorem Roots.priced_static (hs : Roots A₀ φ) (he : ∀ P ∈ A₀, Early N t P) (th : PricedFactors N t G C loose) :
    staticFee slots (∏ P ∈ A₀, φ P) < 93/10 := by
  apply th.cheap_static
  apply hs.force
  intro P hP
  have hp := hs.prime P hP
  have hx := hs.span P hP
  have hl := he P hP
  obtain ⟨i,hi⟩ := factor_deriv (hl.priced_small th hx) hp
  exact force_one th.weights.valid hl.1 hp hx hl.2.2 ⟨i,hi,th.weights.high i⟩
theorem Roots.priced_moving (hs : Roots A₀ φ) (he : ∀ P ∈ A₀, Early N t P) (th : PricedFactors N t G C loose)
    (hm : ∀ P ∈ A₀, ¬ Fixed (φ P)) : LightLaw (∏ P ∈ A₀, φ P) loose := by
  apply th.moving
  apply hs.force
  intro P hP
  have hx := hs.span P hP
  have hl := he P hP
  obtain ⟨i,hi,hw⟩ := moving_deriv th.weights (hl.priced_small th hx) (hm _ hP)
  exact force_one th.weights.valid hl.1 (hs.prime P hP) hx hl.2.2 ⟨i,hi,hw.le⟩
end Iris71.Geo.DivisorBox
end
end Twice

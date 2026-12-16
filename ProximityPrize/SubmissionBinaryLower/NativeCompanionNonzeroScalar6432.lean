import ProximityPrize.SubmissionBinaryLower.NativeCompanionCuts6430
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem rowNonzero (p : Rows) (bs : 0≤b ∧ b≤i) (g0 : 0≤g) (G0 : 0≤G)
    (at_node : e=1 → y=(if 0<g then 1 else 0) ∧ j=(if 0<G then 1 else 0))
    (par : l%2=j) (z0 : 0≤Z) (boost : b=1 → a=0 → m+1≤k+2*i)
    (P wp : ℤ) (wp0 : 0≤wp) (cross : P=d+2*wp)
    (pay : g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2 ≤ P) :
    0 ≤ 6*k-4*l-2*Z+a+11*d-4*o-a%2+28*i-6*b+3*P := by
  have si := p.site
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have hl := p.companion
  have ha := p.leading
  have hh := p.middle
  have hy := p.source
  have hj := p.second_source
  have ho := p.second_factor
  have hf := p.factor
  have hθ := p.wronskian
  have hq := p.second_wronskian
  have den := p.denominator
  have pol := p.polar
  have pl := p.polar_lower
  have lead := p.leading_odd
  have hp := p.quartic
  have ft := p.fourth
  have zz := p.second_companion
  clear p
  grind (splits := 35) (liaSteps := 50000) -ring

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

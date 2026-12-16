import ProximityPrize.SubmissionBinaryLower.NativeCompanionCuts6430
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem rowBase (p : Rows) (bs : 0≤b ∧ b≤i)
    (g0 : 0≤g) (gg : g=G) (yy : y=j)
    (at_node : e=1 → y=(if 0<g then 1 else 0) ∧ j=(if 0<G then 1 else 0))
    (rel : l≤2*Z-o) (par : l%2=y) (z0 : 0≤Z)
    (boost : b=1 → a=0 → m+1≤k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k) :
    0 ≤ 15*k-20*Z+3*a+6*d+2*o-a%2+50*i-2*b := by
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
  subst G j
  clear hj par rel hl
  grind (splits := 35) -ring

theorem rowAux6436 (p : Rows) (bs : 0≤b ∧ b≤i)
    (g0 : 0≤g) (gg : g=G) (yy : y=j)
    (at_node : e=1 → y=(if 0<g then 1 else 0) ∧ j=(if 0<G then 1 else 0))
    (rel : l≤2*Z-o) (par : l%2=y) (z0 : 0≤Z)
    (boost : b=1 → a=0 → m+1≤k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k) :
    0 ≤ 9*k-12*Z+2*a+6*d+30*i-2*b := by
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
  subst G j
  clear hj par rel hl
  grind (splits := 35) -ring

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

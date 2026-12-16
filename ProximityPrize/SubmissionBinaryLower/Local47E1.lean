import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem row47E1 (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (bs : 0 ≤ b ∧ b ≤ i) (at_node : e=1 → y=(if 0 < g then 1 else 0))
    (rel : l ≤ 2*Z-o) (par : l%2=y) (z0 : 0 ≤ Z)
    (boost : b=1 → a=0 → m+1 ≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2 ≤ k)
    (hn : 0 ≤ H) (hc : H+i≤1) (ex : 0 ≤ Ex) (hex : H≤ Ex) (site : e=1 → i=0 → 0< a → 1 ≤ Ex)
    (tp : 0 ≤ T+k+3*i) (ro : -π₀-1+e ≤ 4*R)
    (one : b=1 → a=1 → k= -2 → 0≤ R)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q)
    (even : (k+2*a)%4=0) (eq : 2*U=R-T) (pay : T+U-U%2≤ v) :
    0 ≤ 3*k-4*Z+2*a+2*d-4*(a%2)+12*i := by
  subst G j
  have ha := p.leading
  have hh := p.middle
  have hf := p.factor
  have ho := p.second_factor
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have hl := p.companion
  have hθ := p.wronskian
  have hq := p.second_wronskian
  have hz := p.denominator
  have hp := p.quartic
  have ft := p.fourth
  have pl := p.polar_lower
  have po := p.polar
  have bo := p.leading_odd
  have pc := p.second_companion
  have pe := p.parity37
  have hy : 0≤ y ∧ y≤1 := by have := p.source; omega
  have hi : 0≤ i ∧ i≤ e ∧ e≤1 := by have := p.site; omega
  have fac : a+h=4*d+3*y := by clear * - hf ho; omega
  have fee : a≤4*d+3*y+i := by clear * - fac hh; omega
  have dd : -i≤ d := by clear * - fee ha hi hy; omega
  have kk : m-2*i≤ k := by clear * - kd; omega
  have az : a%2≤ a := by clear * - ha; omega
  have cheap : a%2≤ d+y+i := by clear * - fee ha hi hy; omega
  have rl : -m-2*i-2*a ≤ 4*R := by clear * - pl hu hm; omega
  have h4 : 0< Z → 4*Z≤π₀+1-y := by
    intro pos
    have := (pc pos).2
    clear * - this ft hz hy; omega
  have base : 4*Z ≤ π₀+1-y := by
    by_cases q : 0< Z
    · exact h4 q
    · clear * - hp ha hi hy q; omega
  have sq : π₀≤2*m+a+3*i ∨ π₀=4*m+4*i-e := by clear * - hm hh hp; omega
  have k2 : k%2=0 := by clear * - even; omega
  rcases sq with light|heavy
  · clear * - kk k2 even base light hi hy az cheap fee dd ha hm
    grind (liaSteps := 2400) -ring
  have alt : Z=0 ∨ Z≤ -R ∨ Z≤ -g-T := by
    by_cases pos : 0< Z
    · have := (pc pos).1
      clear * - this hz; omega
    · clear * - z0 pos;omega
  rcases alt with z|zr|zt
  · clear * - z kk k2 even hi hy fee dd ha hm
    grind (liaSteps := 2400) -ring
  · have zz : 4*Z≤ m+2*i+2*a := by clear * - zr rl; omega
    clear * - zz hi hy fee dd ha hm kd even
    grind (liaSteps := 3200) -ring
  have tlo : -m-i≤ T := by clear * - heavy ft hi; omega
  have zz : Z≤ m+i-g := by clear * - tlo zt; omega
  have bound : 3*m≤4*d+2*y+4*g ∨
      m+y+i-a≤4*g ∨ m+(m+1)/2+e≤6*g+2*d+1 := by
    by_cases up : θ-m<(m+1)/2
    · have := po up
      clear * - this sharp hθ hq ho
      by_cases pos : 0≤θ-(m+1)/2-a-e+i <;> omega
    · clear * - up hθ ho; omega
  by_contra! bad
  have need : 4*g+2*a+2*d+2*i+1≤ m+4*(a%2) := by
    clear * - bad kk zz;omega
  have small : a≤4 ∧ d≤5 ∧ k+2*i≤ m+2 := by
    clear * - bad kk zz need bound hi hy dd ha hm g0
    grind (liaSteps := 4000) -ring
  clear * - bad base bound zz need small hi hy fee dd ha hm kd even pe hθ hq ho po pl ft heavy sharp zt g0
  grind (liaSteps := 8500) (splits := 40) -ring

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

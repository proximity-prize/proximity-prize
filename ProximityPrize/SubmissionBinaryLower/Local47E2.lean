import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem row47E2 (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (bs : 0 ≤ b ∧ b ≤ i) (at_node : e=1 → y=(if 0 < g then 1 else 0))
    (rel : l ≤ 2*Z-o) (par : l%2=y) (z0 : 0 ≤ Z)
    (boost : b=1 → a=0 → m+1 ≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2 ≤ k)
    (hn : 0 ≤ H) (hc : H+i≤1) (ex : 0 ≤ Ex) (hex : H≤ Ex) (site : e=1 → i=0 → 0< a → 1 ≤ Ex)
    (tp : 0 ≤ T+k+3*i) (ro : -π₀-1+e ≤ 4*R)
    (one : b=1 → a=1 → k= -2 → 0≤ R)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q)
    (even : (k+2*a)%4=0) (eq : 2*U=R-T) (pay : T+U-U%2≤ v) :
    0 ≤ 21*k-20*Z+6*a+4*d+68*i-4*b+8*v := by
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
  have price : 4*R+4*T-8 ≤ 8*v := by clear * - pay eq; omega
  have bt : a=0 → b≤ k+2*i-m := by clear * - kk boost hi bs; omega
  by_contra! bad
  rcases sq with light|heavy
  · have mcase : k+2*i=m ∧ (m=0 ∨ m=2) := by
      clear * - bad kk base ft ro price light fee hi hy bs k2 hm
      omega
    clear * - bad mcase base ft ro price light fee hi hy bs ha eq pay even bt
    obtain ⟨eqm,w|w⟩ := mcase <;> subst m <;> rcases (show i=0 ∨ i=1 by clear * - hi; omega) with rfl|rfl <;>
      grind (liaSteps := 3400) -ring
  have tlo : -m-i≤ T := by clear * - heavy ft hi; omega
  have zz : Z≤ m+i := by clear * - heavy base hi hy;omega
  have nz : 0< Z := by
    clear * - bad kk rl price tlo hi hy dd ha hm bs k2 ro heavy bt eq pay even
    grind (liaSteps := 2300) -ring
  have alt : Z≤ -R ∨ Z≤ -g-T := by
    have := (pc nz).1
    clear * - this hz; omega
  have bound : 3*m≤4*d+2*y+4*g ∨
      m+y+i-a≤4*g ∨ m+(m+1)/2+e≤6*g+2*d+1 := by
    by_cases up : θ-m<(m+1)/2
    · have := po up
      clear * - this sharp hθ hq ho
      by_cases pos : 0≤θ-(m+1)/2-a-e+i <;> omega
    · clear * - up hθ ho; omega
  have ru : 4*R≥4*d+2*y+4*g-2*m-2*i-2*a ∨ 4*R≥ m-2*i-2*a := by
    clear * - po pl ho hθ
    by_cases up : θ-m<(m+1)/2 <;> omega
  have top : k+2*i=m := by
    clear * - bad kk rl price tlo zz alt bound ru hi hy dd ha hm bs k2 g0
    grind (liaSteps := 3500) -ring
  have narrow : 0≤ a ∧ a≤6 ∧ -1≤ d ∧ d≤7 := by
    clear * - bad top rl price tlo zz alt bound ru hi hy dd ha hm bs g0 fee even
    grind (liaSteps := 4400) -ring
  have tight : m+i-1≤ Z ∧ -m-i≤ T ∧ k%2=0 := by
    clear * - bad top narrow rl price tlo zz alt bound ru hi hy dd ha hm bs g0 fee even
    grind (liaSteps := 2800) -ring
  have gf : 0≤ g ∧ (g≤1 ∨ Z≤ -R) := by
    clear * - tight alt g0;omega
  have ms : m≤14 := by
    clear * - bound narrow tight gf rl fee hi hy hm
    grind (liaSteps := 2600) -ring
  clear * - ms bad top narrow price tlo zz alt bound ru hi hy fee hm bs g0 even pe eq pay bt sharp ho hθ hq po pl base heavy tight gf
  obtain ⟨nm,am,dl,dh⟩ := narrow
  interval_cases a <;> grind (liaSteps := 4600) (splits := 40) -ring

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

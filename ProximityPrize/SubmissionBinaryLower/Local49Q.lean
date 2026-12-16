import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem row49Q (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (bs : 0 ≤ b ∧ b ≤ i) (at_node : e=1 → y=(if 0 < g then 1 else 0))
    (rel : l ≤ 2*Z-o) (par : l%2=y) (z0 : 0 ≤ Z)
    (boost : b=1 → a=0 → m+1 ≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2 ≤ k)
    (hn : 0 ≤ H) (hc : H+i≤1) (ex : 0 ≤ Ex) (hex : H≤ Ex) (site : e=1 → i=0 → 0< a → 1 ≤ Ex)
    (tp : 0 ≤ T+k+3*i) (ro : -π₀-1+e ≤ 4*R)
    (one : b=1 → a=1 → k= -2 → 0≤ R)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q)
    (even : k%2=0) (flat : (R+T)%2=0) (pay : g-zd-(g-zd)%2≤ v) :
    0 ≤ 7*k-4*l-2*Z+2*a+4*d-3*o+25*i-3*b+4*zd+2*v := by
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
  have tight : 4*Z≤π₀+1-y := by
    by_cases hz : 0< Z
    · exact h4 hz
    · clear * - hz hp hy ha hi;omega
  have budget : 0≤2*d+y+i := by clear * - fee ha hy hi;omega
  have hard (heavy : θ-m < (m+1)/2) :
      θ-m-i-a=2*R ∧ (y+m+i-a≤4*g ∨ m+e+(m+1)/2-2*d-1≤6*g) := by
    have pol := p.polar heavy
    refine ⟨pol, ?_⟩
    have hq := p.second_wronskian
    clear * - hq sharp pol hθ ho
    by_cases pos : 0 < θ-(m+1)/2-a-e+i
    · right
      have c : 2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2) ≤ θ-(m+1)/2-a-e+i+1 := by
        clear * - pos; omega
      omega
    · left
      have c : (max 0 (θ-(m+1)/2-a-e+i)+1)/2 = 0 := by clear * - pos; omega
      rw [c] at sharp
      omega
  have sv : 0≤4*zd+2*v := by
    clear * - g0 hz pay
    by_cases small : g+zd≤1 <;> omega
  have gv : 2*g-2≤4*zd+2*v := by clear * - pay hz; omega
  by_contra! br
  have neg : 7*k-10*Z+2*a+6*d+y+25*i-3*b+4*zd+2*v<0 := by
    clear * - br rel ho;omega
  have pos : 0< Z := by clear * - neg hm kk ha dd hi hy bs sv; omega
  obtain ⟨h1,h2⟩ := p.second_companion pos
  have cc : π₀≤2*m+a+3*i ∨ π₀=4*m+4*i-e := by clear * - hp hm hh; omega
  rcases cc with aa|mm
  · have c4 : 4*Z ≤ 2*m+a+3*i+1-y := by clear * - tight aa; omega
    have mini : m+2*d+y≤1 := by clear * - neg sv kk c4 fee hi bs; omega
    clear * - neg c4 hm kd ha fee hy hi bs even boost sv fac dd hh kk pos mini
    by_cases ii : i=0 <;> by_cases yy : y=0 <;> by_cases aa : a=0 <;>
      first | omega | grind (liaSteps := 1200) -ring
  have hg0 : Z≤ m+i := by clear * - tight mm hi hy; omega
  have tl : -m-i ≤ T := by clear * - mm ft hi; omega
  have gr : Z+g≤ -T := by
    rcases le_max_iff.mp h1 with h|h
    · exfalso
      have cap : 2*a≤2*m+2*i+4*d+3*y-e := by clear * - mm hp fac;omega
      have mini : 3*m+3*e<7*y := by clear * - neg h hz rl cap kk sv bs;omega
      clear * - neg h hz rl hg0 hm kd ha fee hy hi bs even boost sv dd hh kk pos fac mini cap
      by_cases ii : i=0 <;> by_cases yy : y=0 <;> by_cases aa : a=0 <;>
        first | omega | grind (liaSteps := 1200) -ring
    · clear * - h; omega
  have hg : Z+g≤ m+i := by clear * - gr tl; omega
  by_cases heavy : θ-m < (m+1)/2
  · obtain ⟨pp,cut⟩ := hard heavy
    have m0 : 0< m := by clear * - hu heavy; omega
    let r := m-4*g
    let D := k+2*i-m
    let u := T+m+i
    have bt : b=1 → a=0 → 0< D := by
      intro h a0
      have h1 := boost h a0
      unfold D; clear * - h1; omega
    have cu : r≤ a-y-i ∨ 3*r≤4*d+2-2*e := by unfold r; clear * - cut; omega
    have du : 0≤ D ∧ 0≤ u := by unfold D u; clear * - kk tl; omega
    let s:=g%2
    have ev : (r+D)%2=0 := by unfold r D; clear * - even; omega
    have fl : (2*s+r+2*d+y+i-a+2*u)%4=0 := by
      unfold s r u; clear * - pp flat ho hθ; omega
    have adj : 2*g-2*s≤4*zd+2*v := by
      unfold s; clear * - pay hz; omega
    have force : 7*D-3*r+10*u+2*a+6*d+y+i-3*b-2*s<0 := by
      unfold r D u; clear * - neg gr adj;omega
    have sb : 0≤ s ∧ s≤1 := by unfold s; clear * - g;omega
    have pm : a+e-i< r+4*s → (a+e-i-r)%2=0 := by
      have sg : 4*s≤4*g := by unfold s;clear * - g0;omega
      intro lt
      have h := p.parity37 m0 (by unfold r at lt; clear * - sg lt; omega)
      unfold r; clear * - h; omega
    clear * - force hi ha hy cu fee dd sb ev fl pm bt bs du
    clear_value s r D u
    by_cases ii : i=0 <;> by_cases yy : y=0 <;> by_cases ss : s=0 <;>
      first | omega | grind (liaSteps := 1200) -ring
  · clear * - neg hg hm kd ha fee hy hi bs heavy sv hθ ho g0 kk boost even pos
    grind (liaSteps := 1600) -ring

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

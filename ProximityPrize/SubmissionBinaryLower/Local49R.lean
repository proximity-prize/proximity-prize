import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem row49R (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (bs : 0 ≤ b ∧ b ≤ i) (at_node : e=1 → y=(if 0 < g then 1 else 0))
    (rel : l ≤ 2*Z-o) (par : l%2=y) (z0 : 0 ≤ Z)
    (boost : b=1 → a=0 → m+1 ≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2 ≤ k)
    (hn : 0 ≤ H) (hc : H+i≤1) (ex : 0 ≤ Ex) (hex : H≤ Ex) (site : e=1 → i=0 → 0< a → 1 ≤ Ex)
    (tp : 0 ≤ T+k+3*i) (ro : -π₀-1+e ≤ 4*R)
    (one : b=1 → a=1 → k= -2 → 0≤ R)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q)
    (even : (k+2*a)%4=0) (flat : (R-T)%4=0) (go : (g-zd)%2=0)
    (pay : g-zd-(g-zd)%4≤ v) :
    0 ≤ 3*k-5*Z+2*a+4*d-2*(a%2)+13*i-2*b+7*zd+3*v := by
  subst G j
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have hl := p.companion
  have ha := p.leading
  have hh := p.middle
  have hy : 0≤ y ∧ y≤1 := by have := p.source; omega
  have hi : 0≤ i ∧ i≤ e ∧ e≤1 := by have := p.site; omega
  have ho := p.second_factor
  have hf := p.factor
  have hθ := p.wronskian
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
  have fac : a+h=4*d+3*y := by clear * - hf ho; omega
  have fee : a ≤ 4*d+3*y+i := by clear * - fac hh; omega
  have dd : -2*i ≤ 2*d := by clear * - fee ha hi hy; omega
  have kk : m-2*i ≤ k := by clear * - kd; omega
  have pl := p.polar_lower
  have rl : -m-2*i-2*a ≤ 4*R := by clear * - pl hu hm; omega
  have low : 0 ≤ k+2*i-m := by clear * - kk; omega
  have hz := p.denominator
  have apr : a%2≤ a := by clear * - ha; omega
  have cheap : -i≤ o := by clear * - fee hy ho hi ha; omega

  have sv : 0≤7*zd+3*v := by
    clear * - g0 hz go pay
    by_cases small : g+zd≤1 <;> omega
  have gv : 3*g-6≤7*zd+3*v := by clear * - go pay hz; omega
  have node : e=1 → (y=0 ∧ g=0) ∨ (y=1 ∧ 0< g) := by
    intro he
    have := at_node he
    clear * - this g0
    split at this <;> omega
  by_contra! br
  have pos : 0< Z := by clear * - br hm kk ha dd hi bs apr sv; omega
  have hp := p.quartic
  have ft := p.fourth
  obtain ⟨h1,h2⟩ := p.second_companion pos
  have h4 : 4*Z ≤ π₀+1-y := by clear * - h2 ft hz hy; omega
  have cc : π₀≤2*m+a+3*i ∨ π₀=4*m+4*i-e := by clear * - hp hm hh; omega
  rcases cc with aa|mm
  · have c4 : 4*Z ≤ 2*m+a+3*i+1-y := by clear * - h4 aa; omega
    have mini : 2*m+3*a+16*d+13*i-8*b+5*y < 5+8*(a%2) := by
      clear * - br sv kk c4; omega
    clear * - mini br c4 hm kd ha fee hy hi bs apr even boost sv tiny fac dd hh kk z0
    have guard : i=1 → y=0 → a>0 → False := by
      intro ii yy aa
      have nd : 0≤ d := by clear * - ii yy aa fee; omega
      have am : a=1 ∧ m≤2 := by
        clear * - nd ii yy aa mini bs hm
        have : a%2≤1 := by omega
        omega
      have kb : k= -2 ∨ 2≤ k := by clear * - even am kk hm ii; omega
      clear * - br c4 ii yy am kb nd sv bs kk
      omega
    clear * - guard br c4 hm kd ha fee hy hi bs apr even boost sv tiny fac dd hh kk z0
    by_cases ii : i=0 <;> by_cases yy : y=0 <;> by_cases aa : a=0 <;> first | exact guard (by omega) (by omega) (by omega) | omega | grind (liaSteps := 1500) -ring
  have hg0 : Z≤ m+i := by clear * - h4 mm hi hy; omega
  have tl : -m-i ≤ T := by clear * - mm ft hi; omega
  have gr : Z+g≤ -T := by
    rcases le_max_iff.mp h1 with h|h
    · exfalso
      clear * - br h hz rl hg0 hm kd ha fee hy hi bs apr even boost sv dd hh kk z0 fac
      by_cases ii : i=0 <;> by_cases yy : y=0 <;> by_cases aa : a=0 <;> first | omega | (by_cases one : a=1 <;> by_cases mm : m=0 <;> omega) | grind (liaSteps := 2000) -ring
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
    have du : 0≤ D ∧ 0≤ u := by unfold D u; clear * - low tl; omega
    have ev : (r+D-2*i+2*a)%4=0 := by unfold r D; clear * - even; omega
    have fl : (6*(g%4)+r+2*d+y+i-a-2*u)%8=0 := by
      unfold r u; clear * - pp flat ho hθ; omega
    have pm : a+e-i< r+4*(g%4) → (a+e-i-r)%2=0 := by
      have sg : 4*(g%4)≤4*g := by clear * - g0; omega
      intro lt
      have h := p.parity37 m0 (by unfold r at lt; clear * - sg lt; omega)
      unfold r; clear * - h; omega
    have nn : 3*D-2*r+5*u+2*a+4*d-2*(a%2)+2*i-2*b+7*zd+3*v-3*g<0 := by
      unfold r D u; clear * - br gr; omega
    have cap : d≤4 ∧ a≤7 ∧ u≤1 ∧ D≤1 ∧ -4≤ r ∧ r≤6 := by
      clear * - ha fee hi hy bs du cu nn dd apr gv bt
      by_cases it : i=0 <;> by_cases yt : y=0 <;> by_cases aa : a=0 <;> first | omega | (by_cases one : a=1 <;> by_cases mm : m=0 <;> omega) | grind (liaSteps := 2000) -ring
    let s:=g%4
    have sb : 0≤ s ∧ s≤3 := by unfold s; clear * - g; omega
    have adj : 7*(s%2)-3*s≤7*zd+3*v-3*g := by
      unfold s; clear * - pay hz go; omega
    have force : 3*D-2*r+5*u+2*a+4*d-2*(a%2)+2*i-2*b+7*(s%2)-3*s<0 := by
      clear * - nn adj;omega
    have fl' : (6*s+r+2*d+y+i-a-2*u)%8=0 := fl
    have pm' : a+e-i< r+4*s → (a+e-i-r)%2=0:=pm
    have d4 : d≤4:=cap.1
    have d0 : -1≤ d:=by clear * - hi dd; omega
    clear * - d0 d4 force hi ha hy cu fee dd sb ev fl' pm' bt bs du cap
    clear_value s r D u
    obtain ⟨s0,s3⟩:=sb
    by_cases ii : i=0 <;> by_cases yy : y=0 <;>
      first | grind (liaSteps := 1200) -ring | interval_cases d <;> first | grind (liaSteps := 1000) -ring | interval_cases s <;> omega
  · clear * - br hg hm kd ha fee hy hi bs apr heavy sv hθ ho g0 kk
    grind (liaSteps := 1600) -ring
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

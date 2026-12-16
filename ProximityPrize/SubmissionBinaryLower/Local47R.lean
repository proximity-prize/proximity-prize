import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e


section
variable {r s D u : ℤ}

theorem heavy47R (ha : 0 ≤ a) (fee : a ≤ 4*d+3*y+i) (hi : 0 ≤ i ∧ i ≤ e ∧ e ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) (bs : 0 ≤ b ∧ b ≤ i) (boost : b=1 → a=0 → 0< D)
    (cut : r ≤ a-y-i ∨ 3*r ≤ 4*d+2-2*e)
    (se : 0 ≤ s ∧ s ≤ 3) (du : 0 ≤ D ∧ 0 ≤ u) (even : (r+D-2*i+2*a)%4=0)
    (flat : (6*s+r+2*d+y+i-a-2*u)%8=0)
    (pm : a+e-i< r+4*s → (a+e-i-r)%2=0)
    (node : e=1 → y=0 → s=0 ∧ 0< r)
    (first : s=1 → 10*D-4*r+14*u+3*a+6*d-a%2-2*b < -2)
    (left : 10*D-4*r+14*u+3*a+6*d-a%2-2*b < 2*s)
    (right : 10*D-4*r+14*u+3*a+6*d-a%2-2*b < 2*(4-s)) :
    False := by
  have top : 10*D-4*r+14*u+3*a+6*d-a%2-2*b < 4 := by
    clear * - left right; omega
  have blo : -i ≤ d := by clear * - ha fee hy hi; omega
  have apr : a%2≤ a := by clear * - ha; omega
  have snd : y=0 → (i=0 ∨ (s=0 ∧ 0< r)) := by
    intro yy
    by_cases h : e=1
    · exact Or.inr (node h yy)
    · left; clear * - h hi; omega
  have ss : s=0 ∨ s=1 ∨ s=2 ∨ s=3 := by clear * - se; omega
  clear node
  rcases cut with h|h
  · have cap : d≤2 ∧ a≤12 ∧ u=0 ∧ D=0 ∧ -3≤ r ∧ r≤12 := by
      clear * - ha fee hi hy bs du h top blo apr
      by_cases it : i=0 <;> by_cases yt : y=0 <;> by_cases aa : a=0 <;> omega
    have de : d= -1 ∨ d=0 ∨ d=1 ∨ d=2 := by clear * - cap blo hi; omega
    clear pm
    rcases ss with ns|ns|ns|ns <;> by_cases yi : y=0 <;> by_cases ii : i=0 <;>
      rcases de with de|de|de|de <;> grind (liaSteps := 980) -ring
  · have cap : d≤12 ∧ a≤1 ∧ u=0 ∧ D=0 ∧ -3≤ r ∧ r≤18 := by
      clear * - ha fee hi hy bs du h top blo apr
      by_cases it : i=0 <;> by_cases yt : y=0 <;> by_cases aa : a=0 <;> omega
    have exc : e=0 → a=1 → r=2 → False := by
      intro ee aa rr
      have q := pm (by clear * - ee aa rr hi se; omega)
      clear * - q ee aa rr hi; omega
    have de : d= -1 ∨ d=0 ∨ d=1 ∨ d=2 ∨ 3≤ d := by clear * - blo hi; omega
    clear pm
    rcases ss with ns|ns|ns|ns <;> by_cases yi : y=0 <;> by_cases ii : i=0 <;>
      by_cases aa : a=0 <;> first | grind (liaSteps := 1450) -ring | omega
end

theorem row47R (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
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
    0 ≤ 10*k-2*l-10*Z+3*a+6*d-2*o-a%2+34*i-2*b+4*zd+2*v+H := by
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
  have hr : 0 ≤ v+2*zd ∧ g-2 ≤ v+2*zd ∧ g-g%4 ≤ v+2*zd ∧ g+g%4-4 ≤ v+2*zd := by
    clear * - g0 go pay hz
    by_cases q : g%4=3 <;> omega
  have apr : a%2≤ a := by clear * - ha; omega
  have cheap : -i≤ o := by clear * - fee hy ho hi ha; omega
  by_contra! bad
  have br : 10*k-14*Z+3*a+6*d-a%2+34*i-2*b < 0 := by
    clear * - bad hn hr rel; omega
  have pos : 0< Z := by
    clear * - br hm kk ha dd hi bs apr even boost fee hy
    by_cases ii : i=0 <;> by_cases aa : a=0 <;> omega
  have hp := p.quartic
  have ft := p.fourth
  obtain ⟨h1,h2⟩ := p.second_companion pos
  have h4 : 4*Z ≤ π₀+1-y := by clear * - h2 ft hz hy; omega
  have cc : π₀≤2*m+a+3*i ∨ π₀=4*m+4*i-e := by clear * - hp hm hh; omega
  have parity := p.parity37
  rcases cc with aa|mm
  · have c4 : 4*Z ≤ 2*m+a+3*i+1-y := by clear * - h4 aa; omega
    clear * - c4 br ha fee hy hi hm kd bs dd low pos even boost
    by_cases ii : i=0 <;> by_cases yy : y=0 <;> by_cases aa : a=0 <;>
      by_cases a1 : a=1 <;> first | grind (liaSteps := 1700) -ring | omega
  · have hg0 : Z≤ m+i := by clear * - h4 mm hi hy; omega
    have right : Z+g≤ -T := by
      rcases le_max_iff.mp h1 with h|h
      · exfalso
        have sl : Z≤ -R := by clear * - h hz; omega
        have cap : m≤10 ∧ k+2*i≤12 ∧ o≤10 ∧ a≤20 := by
          clear * - br sl rl low hm hi bs cheap ha fee ho hy apr hg0; omega
        clear * - cap br sl hg0 rl kd hm hi bs cheap ha fee ho hy apr even one boost pos
        by_cases ii : i=0 <;> by_cases yy : y=0 <;> by_cases aa : a=0 <;>
          grind (liaSteps := 2600) -ring
      · clear * - h; omega
    have tl : -m-i ≤ T := by clear * - mm ft hi; omega
    have hg : Z+g≤ m+i := by clear * - right tl; omega
    by_cases heavy : θ-m < (m+1)/2
    · obtain ⟨pp,cut⟩ := hard heavy
      have m0 : 0< m := by clear * - hu heavy; omega
      let r := m-4*g
      let s := g%4
      let D := k+2*i-m
      let u := T+m+i
      have bt : b=1 → a=0 → 0< D := by
        intro h q
        have h1 := boost h q
        unfold D; clear * - h1; omega
      have cu : r≤ a-y-i ∨ 3*r≤4*d+2-2*e := by unfold r; clear * - cut; omega
      have se : 0≤ s ∧ s≤3 := by unfold s; clear * - g; omega
      have du : 0≤ D ∧ 0≤ u := by unfold D u; clear * - low tl; omega
      have ev : (r+D-2*i+2*a)%4=0 := by unfold r D; clear * - even; omega
      have fl : (6*s+r+2*d+y+i-a-2*u)%8=0 := by
        unfold s r u; clear * - pp flat ho hθ; omega
      have pm : a+e-i< r+4*s → (a+e-i-r)%2=0 := by
        have sg : 4*s≤4*g := by unfold s; clear * - g0; omega
        intro lt
        have h := parity m0 (by unfold r at lt; clear * - sg lt; omega)
        unfold r; clear * - h; omega
      have nd : e=1 → y=0 → s=0 ∧ 0< r := by
        intro ee yy
        have z : g=0 := by have := at_node ee; clear * - this yy g0; split at this <;> omega
        unfold r s; clear * - z m0; omega
      have hfirst : s=1 → g+1 ≤ v+2*zd := by
        unfold s
        clear * - g0 go pay hz
        intro hs
        by_cases zz : zd≤1 <;> omega
      apply heavy47R ha fee hi hy bs bt cu se du ev fl pm nd
      · intro hs
        have hs1 := hfirst hs
        unfold r D u; clear * - bad hn rel hs1 right; omega
      · unfold r s D u; clear * - bad hn rel hr right; omega
      · unfold r s D u; clear * - bad hn rel hr right; omega
    · have r0 : (m+1)/2-i≤ a+2*R := by clear * - pl heavy; omega
      have cap : m≤16 ∧ k+2*i≤18 ∧ a≤8 ∧ g≤6 := by
        clear * - hg low hm bs hi ha hy ho hθ heavy r0 br g0 pos
        by_cases it : i=0 <;> by_cases aa : a=0 <;> omega
      have yi : i=1 → y=1 → 0< g := by
        intro ii yt
        have := at_node (by clear * - hi ii; omega)
        clear * - this yt
        split at this <;> omega
      clear * - yi cap hg right tl hm bs hi ha hy ho hθ heavy r0 br g0 pos flat even one boost fee kd rl
      by_cases it : i=0 <;> by_cases yt : y=0 <;> by_cases aa : a=0 <;>
        grind (liaSteps := 11000) -ring

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

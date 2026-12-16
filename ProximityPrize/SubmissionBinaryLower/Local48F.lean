import ProximityPrize.SubmissionBinaryLower.Local48FCap
import ProximityPrize.SubmissionBinaryLower.Local48FHeavy
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e


theorem row48F (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (bs : 0 ≤ b ∧ b ≤ i) (at_node : e=1 → y=(if 0 < g then 1 else 0))
    (rel : l ≤ 2*Z-o) (par : l%2=y) (z0 : 0 ≤ Z)
    (boost : b=1 → (a=0 ∨ 0< m) → m+1 ≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2 ≤ k)
    (hn : 0 ≤ H) (hc : H+i≤1) (ex : 0 ≤ Ex) (hex : H≤ Ex) (site : e=1 → i=0 → 0< a → 1 ≤ Ex)
    (tp : 0 ≤ T+k+3*i) (ro : -π₀-1+e ≤ 4*R)
    (one : b=1 → a=1 → k= -2 → 0≤ R)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q)
    (even : (k+2*a)%4=0) (flat : (R-T)%4=0) (go : (g-zd)%4=0)
    (angle : (k+4*H-2*a-4*R)%8=0) (tilt : (o+2*g-l-2*a-4*R)%8=0)
    (pole : 0< Z → l=2*Z-o) :
    0 ≤ 12*k-l-13*Z+5*a+7*d-3*o-2*(a%2)+39*i-12*b+zd+3*R+H := by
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

  by_contra! bad
  have br : 12*k-15*Z+5*a+3*d-2*y-2*(a%2)+39*i-12*b+zd+3*R+H < 0 := by
    clear * - bad rel ho; omega
  have gv : g%4≤ zd := by clear * - go hz; omega
  have yi : e=1 → (y=0 ∧ g=0) ∨ (y=1 ∧ 0< g) := by
    intro he
    have := at_node he
    clear * - this g0
    split at this <;> omega
  have pos : 0< Z := by
    by_contra! h
    have low0 : m=0 ∧ k=0 ∧ i=0 ∧ a=0 ∧ y=1 ∧ d=0 ∧ R=0 ∧ Z=0 ∧ zd≤1 := by
      clear * - br hm kk ha dd hi bs apr even boost fee hy rl hz hn one kd h
      grind (liaSteps := 1200) -ring
    clear * - low0 rel bad ho go tilt bs hz hn
    omega
  have hp := p.quartic
  have ft := p.fourth
  obtain ⟨h1,h2⟩ := p.second_companion pos
  have h4 : 4*Z ≤ π₀+1-y := by clear * - h2 ft hz hy; omega
  have cc : π₀≤2*m+a+3*i ∨ π₀=4*m+4*i-e := by clear * - hp hm hh; omega
  have root0 (mm : m=0) : -a-3*i-1+e ≤ 4*R := by
    clear * - ro hp mm hi hh ha; omega
  have parity := p.parity37
  have eq := pole pos

  have right : Z+g≤ -T := by
    rcases le_max_iff.mp h1 with h|h
    · exfalso
      have rate : 4*Z≤2*m+a+3*i+1-y ∨ Z≤ m+i := by clear * - cc h4 hi hy; omega
      exact near48F hm hi ha hy fee bs hz hn hc even kd root0 rl one boost br angle tilt go ho eq h pos rate
    · clear * - h; omega
  have small : m=0 → -i≤ T → False := by
    intro m0 tl
    have hot : i=1 ∧ e=1 ∧ Z=1 ∧ g=0 ∧ y=0 ∧ T= -1 := by
      clear * - right m0 tl hi g0 yi pos; by_cases eq : i=1 <;> omega
    clear * - hot br low bs ha fee one even flat boost rl hn hz m0
    grind (liaSteps := 1100) -ring
  rcases cc with aa|mm
  · have c4 : 4*Z ≤ 2*m+a+3*i+1-y := by clear * - h4 aa; omega
    have full : 4*m+4*i-e ≤ 2*m+a+3*i := by clear * - aa hp; omega
    have cap : m=0 ∧ k= -2 ∧ i=1 := by
      have weak : 48*(k+2*i-m-b)+15*m+9*i-a+12*d+7*y-15-8*(a%2)+4*zd+4*H<0 := by
        clear * - br c4 rl; omega
      have m0 : m=0 := by
        by_contra mn
        have db : b≤ k+2*i-m := by clear * - boost mn hm hi bs low; grind -ring
        clear * - weak db mn hm hi bs fee full kd hy hz hn ha
        grind (liaSteps := 700) -ring
      have lowr := root0 m0
      have w : 48*k+2*a+12*d+7*y-18+3*e+102*i-48*b-8*(a%2)<0 := by
        clear * - lowr c4 br m0 hz hn; omega
      have kc : k≤0 := by clear * - w hi bs fee hy ha; omega
      have ke : k=0 ∨ k= -2 ∧ i=1 := by clear * - kc hi even kd m0; omega
      rcases ke with ke|ke
      · have ae : a%2=0 := by clear * - ke even; omega
        have i0 : i=0 := by clear * - ke ae w hi bs fee hy ha; omega
        have ad : 4≤ a ∧ 1≤ d := by clear * - i0 m0 ae pos c4 fee hy; omega
        clear * - i0 ad w ke ae hi bs hy; omega
      · exact ⟨m0,ke⟩
    exact small cap.1 (by clear * - tp cap; omega)
  · have hg0 : Z≤ m+i := by clear * - h4 mm hi hy; omega
    have tl : -m-i ≤ T := by clear * - mm ft hi; omega
    have hg : Z+g≤ m+i := by clear * - right tl; omega
    by_cases heavy : θ-m < (m+1)/2
    · obtain ⟨pp,cut⟩ := hard heavy
      have m0 : 0< m := by clear * - hu heavy; omega
      let r := m-4*g
      let s := g%4
      let D := k+2*i-m
      let u := T+m+i
      have bt : b=1 → 0< D := by
        intro h
        have h1 := boost h (.inr m0)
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
      have an : (3*r+D+4*H-4*d-2*y)%8=0 := by
        unfold r D; clear * - pp angle hθ ho; omega
      apply heavy48F ha fee hi hy bs bt cu se du ev fl pm nd ⟨hn,hc⟩ an
      unfold r s D u; clear * - br gv right pp ho hθ; omega
    · have r0 : (m+1)/2-i≤ a+2*R := by clear * - pl heavy; omega


      have m0 : 0< m := by
        by_contra! z
        exact small (by clear * - z hm; omega) (by clear * - z tl; omega)
      have np : b≤ k+2*i-m := by clear * - boost hi bs m0 low; by_cases bb : b=1 <;> omega
      have nn : 24*g+7*a-7*y-4*(a%2)-3*i-24*b+2*zd+24*(k+2*i-m)+2*H<0 := by
        clear * - hg hθ ho heavy r0 br; omega
      have cap : g=0 ∧ a≤1 ∧ k+2*i-m=b ∧ Z=m+i ∧ T= -m-i := by
        clear * - nn hg right tl hm hi ha hy ho hθ heavy r0 br g0 pos np hn hz
        omega
      have par : (y+m+i-a)%2=0 := by
        clear * - cap ho flat tilt eq; omega
      have forced : y=1 ∧ a=1 ∧ e=0 ∧ i=0 ∧ b=0 ∧ m%2=0 := by
        have pm := parity m0
        clear * - nn cap hi hy ha bs even par yi hz hn m0 pm
        grind (liaSteps := 700) -ring
      have contr := parity m0 (by clear * - forced m0; omega)
      clear * - forced contr; omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

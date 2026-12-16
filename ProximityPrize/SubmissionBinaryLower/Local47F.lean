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

theorem heavy47F (ha : 0 ≤ a) (fee : a ≤ 4*d+3*y+i) (hi : 0 ≤ i ∧ i ≤ e ∧ e ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) (bs : 0 ≤ b ∧ b ≤ i) (boost : b=1 → a=0 → 0< D)
    (cut : r ≤ a-y-i ∨ 3*r ≤ 4*d+2-2*e)
    (se : 0 ≤ s ∧ s ≤ 3) (du : 0 ≤ D ∧ 0 ≤ u) (even : (r+D-2*i+2*a)%4=0)
    (flat : (6*s+r+2*d+y+i-a-2*u)%8=0)
    (pm : a+e-i< r+4*s → (a+e-i-r)%2=0)
    (node : e=1 → y=0 → s=0 ∧ 0< r)
    (hH : 0 ≤ H ∧ H+i≤1) (angle : (3*r+D+4*H-4*d-2*y)%8=0)
    (loss : 16*D-6*r+20*u+5*a+8*d-2*(a%2)-3*i-16*b+3*s < 0) :
    False := by
  have blo : -i ≤ d := by clear * - ha fee hy hi; omega
  have apr : a%2≤ a := by clear * - ha; omega
  have ss : s=0 ∨ s=1 ∨ s=2 ∨ s=3 := by clear * - se; omega
  rcases cut with h|h
  · have cap : d≤5 ∧ a≤24 ∧ u=0 ∧ D=0 ∧ -5≤ r ∧ r≤24 := by
      clear * - ha fee hi hy bs du h loss blo apr se
      by_cases it : i=0 <;> by_cases yt : y=0 <;> by_cases aa : a=0 <;> omega
    have ii : i=1 ∧ e=1 ∧ b=1 ∧ H=0 ∧ 0< a := by
      have nn : 5*a+8*d+3*s-6*r < 2+3*i+16*b := by clear * - du loss; omega
      have nn0 : a=0 → 8*d+3*s-6*r < 3*i+16*b := by intro aa; clear * - du loss aa; omega
      clear * - ha fee hi hy bs du h nn nn0 blo apr se hH boost cap
      by_cases it : i=0 <;> by_cases yt : y=0 <;> by_cases aa : a=0 <;> by_cases bt : b=0 <;> omega
    obtain ⟨idt,edt,bd,ht,pa⟩ := ii
    have nd := node edt
    have zp := cap.2.2.1
    have dp := cap.2.2.2.1
    subst i e b H u D
    have d1 := cap.1
    clear * - d1 nd h loss even angle flat fee pa se hy blo ss
    interval_cases d <;> by_cases yy : y=0 <;>
      first | grind (liaSteps := 1100) -ring | rcases ss with ns|ns|ns|ns <;> omega
  · have cap : a≤4 ∧ D≤1 ∧ u=0 ∧ -2≤4*d-3*r ∧ 4*d-3*r≤9 := by
      clear * - ha hi hy bs du h loss apr se; omega
    have par : (a+e-i-r)%2=0 ∨ r+4*s≤ a+e-i := by
      by_cases lt : a+e-i< r+4*s
      · exact Or.inl (pm lt)
      · exact Or.inr (le_of_not_gt lt)
    have a1 := cap.1
    clear pm
    by_cases ii : i=0 <;> by_cases yy : y=0 <;> interval_cases a <;>
      first | grind (liaSteps := 1550) -ring | rcases ss with ns|ns|ns|ns <;> grind (liaSteps := 2600) -ring
end

theorem row47F (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (bs : 0 ≤ b ∧ b ≤ i) (at_node : e=1 → y=(if 0 < g then 1 else 0))
    (rel : l ≤ 2*Z-o) (par : l%2=y) (z0 : 0 ≤ Z)
    (boost : b=1 → a=0 → m+1 ≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2 ≤ k)
    (hn : 0 ≤ H) (hc : H+i≤1) (ex : 0 ≤ Ex) (hex : H≤ Ex) (site : e=1 → i=0 → 0< a → 1 ≤ Ex)
    (tp : 0 ≤ T+k+3*i) (ro : -π₀-1+e ≤ 4*R)
    (one : b=1 → a=1 → k= -2 → 0≤ R)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q)
    (even : (k+2*a)%4=0) (flat : (R-T)%4=0) (go : (g-zd)%4=0)
    (angle : (k+4*H-2*a-4*R)%8=0) (tilt : (o+2*g-l-2*a-4*R)%8=0)
    (pole : 0< Z → l=2*Z-o) :
    0 ≤ 16*k-10*l+7*a+8*d-12*o-2*(a%2)+51*i-16*b+3*zd+4*R := by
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
  have br : 16*k-20*Z+7*a+4*d-2*y-2*(a%2)+51*i-16*b+3*zd+4*R < 0 := by
    clear * - bad rel ho; omega
  have gv : g%4≤ zd := by clear * - go hz; omega
  have yi : e=1 → (y=0 ∧ g=0) ∨ (y=1 ∧ 0< g) := by
    intro he
    have := at_node he
    clear * - this g0
    split at this <;> omega
  have pos : 0< Z := by
    by_contra! zz
    have cap : m≤1 ∧ k+2*i≤1 ∧ a≤3 ∧ d≤1 ∧ zd≤2 := by
      clear * - br hm kk ha dd hi bs apr even boost fee hy rl hz zz
      by_cases ii : i=0 <;> by_cases aa : a=0 <;> by_cases yy : y=0 <;> omega
    clear * - cap zz z0 bad ho hm kd ha fee hy hi bs even angle tilt rel go hz hn hc boost one rl apr yi
    by_cases ii : i=0 <;> by_cases aa : a=0 <;> by_cases yy : y=0 <;>
      grind (liaSteps := 2400) -ring
  have hp := p.quartic
  have ft := p.fourth
  obtain ⟨h1,h2⟩ := p.second_companion pos
  have h4 : 4*Z ≤ π₀+1-y := by clear * - h2 ft hz hy; omega
  have cc : π₀≤2*m+a+3*i ∨ π₀=4*m+4*i-e := by clear * - hp hm hh; omega
  have root0 (mm : m=0) : -a-3*i-1+e ≤ 4*R := by
    clear * - ro hp mm hi hh ha; omega
  have parity := p.parity37
  rcases cc with aa|mm
  · have c4 : 4*Z ≤ 2*m+a+3*i+1-y := by clear * - h4 aa; omega
    have cap : m≤6 ∧ k+2*i≤7 ∧ a≤28 ∧ d≤6 ∧ zd≤10 := by
      clear * - br c4 hm kk ha dd hi bs apr fee hy rl hz; omega
    have eq := pole pos
    have strong : 5*m+4*d+3*y-2*(a%2)+2*i-16*b-5+3*zd+16*(k+2*i-m)<0 := by
      clear * - c4 br rl; omega
    have capk : k+2*i≤5 := by clear * - strong low hi hy dd hz bs; omega
    have tl : -2*m-a-3*i-1≤4*T := by clear * - aa ft; omega
    have kd0 : -2 ≤ k := by clear * - low hi hm; omega
    have kd1 : k ≤ 2 := by clear * - capk even strong hi low hz bs dd hy hm; omega
    rcases le_max_iff.mp h1 with h|h
    · clear * - root0 ho eq go tilt h strong cap pos br c4 hm kd ha fee hy hi bs even angle hz hn hc boost one rl kd0 kd1
      interval_cases k <;> by_cases ii : i=0 <;> by_cases yy : y=0 <;>
        first | grind (liaSteps := 1400) -ring | by_cases d0 : d≤1 <;> by_cases a1 : a≤5 <;> grind (liaSteps := 3000) -ring
    · clear * - root0 ho eq go tilt h strong cap pos br c4 hm kd ha fee hy hi bs even angle hz hn hc boost one rl kd0 kd1 g0 yi flat tl gv
      interval_cases k <;> by_cases ii : i=0 <;> by_cases yy : y=0 <;>
        first | grind (liaSteps := 1400) -ring | by_cases d0 : d≤1 <;> by_cases a1 : a≤5 <;> grind (liaSteps := 3000) -ring
  · have hg0 : Z≤ m+i := by clear * - h4 mm hi hy; omega
    have right : Z+g≤ -T := by
      rcases le_max_iff.mp h1 with h|h
      · exfalso
        have cap : m≤16 ∧ k+2*i≤18 ∧ a≤24 ∧ d≤10 ∧ zd≤5 := by
          clear * - br h rl low hm hi bs dd ha fee hy apr hg0 hz; omega
        have eq := pole pos
        clear * - root0 cap br h hg0 rl kd hm hi bs ha fee ho hy apr even one boost pos angle tilt go yi gv hn hc eq hz
        by_cases ii : i=0 <;> by_cases yy : y=0 <;> by_cases aa : a=0 <;>
          first | grind (liaSteps := 1700) -ring | by_cases a1 : a=1 <;> by_cases m0 : m=0 <;> grind (liaSteps := 4300) -ring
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
      have an : (3*r+D+4*H-4*d-2*y)%8=0 := by
        unfold r D; clear * - pp angle hθ ho; omega
      apply heavy47F ha fee hi hy bs bt cu se du ev fl pm nd ⟨hn,hc⟩ an
      unfold r s D u; clear * - br gv right pp ho hθ; omega
    · have r0 : (m+1)/2-i≤ a+2*R := by clear * - pl heavy; omega
      have cap : a≤8 ∧ g≤2 ∧ k+2*i≤ m+2 ∧ T+m+i≤2 ∧ zd≤10 := by
        clear * - hg low hm bs hi ha hy ho hθ heavy r0 br g0 pos hz tl right; omega
      have eq := pole pos
      have nn : 16*g+5*a-4*y-2*(a%2)-3*i-16*b+3*zd+16*(k+2*i-m)<0 := by
        clear * - hg hθ ho heavy r0 br; omega
      have yy : i=1 → y=0 := by
        intro ii
        have ey := yi (by clear * - ii hi; omega)
        by_contra! yt
        have ee : e=1 := by clear * - hi ii; omega
        have q : g=1 ∧ a=1 ∧ b=1 ∧ k+2*i=m := by
          clear * - nn ii ey yt low hz gv ha boost bs
          by_cases gg : g=1 <;> by_cases aa : a=0 <;> omega
        have mm0 : m=0 := by
          by_contra! mm0
          have pm := parity (by clear * - hm mm0; omega)
          clear * - pm ee ii q mm0 hm even kd; omega
        clear * - q mm0 boost one ii hg pos; omega
      clear * - yy nn cap hg right tl hm bs hi ha hy ho hθ heavy r0 br g0 pos flat even one boost fee kd rl angle tilt hn hc hz yi eq parity gv
      by_cases it : i=0 <;> by_cases yt : y=0 <;> by_cases aa : a=0 <;>
        grind (liaSteps := 4500) -ring

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

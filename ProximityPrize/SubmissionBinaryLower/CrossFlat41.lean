import ProximityPrize.SubmissionBinaryLower.CrossHeavy41
import ProximityPrize.SubmissionBinaryLower.NativeCompanionEvenScalar6432
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem flat41 (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (bs : 0 ≤ b ∧ b ≤ i)
    (even : (k+2*a)%4=0) (tp : 0 ≤ T+k+3*i)
    (rel : l ≤ 2*Z-o) (par : l%2=y) (z0 : 0 ≤ Z)
    (boost : b=1 → a=0 → m+1 ≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2 ≤ k)
    (node : e=1 → y=(if 0<g then 1 else 0))
    (one : b=1 → a=1 → k= -2 → 0≤R) (flat : (R-T)%4=0)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q)
    (ro : -π₀-1+e ≤ 4*R)
    (H Ex : ℤ) (ex : 0≤Ex) (hx : (k+4*H-2*a-4*R)%8=0)
    (hc : 0≤H ∧ H≤Ex ∧ H+i≤1) (site : e=1 → i=0 → 0<a → 1≤Ex) :
    0≤28*k-37*Z+7*a+12*d-3*(a%2)+90*i-4*b+R+2*Ex := by
  subst G j
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have hl := p.companion
  have ha := p.leading
  have hh := p.middle
  have hy : 0≤y ∧ y≤1 := by have := p.source; omega
  have hi : 0≤i ∧ i≤e ∧ e≤1 := by have := p.site; omega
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
  by_contra! bad
  have pos : 0<Z := by clear * - bad rl low hm ha bs hi dd ex; omega
  have hp := p.quartic
  have ft := p.fourth
  obtain ⟨h1,h2⟩ := p.second_companion pos
  have h4 : 4*Z ≤ π₀+1-y := by clear * - h2 ft hz hy; omega
  have cc : π₀=a+3*i ∨ π₀=4*m+4*i-e ∨ π₀=2*m+a+2*i-h := by clear * - hp; omega
  have parity := p.parity37
  have reg : i=1 → k= -2 → a=1 → b=1 → R≥0 := by
    intro ii ki ai bi
    exact one bi ai ki
  rcases cc with aa|mm|bb
  · have lim : m=0 ∧ k= -2*i := by
      clear * - bad h4 aa hm low fee hi ha bs hy rl ex; omega
    have evenA : a%2=i := by clear * - hi even lim; omega
    have cap : 4*Z≤a+3*i ∧ 4*R≥-a-3*i := by clear * - evenA hi h4 hy ro aa; omega
    have ycap : 4*d≥a-3-i := by clear * - fee hy; omega
    have eq : 4*Z=a+3*i := by
      clear * - bad lim ycap evenA hi cap ha ex bs; omega
    have corner : i=1 := by
      clear * - bad lim ycap evenA hi cap ha ex bs eq pos; omega
    have low : R= -Z ∨ Z=1 := by clear * - h1 hz tp g0 lim eq corner cap pos; omega
    have h0 : H=0 := by clear * - hc corner; omega
    clear * - low corner eq cap hx h0 lim evenA ycap bs ex bad reg pos hi flat h1 hz tp g0
    rcases low with low|low <;> by_cases bi : b=1 <;> omega
  · have tl : -m-i ≤ T := by clear * - mm ft hi; omega
    have zm : Z ≤ m+i := by clear * - mm h4 hi hy; omega
    have right : Z+g+T ≤ 0 := by
      rcases le_max_iff.mp h1 with left|right
      · have less : Z≤ -R := by clear * - left hz; omega
        have small : k+2*i=m ∧ (m=0 ∨ m=2) := by
          clear * - bad less low zm hi hm fee hy rl bs ex even; omega
        have cap : a≤8 ∧ d≤2 := by
          clear * - bad small zm hi hm fee ha hy rl bs ex; omega
        clear * - bad small cap hi hc hx less low zm fee hy rl bs ex even pos reg ha
        rcases small with ⟨eq,hm|hm⟩ <;> by_cases ii : i=0 <;> grind (liaSteps := 1200) -ring
      · clear * - right; omega
    have hg : Z+g≤m+i := by clear * - right tl; omega
    by_cases heavy : θ-m < (m+1)/2
    · obtain ⟨pp,cut⟩ := hard heavy
      have forced : k+2*i=m ∧ Z+g=m+i ∧ T= -m-i := by
        clear * - bad low hg tl right fee hi ha hy dd bs pp cut ho hθ ex
        rcases cut with eq|eq <;> omega
      have m0 : 0<m := by clear * - hu heavy; omega
      have eq : m%2=0 := by clear * - forced even; omega
      let r := m-4*g
      let s := g%4
      have bt : b=1 → a≠0 := by clear * - forced boost; omega
      have cu : r≤a-y-i ∨ 3*r≤4*d+2-2*e := by unfold r; clear * - cut; omega
      have se : 0≤s ∧ s≤3 := by unfold s; clear * - g; omega
      have ev : (r-2*i+2*a)%4=0 := by unfold r; clear * - forced even; omega
      have fl : (6*s+r+2*d+y+i-a)%8=0 := by
        unfold s r; clear * - pp flat forced ho hθ; omega
      have pm : a+e-i<2 ∨ a+e-i<r+4*s → (a+e-i)%2=0 := by
        have sg : 4*s≤4*g := by unfold s; clear * - g0; omega
        unfold r; clear * - m0 parity eq sg; omega
      have nd : e=1 → y=0 → s=0 ∧ 0<r := by
        intro ee yy
        have z : g=0 := by have := node ee; clear * - this yy g0; split at this <;> omega
        unfold r s; clear * - z m0; omega
      apply flat_heavy41 ha fee hi hy bs bt cu se ev fl pm nd hc site
      · unfold r s; clear * - hx forced flat; omega
      · unfold r; clear * - bad forced pp ho hθ; omega
    · have r0 : (m+1)/2-i≤a+2*R := by clear * - pl heavy; omega
      clear * - bad low hg right tl fee hi ha hy dd bs ho hθ hm heavy r0 even g0 flat boost node pos kd ex hx hc site reg
      have lim : g=0 ∧ k+2*i=m ∧ a≤2 := by
        clear * - bad low hg hi ha hy bs ho hθ hm heavy r0 g0 ex; omega
      have eqZ : Z=m+i ∧ T= -m-i := by
        clear * - lim bad low hg right tl hi ha hy bs ho hθ hm heavy r0 g0 ex; omega
      by_cases it : i=0 <;> by_cases yt : y=0 <;> grind (liaSteps := 2400) -ring
  · have lim : k+2*i=m ∧ (m=0 ∨ m=2) := by
      clear * - bad h4 bb hm low fee hi ha bs hy rl ex even fac; omega
    have cap : a≤42 := by clear * - bad h4 bb lim fee hi ha bs hy ro ex fac; omega
    clear * - lim cap bad h4 bb fac hm low fee ha hi bs hy even tiny dd pos rl h1 hz tp g0 reg flat ro parity ex hx hc site
    rcases lim with ⟨kv,mv|mv⟩ <;> by_cases it : i=0 <;> grind (liaSteps := 1200) -ring
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

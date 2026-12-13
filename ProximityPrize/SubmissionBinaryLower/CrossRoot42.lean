import ProximityPrize.SubmissionBinaryLower.CrossHeavy41
import ProximityPrize.SubmissionBinaryLower.NativeCompanionEvenScalar6432
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

section
variable {r s : ℤ}
theorem root_heavy42 (ha : 0 ≤ a) (fee : a ≤ 4*d+3*y+i) (hi : 0 ≤ i ∧ i ≤ e ∧ e ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) (bs : 0 ≤ b ∧ b ≤ i) (boost : b=1 → a ≠ 0)
    (cut : r ≤ a-y-i ∨ 3*r ≤ 4*d+2-2*e)
    (se : 0 ≤ s ∧ s ≤ 3) (even : (r-2*i+2*a)%4=0)
    (flat : (6*s+r+2*d+y+i-a)%8=0)
    (pm : a+e-i<2 ∨ a+e-i<r+4*s → (a+e-i)%2=0)
    (node : e=1 → y=0 → s=0 ∧ 0<r)
    (root : 2*a+3*d-2*(a%2)+i-b-2*r-s<0)
    (small : 2*a+3*d-2*(a%2)+i-b-2*r-2<0) : False := by

  rcases cut with h|h
  · have eq : -1≤d ∧ d≤1 ∧ a≤8 ∧ r≤8 ∧ -3≤r := by
      clear * - ha fee hi hy bs small h
      by_cases it : i=0 <;> by_cases y0 : y=0 <;> omega
    clear * - eq h root small hi hy bs even fee ha flat se boost
    have ed : d=0 ∧ r=a-y-i := by clear * - ha fee hi hy bs small h even boost eq; by_cases ap : a%2=0 <;> by_cases dp : d=0 <;> by_cases it : i=0 <;> by_cases yt : y=0 <;> omega
    have es : s=0 := by omega
    omega
  · have eq : a≤1 ∧ -1≤d ∧ d≤9 ∧ -3≤r ∧ r≤12 := by
      clear * - ha fee hi hy bs small h
      by_cases it : i=0 <;> by_cases a0 : a=0 <;> omega
    have ss : s=0 ∨ s=1 ∨ s=2 ∨ s=3 := by omega
    have rr : r=0 ∨ r=2 ∨ r=4 ∨ r=6 ∨ r=8 ∨ r=10 ∨ r=12 ∨ r= -2 := by omega
    rcases rr with rr|rr|rr|rr|rr|rr|rr|rr <;> by_cases aa : a=0 <;> by_cases it : i=0 <;> by_cases yt : y=0 <;> omega

end

theorem root42 (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (bs : 0 ≤ b ∧ b ≤ i)
    (even : (k+2*a)%4=0) (tp : 0 ≤ T+k+3*i)
    (rel : l ≤ 2*Z-o) (par : l%2=y) (z0 : 0 ≤ Z)
    (boost : b=1 → a=0 → m+1 ≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2 ≤ k)
    (node : e=1 → y=(if 0<g then 1 else 0))
    (one : b=1 → a=1 → k= -2 → 0≤R) (flat : (R-T)%4=0)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q)
    (ro : -π₀-1+e ≤ 4*R)
    (go : (g-zd)%2=0) (pay : g-zd-(g-zd)%4≤v) :
    0≤5*k-7*Z+2*a+3*d-2*(a%2)+18*i-b+2*zd+v := by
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
  have hr : 0 ≤ v+2*zd ∧ g-2 ≤ v+2*zd ∧ g-g%4 ≤ v+2*zd := by
    clear * - g0 go pay hz; omega
  by_contra! bad
  have pos : 0<Z := by clear * - bad hr low hm ha bs hi dd; omega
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
  · clear * - bad h4 aa fac hm low fee ha hi bs hy even tiny dd pos rl h1 hz tp g0 reg flat ro hr
    grind (liaSteps := 750) -ring
  · have tl : -m-i ≤ T := by clear * - mm ft hi; omega
    have zm : Z ≤ m+i := by clear * - mm h4 hi hy; omega
    have alt : Z ≤ -R ∨ Z+g ≤ m+i := by clear * - h1 tl hz; omega
    rcases alt with hr'|hg
    · clear * - bad zm hr' hm low fee ha hi bs hy even tiny dd pos rl h1 hz tp g0 reg flat mm ro parity fac hr
      grind (liaSteps := 2200) -ring
    by_cases heavy : θ-m < (m+1)/2
    · obtain ⟨pp,cut⟩ := hard heavy
      have right : Z+g+T ≤ 0 := by
        rcases le_max_iff.mp h1 with left|right
        · clear * - bad zm left hm low fee ha hi bs hy even tiny dd pos rl hz tp g0 reg flat mm ro parity fac hr
          grind (liaSteps := 2200) -ring
        · clear * - right; omega
      have forced : k+2*i=m ∧ Z+g=m+i ∧ T= -m-i := by
        clear * - bad low hg tl right fee hi ha hy dd bs pp cut ho hθ hr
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
      apply root_heavy42 ha fee hi hy bs bt cu se ev fl pm nd
      · unfold r s; clear * - bad hr forced; omega
      · unfold r; clear * - bad hr forced; omega
    · have r0 : (m+1)/2-i≤a+2*R := by clear * - pl heavy; omega
      clear * - bad low hg tl fee hi ha hy dd bs ho hθ hm heavy r0 even g0 flat boost node pos kd parity hr
      have cm : m≤5 ∧ g=0 ∧ a≤1 ∧ y=1 ∧ m=k+2*i ∧ Z=m+i := by
        clear * - low hg bs hi ha hy ho hθ heavy bad hr g0 hm
        omega
      have ei : e=0 ∧ i=0 := by
        clear * - hi cm node
        by_cases ne : e=1
        · specialize node ne
          split at node <;> omega
        · omega
      clear * - cm ei pos bad ho hθ heavy parity even ha bs hr
      by_cases mm : m=2 <;> omega
  · clear * - bad h4 bb fac hm low fee ha hi bs hy even tiny dd pos rl h1 hz tp g0 reg flat ro parity hr
    grind (liaSteps := 750) -ring

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

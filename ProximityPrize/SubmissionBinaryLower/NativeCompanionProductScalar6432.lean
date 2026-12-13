import ProximityPrize.SubmissionBinaryLower.NativeCompanionCuts6430
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem rowProduct (p : Rows) (bs : 0≤b ∧ b≤i)
    (g0 : 0≤g) (gg : g=G) (yy : y=j)
    (at_node : e=1 → y=(if 0<g then 1 else 0) ∧ j=(if 0<G then 1 else 0))
    (rel : l≤2*Z-o) (par : l%2=y) (z0 : 0≤Z)
    (boost : b=1 → a=0 → m+1≤k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
    (v : ℤ) (prod : R+T-(R+T)%2 ≤ v) :
    0 ≤ 12*k-12*Z+4*a+5*d-2*(a%2)+40*i-2*b+2*v := by

  subst G j
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have hl := p.companion
  have ha := p.leading
  have hh := p.middle
  have hy : 0≤y ∧ y≤1 := by have := p.source; omega
  have hi : 0≤i ∧ i≤1 := by have := p.site; omega
  have ho := p.second_factor
  have hf := p.factor
  have hθ := p.wronskian
  have hard (heavy : θ-m < (m+1)/2) :
      θ-m-i-a=2*R ∧ (y+m+i-a≤4*g ∨ m+i+(m+1)/2-2*d-1≤6*g) := by
    have pol := p.polar heavy
    refine ⟨pol, ?_⟩
    have hq := p.second_wronskian
    have lead := p.leading_odd
    clear * - hq lead pol hθ ho
    by_cases pos : 0 < θ-(m+1)/2-a
    · right
      have c : 2*((max 0 (θ-(m+1)/2-a)+1)/2) ≤ θ-(m+1)/2-a+1 := by
        clear * - pos; omega
      omega
    · left
      have c : (max 0 (θ-(m+1)/2-a)+1)/2 = 0 := by clear * - pos; omega
      rw [c] at lead
      omega

  have fac : a+h=4*d+3*y := by clear * - hf ho; omega
  have fee : a ≤ 4*d+3*y+i := by clear * - fac hh; omega
  have dd : -2*i ≤ 2*d := by clear * - fee ha hi hy; omega
  have kk : m-2*i ≤ k := by clear * - kd; omega
  have pl := p.polar_lower
  have rl : -m-2*i-2*a ≤ 4*R := by clear * - pl hu hm; omega
  have ft := p.fourth
  have hp := p.quartic
  have lower : 4*Z ≤ π₀+1-y := by
    by_cases z : 0<Z
    · have hz := p.denominator
      obtain ⟨_,ll⟩ := p.second_companion z
      clear * - ll ft hz hy; omega
    · clear * - z hp ha hi hy; omega
  have cc : π₀=a+3*i ∨ π₀=4*m+4*i-e ∨ π₀=2*m+a+2*i-h := by clear * - hp; omega

  have he : i ≤ e := by have := p.site; omega
  by_contra bad
  have weak : 12*k-12*Z+4*a+5*d-2*(a%2)+40*i-2*b+2*R+2*T ≤ 1 := by
    clear * - bad prod; omega
  have weak' : 12*m-12*Z+4*a+5*d-2*(a%2)+14*i+2*R+2*T ≤ 1 := by
    clear * - weak kk bs; omega
  have first : m=0 ∨ π₀=4*m+4*i-e := by
    rcases cc with eq|eq|eq
    · left
      clear * - eq ft lower weak kd hm ha hi fee dd rl hy bs
      omega
    · exact Or.inr eq
    · left
      clear * - eq ft lower weak kd hm ha hi fee dd rl hy bs hh
      omega
  by_cases mp : m=0
  · have eq : π₀=a+3*i := by clear * - mp hp hi he ha hh; omega
    rw [eq] at ft lower
    by_cases low : Z ≤ i
    · have bound : a≤1 := by
        clear * - low ft lower weak' mp ha hi hy fee rl dd
        by_cases dx : d= -1 <;> omega
      have tt : -i≤T := by clear * - bound hi ft; omega
      have rr : -i≤R := by clear * - bound mp hi rl; omega
      have d0 : d≥0 := by
        clear * - bound tt rr low weak' mp hi hy ha fee lower
        by_cases ix : i=0 <;> omega
      clear * - rr tt d0 low bad prod bound ha kk mp bs boost hi
      by_cases u : a=0 <;> by_cases ix : i=0 <;> omega
    · have bound : i=0 ∧ a=3 ∧ y=0 ∧ Z=1 ∧ d=1 ∧ h=1 := by
        have low' : 3+i+y≤a := by clear * - low lower; omega
        clear * - low' low ft lower weak' mp hi hy fac hh rl
        by_cases ix : i=0 <;> by_cases yy : y=0 <;> omega
      clear * - bound mp tiny weak ft rl bs
      omega
  have eq := first.resolve_left mp
  have tl : -m-i ≤ T := by clear * - eq he ft hi; omega
  have zl : Z ≤ m+i := by clear * - eq he lower hy hi; omega
  have pos : 0<Z := by clear * - weak' tl hm mp ha dd hi rl; omega
  have hz := p.denominator
  obtain ⟨u,_⟩ := p.second_companion pos
  have hg : Z ≤ m+i-g := by
    have cases : Z≤-R ∨ Z≤m+i-g := by clear * - tl hz u; omega
    rcases cases with hr|hg
    · clear * - hr tl zl hi ha hy rl fee hm mp weak kd bs
      by_cases u : a≤1 <;> omega
    · exact hg
  have q : 12*(k+2*i-m)-2*m+4*a+5*d-2*(a%2)+2*i-2*b+2*R+12*g ≤ 1 := by
    clear * - weak hg tl; omega
  have extra (aa : a=0) : 2*b ≤ 2*(k+2*i-m) := by
    clear * - aa bs boost hi kk; omega
  have close : m=2 ∧ a=0 ∧ d=1 ∧ i=0 ∧ g=0 := by
    clear * - mp hm q ho hθ hard extra hi ha hy fee bs kd g0 pl
    by_cases heavy : θ-m < (m+1)/2
    · obtain ⟨pp,f⟩ := hard heavy
      have r0 : 12*(k+2*i-m)-3*m+3*a+7*d-2*(a%2)+i-2*b+y+14*g ≤ 1 := by
        clear * - q pp ho hθ; omega
      clear * - r0 mp hm f extra hi ha hy fee bs kd g0
      rcases f with f|f
      · have low : 12*(k+2*i-m)+7*d-2*(a%2)+4*i-2*b+4*y+2*g ≤ 1 := by
          clear * - f r0; omega
        have sign : d≥0 ∨ (d= -1 ∧ i=1 ∧ y=1 ∧ a=0) := by clear * - hi hy fee ha; omega
        rcases sign with ds | ds
        · by_cases aa : a=0 <;> by_cases yy : y=0 <;> omega
        · have hb := extra ds.2.2.2
          omega
      · have low : 12*(k+2*i-m)+3*a+3*d-2*(a%2)+3*i-2*b+y+2*g ≤ 3 := by
          clear * - f r0; omega
        have sign : d≥0 ∨ (d= -1 ∧ i=1 ∧ y=1 ∧ a=0) := by clear * - hi hy fee ha; omega
        rcases sign with ds | ds
        · have g2 : g=0 ∨ g=1 := by clear * - ds low kd ha hy g0 hi bs; omega
          rcases g2 with gg|gg
          · by_cases aa : a=0 <;> by_cases yy : y=0 <;> omega
          · have d0 : d=0 := by clear * - ds low kd ha hy gg hi bs; omega
            have m4 : m ≤ 4 := by clear * - f d0 hi gg; omega
            by_cases aa : a=0 <;> omega
        · have hb := extra ds.2.2.2
          omega
    · have lo : (m+1)/2-i ≤ a+2*R := by clear * - heavy pl; omega
      clear * - lo heavy q ho hθ mp hm extra hi ha hy fee bs kd g0
      by_cases aa : a=0 <;> by_cases yy : y=0 <;> omega
  have rn : 0≤R := by clear * - close pl ho hθ hy; omega
  clear * - close tl zl rn bad prod bs kk
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

import ProximityPrize.SubmissionBinaryLower.NativeCompanionCuts6430
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

private theorem shortBound (p : Rows) (bs : 0≤b ∧ b≤i)
    (g0 : 0≤g) (gg : g=G) (yy : y=j)
    (at_node : e=1 → y=(if 0<g then 1 else 0) ∧ j=(if 0<G then 1 else 0))
    (rel : l≤2*Z-o) (par : l%2=y) (z0 : 0≤Z)
    (boost : b=1 → a=0 → m+1≤k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
    (ke : k%2=0) (v : ℤ) (prod : (R+T)%2=0) (gd : g-zd-(g-zd)%2 ≤ v) :
    0 ≤ k-2*Z+a+2*d-a%2+6*i-2*b+4*zd+2*v := by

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

  have weak : 0≤4*zd+2*v := by
    have hz := p.denominator
    clear * - gd g0 hz
    omega
  rcases cc with eq|eq|eq
  · rw [eq] at lower
    clear * - lower hi hy ha fee hm kk bs weak
    omega
  · have he : i≤e ∧ e≤1 := by have := p.site; omega
    have tl : -m-i ≤ T := by clear * - eq he hi ft; omega
    by_cases pos : 0<Z
    · have hz := p.denominator
      obtain ⟨u,_⟩ := p.second_companion pos
      have cases : Z≤-R ∨ Z≤-g-T := by clear * - hz u; omega
      rcases cases with hr|hg
      · clear * - hr hm hi hy ha fee dd rl kk bs weak
        omega
      · have gL : 2*g-2 ≤ 4*zd+2*v := by clear * - gd hz; omega
        have zy : Z ≤ m+i-g := by clear * - hg tl; omega
        by_cases heavy : θ-m < (m+1)/2
        · obtain ⟨pp,f⟩ := hard heavy
          by_contra bad
          have cost : 2*d+2*(i-b)+2*(T+m+i)+2*(zd+1-(g-zd)%2)+
              (a-a%2)+(k+2*i-m)+(4*g-m) ≤ 0 := by
            clear * - gd hg bad ke
            omega
          have af : a%2 ≤ a := by clear * - ha; omega
          have oi : a%2 ≤ o+i := by
            clear * - ho fee ha hi hy
            by_cases w : a=0 <;> omega
          have odd : g%2=1 ∧ m%2=0 ∧ T=-m-i ∧ b=i ∧ k+2*i=m := by
            have close : T+m+i=0 ∧ zd+1-(g-zd)%2=0 ∧ i-b=0 ∧ k+2*i-m=0 := by
              clear * - cost oi ho tl bs kk f af dd hi hy hz
              rcases f with f|f <;> omega
            clear * - close hz ke; omega
          obtain ⟨odd,mm,te,bi,km⟩ := odd
          have pos : a=0 → i=0 := by clear * - bi km boost hi; omega
          have tight : 2*d+(a-a%2)+(4*g-m) ≤ 0 := by
            clear * - cost km te bi hz
            omega
          clear * - tight pp f odd mm te pos fee prod hi hy ha ho hθ oi dd af
          rcases f with f|f
          · have sat : o+i=a%2 ∧ 4*g-m=y+i-a := by
              clear * - f tight oi ho; omega
            have oy : o=y := by clear * - sat ho hi hy fee pos ha; omega
            clear * - sat oy pp hθ odd mm te prod
            omega
          · have sat : 4*g-m = -2*d ∧ a=a%2 := by
              clear * - tight f dd hi af mm; omega
            have oy : y+i=a := by
              clear * - sat pp ho hθ mm hy hi pos; omega
            clear * - sat oy pp ho hθ odd mm te prod
            omega
        · clear * - heavy zy gL weak kd fee ho hθ g0 bs ha hi hy
          omega
    · clear * - pos hm hi ha kk bs weak dd
      omega
  · rw [eq] at lower
    clear * - lower hi hy ha fee fac kk ke bs weak
    omega

theorem rowQuotient (p : Rows) (bs : 0≤b ∧ b≤i)
    (g0 : 0≤g) (gg : g=G) (yy : y=j)
    (at_node : e=1 → y=(if 0<g then 1 else 0) ∧ j=(if 0<G then 1 else 0))
    (rel : l≤2*Z-o) (par : l%2=y) (z0 : 0≤Z)
    (boost : b=1 → a=0 → m+1≤k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
    (ke : k%2=0) (v : ℤ) (prod : (R+T)%2=0) (gd : g-zd-(g-zd)%2 ≤ v) :
    0 ≤ 8*k-12*Z+3*a+6*d+o-2*(a%2)+31*i-4*b+8*zd+4*v := by

  have sharp := shortBound p bs g0 gg yy at_node rel par z0 boost tiny ke v prod gd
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

  have weak : 0≤4*zd+2*v := by
    have hz := p.denominator
    clear * - gd g0 hz
    omega
  rcases cc with eq|eq|eq
  · rw [eq] at lower
    clear * - lower hi hy ha fee hm kk bs weak ho ke boost
    omega
  · have he : i≤e ∧ e≤1 := by have := p.site; omega
    have tl : -m-i ≤ T := by clear * - eq he hi ft; omega
    by_cases pos : 0<Z
    · have hz := p.denominator
      obtain ⟨u,_⟩ := p.second_companion pos
      have cases : Z≤-R ∨ Z≤-g-T := by clear * - hz u; omega
      rcases cases with hr|hg
      · have zm : Z≤m+i := by clear * - lower eq he hi hy; omega
        clear * - hr zm hm hi hy ha fee dd rl kk bs weak ho ke boost
        by_cases dp : 0<d
        · omega
        by_cases dn : d<0
        · by_cases b1 : b=1
          · have a0 : a=0 := by omega
            have b' := boost b1 a0
            omega
          · omega
        by_cases y0 : y=0 <;> omega
      · have gL : 2*g-2 ≤ 4*zd+2*v := by clear * - gd hz; omega
        have zy : Z ≤ m+i-g := by clear * - hg tl; omega
        by_cases knot : k= -2
        · have fast : i=1 ∧ m=0 ∧ g=0 ∧ Z=1 := by clear * - knot kk hi hm zy g0 pos; omega
          have nonneg : 0≤d := by clear * - fast hu hθ ho hy; omega
          clear * - fast nonneg boost knot weak ho hy ha bs
          by_cases b1 : b=1
          · have ap : 0<a := by omega
            omega
          · omega
        suffices bound : 0≤6*k-8*Z+a+4*d+y+19*i by
          linarith only [sharp,bound,ho]
        by_cases heavy : θ-m < (m+1)/2
        · obtain ⟨pp,f⟩ := hard heavy
          clear * - pp f ke ho fee hθ ha hi hy kk zy
          rcases f with f|f
          · omega
          have cap : -1≤6*k-8*Z+a+4*d+y+19*i := by
            clear * - f fee ha hi kk zy
            omega
          by_cases km : k=m-2*i
          · have odd : (a+y+i)%2=0 := by clear * - pp km hθ ho ke; omega
            clear * - odd cap
            omega
          · omega
        · clear * - heavy zy kk fee ho hθ g0 ha hi hy ke hm pos knot
          by_cases i0 : i=0 <;> omega
    · clear * - pos hm hi ha kk bs weak dd ho hy boost ke fee
      omega
  · rw [eq] at lower
    clear * - lower hi hy ha fee fac kk ke bs weak ho boost hm
    omega


set_option maxHeartbeats 6500000 in
theorem cutQuotient37 (p : Rows) (bs : 0 ≤ b ∧ b ≤ i)
    (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (at_node : e=1 → y=(if 0 < g then 1 else 0) ∧ j=(if 0 < G then 1 else 0))
    (rel : l ≤ 2*Z-o) (par : l%2=y) (z0 : 0 ≤ Z)
    (boost : b=1 → a=0 → m+1 ≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2 ≤ k)
    (ke : k%2=0) (v : ℤ) (prod : (R+T)%2=0) (gd : g-zd-(g-zd)%2  ≤  v) :
    0 ≤ 37*k-6*l-38*Z+7*a+14*d-a%2+124*i-4*b+4*zd+2*v := by
  have sharp := shortBound p bs g0 gg yy at_node rel par z0 boost tiny ke v prod gd
  subst G j
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have hl := p.companion
  have ha := p.leading
  have hh := p.middle
  have hy : 0 ≤ y ∧ y ≤ 1 := by have := p.source; omega
  have hi : 0 ≤ i ∧ i ≤ 1 := by have := p.site; omega
  have ho := p.second_factor
  have hf := p.factor
  have hθ := p.wronskian
  have hard (heavy : θ-m < (m+1)/2) :
      θ-m-i-a=2*R ∧ (y+m+i-a ≤ 4*g ∨ m+i+(m+1)/2-2*d-1 ≤ 6*g) := by
    have pol := p.polar heavy
    refine ⟨pol, ?_⟩
    have hq := p.second_wronskian
    have lead := p.leading_odd
    clear * - hq lead pol hθ ho
    by_cases pos : 0 < θ-(m+1)/2-a
    · right
      have c : 2*((max 0 (θ-(m+1)/2-a)+1)/2)  ≤  θ-(m+1)/2-a+1 := by
        clear * - pos; omega
      omega
    · left
      have c : (max 0 (θ-(m+1)/2-a)+1)/2 = 0 := by clear * - pos; omega
      rw [c] at lead
      omega

  have fac : a+h=4*d+3*y := by clear * - hf ho; omega
  have fee : a  ≤  4*d+3*y+i := by clear * - fac hh; omega
  have dd : -2*i  ≤  2*d := by clear * - fee ha hi hy; omega
  have kk : m-2*i  ≤  k := by clear * - kd; omega
  have pl := p.polar_lower
  have rl : -m-2*i-2*a  ≤  4*R := by clear * - pl hu hm; omega
  have ft := p.fourth
  have hp := p.quartic
  have lower : 4*Z  ≤  π₀+1-y := by
    by_cases z : 0<Z
    · have hz := p.denominator
      obtain ⟨_,ll⟩ := p.second_companion z
      clear * - ll ft hz hy; omega
    · clear * - z hp ha hi hy; omega
  have cc : π₀=a+3*i ∨ π₀=4*m+4*i-e ∨ π₀=2*m+a+2*i-h := by clear * - hp; omega

  have weak : 0 ≤ 4*zd+2*v := by
    have hz := p.denominator
    clear * - gd g0 hz
    omega
  rcases cc with eq|eq|eq
  · rw [eq] at lower
    clear * - lower hi hy ha fee hm kk bs weak ho ke boost rel tiny fac
    by_cases ix : i=0 <;> by_cases yy : y=0 <;> omega
  · have he : i ≤ e ∧ e ≤ 1 := by have := p.site; omega
    have tl : -m-i  ≤  T := by clear * - eq he hi ft; omega
    by_cases pos : 0<Z
    · have hz := p.denominator
      obtain ⟨u,_⟩ := p.second_companion pos
      have cases : Z ≤ -R ∨ Z ≤ -g-T := by clear * - hz u; omega
      rcases cases with hr|hg
      · have zm : Z ≤ m+i := by clear * - lower eq he hi hy; omega
        clear * - hr zm hm hi hy ha fee dd rl kk bs weak ho ke boost rel
        by_cases dp : 0<d
        · omega
        by_cases dn : d<0
        · by_cases b1 : b=1
          · have a0 : a=0 := by omega
            have b' := boost b1 a0
            omega
          · omega
        by_cases y0 : y=0 <;> omega
      · have gL : 2*g-2  ≤  4*zd+2*v := by clear * - gd hz; omega
        have zy : Z  ≤  m+i-g := by clear * - hg tl; omega
        by_cases knot : k= -2
        · have fast : i=1 ∧ m=0 ∧ g=0 ∧ Z=1 := by clear * - knot kk hi hm zy g0 pos; omega
          have nonneg : 0 ≤ d := by clear * - fast hu hθ ho hy; omega
          clear * - fast nonneg boost knot weak ho hy ha bs rel
          by_cases b1 : b=1
          · have ap : 0<a := by omega
            omega
          · omega
        suffices bound : 0 ≤ 6*k-8*Z+a+4*d+y+19*i by
          linarith only [sharp,bound,ho,rel,bs.1,bs.2]
        by_cases heavy : θ-m < (m+1)/2
        · obtain ⟨pp,f⟩ := hard heavy
          clear * - pp f ke ho fee hθ ha hi hy kk zy
          rcases f with f|f
          · omega
          have cap : -1 ≤ 6*k-8*Z+a+4*d+y+19*i := by
            clear * - f fee ha hi kk zy
            omega
          by_cases km : k=m-2*i
          · have odd : (a+y+i)%2=0 := by clear * - pp km hθ ho ke; omega
            clear * - odd cap
            omega
          · omega
        · clear * - heavy zy kk fee ho hθ g0 ha hi hy ke hm pos knot
          by_cases i0 : i=0 <;> omega
    · clear * - pos hm hi ha kk bs weak dd ho hy boost ke fee rel
      omega
  · rw [eq] at lower
    clear * - lower hi hy ha fee fac kk ke bs weak ho boost hm rel
    omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

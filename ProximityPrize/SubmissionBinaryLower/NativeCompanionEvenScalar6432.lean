import ProximityPrize.SubmissionBinaryLower.NativeCompanionCuts6430
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem rowEven (p : Rows) (bs : 0≤b ∧ b≤i)
    (g0 : 0≤g) (gg : g=G) (yy : y=j)
    (at_node : e=1 → y=(if 0<g then 1 else 0) ∧ j=(if 0<G then 1 else 0))
    (rel : l≤2*Z-o) (par : l%2=y) (z0 : 0≤Z)
    (boost : b=1 → a=0 → m+1≤k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
    (even : (k+2*a)%4=0) :
    0 ≤ 18*k-24*Z+4*a+6*d+o-a%2+57*i := by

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

  have low : 2*m≤2*k+4*i := by clear * - kd; omega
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
  have split (z : 0 < Z) :
      4*(Z-i) ≤ a-i+1-y ∨ (Z-i ≤ m ∧ (Z ≤ -R ∨ Z-i ≤ m-g)) ∨
      4*(Z-i) ≤ 2*m+a-h-2*i+1-y := by
    have hp := p.quartic
    have hz := p.denominator
    have hs := p.site
    have ft := p.fourth
    obtain ⟨u,v⟩ := p.second_companion z
    have z4 : 4*Z ≤ π₀+1-y := by omega
    have cc : π₀=a+3*i ∨ π₀=4*m+4*i-e ∨ π₀=2*m+a+2*i-h := by omega
    rcases cc with eq|eq|eq
    · left; omega
    · have ht : -m-i ≤ T := by omega
      right; left; omega
    · right; right; omega


  by_cases pos : 0<Z
  · rcases split pos with aa|⟨hz,hr|hg⟩|cc
    · clear * - aa hm kk fee ha hy hi even tiny fac ho
      grind (splits := 15) -ring
    · clear * - hz hr hm kk fee ha hy hi even rl hu ho
      grind (splits := 15) -ring
    · by_cases heavy : θ-m < (m+1)/2
      · obtain ⟨pp,u|u⟩ := hard heavy
        · clear * - hg pp u kk hu hθ ho ha g0 hi hy even
          grind (splits := 15) -ring
        · clear * - hg pp u kk hu hθ ho ha g0 hi hy even
          grind (splits := 15) -ring
      · have ni : i=1 → y=1 → 0<g := by
          intro i1 y1
          have e1 : e=1 := by have := p.site; omega
          have node := (at_node e1).1
          split at node <;> omega
        clear * - hg heavy kk hθ ho fee ha hi hy g0 even hm pos ni kd
        grind (splits := 25) -ring
    · clear * - cc hm kk fac hh fee ha hy hi even ho
      have bound : 2*Z ≤ m + 2*d + y - h + i := by omega
      have low : 0 ≤ 6*k+13*i+y-a%2 := by
        by_cases h : k+2*i=0 <;> omega
      omega
  · clear * - pos hm kk ha dd hi even ho hy; omega

set_option maxHeartbeats 6500000 in
theorem cutEven37 (p : Rows) (bs : 0  ≤  b ∧ b  ≤  i)
    (g0 : 0  ≤  g) (gg : g=G) (yy : y=j)
    (at_node : e=1 → y=(if 0 < g then 1 else 0) ∧ j=(if 0 < G then 1 else 0))
    (rel : l  ≤  2*Z-o) (par : l%2=y) (z0 : 0  ≤  Z)
    (boost : b=1 → a=0 → m+1  ≤  k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2  ≤  k)
    (prior : 0 ≤ 18*k-24*Z+4*a+6*d+o-a%2+57*i)
    (even : (k+2*a)%4=0) (Ex : ℤ) (ex : 0  ≤  Ex)
    (site : e=1 → i=0 → 0<a → 1  ≤  Ex) :
    0   ≤   33*k-l-42*Z+8*a+13*d-3*(a%2)+105*i+Ex := by
  by_contra! bad
  have sy := p.site
  have hh := p.middle
  have ho := p.second_factor
  have hy := p.source
  have hf := p.factor
  have ha := p.leading
  have debt : 33*k-44*Z+8*a+15*d+y-3*(a%2)+105*i+Ex < 0 := by
    clear * - rel ho yy bad
    omega
  have shape : a=1 ∧ y=1 ∧ i=0 ∧ e=0 ∧ d=1 ∧ 4*Z=3*k+2 := by
    have d0 : -i  ≤  d := by clear * - ho hf yy hy hh ha sy; omega
    have w : 4*a+2*d-5*y-7*(a%2)+3*i+6*Ex  ≤  -6 := by
      clear * - debt prior ho yy
      omega
    have av : a=1 ∧ y=1 ∧ i=0 ∧ Ex=0 ∧ 0 ≤ d ∧ d ≤ 1 := by
      clear * - d0 w ha sy hy ex hf ho yy hh
      by_cases a0 : a=0 <;> omega
    have e0 : e=0 := by clear * - site sy av; omega
    clear * - debt prior av e0 ho yy even
    omega
  obtain ⟨av,yv,iv,ev,dv,zk⟩ := shape
  have hm := p.plane
  have km : m  ≤  k := by have := p.determinant; clear * - this iv; omega
  have pk : 2  ≤  k := by clear * - even km hm av; omega
  have z : 0 < Z := by clear * - zk pk; omega
  have pol := p.polar
  have bound := p.polar_lower
  have hu := p.plane_upper
  have pc := p.parity37
  have hz := p.denominator
  have ft := p.fourth
  have hp := p.quartic
  have ht := p.wronskian
  obtain ⟨u,_⟩ := p.second_companion z
  have Rlo : -m-2 ≤ 4*R := by clear * - hu bound av iv hm; omega
  have Tlo : -m ≤ T := by clear * - hp hm iv ev av hf ho yy yv dv ft; omega
  have zm : Z+g  ≤  m := by clear * - u Tlo Rlo hz gg zk pk km; omega
  have heavy : θ-m < (m+1)/2 ∨ m=2 := by
    clear * - ht ho yy yv dv zm km zk pk
    omega
  have odd : m%2=1 := by
    have ps : 0<m := by clear * - zm g0 z; omega
    clear * - ps av pc iv ev
    by_cases v : 1<m <;> omega
  clear * - heavy pol odd ht ho yy yv dv iv av
  omega

theorem cutExceptional38 (p : Rows) (bs : 0  ≤  b ∧ b  ≤  i)
    (g0 : 0  ≤  g) (gg : g=G) (yy : y=j)
    (at_node : e=1 → y=(if 0 < g then 1 else 0) ∧ j=(if 0 < G then 1 else 0))
    (rel : l  ≤  2*Z-o) (par : l%2=y) (z0 : 0  ≤  Z)
    (boost : b=1 → a=0 → m+1  ≤  k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2  ≤  k)
    (prior : 0 ≤ 18*k-24*Z+4*a+6*d+o-a%2+57*i)
    (even : (k+2*a)%4=0) (Ex : ℤ) (ex : 0  ≤  Ex)
    (site : e=1 → i=0 → 0<a → 1  ≤  Ex)
    (aux : 0 ≤ 9*k-12*Z+2*a+4*d+28*i)
    (extra : 0 ≤ 3*k-4*Z+2*a+4*d-4*(a%2)+12*i) :
    0 ≤ 21*k-28*Z+10*a+12*d-16*(a%2)+76*i+8*Ex := by
  by_contra! bad
  have sy := p.site
  have hh := p.middle
  have ho := p.second_factor
  have hy := p.source
  have hf := p.factor
  have ha := p.leading
  have shape : a=1 ∧ y=1 ∧ i=0 ∧ e=0 ∧ d=1 ∧ 4*Z=3*k+2 := by
    have av : a=1 ∧ i=0 ∧ Ex=0 := by
      clear * - aux extra sy ha bad ex
      omega
    have ev : e=0 := by clear * - site sy av; omega
    have ka : k%4=2 := by clear * - even av; omega
    clear * - prior aux extra av ev ka ho yy hy bad
    omega
  obtain ⟨av,yv,iv,ev,dv,zk⟩ := shape
  have hm := p.plane
  have km : m  ≤  k := by have := p.determinant; clear * - this iv; omega
  have pk : 2  ≤  k := by clear * - even km hm av; omega
  have z : 0 < Z := by clear * - zk pk; omega
  have pol := p.polar
  have bound := p.polar_lower
  have hu := p.plane_upper
  have pc := p.parity37
  have hz := p.denominator
  have ft := p.fourth
  have hp := p.quartic
  have ht := p.wronskian
  obtain ⟨u,_⟩ := p.second_companion z
  have Rlo : -m-2 ≤ 4*R := by clear * - hu bound av iv hm; omega
  have Tlo : -m ≤ T := by clear * - hp hm iv ev av hf ho yy yv dv ft; omega
  have zm : Z+g  ≤  m := by clear * - u Tlo Rlo hz gg zk pk km; omega
  have heavy : θ-m < (m+1)/2 ∨ m=2 := by
    clear * - ht ho yy yv dv zm km zk pk
    omega
  have odd : m%2=1 := by
    have ps : 0<m := by clear * - zm g0 z; omega
    clear * - ps av pc iv ev
    by_cases v : 1<m <;> omega
  clear * - heavy pol odd ht ho yy yv dv iv av
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

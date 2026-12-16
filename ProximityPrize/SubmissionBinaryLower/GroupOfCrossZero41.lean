import ProximityPrize.SubmissionBinaryLower.GroupOfCutC45

-- Source unit CrossRoot42.lean
section UnitOfCrossRoot42
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

section
variable {r s : ℤ}

end


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitOfCrossRoot42

-- Source unit CrossRoot41.lean
section UnitOfCrossRoot41
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem root41 (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (bs : 0 ≤ b ∧ b ≤ i)
    (even : (k+2*a)%4=0) (tp : 0 ≤ T+k+3*i)
    (rel : l ≤ 2*Z-o) (par : l%2=y) (z0 : 0 ≤ Z)
    (boost : b=1 → a=0 → m+1 ≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2 ≤ k)
    (node : e=1 → y=(if 0< g then 1 else 0))
    (one : b=1 → a=1 → k= -2 → 0≤ R) (flat : (R-T)%4=0)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q)
    (ro : -π₀-1+e ≤ 4*R)
    (go : (g-zd)%2=0) (pay : g-zd-(g-zd)%4≤ v) :
    0≤8*k-11*Z+2*a+5*d+29*i-4*b+2*zd+v := by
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
  have hr : 0 ≤ v+2*zd ∧ g-2 ≤ v+2*zd ∧ g-g%4 ≤ v+2*zd := by
    clear * - g0 go pay hz; omega
  by_contra! bad
  have pos : 0< Z := by clear * - bad hr low hm ha bs hi dd; omega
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
      have m0 : 0< m := by clear * - hu heavy; omega
      have eq : m%2=0 := by clear * - forced even; omega
      let r := m-4*g
      let s := g%4
      have bt : b=1 → a≠0 := by clear * - forced boost; omega
      have cu : r≤ a-y-i ∨ 3*r≤4*d+2-2*e := by unfold r; clear * - cut; omega
      have se : 0≤ s ∧ s≤3 := by unfold s; clear * - g; omega
      have ev : (r-2*i+2*a)%4=0 := by unfold r; clear * - forced even; omega
      have fl : (6*s+r+2*d+y+i-a)%8=0 := by
        unfold s r; clear * - pp flat forced ho hθ; omega
      have pm : a+e-i<2 ∨ a+e-i< r+4*s → (a+e-i)%2=0 := by
        have sg : 4*s≤4*g := by unfold s; clear * - g0; omega
        unfold r; clear * - m0 parity eq sg; omega
      have nd : e=1 → y=0 → s=0 ∧ 0< r := by
        intro ee yy
        have z : g=0 := by have := node ee; clear * - this yy g0; split at this <;> omega
        unfold r s; clear * - z m0; omega
      apply root_heavy41 ha fee hi hy bs bt cu se ev fl pm nd
      · unfold r s; clear * - bad hr forced; omega
      · unfold r; clear * - bad hr forced; omega
    · have r0 : (m+1)/2-i≤ a+2*R := by clear * - pl heavy; omega
      clear * - bad low hg tl fee hi ha hy dd bs ho hθ hm heavy r0 even g0 flat boost node pos kd hr
      have lim : m≤10 ∧ k+2*i≤12 ∧ g≤2 := by
        clear * - bad low hg fee hi ha hy dd bs ho hθ hm heavy g0 hr; omega
      by_cases it : i=0 <;> by_cases yt : y=0 <;> grind (liaSteps := 2000) -ring
  · clear * - bad h4 bb fac hm low fee ha hi bs hy even tiny dd pos rl h1 hz tp g0 reg flat ro parity hr
    grind (liaSteps := 750) -ring

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitOfCrossRoot41

-- Source unit CrossFlat41.lean
section UnitOfCrossFlat41
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitOfCrossFlat41

-- Source unit CrossTilt41.lean
section UnitOfCrossTilt41
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem tilt41 (p : Rows) (yy : y=j) (gg : G=g) (g0 : 0≤ g)
    (rel : l ≤ 2*Z-o) (par : l%2=y) (even : (k+2*a)%4=0) (tp : 0≤ T+k+3*i)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q)
    (node : e=1 → y=(if 0< g then 1 else 0))
    (flat : (R-T)%4=0) (go : (g-zd)%4=0) (H ξ ψ : ℤ) (hn : 0≤ H) (hc : H+i≤1)
    (xe : 4*ξ=k+4*H-2*a-4*R) (ye : 4*ψ=θ-l-2*a-4*R)
    (lc : T-ψ%2≤ v) (lv : T+ξ-ξ%2-ψ≤ v) :
    0 ≤ 4*k-2*l+a+13*i+zd+2*v := by
  by_contra bad
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have hl := p.companion
  have ha := p.leading
  have hh := p.middle
  have hy : 0≤ y ∧ y≤1 := by have := p.source; omega
  have hi : 0≤ i ∧ i≤ e ∧ e≤1 := by have := p.site; omega
  have ho : o=2*d+y := by have := p.second_factor; omega
  have hf := p.factor
  have hθ := p.wronskian
  have hz := p.denominator
  have kk : m-2*i ≤ k := by clear * - kd; omega
  have x0 : 2*θ-m≥0 := by omega
  have fake : 0<2*m-θ ∨ k+2*i=0 := by
    clear * - hl even ha hm kk lc tp bad hi hz
    omega
  rcases fake with heavy|shallow
  · rw [max_eq_right heavy.le] at hl
    have sim : 5*(k+2*i-m)+3*(2*m-θ+2*i-l)+(2*θ-m)+2*a+2*zd+4*H+4*(T+k+3*i) < 4+2*i :=
      by clear * - lv bad xe ye tp; omega
    have tight : 0≤ k+2*i-m ∧ 0≤2*m-θ+2*i-l := by clear * - kk hl; omega
    have hp := p.polar
    have hn0 : H=0 := by clear * - tight sim x0 ha hz hn tp hc hi; omega
    have lim : k+2*i=m := by
      clear * - sim x0 ha hz hn tp tight heavy kd even hi
      omega
    have hmz : 0< Z → Z ≤ max (-(zd+R)) (-(g+T)) := by intro z; have h := (p.second_companion z).1; rwa [gg] at h
    have hq := p.second_wronskian
    have fee : a≤2*o+y+i := by clear * - hh hf; omega
    have pr : θ-m<(m+1)/2 := by
      clear * - lim sim x0 ha hz hn tp tight heavy kd even hi node go hθ ho hy g0 fee
      grind -ring
    have pr := hp pr
    have ll : l=2*m-θ+2*i := by clear * - lim sim x0 ha hz hn tp tight hi par hθ ho; omega
    have eq : 2*θ=m ∧ ψ=0 ∧ ξ%2=1 := by
      clear * - lim ll sim x0 ha hz hn0 tp pr xe ye lv bad hi even
      by_cases it : i=0 <;> by_cases aa : a=0 <;> omega
    have y1 : y=1 := by clear * - eq ho hθ lim xe pr hn0 hy; omega
    have pole : 4*g ≥ y+m+i-a := by
      have z : max 0 (θ-(m+1)/2-a-e+i)=0 := by clear * - eq ha hi; omega
      rw [z] at sharp
      clear * - sharp gg hq ho pr hθ
      omega
    have corner : i=1 ∧ a=0 ∧ o= -1 := by
      clear * - eq hi pole hθ ha y1 ho fee lim even sim hz hn0 tp tight; omega
    have zcap : zd=0 ∨ zd=1 ∨ zd=2 := by clear * - lim sim x0 ha hz hn tp tight hi; omega
    clear * - corner go flat tp eq sim lim x0 hz hn0 pr hθ ll ha zcap
    rcases zcap with z|z|z <;> omega
  · have m0 : m=0 := by clear * - kk hm shallow; omega
    have shape : l≤2*i ∧ a+zd≤2 := by
      clear * - hl m0 hu shallow lc tp bad hi hz ha even; omega
    have tl : -i≤ T := by clear * - shallow tp; omega
    have ro := p.polar_lower
    have fee : a≤2*o+y+i := by clear * - hh hf; omega
    have node' : i=1 → y=(if 0< g then 1 else 0) := by
      intro ii; exact node (by clear * - ii hi; omega)
    have pz : 0< Z → Z ≤ max (-(zd+R)) (-(g+T)) := by intro z; have h := (p.second_companion z).1; rwa [gg] at h
    clear * - rel pz par hc tl bad shallow lc even hz xe ye shape hθ ho hy m0 ro hu flat go node' fee ha hi lv g0
    by_cases I : i=0 <;> by_cases G0 : g=0 <;> grind -ring
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitOfCrossTilt41

-- Source unit CrossZero41.lean
section UnitOfCrossZero41
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem product41 (p : Rows) (yy : y=j) (bs : 0≤ b ∧ b≤ i)
    (even : k%2=0) (tp : 0≤ T+k+3*i)
    (boost : b=1 → a=0 → m+1 ≤ k+2*i)
    (node : e=1 → y=(if 0< g then 1 else 0))
    (ro : -π₀-1+e ≤ 4*R)
    (charge : R+T-(R+T)%2 ≤ v) :
    0 ≤ 6*k+3*a-a%2+20*i-2*b+4*v := by
  by_contra bad
  have ha := p.leading
  have hh := p.middle
  have hm := p.plane
  have mt := p.plane_upper
  have hk := p.determinant
  have hs := p.site
  have hi : 0≤ i ∧ i≤1 := by clear * - hs; omega
  have rl := p.polar_lower
  have q := p.quartic
  have pol : -m-2*i-2*a ≤ 4*R := by clear * - mt rl hm; omega
  have small : k+(a-a%2)+4*i-2*b < 4 := by
    clear * - hk pol charge tp bad; omega
  have simple : 0≤ k+2*i ∧ 0≤ a-a%2 := by clear * - ha hk hm; omega
  have bound : m=0 → -a-3*i-1+e ≤ 4*R := by
    intro z; clear * - ro q z hs hh ha; omega
  have flat : i=0 ∧ k=2 ∧ m=2 ∧ a=1 ∧ R= -1 := by
    clear * - small ha hk hi hm even bs charge tp bad boost bound hs pol simple
    by_cases zero : m=0
    · have h := bound zero
      clear * - h zero hs small ha hk even bs charge tp bad boost simple
      rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> by_cases K : k= -2 <;> by_cases A : a=0 <;> by_cases B : a=1 <;> by_cases KK : k=0 <;> omega
    · clear * - zero small ha hk hi hm even bs charge tp bad boost pol simple
      by_cases I : i=0 <;> by_cases A : a=0 <;> by_cases B : a=1 <;> by_cases K : k=0 <;> omega
  have th : θ=1 := by clear * - mt rl flat; omega
  have ep := p.parity37
  have f := p.factor
  have wk := p.wronskian
  have hd := p.second_factor
  have hj := p.second_source
  clear * - flat th hs ep f wk hd hj yy node hh
  omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitOfCrossZero41

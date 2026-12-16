-- Check the largest proofs in sequence.
import ProximityPrize.SubmissionBinaryLower.GroupOfCutC45
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases

-- Source unit NativeCompanionBaseScalar6432.lean
section UnitOfNativeCompanionBaseScalar6432
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem rowBase (p : Rows) (bs : 0≤ b ∧ b≤ i)
    (g0 : 0≤ g) (gg : g=G) (yy : y=j)
    (at_node : e=1 → y=(if 0< g then 1 else 0) ∧ j=(if 0< G then 1 else 0))
    (rel : l≤2*Z-o) (par : l%2=y) (z0 : 0≤ Z)
    (boost : b=1 → a=0 → m+1≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤ k) :
    0 ≤ 15*k-20*Z+3*a+6*d+2*o-a%2+50*i-2*b := by
  have si := p.site
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have hl := p.companion
  have ha := p.leading
  have hh := p.middle
  have hy := p.source
  have hj := p.second_source
  have ho := p.second_factor
  have hf := p.factor
  have hθ := p.wronskian
  have hq := p.second_wronskian
  have den := p.denominator
  have pol := p.polar
  have pl := p.polar_lower
  have lead := p.leading_odd
  have hp := p.quartic
  have ft := p.fourth
  have zz := p.second_companion
  clear p
  subst G j
  clear hj par rel hl
  grind (splits := 35) -ring

theorem rowAux6436 (p : Rows) (bs : 0≤ b ∧ b≤ i)
    (g0 : 0≤ g) (gg : g=G) (yy : y=j)
    (at_node : e=1 → y=(if 0< g then 1 else 0) ∧ j=(if 0< G then 1 else 0))
    (rel : l≤2*Z-o) (par : l%2=y) (z0 : 0≤ Z)
    (boost : b=1 → a=0 → m+1≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤ k) :
    0 ≤ 9*k-12*Z+2*a+6*d+30*i-2*b := by
  have si := p.site
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have hl := p.companion
  have ha := p.leading
  have hh := p.middle
  have hy := p.source
  have hj := p.second_source
  have ho := p.second_factor
  have hf := p.factor
  have hθ := p.wronskian
  have hq := p.second_wronskian
  have den := p.denominator
  have pol := p.polar
  have pl := p.polar_lower
  have lead := p.leading_odd
  have hp := p.quartic
  have ft := p.fourth
  have zz := p.second_companion
  clear p
  subst G j
  clear hj par rel hl
  grind (splits := 35) -ring

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitOfNativeCompanionBaseScalar6432

-- Source unit NativeCompanionProductScalar6432.lean
section UnitOfNativeCompanionProductScalar6432
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e


set_option maxHeartbeats 6500000 in
theorem cutProduct37 (p : Rows) (bs : 0  ≤  b ∧ b  ≤  i)
    (g0 : 0  ≤  g) (gg : g=G) (yy : y=j)
    (at_node : e=1 → y=(if 0 < g then 1 else 0) ∧ j=(if 0 < G then 1 else 0))
    (rel : l  ≤  2*Z-o) (par : l%2=y) (z0 : 0  ≤  Z)
    (boost : b=1 → a=0 → m+1  ≤  k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2  ≤  k)
    (ke : k%2=0) (v : ℤ) (prod : R+T-(R+T)%2   ≤   v) :
    0   ≤   234*k-260*Z+72*a+104*d-36*(a%2)+780*i-36*b+26*v := by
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
    by_cases z : 0< Z
    · have hz := p.denominator
      obtain ⟨_,ll⟩ := p.second_companion z
      clear * - ll ft hz hy; omega
    · clear * - z hp ha hi hy; omega
  have cc : π₀=a+3*i ∨ π₀=4*m+4*i-e ∨ π₀=2*m+a+2*i-h := by clear * - hp; omega

  have he : i  ≤  e ∧ e  ≤  1 := by have := p.site; omega
  have P : 0  ≤  117*k-130*Z+36*a+52*d-18*(a%2)+390*i-18*b+13*v := by
    by_contra! bad
    have weak : 117*(k+2*i-m)+117*m-130*Z+36*a+52*d-18*(a%2)+156*i-18*b+13*R+13*T  ≤  12 := by
      clear * - bad prod
      omega
    by_cases mp : m=0
    · have eq : π₀=a+3*i := by clear * - hp ha hh mp hi he; omega
      rw [eq] at ft lower
      have weak' : -130*Z+36*a+52*d-18*(a%2)+138*i+13*R+13*T  ≤  12 := by
        clear * - weak kk bs mp
        omega
      by_cases low : Z  ≤  i
      · have cost : 105*a+208*d-72*(a%2)-33*i  ≤  61 := by
          clear * - low mp weak' rl ft
          omega
        have bound : a ≤ 1 := by clear * - cost fee hi hy; by_cases d0 : 0 ≤ d <;> omega
        have tt : -i ≤ T := by clear * - bound hi ft; omega
        have rr : -i ≤ R := by clear * - bound mp hi rl; omega
        have d0 : d≥0 := by
          clear * - bound tt rr low weak' mp hi hy ha fee lower
          by_cases ix : i=0 <;> omega
        clear * - rr tt d0 low bad prod bound ha kk mp bs boost hi
        by_cases u : a=0 <;> by_cases ix : i=0 <;> omega
      · have bound : i=0 ∧ a=3 ∧ y=0 ∧ Z=1 ∧ d=1 ∧ h=1 := by
          have low' : 3+i+y ≤ a := by clear * - low lower; omega
          have dx : 1 ≤ d := by clear * - low' fee hy; omega
          have cost : -25*a+208*d-72*(a%2)+97*i+130*y+130*(a+3*i+1-y-4*Z)+26*(2*R+a+i)  ≤  191 := by
            clear * - ft weak'; omega
          have rr : 0 ≤ 2*R+a+i := by clear * - rl mp; omega
          have tight : 4*Z=a+3*i+1-y := by
            have rough : 108*d-72*(a%2)+72*i+55*y+130*(a+3*i+1-y-4*Z)  ≤  191 := by
              clear * - cost fee rr; omega
            clear * - dx rough lower hi hy
            by_contra ht
            have w : i=0 ∧ y=0 ∧ a+3*i+1-y-4*Z=1 := by omega
            omega
          have minR : 1-y ≤ 2*R+a+i := by clear * - tight rr hy; omega
          have bill : -25*a+208*d-72*(a%2)+97*i+104*y  ≤  165 := by
            clear * - tight cost minR; omega
          clear * - dx tight bill low' hi hy fac hh
          by_cases ix : i=0 <;> by_cases yy : y=0 <;> omega
        clear * - bound mp tiny weak ft rl bs
        omega
    have eq : π₀=4*m+4*i-e := by
      rcases cc with eq|eq|eq
      · clear * - eq ft lower weak kd hm ha hi fee dd rl hy bs mp
        omega
      · exact eq
      · clear * - eq ft lower weak kd hm ha hi fee dd rl hy bs hh mp
        by_cases dx : d= -1 <;> omega
    have tl : -m-i  ≤  T := by clear * - eq he hi ft; omega
    have zl : Z  ≤  m+i := by clear * - eq he hi lower hy; omega
    have pos : 0< Z := by clear * - weak tl hm mp ha dd hi rl bs kk; omega
    have hz := p.denominator
    obtain ⟨u,_⟩ := p.second_companion pos
    have hg : Z  ≤  m+i-g := by
      have cases : Z ≤ -R ∨ Z ≤ m+i-g := by clear * - tl hz u; omega
      rcases cases with hr|hg
      · have only : m=2 ∧ i=0 ∧ d=0 ∧ a=3 := by
          clear * - hr tl zl hi ha hy rl fee hm mp weak kd bs
          by_cases dx : d  ≤  0
          · by_cases sx : a  ≤  1
            · omega
            · by_cases ax : a=3 <;> by_cases it : i=0 <;> omega
          · omega
        clear * - only tl zl bad prod rl bs kk
        omega
      · exact hg
    have q : 117*(k+2*i-m)-26*m+36*a+52*d-18*(a%2)+13*i-18*b+13*R+130*g  ≤  12 := by
      clear * - weak hg tl
      omega
    have extra (aa : a=0) : b  ≤  k+2*i-m := by clear * - aa bs boost hi kk; omega
    have sgn : d≥0 ∨ (d= -1 ∧ i=1 ∧ y=1 ∧ a=0) := by clear * - hi hy fee ha; omega
    by_cases heavy : θ-m < (m+1)/2
    · obtain ⟨pp,f⟩ := hard heavy
      have r0 : 234*(k+2*i-m)-65*m+59*a+130*d-36*(a%2)+13*i-36*b+13*y+286*g  ≤  24 := by
        clear * - q pp ho hθ
        omega
      have endgame : m=2 ∧ i=0 ∧ ((a=0 ∧ d=1 ∧ 0 ≤ R) ∨ (a=3 ∧ d=0 ∧ -2 ≤ R)) := by
        clear * - r0 f hi hy ha fee kd kk bs hm mp g0 sgn extra pp hθ ho
        rcases f with f|f
        · have low : 234*(k+2*i-m)-6*a+130*d-36*(a%2)+78*i-36*b+78*y+26*g  ≤  24 := by
            clear * - f r0; omega
          rcases sgn with ds|ds
          · have rough : 234*(k+2*i-m)+106*d-36*(a%2)+36*i+60*y+26*g  ≤  24 := by
              clear * - low fee bs; omega
            have gzero : g=0 ∧ d=0 ∧ k+2*i=m := by
              have dc : d=0 := by clear * - rough ds hi hy kk g0; omega
              have disc : 0 ≤  -36*(a%2)+36*i+60*y := by
                clear * - dc hi hy fee ha
                by_cases aa : a=0 <;> by_cases yy : y=0 <;> omega
              clear * - rough dc kk g0 disc
              omega
            have main : a=3 ∧ y=1 ∧ i=0 := by
              clear * - low gzero hm mp f hi hy ha fee bs
              by_cases yy : y=0 <;> omega
            clear * - main gzero mp hm f kd pp hθ ho
            omega
          · have hb := extra ds.2.2.2
            clear * - low hb kd ds g0
            omega
        · have low : 702*(k+2*i-m)+177*a+130*d-108*(a%2)+169*i-108*b+39*y+78*g  ≤  202 := by
            clear * - f r0; omega
          have bill : 0  ≤  234*(k+2*i-m)+59*a-36*(a%2)+13*i-36*b := by
            clear * - kd ha hi bs extra
            by_cases aa : a=0 <;> omega
          rcases sgn with ds|ds
          · have dx : d=1 ∧ g=0 := by
              have lift : 0  ≤  702*(k+2*i-m)+177*a-108*(a%2)+169*i-108*b := by
                clear * - bill hi; omega
              have strength : 130*d+78*g  ≤  202 := by clear * - low lift hy; omega
              have mass : -65*m+130*d+286*g  ≤  24 := by clear * - r0 bill hy; omega
              clear * - f strength mass hm mp ds hi g0
              by_cases d0 : d=0
              · have mq : m ≤ 4*g := by clear * - d0 f hi; omega
                omega
              · omega
            have main : m=2 ∧ i=0 := by clear * - dx mp hm f r0 bill hi hy; omega
            have pay : 59*a-36*(a%2)+13*y  ≤  24 := by clear * - r0 main dx bs kd; omega
            clear * - main pay ha hy dx pp hθ ho
            by_cases aa : a=0 <;> omega
          · clear * - bill f r0 hi hy hm mp ds g0
            omega
      clear * - endgame tl zl bad prod bs kk
      omega
    · have lo : (m+1)/2-i  ≤  a+2*R := by clear * - heavy pl; omega
      have bill : 0  ≤  468*(k+2*i-m)+118*a-72*(a%2)+26*i-72*b := by
        clear * - ha hi bs extra kd
        by_cases aa : a=0 <;> omega
      have pay : -91*m+208*d+520*g  ≤  48 := by clear * - bill q lo; omega
      have small : m=2 ∧ d=1 ∧ g=0 := by
        clear * - heavy pay ho hθ hm mp g0 hy
        omega
      clear * - small lo q extra hi ha bs kd
      by_cases aa : a=0 <;> by_cases it : i=0 <;> omega
  linarith only [P]

set_option maxHeartbeats 3200000 in
theorem cutProduct38 (p : Rows) (bs : 0 ≤ b ∧ b ≤ i)
    (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (boost : b=1 → a=0 → m+1 ≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2 ≤ k)
    (ke : k%2=0) (v : ℤ) (prod : R+T-(R+T)%2 ≤ v)
    (tp : 0 ≤ T+k+3*i)
    (prior : 0 ≤ 234*k-260*Z+72*a+104*d-36*(a%2)+780*i-36*b+26*v) :
    0 ≤ 24*k-24*Z+6*a+8*d-a%2+80*i-5*b+4*v := by
  by_contra! bad
  subst G j
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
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
  have fee : a ≤ 4*d+3*y+i := by clear * - fac hh; omega
  have dd : -i ≤ d := by clear * - fee ha hi hy; omega
  have kk : m-2*i ≤ k := by clear * - kd; omega
  have pl := p.polar_lower
  have rl : -m-2*i-2*a ≤ 4*R := by clear * - pl hu hm; omega
  have ft := p.fourth
  have hp := p.quartic
  have he : i ≤ e ∧ e ≤ 1 := by have := p.site; omega
  have pos : 0 < Z := by
    clear * - bad kk hm rl prod tp bs dd hi ha prior ke boost
    by_cases aa : a=0 <;> omega
  obtain ⟨z1,z2⟩ := p.second_companion pos
  have hz := p.denominator
  have h4 : 4*Z ≤ π₀+1-y := by clear * - z2 ft hz hy; omega
  have cc : π₀=a+3*i ∨ π₀=4*m+4*i-e ∨ π₀=2*m+a+2*i-h := by clear * - hp; omega
  have weak : 19*(k+2*i)-24*Z+4*a+8*d+26*i-5*b-a%2 ≤ 3 := by
    clear * - bad kk rl prod tp
    omega
  by_cases zero : m=0
  · have eq : π₀=a+3*i := by clear * - hp hh hi he zero ha; omega
    have d0 : Z ≤ k+3*i ∨ 4*Z ≤ a+3*i := by clear * - eq z2 hz tp hy; omega
    have tight : k+2*i=0 := by
      clear * - weak h4 eq kk zero fee bs hi hy ha
      omega
    by_cases small : i=1 ∧ a=0
    · have nb : b=0 := by clear * - boost bs tight small zero;omega
      clear * - nb h4 pos tp rl bad prod eq hy fee small tight zero
      omega
    have bound : 4*Z-3*i ≤ a := by
      clear * - d0 tight hi ha pos bs boost zero small
      by_cases it : i=0 <;> by_cases aa : a=0 <;> omega
    clear * - bound tight rl prod tp bad fee ha hi bs zero hy
    by_cases it : i=0 <;> by_cases ad : a=4*Z-3*i <;> omega
  rcases cc with aa|mm|bb
  · clear * - weak aa h4 kk hm zero fee bs hi hy ha ke
    omega
  · have tl : -m-i ≤ T := by clear * - mm ft he hi; omega
    have alt : Z ≤ -R ∨ Z+g ≤ m+i := by clear * - z1 tl hz; omega
    rcases alt with hr|hg
    · have zm : Z ≤ m+i := by clear * - h4 mm he hi hy;omega
      have tinyK : k+2*i=2 := by
        have crude : 4*(k+2*i)+i ≤ 10 := by clear * - weak hr rl zm kk hi hy bs fee;omega
        clear * - crude hi kk hm zero ke;omega
      have ap : a ≤ 4 := by clear * - weak zm kk tinyK fee bs hi hy;omega
      clear * - hr rl zm kk ha hi hy bs hm zero prod bad tl tinyK ap fee
      interval_cases a <;> by_cases it : i=0 <;> omega
    · have bill : 24*(k+2*i-m)-4*m+6*a+8*d-a%2+4*i-5*b+24*g+4*R ≤ 3 := by
        clear * - hg tl prod bad;omega
      have ex (az : a=0) : b ≤ k+2*i-m := by clear * - boost az kk bs hi;omega
      by_cases heavy : θ-m < (m+1)/2
      · obtain ⟨pp,f⟩ := hard heavy
        have cost : 24*(k+2*i-m)-6*m+4*a+12*d-a%2+2*i-5*b+28*g+2*y ≤ 3 := by
          clear * - bill pp ho hθ;omega
        rcases f with f|f
        · have cheap : 24*(k+2*i-m)+4*g+4*d+i+2*y ≤ 4 := by clear * - cost f fee bs;omega
          have kt : k+2*i=m ∧ 2≤ m ∧ m%2=0 := by
            clear * - cheap kk hm zero ke dd hi g0 hy;omega
          have constraints : 0 ≤ d ∧ d ≤ 1 ∧ g ≤ 1 := by
            clear * - cheap hi hy ha dd fee cost ex bs kk f g0 kt
            by_cases z : d<0 <;> omega
          have shape : d=0 ∧ g=0 ∧ y=1 ∧ a=3+i ∧ m=2 := by
            clear * - cheap f cost hi hy ha constraints fee bs g0 kt
            obtain ⟨dl,dh,gh⟩ := constraints
            interval_cases d <;> interval_cases g <;> by_cases q : a ≤ 3 <;> omega
          clear * - shape kt pp hθ ho bs hi tl prod hg bad
          by_cases it : i=0 <;> omega
        · have cheap : 24*(k+2*i-m)+4*g+4*d+4*a+6*i-5*b+2*y-a%2 ≤ 7 := by
            clear * - cost f;omega
          have kt : k+2*i=m ∧ 2≤ m ∧ m%2=0 := by
            clear * - cheap kk hm zero ke dd hi g0 hy ha bs;omega
          have constraints : 0 ≤ d ∧ d ≤ 2 ∧ g ≤ 2 := by
            clear * - cheap hi hy ha dd fee cost ex bs kk f g0 kt
            by_cases z : d<0 <;> omega
          have shape : d=1 ∧ g=0 ∧ y=0 ∧ a=0 ∧ i=0 ∧ m=2 := by
            clear * - cheap f cost hi hy ha constraints fee bs g0 kt ex pp hθ ho
            have ap : a ≤ 2 := by clear * - cheap constraints kt hi bs hy g0;omega
            interval_cases a <;> by_cases gg : g=0 <;> by_cases it : i=0 <;> omega
          clear * - shape kt pp hθ ho bs hi tl prod hg bad
          omega
      · have lo : (m+1)/2-i ≤ a+2*R := by clear * - heavy pl;omega
        have cheap : 24*(k+2*i-m)+4*a+4*d-a%2+2*i-5*b+20*g-2*y ≤ 3 := by
          clear * - bill heavy lo hθ ho;omega
        clear * - cheap bill heavy kk lo hi hy ha fee bs hm zero g0 ke ex hθ ho dd
        by_cases aa : a=0 <;> by_cases it : i=0 <;> omega
  · clear * - weak bb h4 kk ha fac hi hy bs he hm zero fee ke hh
    omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitOfNativeCompanionProductScalar6432

-- Source unit NativeCompanionQuotientScalar6432.lean
section UnitOfNativeCompanionQuotientScalar6432
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem shortBound41 (p : Rows) (bs : 0≤ b ∧ b≤ i)
    (g0 : 0≤ g) (gg : g=G) (yy : y=j)
    (at_node : e=1 → y=(if 0< g then 1 else 0) ∧ j=(if 0< G then 1 else 0))
    (rel : l≤2*Z-o) (par : l%2=y) (z0 : 0≤ Z)
    (boost : b=1 → a=0 → m+1≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤ k)
    (ke : k%2=0) (v : ℤ) (prod : (R+T)%2=0) (gd : g-zd-(g-zd)%2 ≤ v) :
    0 ≤ k-2*Z+a+2*d-a%2+6*i-2*b+4*zd+2*v := by

  subst G j
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have hl := p.companion
  have ha := p.leading
  have hh := p.middle
  have hy : 0≤ y ∧ y≤1 := by have := p.source; omega
  have hi : 0≤ i ∧ i≤1 := by have := p.site; omega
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
    by_cases z : 0< Z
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
  · have he : i≤ e ∧ e≤1 := by have := p.site; omega
    have tl : -m-i ≤ T := by clear * - eq he hi ft; omega
    by_cases pos : 0< Z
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

theorem rowQuotient (p : Rows) (bs : 0≤ b ∧ b≤ i)
    (g0 : 0≤ g) (gg : g=G) (yy : y=j)
    (at_node : e=1 → y=(if 0< g then 1 else 0) ∧ j=(if 0< G then 1 else 0))
    (rel : l≤2*Z-o) (par : l%2=y) (z0 : 0≤ Z)
    (boost : b=1 → a=0 → m+1≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤ k)
    (ke : k%2=0) (v : ℤ) (prod : (R+T)%2=0) (gd : g-zd-(g-zd)%2 ≤ v) :
    0 ≤ 8*k-12*Z+3*a+6*d+o-2*(a%2)+31*i-4*b+8*zd+4*v := by

  have sharp := shortBound41 p bs g0 gg yy at_node rel par z0 boost tiny ke v prod gd
  subst G j
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have hl := p.companion
  have ha := p.leading
  have hh := p.middle
  have hy : 0≤ y ∧ y≤1 := by have := p.source; omega
  have hi : 0≤ i ∧ i≤1 := by have := p.site; omega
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
    by_cases z : 0< Z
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
  · have he : i≤ e ∧ e≤1 := by have := p.site; omega
    have tl : -m-i ≤ T := by clear * - eq he hi ft; omega
    by_cases pos : 0< Z
    · have hz := p.denominator
      obtain ⟨u,_⟩ := p.second_companion pos
      have cases : Z≤-R ∨ Z≤-g-T := by clear * - hz u; omega
      rcases cases with hr|hg
      · have zm : Z≤ m+i := by clear * - lower eq he hi hy; omega
        clear * - hr zm hm hi hy ha fee dd rl kk bs weak ho ke boost
        by_cases dp : 0< d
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
          have nonneg : 0≤ d := by clear * - fast hu hθ ho hy; omega
          clear * - fast nonneg boost knot weak ho hy ha bs
          by_cases b1 : b=1
          · have ap : 0< a := by omega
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
  have sharp := shortBound41 p bs g0 gg yy at_node rel par z0 boost tiny ke v prod gd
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
    by_cases z : 0< Z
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
    by_cases pos : 0< Z
    · have hz := p.denominator
      obtain ⟨u,_⟩ := p.second_companion pos
      have cases : Z ≤ -R ∨ Z ≤ -g-T := by clear * - hz u; omega
      rcases cases with hr|hg
      · have zm : Z ≤ m+i := by clear * - lower eq he hi hy; omega
        clear * - hr zm hm hi hy ha fee dd rl kk bs weak ho ke boost rel
        by_cases dp : 0< d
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
          · have ap : 0< a := by omega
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
end UnitOfNativeCompanionQuotientScalar6432

-- Source unit NativeCompanionLogScalar6432.lean
section UnitOfNativeCompanionLogScalar6432
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem rowLog (p : Rows) (bs : 0≤ b ∧ b≤ i)
    (g0 : 0≤ g) (gg : g=G) (yy : y=j)
    (at_node : e=1 → y=(if 0< g then 1 else 0) ∧ j=(if 0< G then 1 else 0))
    (rel : l≤2*Z-o) (par : l%2=y) (z0 : 0≤ Z)
    (boost : b=1 → a=0 → m+1≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤ k)
    (v J W H : ℤ) (hn : 0≤ H)
    (je : 2*J=o-l+2*zd-2*a) (we : 2*W=k-2*a+4*H)
    (ge : (g-zd)%2=0) (dw : W-W%2-J-g+zd≤ v) (dj : -(J%2)≤ v) :
    0 ≤ k-l+d+5*i-b+zd+v := by
  subst G j
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have hl := p.companion
  have ha := p.leading
  have hh := p.middle
  have hy : 0≤ y ∧ y≤1 := by have := p.source; omega
  have hi : 0≤ i ∧ i≤1 := by have := p.site; omega
  have ho := p.second_factor
  have hf := p.factor
  have hθ := p.wronskian
  have den := p.denominator
  clear * - hm hu kd hl ha hh hy hi ho hf hθ den hn je we dw dj bs boost
  by_cases light : l≤2*i
  · clear * - light hm kd ha hh hy hi ho hf bs boost den je dj
    by_contra bad
    have dd : -i ≤ d := by clear * - ha hh hy hi ho hf; omega
    have low : -2*i ≤ k := by omega
    have even : l%2=y := by clear * - je ho hy; omega
    by_cases i0 : i=0
    · have c : l=0 ∧ d=0 ∧ zd=0 := by clear * - bad dj low light i0 dd bs den; omega
      have a0 : a=0 := by clear * - i0 c even ho hf ha hh; omega
      omega
    · by_cases neg : d<0
      · have c : y=1 ∧ a=0 := by clear * - neg ho hf hy hi ha hh; omega
        by_cases b1 : b=1
        · have hb := boost b1 c.2
          omega
        · omega
      · have c : k= -2 ∧ b=1 ∧ l=2 ∧ d=0 ∧ zd=0 := by
          clear * - bad dj low light neg hi bs den i0; omega
        have a1 : a=1 := by
          have hb := boost c.2.1
          clear * - c hb hm hi even ho hf hh ha; omega
        omega
  · have high : l ≤ 2*m-θ+2*i := by omega
    by_contra bad
    have bound : m+2*i+3*(k+2*i-m)+2*d < 2*b+2 := by
      clear * - high bad den hn je we dw ho hθ
      omega
    have m0 : 0< m := by clear * - light high hu; omega
    have dd : 0 ≤ d+y := by
      have he : i ≤ 1 := by omega
      clear * - hh hf ho he ha hy
      omega
    clear * - bound m0 dd hf ho hh ha hy kd hi we bs boost
    have low : m ≤ k+2*i := by omega
    have eq : m=k+2*i := by omega
    omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitOfNativeCompanionLogScalar6432

-- Source unit NativeCompanionNonzeroScalar6432.lean
section UnitOfNativeCompanionNonzeroScalar6432
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem rowNonzero (p : Rows) (bs : 0≤ b ∧ b≤ i) (g0 : 0≤ g) (G0 : 0≤ G)
    (at_node : e=1 → y=(if 0< g then 1 else 0) ∧ j=(if 0< G then 1 else 0))
    (par : l%2=j) (z0 : 0≤ Z) (boost : b=1 → a=0 → m+1≤ k+2*i)
    (P wp : ℤ) (wp0 : 0≤ wp) (cross : P=d+2*wp)
    (pay : g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2 ≤ P) :
    0 ≤ 6*k-4*l-2*Z+a+11*d-4*o-a%2+28*i-6*b+3*P := by
  have si := p.site
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have hl := p.companion
  have ha := p.leading
  have hh := p.middle
  have hy := p.source
  have hj := p.second_source
  have ho := p.second_factor
  have hf := p.factor
  have hθ := p.wronskian
  have hq := p.second_wronskian
  have den := p.denominator
  have pol := p.polar
  have pl := p.polar_lower
  have lead := p.leading_odd
  have hp := p.quartic
  have ft := p.fourth
  have zz := p.second_companion
  clear p
  grind (splits := 35) (liaSteps := 50000) -ring

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitOfNativeCompanionNonzeroScalar6432

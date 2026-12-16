import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

-- Source unit Local46P.lean
section UnitOfLocal46P
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem row46P (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (bs : 0 ≤ b ∧ b ≤ i) (at_node : e=1 → y=(if 0 < g then 1 else 0))
    (rel : l ≤ 2*Z-o) (par : l%2=y) (z0 : 0 ≤ Z)
    (boost : b=1 → a=0 → m+1 ≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2 ≤ k)
    (hn : 0 ≤ H) (hc : H+i≤1) (ex : 0 ≤ Ex) (hex : H≤ Ex) (site : e=1 → i=0 → 0< a → 1 ≤ Ex)
    (tp : 0 ≤ T+k+3*i) (ro : -π₀-1+e ≤ 4*R)
    (one : b=1 → a=1 → k= -2 → 0≤ R)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q)
    (even : k%2=0) (pay : R+T-(R+T)%2≤ v) :
    0 ≤ 9*k-4*Z+3*a+2*d-a%2+30*i-2*b+4*v := by
  subst G j
  have ha := p.leading
  have hh := p.middle
  have hf := p.factor
  have ho := p.second_factor
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have hl := p.companion
  have hθ := p.wronskian
  have hq := p.second_wronskian
  have hz := p.denominator
  have hp := p.quartic
  have ft := p.fourth
  have pl := p.polar_lower
  have po := p.polar
  have bo := p.leading_odd
  have pc := p.second_companion
  have pe := p.parity37
  have hy : 0≤ y ∧ y≤1 := by have := p.source; omega
  have hi : 0≤ i ∧ i≤ e ∧ e≤1 := by have := p.site; omega
  have fac : a+h=4*d+3*y := by clear * - hf ho; omega
  have fee : a≤4*d+3*y+i := by clear * - fac hh; omega
  have dd : -i≤ d := by clear * - fee ha hi hy; omega
  have kk : m-2*i≤ k := by clear * - kd; omega
  have az : a%2≤ a := by clear * - ha; omega
  have cheap : a%2≤ d+y+i := by clear * - fee ha hi hy; omega
  have rl : -m-2*i-2*a ≤ 4*R := by clear * - pl hu hm; omega
  have h4 : 0< Z → 4*Z≤π₀+1-y := by
    intro pos
    have := (pc pos).2
    clear * - this ft hz hy; omega
  have k2 : k%2=0 := by clear * - even; omega
  have bt : a=0 → b≤ k+2*i-m := by clear * - kk boost hi bs; omega
  have simple : a%2≤1 := by omega
  have sq : π₀≤2*m+a+3*i ∨ π₀=4*m+4*i-e := by clear * - hm hh hp; omega
  have price : 4*R+4*T-4 ≤ 4*v := by clear * - pay; omega
  have ex0 : 0≤ Ex := ex
  have z4 : 4*Z ≤ π₀+1-y := by
    by_cases pos : 0< Z
    · exact h4 pos
    · clear * - hp ha hi hy pos; omega
  by_contra! bad
  rcases sq with light|heavy
  · have mcase : k+2*i=m ∧ (m=0 ∨ m=2) := by
      clear * - bad kk z4 ft ro price light simple az dd hi hy bs ex0 ha k2 hm
      omega
    have zr : 4*Z ≤ 2*m+a+3*i+1-y := by clear * - light z4;omega
    have rr : 4*R ≥ -(2*m+a+3*i)-1+e := by clear * - light ro;omega
    have tr : 4*T ≥ -(2*m+a+3*i)-1 := by clear * - light ft;omega
    have ne : a=0 → b=0 := by clear * - bs bt mcase;omega
    clear * - bad mcase zr rr tr rl az simple ne pay hi hy bs ex0 ha fee fac tiny z0 dd
    obtain ⟨eqm,w|w⟩ := mcase <;> subst m <;> rcases (show i=0 ∨ i=1 by clear * - hi; omega) with rfl|rfl <;> grind (liaSteps := 4500) -ring
  · have tz : -m-i ≤ T := by clear * - heavy ft hi; omega
    have zz : Z ≤ m+i := by clear * - heavy z4 hi hy; omega
    have top : k+2*i=m := by
      clear * - bad kk zz tz rl price az dd hi bs ex0
      omega
    have kk2 : m%2=0 := by clear * - top k2; omega
    have ne : a=0 → b=0 := by clear * - bs bt top; omega
    have bound : 0≤2*d+(2*i-2*b) := by clear * - dd hi bs ne fee ha hy;omega
    have d1 : a+2*d≤4 := by
      clear * - bad top zz tz rl price simple hi bs ex0; omega
    have rem : 4*R+m+2*i+2*a≤2 := by
      clear * - bad top zz tz rl price az bound bs hi ex0 k2; omega
    have boost4 : Z=m+i ∧ T= -m-i ∧ (R+T)%2=1 := by
      clear * - bad top zz tz rl price az bound bs hi ex0 k2 pay; omega
    have alt : Z=0 ∨ Z≤ -R ∨ Z≤ -g-T := by
      by_cases pos : 0< Z
      · have := (pc pos).1
        clear * - this hz; omega
      · clear * - z0 pos;omega
    have gg : 2*R≥2*d+2*y-2*g-2*a ∨ 4*R≥2*y-8*g-2*a+m-2 := by
      clear * - bo hq ho hθ
      by_cases z : 0<θ-(m+1)/2-a <;> omega
    have rr : 2*R≥(m+1)/2-i-a ∨ 2*R≥2*d+y+2*g-m-i-a := by clear * - pl hθ ho; omega
    have qlo : -m-i ≤ R := by clear * - heavy ro hi;omega
    have hu' : m≤4*d+2*y+4*g := by clear * - hu hθ ho;omega

    have pos : 0< Z := by clear * - bad top ne boost4 bs bound price qlo pay az z0 hm hi;omega
    have gzero : g=0 := by clear * - alt pos qlo g0 boost4;omega
    have narrow : 0≤ d ∧ d≤2 := by clear * - hu' gzero d1 hm hy ha;omega
    clear * - bad top boost4 ne bound pay gzero qlo narrow gg rr hu' kk2 hi hy bs fee ha d1 hm
    subst g
    obtain ⟨dl,dh⟩ := narrow
    interval_cases d <;> grind (liaSteps := 6500) -ring

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitOfLocal46P

-- Source unit Local46E.lean
section UnitOfLocal46E
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem row46E (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (bs : 0 ≤ b ∧ b ≤ i) (at_node : e=1 → y=(if 0 < g then 1 else 0))
    (rel : l ≤ 2*Z-o) (par : l%2=y) (z0 : 0 ≤ Z)
    (boost : b=1 → a=0 → m+1 ≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2 ≤ k)
    (hn : 0 ≤ H) (hc : H+i≤1) (ex : 0 ≤ Ex) (hex : H≤ Ex) (site : e=1 → i=0 → 0< a → 1 ≤ Ex)
    (tp : 0 ≤ T+k+3*i) (ro : -π₀-1+e ≤ 4*R)
    (one : b=1 → a=1 → k= -2 → 0≤ R)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q)
    (even : (k+2*a)%4=0) (eq : 2*U=R-T) (pay : T+U-U%2≤ v) :
    0 ≤ 9*k-4*Z+4*a-2*(a%2)+32*i-4*b+8*v+4*Ex := by
  subst G j
  have ha := p.leading
  have hh := p.middle
  have hf := p.factor
  have ho := p.second_factor
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have hl := p.companion
  have hθ := p.wronskian
  have hq := p.second_wronskian
  have hz := p.denominator
  have hp := p.quartic
  have ft := p.fourth
  have pl := p.polar_lower
  have po := p.polar
  have bo := p.leading_odd
  have pc := p.second_companion
  have pe := p.parity37
  have hy : 0≤ y ∧ y≤1 := by have := p.source; omega
  have hi : 0≤ i ∧ i≤ e ∧ e≤1 := by have := p.site; omega
  have fac : a+h=4*d+3*y := by clear * - hf ho; omega
  have fee : a≤4*d+3*y+i := by clear * - fac hh; omega
  have dd : -i≤ d := by clear * - fee ha hi hy; omega
  have kk : m-2*i≤ k := by clear * - kd; omega
  have az : a%2≤ a := by clear * - ha; omega
  have cheap : a%2≤ d+y+i := by clear * - fee ha hi hy; omega
  have rl : -m-2*i-2*a ≤ 4*R := by clear * - pl hu hm; omega
  have h4 : 0< Z → 4*Z≤π₀+1-y := by
    intro pos
    have := (pc pos).2
    clear * - this ft hz hy; omega
  have k2 : k%2=0 := by clear * - even; omega
  have bt : a=0 → b≤ k+2*i-m := by clear * - kk boost hi bs; omega
  have simple : a%2≤1 := by omega
  have sq : π₀≤2*m+a+3*i ∨ π₀=4*m+4*i-e := by clear * - hm hh hp; omega
  have price : 4*R+4*T-8 ≤ 8*v := by clear * - pay eq; omega
  have ex0 : 0≤ Ex := ex
  have z4 : 4*Z ≤ π₀+1-y := by
    by_cases pos : 0< Z
    · exact h4 pos
    · clear * - hp ha hi hy pos; omega
  by_contra! bad
  rcases sq with light|heavy
  · have mcase : k+2*i=m ∧ (m=0 ∨ m=2) := by
      clear * - bad kk z4 ft ro price light simple az dd hi hy bs ex0 ha k2 hm
      omega
    have zr : 4*Z ≤ 2*m+a+3*i+1-y := by clear * - light z4;omega
    have rr : 4*R ≥ -(2*m+a+3*i)-1+e := by clear * - light ro;omega
    have tr : 4*T ≥ -(2*m+a+3*i)-1 := by clear * - light ft;omega
    have ne : a=0 → b=0 := by clear * - bs bt mcase;omega
    clear * - bad mcase zr rr tr rl az simple ne pay hi hy bs ex0 ha eq even
    obtain ⟨eqm,w|w⟩ := mcase <;> subst m <;> rcases (show i=0 ∨ i=1 by clear * - hi; omega) with rfl|rfl <;> omega
  · have tz : -m-i ≤ T := by clear * - heavy ft hi; omega
    have zz : Z ≤ m+i := by clear * - heavy z4 hi hy; omega
    have top : k+2*i=m := by
      clear * - bad kk zz tz rl price az dd hi bs ex0
      omega
    have kk2 : m%2=0 := by clear * - top k2; omega
    have ne : a=0 → b=0 := by clear * - bs bt top; omega
    have bound : 0≤2*d+(2*i-2*b) := by clear * - dd hi bs ne fee ha hy;omega
    have d1 : a≤4 := by
      clear * - bad top zz tz rl price simple hi bs ex0; omega
    have rem : 4*R+m+2*i+2*a≤6 := by
      clear * - bad top zz tz rl price az bound bs hi ex0 k2; omega
    have boost4 : m+i-1≤ Z ∧ T≤1-m-i ∧ U%2=1 := by
      clear * - bad top zz tz rl price az bound bs hi ex0 k2 pay eq; omega
    have alt : Z=0 ∨ Z≤ -R ∨ Z≤ -g-T := by
      by_cases pos : 0< Z
      · have := (pc pos).1
        clear * - this hz; omega
      · clear * - z0 pos;omega
    have gg : 2*R≥2*d+2*y-2*g-2*a ∨ 4*R≥2*y-8*g-2*a+m-2 := by
      clear * - bo hq ho hθ
      by_cases z : 0<θ-(m+1)/2-a <;> omega
    have rr : 2*R≥(m+1)/2-i-a ∨ 2*R≥2*d+y+2*g-m-i-a := by clear * - pl hθ ho; omega
    have qlo : -m-i ≤ R := by clear * - heavy ro hi;omega
    have hu' : m≤4*d+2*y+4*g := by clear * - hu hθ ho;omega

    have rr4 : 4*R+m+2*i+2*a=0 ∨ 4*R+m+2*i+2*a=4 := by clear * - top even rem rl;omega
    have rare : a=1 → i=0 → m≥2 → 1≤ Ex := by
      intro one io big
      by_cases eo : e=0
      · have := pe (by omega) (by omega)
        clear * - this one io kk2 eo;omega
      · exact site (by omega) io (by omega)
    clear * - bad top zz tz rl price az hi bs ex0 d1 kk2 ne hm fee ha hy rem boost4
      alt gg rr pay eq even g0 qlo hu' rr4 rare
    rcases rr4 with r|r <;> rcases alt with a0|a0|a0 <;> grind (liaSteps := 4200) -ring

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitOfLocal46E

-- Source unit Local46FB.lean
section UnitOfLocal46FB
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem row46FB (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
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
    0 ≤ 3*k-l-2*Z+a+6*d-3*o-a%2+10*i+zd+2*H := by
  subst G j
  have ha := p.leading
  have hh := p.middle
  have hf := p.factor
  have ho := p.second_factor
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have hl := p.companion
  have hθ := p.wronskian
  have hq := p.second_wronskian
  have hz := p.denominator
  have hp := p.quartic
  have ft := p.fourth
  have pl := p.polar_lower
  have po := p.polar
  have bo := p.leading_odd
  have pc := p.second_companion
  have pe := p.parity37
  have hy : 0≤ y ∧ y≤1 := by have := p.source; omega
  have hi : 0≤ i ∧ i≤ e ∧ e≤1 := by have := p.site; omega
  have fac : a+h=4*d+3*y := by clear * - hf ho; omega
  have fee : a≤4*d+3*y+i := by clear * - fac hh; omega
  have dd : -i≤ d := by clear * - fee ha hi hy; omega
  have kk : m-2*i≤ k := by clear * - kd; omega
  have az : a%2≤ a := by clear * - ha; omega
  have cheap : a%2≤ d+y+i := by clear * - fee ha hi hy; omega
  have rl : -m-2*i-2*a ≤ 4*R := by clear * - pl hu hm; omega
  have h4 : 0< Z → 4*Z≤π₀+1-y := by
    intro pos
    have := (pc pos).2
    clear * - this ft hz hy; omega
  have congr : (o+2*zd-l-k-4*H)%8=0 := by clear * - angle tilt go;omega
  have tight : 4*Z≤π₀+1-y := by
    by_cases hz : 0< Z
    · exact h4 hz
    · clear * - hz hp hy ha hi;omega
  have budget : 0≤2*d+y+i := by clear * - fee ha hy hi;omega
  by_contra! bad
  have cut : 3*k-l-2*Z+a-a%2-3*y+10*i+zd+2*H<0 := by clear * - bad ho;omega
  have nlight : ¬ 4*Z≤2*m+a+3*i+1-y := by
    intro cost
    have ub : k+2*i+2*(k+2*i-m)+i+2*d+zd+2*H≤ a%2+y := by
      clear * - cut rel ho cost;omega
    have cp : -7≤ o+2*zd-l-k-4*H ∧ o+2*zd-l-k-4*H≤7 := by
      clear * - cost kk hm ha fee hi hy hz hn rel ho cut ub dd;omega
    have zero : o+2*zd-l-k-4*H=0 := by clear * - cp congr;omega
    clear * - cost kk hm ha fee hi hy hz hn rel ho cut ub dd zero
    by_cases hj : y=0 <;> by_cases hi2 : i=0 <;> first | omega | grind (liaSteps := 2600) -ring
  have heavy : π₀=4*m+4*i-e := by clear * - hp hm hh nlight tight;omega
  have ztop : Z≤ m+i := by clear * - heavy tight hi hy;omega
  have zpos : 0< Z := by clear * - nlight hm ha hy hi;omega
  have eq := pole zpos
  have deficit : 3*(k+2*i-m)+4*(m+i-Z-g)+a-a%2+2*d-2*y+zd+2*H< m-4*g := by
    clear * - eq cut ho;omega
  by_cases no : l≤2*i
  · have ub : k+2*i≤2 ∧ d≤2 := by clear * - no ztop kk cut hi hy hz hn az ho eq;omega
    clear * - no ztop kk hm ha fee hi hy hz hn eq ho congr cut ub dd
    by_cases hj : y=0 <;> by_cases hi2 : i=0 <;> first | omega | grind (liaSteps := 2600) -ring
  have mz : Z+g≤ m+i := by clear * - hl hθ no eq;omega
  have high : 2*θ<3*m := by
    by_contra! h
    have slim : m≤5 ∧ g≤1 ∧ k+2*i≤5 := by clear * - deficit mz kk hθ ho h hm az hz hn hy g0;omega
    have ce : 4*Z≤4*m+4*i-e+1-y := by clear * - heavy tight;omega
    have parity : a+e-i< m → (a+e-i-m)%2=0 := fun x => pe (by clear * - ha hi x;omega) x
    have eq1 : o+2*zd-l-k-4*H=0 := by
      clear * - slim mz deficit kk dd hm ha az hi hy hz hn hθ ho congr eq h g0 fee
      omega
    clear * - slim mz deficit kk dd hm ha hi hy hz hn hθ ho eq1 eq h g0 parity fee ce even
    have c0 : m=2 ∧ i=0 ∧ e=0 ∧ k=2 ∧ a≤1 := by
      clear * - slim mz deficit kk dd hm ha hi hy hz hn hθ ho eq1 eq h g0 fee ce
      by_cases hg : g=0 <;> by_cases hj : y=0 <;> first | omega | grind (liaSteps := 3500) -ring
    have := parity (by clear * - c0;omega)
    omega
  have pol : θ-m-i-a=2*R := po (by clear * - high;omega)
  have lower : m+y+i-a≤4*g ∨ 3*m+2*e-4*d-2≤12*g := by
    clear * - pol sharp hθ ho hq
    by_cases pos : 0<θ-(m+1)/2-a-e+i <;> omega
  have dist : (m+i-Z-g)%4=0 := by clear * - eq tilt pol hθ;omega
  have rem : (k+2*m+2*i+4*H-4*d-2*y-4*g)%8=0 := by clear * - angle pol hθ ho;omega
  have parity : a+e-i< m → (a+e-i-m)%2=0 := fun x => pe (by clear * - ha hi x;omega) x
  have polpar : (y-m-i-a)%2=0 := by clear * - pol hθ ho;omega
  rcases lower with low|low
  · have eq1 : k+2*i=m ∧ d≤0 := by clear * - deficit kk mz hi hy hz hn fee ha low;omega
    clear * - low eq1 deficit kk rem mz hi hy ha hz hn fee dd
    omega
  have eq1 : k+2*i=m ∧ d≤3 := by clear * - deficit kk mz hi hy hz hn fee ha low;omega
  clear * - low eq1 deficit kk polpar parity rem mz hi hy ha hz hn fee hm dd
  have simple : 3*(m-4*g)+4*H-4*d-2*y=0 := by
    clear * - low eq1 deficit rem mz hi hy ha hz hn fee dd
    omega
  by_cases par0 : a+e-i< m
  · have := parity par0
    have hy1 : e=y := by clear * - polpar this hy hi;omega
    omega
  by_cases hj : y=0 <;> omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitOfLocal46FB

-- Source unit Local46FA.lean
section UnitOfLocal46FA
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem row46FA (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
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
    0 ≤ 9*k-12*Z+2*a+4*d+28*i := by
  subst G j
  have ha := p.leading
  have hh := p.middle
  have hf := p.factor
  have ho := p.second_factor
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have hl := p.companion
  have hθ := p.wronskian
  have hq := p.second_wronskian
  have hz := p.denominator
  have hp := p.quartic
  have ft := p.fourth
  have pl := p.polar_lower
  have po := p.polar
  have bo := p.leading_odd
  have pc := p.second_companion
  have pe := p.parity37
  have hy : 0≤ y ∧ y≤1 := by have := p.source; omega
  have hi : 0≤ i ∧ i≤ e ∧ e≤1 := by have := p.site; omega
  have fac : a+h=4*d+3*y := by clear * - hf ho; omega
  have fee : a≤4*d+3*y+i := by clear * - fac hh; omega
  have dd : -i≤ d := by clear * - fee ha hi hy; omega
  have kk : m-2*i≤ k := by clear * - kd; omega
  have az : a%2≤ a := by clear * - ha; omega
  have cheap : a%2≤ d+y+i := by clear * - fee ha hi hy; omega
  have rl : -m-2*i-2*a ≤ 4*R := by clear * - pl hu hm; omega
  have h4 : 0< Z → 4*Z≤π₀+1-y := by
    intro pos
    have := (pc pos).2
    clear * - this ft hz hy; omega
  clear * - hi hy ha hh hm kd hl hz ho hf hθ hq po bo ft pc hp angle pole fac fee dd kk az h4
  grind (liaSteps := 48000) (splits := 65) -ring

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitOfLocal46FA

-- Source unit Local46FC.lean
section UnitOfLocal46FC
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem row46FC (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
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
    0 ≤ 9*k-12*Z+2*a+4*d+30*i-2*(a%2)+2*H := by
  have first := row46FA p g0 gg yy bs at_node rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go angle tilt pole
  by_contra! bad
  have special : a%2=1 ∧ i=0 ∧ H=0 ∧ 9*k-12*Z+2*a+4*d+28*i=0 := by
    have := p.site
    clear * - first bad this hn even;omega
  obtain ⟨odd,i0,h0,fe⟩ := special
  subst G j
  have ha := p.leading
  have hh := p.middle
  have hf := p.factor
  have ho := p.second_factor
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have hl := p.companion
  have hθ := p.wronskian
  have hq := p.second_wronskian
  have hz := p.denominator
  have hp := p.quartic
  have ft := p.fourth
  have pl := p.polar_lower
  have po := p.polar
  have bo := p.leading_odd
  have pc := p.second_companion
  have pe := p.parity37
  have hy : 0≤ y ∧ y≤1 := by have := p.source; omega
  have hi : 0≤ i ∧ i≤ e ∧ e≤1 := by have := p.site; omega
  have fac : a+h=4*d+3*y := by clear * - hf ho; omega
  have fee : a≤4*d+3*y+i := by clear * - fac hh; omega
  have dd : -i≤ d := by clear * - fee ha hi hy; omega
  have kk : m-2*i≤ k := by clear * - kd; omega
  have az : a%2≤ a := by clear * - ha; omega
  have cheap : a%2≤ d+y+i := by clear * - fee ha hi hy; omega
  have rl : -m-2*i-2*a ≤ 4*R := by clear * - pl hu hm; omega
  have h4 : 0< Z → 4*Z≤π₀+1-y := by
    intro pos
    have := (pc pos).2
    clear * - this ft hz hy; omega
  subst i H
  have zpos : 0< Z := by clear * - fe odd ha hm kk dd; omega
  have k2 : k%4=2 := by clear * - even odd;omega
  have loss := pole zpos
  have p4 := h4 zpos
  have tall : π₀≤2*m+a ∨ π₀=4*m-e := by clear * - hm hh hp; omega
  obtain ⟨h1,h2⟩ := pc zpos
  rcases tall with light|heavy
  · have slim : k≤1 := by
      clear * - light fee fe kk hm odd p4 hy ha
      omega
    clear * - slim kk hm k2;omega
  · have bound : 2*a+4*d≤3*k := by clear * - p4 heavy fe kk hi hy;omega
    have mz : Z≤ m := by clear * - heavy p4 hy hi;omega
    have apos : 1≤ a := by clear * - odd ha;omega
    have near : Z+g≤ m := by
      have lpos : 0< l := by clear * - loss fe ho mz kk hy apos k2 hm; omega
      clear * - lpos hl hθ loss;omega
    have nz : ¬ (m=k ∧ a=1 ∧ e=0) := by
      rintro ⟨eqm,ea,ez⟩
      have ge : 2≤ k := by clear * - hm kk k2;omega
      have par := pe (by clear * - ge eqm;omega) (by clear * - ge eqm ea ez;omega)
      clear * - par eqm ea ez k2;omega
    have hhg : 2*θ < 3*m := by
      by_contra! hge
      have edge : m=k ∧ a=1 ∧ y=1 ∧ g=0 := by
        clear * - hge near fe kk mz hy apos ho hθ g0
        omega
      have eo : e=1 := by clear * - edge nz hi;omega
      have y0 := at_node eo
      clear * - edge y0;omega
    have pol := po (by clear * - hhg; omega)
    have either : m+y-a≤4*g ∨ 3*m-4*d+2*e-2≤12*g := by
      clear * - pol sharp hθ ho hq
      by_cases pos : 0<θ-(m+1)/2-a-e <;> omega
    rcases either with case1|case2
    · have eq : k=m ∧ 4*g=m+y-a := by
        clear * - case1 near kk fe fee;omega
      clear * - eq pol k2 hθ ho angle fee fe near kk case1
      omega
    · clear * - case2 near fe kk apos nz hi
      omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitOfLocal46FC

-- Source unit RootA46.lean
section UnitOfRootA46
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e


section
variable {r s D u : ℤ}

theorem heavy46RA (ha : 0 ≤ a) (fee : a ≤ 4*d+3*y+i) (hi : 0 ≤ i ∧ i ≤ e ∧ e ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) (bs : 0 ≤ b ∧ b ≤ i) (boost : b=1 → a=0 → 0< D)
    (cut : r ≤ a-y-i ∨ 3*r ≤ 4*d+2-2*e)
    (se : 0 ≤ s ∧ s ≤ 3) (du : 0 ≤ D ∧ 0 ≤ u) (even : (r+D-2*i+2*a)%4=0)
    (flat : (6*s+r+2*d+y+i-a-2*u)%8=0)
    (pm : a+e-i< r+4*s → (a+e-i-r)%2=0)
    (node : e=1 → y=0 → s=0 ∧ 0< r)
    (first : s=1 → 6*d+y-3*r+3*a-4*(a%2)+3*i-10*b+4*D+6*u < -4)
    (left : 6*d+y-3*r+3*a-4*(a%2)+3*i-10*b+4*D+6*u < 4*s)
    (right : 6*d+y-3*r+3*a-4*(a%2)+3*i-10*b+4*D+6*u < 4*(4-s)) :
    False := by
  have top : 6*d+y-3*r+3*a-4*(a%2)+i-8*b+4*D+6*u < 8 := by
    clear * - left right bs; omega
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
  · have cap : d≤2 ∧ a≤12 ∧ u≤3 ∧ D≤5 ∧ -8≤ r ∧ r≤12 := by
      clear * - ha fee hi hy bs du h top blo apr
      by_cases it : i=0 <;> by_cases yt : y=0 <;> by_cases aa : a=0 <;> omega
    have de : d= -1 ∨ d=0 ∨ d=1 ∨ d=2 := by clear * - cap blo hi; omega
    clear pm
    rcases ss with ns|ns|ns|ns <;> by_cases yi : y=0 <;> by_cases ii : i=0 <;>
      rcases de with de|de|de|de <;> grind (liaSteps := 980) -ring
  · have cap : d≤10 ∧ a≤8 ∧ u≤4 ∧ D≤6 ∧ -9≤ r ∧ r≤14 := by
      clear * - ha fee hi hy bs du h top blo apr
      by_cases it : i=0 <;> by_cases yt : y=0 <;> by_cases aa : a=0 <;> omega
    have exc : e=0 → a=1 → r=2 → False := by
      intro ee aa rr
      have q := pm (by clear * - ee aa rr hi se; omega)
      clear * - q ee aa rr hi; omega
    have de : d= -1 ∨ d=0 ∨ d=1 ∨ d=2 ∨ 3≤ d := by clear * - blo hi; omega
    clear pm
    rcases ss with ns|ns|ns|ns <;> by_cases yi : y=0 <;> by_cases ii : i=0 <;>
      first | grind (liaSteps := 2400) -ring | rcases de with de|de|de|de|de <;> grind (liaSteps := 4200) -ring
end

theorem row46RA (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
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
    0 ≤ 2*k-3*Z+2*a+2*d-2*(a%2)+9*i-5*b+4*zd+2*v+R := by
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
  have br : 2*k-3*Z+2*d+2*a-2*(a%2)+8*i-4*b+R < 0 := by
    clear * - bad hr hz bs; omega
  have root0 (mm : m=0) : -a-3*i-1+e ≤ 4*R := by
    have q := p.quartic
    clear * - ro q mm hi hh ha; omega
  have noleft (sl : Z≤ -R) (zm : Z≤ m+i ∨ 4*Z≤2*m+a+3*i+1-y) : False := by
    have cap : m≤8 ∧ k+2*i≤10 ∧ o≤8 ∧ a≤18 := by
      clear * - br sl rl low hm hi bs cheap ha fee ho hy apr; omega
    clear * - cap br sl zm rl kd hm hi bs cheap ha fee ho hy apr even one boost root0
    by_cases ii : i=0 <;> by_cases yy : y=0 <;> by_cases aa : a=0 <;>
      grind (liaSteps := 2600) -ring
  have pos : 0< Z := by
    by_contra! zz
    apply noleft _ (Or.inl (by clear * - hm hi zz; omega))
    clear * - br low hm hi bs cheap apr zz dd boost even fee hy ha
    omega
  have hp := p.quartic
  have ft := p.fourth
  obtain ⟨h1,h2⟩ := p.second_companion pos
  have h4 : 4*Z ≤ π₀+1-y := by clear * - h2 ft hz hy; omega
  have cc : π₀≤2*m+a+3*i ∨ π₀=4*m+4*i-e := by clear * - hp hm hh; omega
  have parity := p.parity37
  have right : Z+g≤ -T := by
    rcases le_max_iff.mp h1 with h|h
    · exfalso
      apply noleft (by clear * - h hz; omega)
      clear * - h4 cc hy hi; omega
    · clear * - h; omega
  rcases cc with aa|mm
  · have t1 : -2*m-a-3*i-1≤4*T := by clear * - aa ft; omega
    have r1 : -2*m-a-3*i-1+e≤4*R := by clear * - aa ro; omega
    clear * - t1 r1 right g0 br ha fee hy hi hm ho kd bs dd low pos flat even one boost rl
    by_cases ii : i=0 <;> by_cases yy : y=0 <;> by_cases aa : a=0 <;>
      grind (liaSteps := 4000) -ring
  · have tl : -m-i ≤ T := by clear * - mm ft hi; omega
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
      apply heavy46RA ha fee hi hy bs bt cu se du ev fl pm nd
      · intro hs
        have hs1 := hfirst hs
        unfold r D u; clear * - bad hs1 right pp ho hθ; omega
      · unfold r s D u; clear * - bad hr right pp ho hθ hz go; omega
      · unfold r s D u; clear * - bad hr right pp ho hθ hz go; omega
    · have r0 : (m+1)/2-i≤ a+2*R := by clear * - pl heavy; omega
      have cap : m≤16 ∧ k+2*i≤18 ∧ a≤8 ∧ g≤6 := by
        clear * - hg low hm bs hi ha hy ho hθ heavy r0 br g0 pos
        by_cases it : i=0 <;> by_cases aa : a=0 <;> omega
      clear * - cap hg right tl hm bs hi ha hy ho hθ heavy r0 br g0 pos flat even one boost fee kd rl
      by_cases it : i=0 <;> by_cases yt : y=0 <;> by_cases aa : a=0 <;>
        grind (liaSteps := 11000) -ring

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitOfRootA46

-- Source unit RootB46.lean
section UnitOfRootB46
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e


section
variable {r s D u : ℤ}

theorem heavy46RB (ha : 0 ≤ a) (fee : a ≤ 4*d+3*y+i) (hi : 0 ≤ i ∧ i ≤ e ∧ e ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) (bs : 0 ≤ b ∧ b ≤ i) (boost : b=1 → a=0 → 0< D)
    (cut : r ≤ a-y-i ∨ 3*r ≤ 4*d+2-2*e)
    (se : 0 ≤ s ∧ s ≤ 3) (du : 0 ≤ D ∧ 0 ≤ u) (even : (r+D-2*i+2*a)%4=0)
    (flat : (6*s+r+2*d+y+i-a-2*u)%8=0)
    (pm : a+e-i< r+4*s → (a+e-i-r)%2=0)
    (node : e=1 → y=0 → s=0 ∧ 0< r)
    (left : 4*d+y-2*r+2*a-3*(a%2)+2*i-b+3*D+5*u < 3*s)
    (right : 4*d+y-2*r+2*a-3*(a%2)+2*i-b+3*D+5*u < 3*(4-s)) :
    False := by
  have top : 4*d+y-2*r+2*a-3*(a%2)+i+3*D+5*u < 6 := by
    clear * - left right bs; omega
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
  · have cap : d≤2 ∧ a≤12 ∧ u≤3 ∧ D≤5 ∧ -8≤ r ∧ r≤12 := by
      clear * - ha fee hi hy bs du h top blo apr
      by_cases it : i=0 <;> by_cases yt : y=0 <;> by_cases aa : a=0 <;> omega
    have de : d= -1 ∨ d=0 ∨ d=1 ∨ d=2 := by clear * - cap blo hi; omega
    clear pm
    rcases ss with ns|ns|ns|ns <;> by_cases yi : y=0 <;> by_cases ii : i=0 <;>
      rcases de with de|de|de|de <;> grind (liaSteps := 980) -ring
  · have cap : d≤10 ∧ a≤8 ∧ u≤4 ∧ D≤6 ∧ -9≤ r ∧ r≤14 := by
      clear * - ha fee hi hy bs du h top blo apr
      by_cases it : i=0 <;> by_cases yt : y=0 <;> by_cases aa : a=0 <;> omega
    have exc : e=0 → a=1 → r=2 → False := by
      intro ee aa rr
      have q := pm (by clear * - ee aa rr hi se; omega)
      clear * - q ee aa rr hi; omega
    have de : d= -1 ∨ d=0 ∨ d=1 ∨ d=2 ∨ 3≤ d := by clear * - blo hi; omega
    clear pm
    rcases ss with ns|ns|ns|ns <;> by_cases yi : y=0 <;> by_cases ii : i=0 <;>
      first | grind (liaSteps := 2400) -ring | rcases de with de|de|de|de|de <;> grind (liaSteps := 4200) -ring
end

theorem row46RB (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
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
    0 ≤ 3*k-l-3*Z+2*a+2*d-3*(a%2)+13*i-b+6*zd+3*v := by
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
  have br : 3*k-5*Z+4*d+y+2*a-3*(a%2)+12*i < 0 := by
    clear * - bad hr hz rel ho bs; omega
  have root0 (mm : m=0) : -a-3*i-1+e ≤ 4*R := by
    have q := p.quartic
    clear * - ro q mm hi hh ha; omega
  have noleft (sl : Z≤ -R) (zm : Z≤ m+i ∨ 4*Z≤2*m+a+3*i+1-y) : False := by
    have cap : m≤8 ∧ k+2*i≤10 ∧ o≤8 ∧ a≤18 := by
      clear * - br sl rl low hm hi bs cheap ha fee ho hy apr zm; omega
    clear * - cap br sl zm rl kd hm hi bs cheap ha fee ho hy apr even one boost root0
    by_cases ii : i=0 <;> by_cases yy : y=0 <;> by_cases aa : a=0 <;>
      grind (liaSteps := 2600) -ring
  have pos : 0< Z := by
    by_contra! zz
    clear * - br low hm hi bs cheap apr zz dd boost even fee hy ha; by_cases it : i=0 <;> by_cases ao : a=0 <;> omega
  have hp := p.quartic
  have ft := p.fourth
  obtain ⟨h1,h2⟩ := p.second_companion pos
  have h4 : 4*Z ≤ π₀+1-y := by clear * - h2 ft hz hy; omega
  have cc : π₀≤2*m+a+3*i ∨ π₀=4*m+4*i-e := by clear * - hp hm hh; omega
  have parity := p.parity37
  have right : Z+g≤ -T := by
    rcases le_max_iff.mp h1 with h|h
    · exfalso
      apply noleft (by clear * - h hz; omega)
      clear * - h4 cc hy hi; omega
    · clear * - h; omega
  rcases cc with aa|mm
  · have t1 : -2*m-a-3*i-1≤4*T := by clear * - aa ft; omega
    have r1 : -2*m-a-3*i-1+e≤4*R := by clear * - aa ro; omega
    have cap : g=0 ∧ m≤7 ∧ a≤5 ∧ d≤1 := by
      clear * - t1 right g0 br ha fee hy hi hm ho kd dd low hu hθ
      by_cases it : i=0 <;> by_cases ao : a=0 <;> omega
    clear * - cap t1 r1 right br ha fee hy hi hm ho kd low pos flat even rl hu hθ at_node
    obtain ⟨rfl,mc,ac,dc⟩ := cap
    norm_num at at_node
    interval_cases a <;> by_cases it : i=0 <;> first | omega | (interval_cases m <;> omega)
  · have tl : -m-i ≤ T := by clear * - mm ft hi; omega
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
      apply heavy46RB ha fee hi hy bs bt cu se du ev fl pm nd
      · unfold r s D u; clear * - bad hr right pp ho hθ hz go rel; omega
      · unfold r s D u; clear * - bad hr right pp ho hθ hz go rel; omega
    · have r0 : (m+1)/2-i≤ a+2*R := by clear * - pl heavy; omega
      have cap : m≤16 ∧ k+2*i≤18 ∧ a≤8 ∧ g≤6 := by
        clear * - hg low hm bs hi ha hy ho hθ heavy r0 br g0 pos
        by_cases it : i=0 <;> by_cases aa : a=0 <;> omega
      clear * - cap hg right tl hm bs hi ha hy ho hθ heavy r0 br g0 pos flat even one boost fee kd rl
      by_cases it : i=0 <;> by_cases yt : y=0 <;> by_cases aa : a=0 <;>
        grind (liaSteps := 11000) -ring

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitOfRootB46

-- Source unit TiltA46.lean
section UnitOfTiltA46
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e


private theorem tiltA_heavy46 {r D u : ℤ}
    (ha : 0 ≤ a) (fee : a ≤ 4*d+3*y+i) (hi : 0 ≤ i ∧ i ≤ e ∧ e ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) (bs : 0 ≤ b ∧ b ≤ i) (boost : b=1 → a=0 → 0< D)
    (cut : r ≤ a-y-i ∨ 3*r ≤ 4*d+2-2*e)
    (du : 0 ≤ D ∧ 0 ≤ u) (even : (r+D-2*i+2*a)%4=0)
    (flat : (6*g+r+2*d+y+i-a-2*u)%8=0)
    (node : i=1 → y=0 → g=0 ∧ 0< r)
    (bad : -9*r+7*a+14*d+y-4*(a%2)-3*i-8*b+26*D+34*u < 0) : False := by
  have blo : -i ≤ d := by clear * - ha fee hy hi; omega
  have apr : a%2≤ a := by clear * - ha; omega
  have small : D=0 ∧ u=0 ∧ d≤8 ∧ a≤10 := by
    clear * - ha fee hi hy bs du cut bad blo apr
    rcases cut with h|h <;> omega
  obtain ⟨rfl,rfl,db,ab⟩ := small
  have phase : (r-2*y)%4=0 ∧ (a-i-y)%2=0 := by
    clear * - even flat
    omega
  by_cases it : i=0 <;> by_cases yt : y=0 <;> by_cases ao : a=0 <;> rcases cut with c|c <;> omega

private theorem tiltA_left46
    (fee : a≤4*d+3*y+i) (ha : 0≤ a) (hi : 0≤ i ∧ i≤ e ∧ e≤1) (hy : 0≤ y ∧ y≤1)
    (bs : 0≤ b ∧ b≤ i) (hm : 0≤ m) (km : m≤ k+2*i)
    (ev : (k+2*a)%4=0) (rl : -m-2*i-2*a≤4*R)
    (one : b=1 → a=1 → k= -2 → 0≤ R)
    (pos : 0< Z) (zm : Z≤ m+i) (sl : Z≤ -R)
    (bad : 13*k-17*Z+4*a+6*d-2*(a%2)+42*i-4*b+R<0) : False := by
  have cap : 13*(k+2*i)<8*i+18*y+8*(a%2) := by
    clear * - bad zm sl km rl fee bs
    omega
  have lock : k+2*i=0 := by
    clear * - cap ev hi hy km hm
    by_cases it : i=0 <;> omega
  have lm : i=1 ∧ m=0 ∧ Z=1 ∧ k= -2 := by omega
  have a0 : a=1 ∧ b=1 := by
    clear * - bad lm ha fee ev rl hy bs
    omega
  have := one a0.2 a0.1 lm.2.2.2
  omega

private theorem tiltA_low46
    (fee : a≤4*d+3*y+i) (ha : 0≤ a) (hi : 0≤ i ∧ i≤ e ∧ e≤1) (hy : 0≤ y ∧ y≤1)
    (bs : 0≤ b ∧ b≤ i) (hm : 0≤ m) (km : m≤ k+2*i)
    (ev : (k+2*a)%4=0) (rl : -m-2*i-2*a≤4*R)
    (one : b=1 → a=1 → k= -2 → 0≤ R)
    (root0 : m=0 → -a-3*i-1+e ≤ 4*R)
    (pos : 0< Z) (zm : 4*Z≤2*m+a+3*i+1-y)
    (sl : Z≤ -R ∨ (Z≤ -T ∧ -2*m-a-3*i-1≤4*T ∧ (R-T)%4=0))
    (bad : 13*k-17*Z+4*a+6*d-2*(a%2)+42*i-4*b+R<0) : False := by
  have db : -i≤ d := by clear * - fee ha hy hi; omega
  have cap : 17*(k+2*i)+12*d-8*(a%2)-8*i-17+8*y<0 := by
    clear * - bad zm km rl fee bs
    omega
  have lock : k+2*i=0 ∨ (k+2*i=2 ∧ d= -1) := by
    clear * - cap ev db hi hy km hm
    omega
  rcases lock with lock|⟨lock,dd⟩
  · have mm : m=0 := by clear * - km hm lock; omega
    have rr := root0 mm
    have small : 0≤ d ∧ d≤2 := by clear * - db cap ev lock hi hy ha fee; omega
    clear * - mm lock small sl cap rr bad ev zm hi hy ha fee bs pos one
    obtain ⟨dl,dh⟩ := small
    interval_cases d <;> by_cases ii : i=0 <;> by_cases yy : y=0 <;> first | omega | by_cases a1 : a=1 <;> first | omega | by_cases z1 : Z=1 <;> omega
  · have exacts : i=1 ∧ a=0 ∧ y=1 ∧ k=0 ∧ Z=2 ∧ m=2 := by
      clear * - dd lock hi hy ha fee km hm pos bad rl bs zm
      omega
    clear * - dd exacts sl rl bad bs
    omega

private theorem tiltA_light46
    (ha : 0≤ a) (hi : 0≤ i ∧ i≤ e ∧ e≤1) (hy : 0≤ y ∧ y≤1)
    (bs : 0≤ b ∧ b≤ i) (hm : 0≤ m) (km : m≤ k+2*i)
    (ev : (k+2*a)%4=0) (rl : m-2*i-2*a≤4*R)
    (one : b=1 → a=1 → k= -2 → 0≤ R)
    (pos : 0< Z) (tl : -m-i≤ T) (rt : Z+g≤ -T) (flat : (R-T)%4=0)
    (g0 : 0≤ g) (nd : e=1 → y=(if 0< g then 1 else 0))
    (d0 : 3*m≤4*d+2*y+4*g)
    (bad : 13*k-17*Z+4*a+6*d-2*(a%2)+42*i-4*b+R<0) : False := by
  have apr : a%2≤ a := by clear * - ha; omega
  have cap : 52*(k+2*i-m)+3*m+44*g+14*a-8*(a%2)-22*i-12*y+68*(m+i-g-Z)<0 := by
    clear * - bad rl d0 bs
    omega
  have lock : k+2*i=m ∧ g=0 ∧ Z=m+i ∧ T= -m-i := by
    clear * - cap tl rt g0 apr ha km hm hi hy
    omega
  have no : i=1 → y=0 := by
    intro ii
    have h := nd (by clear * - ii hi; omega)
    rw [lock.2.1] at h
    simpa using h
  have small : m≤7 ∧ a≤1 := by
    clear * - cap lock ha hi no hm hy
    by_cases ii : i=1 <;> omega
  clear * - cap lock ha hi no hm hy small flat ev one rl d0 bad bs pos
  obtain ⟨mh,ah⟩ := small
  interval_cases a <;> by_cases it : i=0 <;> first | omega | interval_cases m <;> omega

theorem row46TA (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (bs : 0 ≤ b ∧ b ≤ i) (at_node : e=1 → y=(if 0 < g then 1 else 0))
    (rel : l ≤ 2*Z-o) (par : l%2=y) (z0 : 0 ≤ Z)
    (boost : b=1 → a=0 → m+1 ≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2 ≤ k)
    (hn : 0 ≤ H) (hc : H+i≤1) (ex : 0 ≤ Ex) (hex : H≤ Ex) (site : e=1 → i=0 → 0< a → 1 ≤ Ex)
    (tp : 0 ≤ T+k+3*i) (ro : -π₀-1+e ≤ 4*R)
    (one : b=1 → a=1 → k= -2 → 0≤ R)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q)
    (even : (k+2*a)%4=0) (flat : (R-T)%4=0) (go : (g-zd)%4=0)
    (xe : 4*ξ=k+4*H-2*a-4*R) (ye : 4*ψ=o+2*g-l-2*a-4*R)
    (lc : T-ψ%2≤ v) (lv : T+ξ-ξ%2-ψ≤ v) :
    0 ≤ 13*k-17*Z+4*a+6*d-2*(a%2)+42*i-4*b+R := by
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
  have kk : m ≤ k+2*i := by clear * - kd; omega
  have pl := p.polar_lower
  have rl : -m-2*i-2*a ≤ 4*R := by clear * - pl hu hm; omega
  have low : 0 ≤ k+2*i-m := by clear * - kk; omega
  have hz := p.denominator
  have apr : a%2≤ a := by clear * - ha; omega
  by_contra! bad
  have root0 (mm : m=0) : -a-3*i-1+e ≤ 4*R := by
    have q := p.quartic
    clear * - ro q mm hi hh ha; omega
  have pos : 0< Z := by
    clear * - bad low hm hi bs apr dd ha rl fee hy
    omega
  have hp := p.quartic
  have ft := p.fourth
  obtain ⟨h1,h2⟩ := p.second_companion pos
  have h4 : 4*Z ≤ π₀+1-y := by clear * - h2 ft hz hy; omega
  have cc : π₀≤2*m+a+3*i ∨ π₀=4*m+4*i-e := by clear * - hp hm hh; omega
  have right : Z+g≤ -T := by
    rcases le_max_iff.mp h1 with h|h
    · exfalso
      have sl : Z≤ -R := by clear * - h hz; omega
      have zm : Z≤ m+i ∨ 4*Z≤2*m+a+3*i+1-y := by clear * - h4 cc hy hi; omega
      rcases zm with h0|h1
      · exact tiltA_left46 fee ha hi hy bs hm kk even rl one pos h0 sl bad
      · exact tiltA_low46 (T:=T) fee ha hi hy bs hm kk even rl one root0 pos h1 (Or.inl sl) bad
    · clear * - h; omega
  rcases cc with aa|mm
  · have t1 : -2*m-a-3*i-1≤4*T := by clear * - aa ft; omega
    have zm : 4*Z≤2*m+a+3*i+1-y := by clear * - h4 aa; omega
    exact tiltA_low46 (T:=T) fee ha hi hy bs hm kk even rl one root0 pos zm
      (Or.inr ⟨by clear * - right g0; omega,t1,flat⟩) bad
  · have tl : -m-i ≤ T := by clear * - mm ft hi; omega
    have hg : Z+g≤ m+i := by clear * - right tl; omega
    by_cases heavy : θ-m < (m+1)/2
    · obtain ⟨pp,cut⟩ := hard heavy
      have m0 : 0< m := by clear * - hu heavy; omega
      let r := m-4*g
      let D := k+2*i-m
      let u := T+m+i
      have bt : b=1 → a=0 → 0< D := by
        intro h q
        have h1 := boost h q
        unfold D; clear * - h1; omega
      have cu : r≤ a-y-i ∨ 3*r≤4*d+2-2*e := by unfold r; clear * - cut; omega
      have du : 0≤ D ∧ 0≤ u := by unfold D u; clear * - low tl; omega
      have ev : (r+D-2*i+2*a)%4=0 := by unfold r D; clear * - even; omega
      have fl : (6*g+r+2*d+y+i-a-2*u)%8=0 := by
        unfold r u; clear * - pp flat ho hθ; omega
      have nd : i=1 → y=0 → g=0 ∧ 0< r := by
        intro ii yy
        have ee : e=1 := by clear * - ii hi; omega
        have z : g=0 := by have := at_node ee; clear * - this yy g0; split at this <;> omega
        unfold r; clear * - z m0; omega
      apply tiltA_heavy46 ha fee hi hy bs bt cu du ev fl nd
      unfold r D u; clear * - bad right pp ho hθ; omega
    · have r0 : (m+1)/2-i≤ a+2*R := by clear * - pl heavy; omega
      have rl' : m-2*i-2*a≤4*R := by clear * - r0; omega
      have d0 : 3*m≤4*d+2*y+4*g := by clear * - heavy hθ ho; omega
      exact tiltA_light46 ha hi hy bs hm kk even rl' one pos tl right flat g0 at_node d0 bad
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitOfTiltA46

-- Source unit TiltB46.lean
section UnitOfTiltB46
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e


private theorem tiltB_heavy46 {D u : ℤ}
    (ha : 0 ≤ a) (fee : a ≤ 4*d+3*y+i) (hi : 0 ≤ i ∧ i ≤ e ∧ e ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) (bs : 0 ≤ b ∧ b ≤ i) (boost : b=1 → a=0 → 0< D)
    (cut : m-4*g ≤ a-y-i ∨ 3*(m-4*g) ≤ 4*d+2-2*e)
    (hm : 1≤ m) (g0 : 0≤ g) (hz : 0≤ zd) (go : (g-zd)%4=0) (dd : 0≤ D)
    (he : 4*d+2*y+4*g<3*m) (pc : 0≤ u ∨ 2*m+i-a-1≤4*u)
    (even : (m+D-2*i+2*a)%4=0) (flat : (m+2*g+2*d+y+i-a-2*u)%8=0)
    (node : i=1 → y=(if 0< g then 1 else 0))
    (bad : 4*d+y+2*g+4*a-4*(a%2)-13*b+5*zd+12*D+8*u < 8) : False := by
  have blo : -i ≤ d := by clear * - ha fee hy hi; omega
  have apr : a%2≤ a := by clear * - ha; omega
  have ul : 0≤ u := by
    clear * - bad pc hm fee hi hy bs dd g0 hz
    by_cases ii : i=0 <;> omega
  have phase : (D+y+i-a)%2=0 := by clear * - even flat; omega
  by_cases ii : i=0
  · have sm : 0≤ d ∧ d≤1 ∧ a≤1 ∧ g≤1 ∧ D=0 ∧ u=0 := by
      clear * - ii blo dd ul g0 hz go hy ha apr bs bad
      omega
    obtain ⟨dl,dh,ah,gh,rfl,rfl⟩ := sm
    clear * - dl dh ha ah g0 gh hy ii cut even flat he hi hm bad hz go bs fee
    interval_cases g <;> interval_cases a <;> by_cases yy : y=0 <;> omega
  have i1 : i=1 := by clear * - ii hi; omega
  have e1 : e=1 := by clear * - i1 hi; omega
  by_cases gz : g=0
  · have y0 : y=0 := by simpa [gz] using node i1
    have mc : m+1≤ a := by clear * - gz y0 cut he i1 e1; omega
    have sm : 1≤ d ∧ d≤2 ∧ a≤5 ∧ D≤1 ∧ u≤2 := by
      clear * - gz y0 mc he hm i1 bs dd ul ha fee bad hz
      omega
    obtain ⟨dl,dh,ah,Dh,uh⟩ := sm
    clear * - dl dh ha ah hm mc dd Dh ul uh even flat i1 gz y0 he bad bs hz
    interval_cases d <;> interval_cases D <;> by_cases u0 : u=0 <;> omega
  have gp : 0< g := by clear * - g0 gz; omega
  have y1 : y=1 := by simpa [gp] using node i1
  have large : 7≤2*g+5*zd := by clear * - gp hz go; omega
  have D1 : D≤1 := by clear * - bad large y1 blo i1 apr bs ul; omega
  have pair : g=1 ∨ g=4 ∨ 14≤2*g+5*zd := by
    clear * - gp hz go
    by_cases z0 : zd=0 <;> by_cases z1 : zd=1 <;> omega
  have sm : d≤1 ∧ (a=0 ∨ a=1 ∨ a=2) ∧ (g=1 ∨ g=4) ∧ u=0 := by
    clear * - bad gp hz go large pair D1 dd ul ha apr bs phase i1 y1 boost fee blo
    by_cases d0 : d<0 <;> by_cases D0 : D=0 <;> by_cases a0 : a=0 <;> omega
  obtain ⟨dh,aa,gg,uz⟩ := sm
  clear * - dh aa gg uz blo i1 y1 e1 cut he D1 dd even flat bad bs fee hz go boost
  rcases aa with a0|a0|a0 <;> rcases gg with g1|g1 <;> omega


private theorem tiltB_midCore46 {z t D u : ℤ}
    (ha : 0≤ a) (dd : 0≤ D) (tt : 4*ξ≤ D) (ul : 0≤ u)
    (hi : 0≤ i ∧ i≤1) (hy : 0≤ y ∧ y≤1) (bs : 0≤ b ∧ b≤ i)
    (bt : b=1 → a=0 → 0< D)
    (hm : D≤16*z-6*a+4*ξ+4*u+6*i-2)
    (fee : 7*i+4+4*D-3*y ≤ 16*t+7*a)
    (nd : i=1 → y=0 → 4*z-2*a+2*i+ξ+u≤ t)
    (bad : 16*z+2*a-4*(a%2)+8*t+2*D+12*u+2*((D+y+i+a)%2)+2*i-y-13*b<8*(ξ%2)) : False := by
  have weak : 16*z+2*a-4*(a%2)+8*t+2*D+12*u+2*i-y-13*b≤7 := by
    clear * - bad; omega
  have zz : 6*a+2≤16*z+4*u+6*i := by clear * - hm tt; omega
  have lo : 9*a+8*D+16*u≤46 := by
    have hu : 9*a+8*D+16*u≤6+8*(a%2)+i+5*y+26*b := by
      clear * - weak zz fee
      omega
    clear * - hu hi hy bs; omega
  have ah : a≤5 := by clear * - lo dd ul; omega
  have zl : 0≤ z := by clear * - lo dd ha zz hi; omega
  have zh : z≤1 := by
    have hu : 32*z≤10+3*a+8*(a%2)-8*D-24*u-11*i+5*y+26*b := by
      clear * - weak fee
      omega
    clear * - hu hi hy bs ah dd ul; omega
  interval_cases z <;> interval_cases a <;> grind (liaSteps := 900) -ring

private theorem tiltB_middle46 {D u t : ℤ}
    (ha : 0 ≤ a) (fee : a ≤ 4*d+3*y+i) (hi : 0 ≤ i ∧ i ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) (bs : 0 ≤ b ∧ b ≤ i) (boost : b=1 → a=0 → 0< D)
    (hm : 2≤ m) (hz : 0≤ zd) (go : (g-zd)%4=0)
    (dd : 0≤ D) (tt : 0≤ t) (ul : 0≤ u)
    (he : 2*d+y+2*g<2*m) (xe : 4*ξ=D-t)
    (flat : (5*m+2*i-2*a+t+4*D-4*u)%16=0)
    (node : i=1 → y=(if 0< g then 1 else 0)) (g0 : 0≤ g)
    (bad : 3*m-2*g-y+4*a-4*(a%2)-13*b+5*zd+t+4*D+8*u+2*((m-y+i+a)%2) < 8*(ξ%2)) : False := by
  let z := (m+D+2*i-2*a+8*a-8*i-4*ξ-4*u)/16
  let s := (m-g+zd-2*a+2*i+D)/4
  have mz : m=16*z-6*a+6*i+4*ξ+4*u-D := by
    unfold z
    clear * - flat xe
    omega
  have gs : m-g+zd=4*s+2*a-2*i-D := by
    unfold s
    clear * - flat xe go
    omega
  have pe : (m-y+i+a)%2=(D+y+i+a)%2 := by clear * - flat xe; omega
  rw [pe] at bad
  refine tiltB_midCore46 (z:=z) (t:=s) (ξ:=ξ) (u:=u) ha dd (by clear * - tt xe; omega) ul hi hy bs boost ?_ ?_ ?_ ?_
  · clear * - hm mz; omega
  · have dg : d+1≤ m-g := by clear * - he hy; omega
    clear * - dg gs fee hz; omega
  · intro it yt
    have nd := node it
    have gz : g=0 := by clear * - g0 nd yt; split at nd <;> omega
    clear * - gs hz gz mz; omega
  · clear * - bad mz gs xe hz; omega


private theorem tiltB_shallowCore46 {x r n D u h q' : ℤ}
    (ha : 0≤ a) (hz : 0≤ zd) (dd : 0≤ D) (ul : 0≤ u) (hh : 0≤ h)
    (hi : 0≤ i ∧ i≤1) (hy : 0≤ y ∧ y≤1) (bs : 0≤ b ∧ b≤ i)
    (bt : b=1 → a=0 → 0< D)
    (hm : D≤4*x+2*a-2*i)
    (rt : 4*x+8*a-8*i ≤ 16*r+D+4*u)
    (fee : 13*a+4*zd+4*h+y≤8*n+13*i+8*u)
    (one : b=1 → a=1 → x=0 → 0≤4*r-2*a+i+u)
    (ft : D≤ u ∨ 2*(4*x+2*a-2*i-D)+4*D+i≤ a+4*u+1)
    (cap : 2*n-zd-(2*h+y)-3*a+4*i+2*u≤0 ∨
           2*n-(2*h+y)-5*a+5*i+3*u+4*r≤0 ∨
           (2*n+4*q'-(2*h+y)-5*a+5*i+3*u-4*x≤0 ∧
            0≤4*n+8*q'-(2*h+y)-10*a+10*i+4*u-8*x+2*D ∧ 0≤4*q'+zd))
    (bad : 16*r+8*x+4*n-4*a+8*i+4*h+y-4*(a%2)-13*b+3*zd+16*u < 8*(n%2)) : False := by
  have weak : 32*r+16*x+5*a+3*i+12*h+3*y-8*(a%2)-26*b+10*zd+24*u≤14 := by
    clear * - bad fee
    omega
  have rw : 6*a-6*i-4*u≤16*r := by clear * - rt hm; omega
  have wx : 32*r-3*a+11*i+4*D+12*h+3*y-8*(a%2)-26*b+10*zd+24*u≤14 := by
    clear * - weak hm; omega
  have wa : 9*a+4*D+12*h+3*y+10*zd+16*u≤49 := by
    clear * - wx rw bs hi; omega
  have ah : a≤5 := by clear * - wa hz dd hh hy ul; omega
  have rl : 0≤ r := by
    clear * - ha hz dd hh hy ul hi bs wa rw wx bt
    by_cases b0 : b=0 <;> by_cases a0 : a=0 <;> omega
  have rh : r≤1 := by clear * - ah hz dd hh hy ul hi bs wx; omega
  have xl : -2≤ x := by clear * - hm ah dd hi; omega
  have xh : x≤2 := by clear * - weak rl hi hy bs hz hh ul ha; omega
  clear rw wx wa
  interval_cases r <;> interval_cases x <;>
    first | grind (liaSteps := 1200) -ring |
      by_cases it : i=0 <;> by_cases b0 : b=0 <;> grind (liaSteps := 1800) -ring


private theorem tiltB_shallow46
    (ha : 0≤ a) (fee : a≤4*d+3*y+i) (hi : 0≤ i ∧ i≤1)
    (hy : 0≤ y ∧ y≤1) (bs : 0≤ b ∧ b≤ i)
    (boost : b=1 → a=0 → m+1≤ k+2*i)
    (hm : 0≤ m) (hz : 0≤ zd) (g0 : 0≤ g) (go : (g-zd)%4=0)
    (km : m≤ k+2*i) (tp : 0≤ T+k+3*i)
    (sh : 2*m≤2*d+y+2*g) (ll : l≤2*i) (ly : l%2=y)
    (ev : (k+2*a)%4=0) (flat : (R-T)%4=0)
    (ro : m-2*i-2*a≤4*R)
    (ye : 4*ψ=2*d+y+2*g-l-2*a-4*R)
    (one : b=1 → a=1 → k= -2 → 0≤ R)
    (ft : -m-i≤ T ∨ -2*m-a-3*i-1≤4*T)
    (rel : l+2*d+y≤2*Z) (cap : 0< Z → Z≤ max (-(zd+R)) (-(g+T)))
    (bad : 10*k-3*l+6*a+2*d-4*(a%2)+36*i-13*b+5*zd+8*T+4*R < 8*(ψ%2)) : False := by
  obtain ⟨D,kD⟩ : ∃D:ℤ, k=m+D-2*i := ⟨k+2*i-m, by clear * - k m i; omega⟩
  obtain ⟨x,kx⟩ : ∃x:ℤ, k=4*x+2*a-4*i := by
    refine ⟨(k-2*a+4*i)/4, ?_⟩
    clear * - ev; omega
  obtain ⟨u,Tu⟩ : ∃u:ℤ, T=u-4*x-2*a+i := ⟨T+4*x+2*a-i, by clear * - T x a i; omega⟩
  obtain ⟨r,Rr⟩ : ∃r:ℤ, R=4*r-2*a+i+u := by
    refine ⟨(R+2*a-i-u)/4, ?_⟩
    clear * - flat Tu; omega
  obtain ⟨h,lh⟩ : ∃h:ℤ, l=2*i-(2*h+y) := by
    refine ⟨(2*i-l-y)/2, ?_⟩
    clear * - ly; omega
  obtain ⟨q',gq⟩ : ∃q':ℤ, g=4*q'+zd := by
    refine ⟨(g-zd)/4, ?_⟩
    clear * - go; omega
  let n := ψ-2*q'+4*r
  have pe : ψ%2=n%2 := by unfold n; clear * - ψ r q'; omega
  have de : 2*d=4*n-y-2*zd-(2*h+y)-6*a+6*i+4*u := by
    unfold n
    clear * - ye gq Rr lh
    omega
  have mm : m=4*x+2*a-2*i-D := by clear * - kD kx; omega
  have D0 : 0≤ D := by clear * - km kD; omega
  have u0 : 0≤ u := by clear * - Tu kx tp; omega
  have h0 : 0≤ h := by clear * - ll ly lh; omega
  refine tiltB_shallowCore46 (x:=x) (r:=r) (n:=n) (q':=q') ha hz D0 u0 h0 hi hy bs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro b1 a0
    have := boost b1 a0
    clear * - this kD; omega
  · clear * - hm mm; omega
  · clear * - mm Rr ro; omega
  · clear * - de fee; omega
  · intro b1 a1 x0
    have k2 : k= -2 := by clear * - kx bs hi b1 a1 x0; omega
    rw [← Rr]; exact one b1 a1 k2
  · clear * - ft kD Tu kx; omega
  · by_cases pos : 0< Z
    · rcases le_max_iff.mp (cap pos) with lef|rig
      · right; left
        clear * - rel lef lh de Rr; omega
      · right; right
        clear * - rel rig lh de Tu gq g0 mm sh; omega
    · left; clear * - pos rel lh de; omega
  · rw [pe] at bad
    clear * - bad kx Tu lh Rr de
    omega

theorem row46TB (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (bs : 0 ≤ b ∧ b ≤ i) (at_node : e=1 → y=(if 0 < g then 1 else 0))
    (rel : l ≤ 2*Z-o) (par : l%2=y) (z0 : 0 ≤ Z)
    (boost : b=1 → a=0 → m+1 ≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2 ≤ k)
    (hn : 0 ≤ H) (hc : H+i≤1) (ex : 0 ≤ Ex) (hex : H≤ Ex) (site : e=1 → i=0 → 0< a → 1 ≤ Ex)
    (tp : 0 ≤ T+k+3*i) (ro : -π₀-1+e ≤ 4*R)
    (one : b=1 → a=1 → k= -2 → 0≤ R)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q)
    (even : (k+2*a)%4=0) (flat : (R-T)%4=0) (go : (g-zd)%4=0)
    (xe : 4*ξ=k+4*H-2*a-4*R) (ye : 4*ψ=o+2*g-l-2*a-4*R)
    (lc : T-ψ%2≤ v) (lv : T+ξ-ξ%2-ψ≤ v) :
    0 ≤ 10*k-3*l+6*a+2*d-4*(a%2)+36*i-13*b+5*zd+8*v+4*R := by
  subst G j
  have ha := p.leading
  have hh := p.middle
  have hf := p.factor
  have ho := p.second_factor
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have hl := p.companion
  have hθ := p.wronskian
  have hz := p.denominator
  have pl := p.polar_lower
  have hy : 0≤ y ∧ y≤1 := by have := p.source; clear * - this; omega
  have hi : 0≤ i ∧ i≤ e ∧ e≤1 := by have := p.site; clear * - this; omega
  have hi' : 0≤ i ∧ i≤1 := by clear * - hi; omega
  have fee : a≤4*d+3*y+i := by clear * - hf ho hh; omega
  have km : m≤ k+2*i := by clear * - kd; omega
  have nd (ii : i=1) : y=(if 0< g then 1 else 0) := at_node (by clear * - ii hi; omega)
  have th : θ=2*d+y+2*g := by clear * - ho hθ; omega
  have ft : -m-i≤ T ∨ -2*m-a-3*i-1≤4*T := by
    have := p.fourth
    have hq := p.quartic
    clear * - this hq hm hi hh
    omega
  by_contra! bad
  by_cases shallow : 2*m≤θ
  · have sh : 2*m≤2*d+y+2*g := by clear * - shallow th; omega
    have ll : l≤2*i := by clear * - shallow hl; omega
    have ro' : m-2*i-2*a≤4*R := by clear * - hm shallow pl; omega
    have ye' : 4*ψ=2*d+y+2*g-l-2*a-4*R := by clear * - ye ho; omega
    have rel' : l+2*d+y≤2*Z := by clear * - rel ho; omega
    apply tiltB_shallow46 ha fee hi' hy bs boost hm hz g0 go km tp sh ll par even flat ro' ye' one ft rel'
      (fun z => (p.second_companion z).1)
    clear * - bad lc
    omega
  have ll : l≤2*m-θ+2*i := by clear * - hl shallow; omega
  have v0 : 12*k-l+6*a+2*d-4*(a%2)+36*i-13*b+5*zd+8*T+8*H-2*θ+4*R < 8*(ξ%2) := by
    clear * - bad lv xe ye hθ
    omega
  obtain ⟨D,kD⟩ : ∃D:ℤ, k=m+D-2*i := ⟨k+2*i-m, by clear * - k m i; omega⟩
  have D0 : 0≤ D := by clear * - km kD; omega
  have bt : b=1 → a=0 → 0< D := by
    intro b1 a0
    have := boost b1 a0
    clear * - this kD; omega
  by_cases heavy : θ-m < (m+1)/2
  · have pol := p.polar heavy
    have hq := p.second_wronskian
    have cut : m-4*g ≤ a-y-i ∨ 3*(m-4*g)≤4*d+2-2*e := by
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
    obtain ⟨u,Tu⟩ : ∃u:ℤ, T=u-m-i := ⟨T+m+i, by clear * - T m i; omega⟩
    have m1 : 1≤ m := by clear * - heavy hu; omega
    have he : 4*d+2*y+4*g<3*m := by clear * - heavy th; omega
    have pc : 0≤ u ∨ 2*m+i-a-1≤4*u := by clear * - ft Tu; omega
    have ev : (m+D-2*i+2*a)%4=0 := by rw [← kD]; exact even
    have fl : (m+2*g+2*d+y+i-a-2*u)%8=0 := by
      clear * - flat Tu pol th; omega
    apply tiltB_heavy46 ha fee hi hy bs bt cut m1 g0 hz go D0 he pc ev fl nd
    clear * - v0 ll kD Tu pol th hn
    omega
  · obtain ⟨u,Tu⟩ : ∃u:ℤ, T=u-k-3*i := ⟨T+k+3*i, by clear * - T k i; omega⟩
    obtain ⟨t,Rt⟩ : ∃t:ℤ, 4*R=m-2*i-2*a+t := ⟨4*R-m+2*i+2*a, by clear * - R m i a; omega⟩
    have u0 : 0≤ u := by clear * - tp Tu; omega
    have t0 : 0≤ t := by clear * - heavy pl Rt; omega
    have m2 : 2≤ m := by clear * - heavy shallow; omega
    have he : 2*d+y+2*g<2*m := by clear * - shallow th; omega
    have xi0 : 4*(ξ-H)=D-t := by clear * - xe kD Rt; omega
    have fl : (5*m+2*i-2*a+t+4*D-4*u)%16=0 := by clear * - flat Rt Tu kD; omega
    have le : 2*((m-y+i+a)%2) ≤ 2*m-θ+2*i-l := by
      have hh : (2*m-θ+2*i-l)%4=2*((m-y+i+a)%2) := by
        clear * - ye hθ th; omega
      clear * - hh ll
      omega
    have vl : ξ%2-H≤(ξ-H)%2 := by clear * - hn; by_cases h0 : H=0 <;> omega
    apply tiltB_middle46 ha fee hi' hy bs bt m2 hz go D0 t0 u0 he xi0 fl nd g0
    clear * - v0 le vl Rt Tu kD th
    omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitOfTiltB46

-- Source unit NativeCompanionEvenScalar6432.lean
section UnitOfNativeCompanionEvenScalar6432
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem rowEven (p : Rows) (bs : 0≤ b ∧ b≤ i)
    (g0 : 0≤ g) (gg : g=G) (yy : y=j)
    (at_node : e=1 → y=(if 0< g then 1 else 0) ∧ j=(if 0< G then 1 else 0))
    (rel : l≤2*Z-o) (par : l%2=y) (z0 : 0≤ Z)
    (boost : b=1 → a=0 → m+1≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤ k)
    (even : (k+2*a)%4=0) :
    0 ≤ 18*k-24*Z+4*a+6*d+o-a%2+57*i := by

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


  by_cases pos : 0< Z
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
      · have ni : i=1 → y=1 → 0< g := by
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

set_option maxHeartbeats 3200000 in
theorem cutEven38 (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (prior : 0 ≤ 18*k-24*Z+4*a+6*d+o-a%2+57*i)
    (even : (k+2*a)%4=0) (Ex : ℤ) (ex : 0 ≤ Ex)
    (site : e=1 → i=0 → 0< a → 1 ≤ Ex) :
    0 ≤ 45*k-60*Z+12*a+20*d-6*(a%2)+144*i+4*Ex := by
  by_contra! bad
  have sy := p.site
  have hh := p.middle
  have ho := p.second_factor
  have hy := p.source
  have hf := p.factor
  have ha := p.leading
  have debt : 45*k-60*Z+12*a+20*d-6*(a%2)+144*i+4*Ex ≤ -4 := by
    clear * - even bad
    omega
  have shape : a=1 ∧ y=1 ∧ i=0 ∧ e=0 ∧ 0 ≤ d ∧ 12*Z=9*k+2+4*d := by
    have bill : 4*a+3*i-7*(a%2)+8*Ex-5*y ≤ -8 := by clear * - prior debt ho yy; omega
    have av : a=1 ∧ y=1 ∧ i=0 ∧ Ex=0 := by
      clear * - bill sy hy ex ha
      by_cases a0 : a=0 <;> omega
    have e0 : e=0 := by clear * - site sy av; omega
    clear * - debt prior av e0 ho yy even hf hh
    omega
  obtain ⟨av,yv,iv,ev,dv,zk⟩ := shape
  have hm := p.plane
  have km : m ≤ k := by have := p.determinant; clear * - this iv; omega
  have pk : 2 ≤ k := by clear * - even km hm av; omega
  have z : 0 < Z := by clear * - zk pk dv; omega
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
  have zm : Z+g ≤ m := by clear * - u Tlo Rlo hz gg zk pk km dv; omega
  have odd : m%2=1 := by
    have ps : 0< m := by clear * - zm g0 z; omega
    clear * - ps av pc iv ev
    by_cases v : 1< m <;> omega
  have heavy : θ-m < (m+1)/2 := by
    clear * - ht ho yy yv zm km zk pk odd even av g0
    omega
  clear * - heavy pol odd ht ho yy yv iv av
  omega

set_option maxHeartbeats 3200000 in
private theorem mainEven39 (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (bs : 0 ≤ b ∧ b ≤ i)
    (prior : 0 ≤ 18*k-24*Z+4*a+6*d+o-a%2+57*i)
    (even : (k+2*a)%4=0) (Ex : ℤ) (ex : 0 ≤ Ex)
    (site : e=1 → i=0 → 0< a → 1 ≤ Ex) (tp : 0 ≤ T+k+3*i)
    (rt : (R+T)%2=0) (node : e=1 → y=(if 0< g then 1 else 0))
    (tally : 45*k-60*Z+12*a+20*d-6*(a%2)+144*i+4*Ex=0) :
    (a=1 ∧ i=1 ∧ k= -2 ∧ d=0 ∧ Z=1) ∨ (i=0 ∧
      (8≤ k ∨ (k=0 ∧ a=0) ∨ (k=2 ∧ a=3) ∨ (k=4 ∧ a=0 ∧ 0< d) ∨ (k=6 ∧ a=3))) := by
  have sy := p.site
  have hh := p.middle
  have ho := p.second_factor
  have hy := p.source
  have hf := p.factor
  have ha := p.leading
  have hm := p.plane
  have hh0 := p.determinant
  have ht := p.wronskian
  have hz := p.denominator
  have k0 : m≤ k+2*i := by clear * - hh0; omega
  have bill : 4*a+3*i-7*(a%2)+8*Ex-5*y≤0 := by clear * - tally prior ho yy; omega
  have ev : (a=0 ∧ i=0 ∧ Ex=0) ∨ (a=1 ∧ i=1 ∧ Ex=0) ∨
      (a=3 ∧ i=0 ∧ Ex=0) ∨ (a=1 ∧ i=0 ∧ Ex=1 ∧ y=1) := by
    clear * - bill sy hy ha ex tally even
    have ma : a=0 ∨ a=1 ∨ a=3 := by by_cases aa : a=0 <;> omega
    rcases ma with h|h|h <;> omega
  have pol := p.polar
  have bound := p.polar_lower
  have hu := p.plane_upper
  have ft := p.fourth
  have hp := p.quartic
  have Rlo : -m-2*i-2*a ≤ 4*R := by clear * - hu bound hm; omega
  have sec := p.second_wronskian
  have lead := p.leading_odd
  rcases ev with ⟨av,iv,xv⟩|⟨av,iv,xv⟩|⟨av,iv,xv⟩|⟨av,iv,xv,yv⟩
  · right
    refine ⟨iv,?_⟩
    by_contra! contra
    have shape : k=4 ∧ d=0 ∧ Z=3 := by
      clear * - av iv xv contra even tally ho yy hy hm k0 hf hh
      omega
    obtain ⟨u,_⟩ := p.second_companion (show 0< Z by omega)
    have mg : 3+g≤ m := by clear * - shape u hp av iv sy hh0 hm Rlo gg hz ft hh k0; omega
    have heavy : θ-m < (m+1)/2 := by clear * - ht ho yy hy mg shape hm k0 iv; omega
    have r := pol heavy
    clear * - lead r ht ho yy gg hy av iv mg shape k0 sec g0 rt hu u tp hz
    omega
  · left
    refine ⟨av,iv,?_⟩
    have dv : 0≤ d := by clear * - av iv ho hf yy hy hh; omega
    obtain ⟨u,_⟩ := p.second_companion (show 0< Z by clear * - dv even av iv xv tally k0 hm; omega)
    by_cases kk : k= -2
    · clear * - u kk dv tally av iv xv Rlo hm k0 hz gg g0 tp
      omega
    have zm : Z+g≤ m+1 := by
      clear * - u dv kk tally even av iv xv Rlo hm k0 hz gg hp ft hh sy
      omega
    have odd : m%2=1 := by
      have pc := p.parity37
      clear * - pc zm tally av iv xv kk k0 hm sy even dv g0
      by_cases mo : 1< m <;> omega
    have heavy : θ-m < (m+1)/2 := by
      clear * - ht ho yy hy zm tally av iv xv kk k0 hm even odd dv g0
      omega
    have r := pol heavy
    clear * - lead r ht ho yy gg hy av iv xv zm k0 sec g0 tally kk even odd dv hm
    omega
  · right; clear * - av iv k0 hm even; omega
  · right
    refine ⟨iv,Or.inl ?_⟩
    by_contra! low
    have dv : 0≤ d := by clear * - av iv ho hf yy yv hh; omega
    obtain ⟨u,_⟩ := p.second_companion (show 0< Z by clear * - dv even av iv xv tally k0 hm; omega)
    have zm : Z+g≤ m := by clear * - u dv tally even av iv xv Rlo hm k0 hz gg hp ft hh sy; omega
    have e1 : e=1 := by
      by_contra ne
      have row := cutEven38 p g0 gg yy prior even 0 le_rfl (by intro en; exact False.elim (ne en))
      clear * - row tally xv
      omega
    have g1 : 0< g := by have v := node e1; clear * - v yv; split at v <;> omega
    have heavy : θ-m < (m+1)/2 := by
      clear * - ht ho yy hy zm tally av iv xv k0 hm even dv g1 yv
      omega
    have r := pol heavy
    clear * - lead r ht ho yy gg yv av iv xv zm k0 sec g0 tally even dv hm low rt u tp hz g1
    by_cases kv : k=6 <;> omega

set_option maxHeartbeats 3200000 in
theorem bothEven39 (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (bs : 0 ≤ b ∧ b ≤ i)
    (prior : 0 ≤ 18*k-24*Z+4*a+6*d+o-a%2+57*i)
    (even : (k+2*a)%4=0) (Ex : ℤ) (ex : 0 ≤ Ex)
    (site : e=1 → i=0 → 0< a → 1 ≤ Ex) (tp : 0 ≤ T+k+3*i)
    (rt : (R+T)%2=0) (node : e=1 → y=(if 0< g then 1 else 0))
    (one : b=1 → a=1 → k= -2 → 0≤ R) :
    let N := 45*k-60*Z+12*a+20*d-6*(a%2)+144*i+4*Ex
    0 ≤ N ∧ ((R-T)%4=0 → 0 ≤ 4*N+4*R+k+4*i+2*a-16*b) ∧
      (∀ U v : ℤ, 2*U=R-T → T+U-U%2 ≤ v → 0 ≤ 2*N+8*v+6*k+18*i+2*a) := by
  intro N
  have nn : 0≤ N := cutEven38 p g0 gg yy prior even Ex ex site
  have pay : 0 ≤ 4*R+k+4*i+2*a := by
    have bound := p.polar_lower
    have hu := p.plane_upper
    have hm := p.plane
    have kd := p.determinant
    clear * - bound hu hm kd
    omega
  have sy := p.site
  have kd := p.determinant
  have hm := p.plane
  have rt0 : N=0 ∨ 4≤ N := by unfold N; clear * - even nn; unfold N at nn; omega
  refine ⟨nn,?_,?_⟩
  · intro flat
    rcases rt0 with zero|pos
    · rcases mainEven39 p g0 gg yy bs prior even Ex ex site tp rt node zero with
        ⟨av,iv,kv,_,zv⟩|⟨iv,_⟩
      · by_cases ob : b=1
        · have rn := one ob av kv
          obtain ⟨u,_⟩ := p.second_companion (show 0< Z by omega)
          have hz := p.denominator
          clear * - ob av iv kv zv rn u gg hz g0 tp flat nn
          omega
        · clear * - bs iv ob pay nn; omega
      · clear * - bs iv pay nn; omega
    · clear * - pos pay sy bs; omega
  · intro U v uv bound
    rcases rt0 with zero|pos
    · have h := mainEven39 p g0 gg yy bs prior even Ex ex site tp rt node zero
      clear * - h pay tp uv bound nn
      rcases h with ⟨av,iv,kv,_,_⟩|⟨iv,lo|lo|lo|lo|lo⟩ <;> omega
    · clear * - pos pay tp uv bound kd hm; omega


set_option maxHeartbeats 1300000 in
theorem noDebt40 (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (node : e=1 → y=(if 0< g then 1 else 0))
    (prior : 0 ≤ 18*k-24*Z+4*a+6*d+o-a%2+57*i)
    (even : (k+2*a)%4=0)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q) :
    0 ≤ 45*k-60*Z+12*a+20*d-6*(a%2)+144*i := by
  by_contra! bad
  have en : e=1 := by
    by_contra miss
    have low := cutEven38 p g0 gg yy prior even 0 le_rfl (by intro eq; exact False.elim (miss eq))
    clear * - bad low; omega
  have sy := p.site
  have hh := p.middle
  have ho := p.second_factor
  have hy := p.source
  have hf := p.factor
  have ha := p.leading
  have debt : 45*k-60*Z+12*a+20*d-6*(a%2)+144*i ≤ -4 := by clear * - even bad; omega
  have bill : 4*a+3*i-7*(a%2)-5*y ≤ -8 := by clear * - prior debt ho yy; omega
  have av : a=1 ∧ y=1 ∧ i=0 := by
    clear * - bill sy hy ha
    by_cases aa : a=0 <;> omega
  have shape : 0 ≤ d ∧ 12*Z=9*k+2+4*d := by
    clear * - debt prior av ho yy even hf hh
    omega
  obtain ⟨av,yv,iv⟩ := av
  obtain ⟨dv,zk⟩ := shape
  have hm := p.plane
  have km : m ≤ k := by have := p.determinant; clear * - this iv; omega
  have pk : 2 ≤ k := by clear * - even km hm av; omega
  have z : 0 < Z := by clear * - zk pk dv; omega
  have bound := p.polar_lower
  have hu := p.plane_upper
  have hz := p.denominator
  have ft := p.fourth
  have hp := p.quartic
  have ht := p.wronskian
  obtain ⟨u,_⟩ := p.second_companion z
  have Rlo : -m-2 ≤ 4*R := by clear * - hu bound av iv hm; omega
  have Tlo : -m ≤ T := by clear * - hp hm iv en av hf ho yy yv dv ft; omega
  have zm : Z+g ≤ m := by clear * - u Tlo Rlo hz gg zk pk km dv; omega
  have gv : 0 < g := by have H := node en; clear * - H yv; split at H <;> omega
  have heavy : θ-m < (m+1)/2 := by
    clear * - ht ho yy yv zm km zk pk even av gv
    omega
  have pol := p.polar heavy
  have hq := p.second_wronskian
  have hg : m ≤ 4*g ∨ m+(m+1)/2-2*d ≤ 6*g := by
    clear * - sharp ht pol hq av yy gg ho yv iv en
    by_cases pos : 0 < θ-(m+1)/2-a-e+i <;> omega
  clear * - hg zm km zk dv
  omega

set_option maxHeartbeats 1200000 in
theorem even40 (p : Rows) (yy : y=j) (bs : 0 ≤ b ∧ b ≤ i)
    (prior : 0 ≤ 18*k-24*Z+4*a+6*d+o-a%2+57*i)
    (N : 0 ≤ 45*k-60*Z+12*a+20*d-6*(a%2)+144*i)
    (even : (k+2*a)%4=0) (tp : 0 ≤ T+k+3*i)
    (boost : b=1 → a=0 → m+1 ≤ k+2*i)
    (U v : ℤ) (uv : 2*U=R-T) (bound : T+U-U%2≤ v) :
    0 ≤ 42*k-48*Z+12*a+16*d-5*(a%2)+136*i-3*b+8*v := by
  by_contra! bad
  have ha := p.leading
  have hy : 0≤ y ∧ y≤1 := by have := p.source; omega
  have hi : 0≤ i ∧ i≤1 := by have := p.site; omega
  have ho : o=2*d+y := by have := p.second_factor; omega
  have hm := p.plane
  have kd := p.determinant
  have kk : m-2*i≤ k := by clear * - kd; omega
  have ka : 0≤ k+2*a := by clear * - hm hi ha kk even; omega
  have rl : -m-2*i-2*a ≤ 4*R := by
    have hu := p.plane_upper
    have pl := p.polar_lower
    clear * - hu pl hm
    omega
  have rp : 0 ≤ 4*R+k+4*i+2*a := by clear * - kk rl; omega
  let L := 6*k+4*a+24*i+8*v
  let C := 18*k-24*Z+4*a+8*d+56*i
  have LL : L%8=0 := by unfold L; clear * - even; omega
  have CC : C%8=0 := by unfold C; clear * - even; omega
  have C0 : 0 ≤ C := by unfold C at CC ⊢; clear * - prior CC ho hy hi; omega
  have low : 4*R+k+4*i+2*a+4*(T+k+3*i)+k+2*a+8*i-8 ≤ L := by
    unfold L; clear * - uv bound; omega
  have small : 2*C+L<5*(a%2)+3*b := by unfold C L; clear * - bad; omega
  have cz : C=0 := by clear * - low rp tp small ka bs hi C0 CC; omega
  have lz : L ≤ 0 := by clear * - small cz LL bs hi; omega
  by_cases ii : i=1
  · have eq : k+2*a=0 ∧ 4*R+k+4*i+2*a=0 ∧ T+k+3*i=0 := by
      clear * - lz ii low rp tp ka; omega
    by_cases aa : a=0
    · have bo : b=1 := by clear * - bs ii aa small cz low rp tp ka; omega
      have u := boost bo aa
      clear * - u aa eq rl ii
      omega
    · unfold L at lz
      clear * - aa eq uv bound kk hm ii ha lz
      omega
  have iv : i=0 := by clear * - ii hi; omega
  by_cases az : a%2=0
  · have ln : L≤ -8 := by clear * - small LL bs iv az cz; omega
    unfold L at ln low
    clear * - ln iv uv bound rp tp kk hm ha ka low
    omega
  have av : 3≤ a := by
    unfold C at cz
    clear * - cz N iv az
    omega
  unfold L at lz low
  clear * - av az low lz iv rp tp kk hm uv bound even
  omega

set_option maxHeartbeats 5500000 in
theorem fourth40 (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (bs : 0 ≤ b ∧ b ≤ i)
    (even : (k+2*a)%4=0) (tp : 0 ≤ T+k+3*i)
    (rel : l ≤ 2*Z-o) (par : l%2=y) (z0 : 0 ≤ Z)
    (boost : b=1 → a=0 → m+1 ≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2 ≤ k)
    (node : e=1 → y=(if 0< g then 1 else 0))
    (one : b=1 → a=1 → k= -2 → 0≤ R) (flat : (R-T)%4=0)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q) :
    0 ≤ 13*k-17*Z+5*a+5*d-5*(a%2)+44*i-4*b+R := by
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
  by_contra! bad
  have cheap : 52*(k+2*i-m)+51*m+18*a+20*d+70*i-16*b-20*(a%2) < 68*Z := by
    clear * - bad rl
    omega
  have pos : 0 < Z := by
    clear * - cheap ha hm bs hi dd low fee hy even
    by_cases aa : a=0 <;> omega
  have hp := p.quartic
  have hz := p.denominator
  have ft := p.fourth
  obtain ⟨h1,h2⟩ := p.second_companion pos
  have h4 : 4*Z ≤ π₀+1-y := by clear * - h2 ft hz hy; omega
  have cc : π₀=a+3*i ∨ π₀=4*m+4*i-e ∨ π₀=2*m+a+2*i-h := by clear * - hp; omega
  have base (aa : a=0) : b ≤ k+2*i-m := by clear * - aa boost bs hi low; omega
  have only (iv : i=1) (kv : k= -2) (av : a=1) (bo : b=1) : False := by
    have rn := one bo av kv
    have tz : T= -1 ∧ Z=1 := by clear * - rn h1 hz tp g0 iv kv pos; omega
    have dn : 0≤ d := by clear * - av fee hy hi; omega
    clear * - iv kv av bo rn flat tz dn bad
    omega
  have corner : ¬ (i=1 ∧ k= -2 ∧ a=1 ∧ b=1) := fun h => only h.1 h.2.1 h.2.2.1 h.2.2.2
  rcases cc with aa|mm|bb
  · have small : 52*(k+2*i-m)+51*m+19*i+a+20*d-20*(a%2)-16*b+17*y ≤ 16 := by
      clear * - cheap h4 aa; omega
    have dn : 0 ≤ d := by clear * - h4 aa pos fee hi hy ha; omega
    have shape : m=0 ∧ k+2*i=0 ∧ d≤1 := by clear * - low dn small hm hi bs ha hy; omega
    by_cases ia : i=0
    · have ka : k=0 := by clear * - shape ia; omega
      have av : a%2=0 := by clear * - ka even; omega
      have dz : d=0 ∧ y=0 := by clear * - av ia shape small bs dn hy ha; omega
      clear * - dz h4 aa pos fee ia; omega
    · have iv : i=1 := by clear * - ia hi; omega
      have kv : k= -2 := by clear * - shape iv; omega
      have az : a%2=1 := by clear * - even kv; omega
      have cap : a≤8 := by clear * - shape iv fee hy; omega
      clear * - cap h4 aa pos fee iv kv az ha hy shape dn bs rl bad corner
      by_cases ze : Z=1 <;> by_cases yy : y=0 <;> omega
  · have tl : -m-i ≤ T := by clear * - mm ft hi; omega
    have zm : Z ≤ m+i := by clear * - mm h4 hi hy; omega
    have alt : Z ≤ -R ∨ Z+g ≤ m+i := by clear * - h1 tl hz; omega
    rcases alt with hr|hg
    · have small : 52*(k+2*i-m)+10*m+20*i+20*d-20*(a%2)-16*b < 0 := by
        clear * - cheap hr rl zm; omega
      have dn : 0 ≤ d := by
        by_contra! dn
        have aa : a=0 := by clear * - dn fee ha hi hy; omega
        have ff := base aa
        clear * - ff aa dd small low hm
        omega
      have shape : i=1 ∧ k= -2 ∧ m=0 ∧ b=1 ∧ d=0 ∧ a%2=1 := by
        clear * - small low bs hm hi even dn pos zm
        by_cases it : i=0 <;> omega
      have av : a=1 := by clear * - fee ha shape mm h4 pos hy hi; omega
      have rn := one shape.2.2.2.1 av shape.2.1
      clear * - rn hr pos
      omega
    · have bill : 26*(k+2*i-m)-8*m+10*a+10*d-10*(a%2)+2*i-8*b+34*g+2*R < 0 := by
        clear * - bad hg; omega
      have parity := p.parity37
      by_cases heavy : θ-m < (m+1)/2
      · obtain ⟨pol,f⟩ := hard heavy
        have cost : 26*(k+2*i-m)-9*m+9*a+12*d-10*(a%2)+i-8*b+36*g+y < 0 := by
          clear * - bill pol hθ ho; omega
        rcases f with f|f
        · have cheap : 26*(k+2*i-m)+12*d+10*y+10*i-8*b-10*(a%2) < 0 := by clear * - cost f; omega
          have shape : a=1 ∧ y=0 ∧ d=0 ∧ i=1 ∧ b=1 ∧ k+2*i=m := by
            clear * - cheap fee low hi hy ha bs
            by_cases ia : i=0 <;> by_cases yy : y=0 <;> by_cases aa : a=0 <;> omega
          clear * - shape parity hi hm even heavy hu
          by_cases mm : 1< m <;> omega
        · have cheap : 26*(k+2*i-m)+9*a-10*(a%2)+6*e+i-8*b+y ≤ 5 := by
            clear * - cost f; omega
          have shape : k+2*i=m ∧ a≤1 := by clear * - cheap low hi hy ha bs; omega
          have eg : e=1 → 0< g := by clear * - f heavy ho hθ hy; omega
          by_cases aa : a=0
          · have ff := base aa
            have ee : e=0 := by clear * - cheap ff aa shape hi hy; omega
            clear * - cost aa ff shape hi hy ee even pol hθ ho f
            omega
          · have av : a=1 := by clear * - shape aa ha; omega
            have nz : 0< m := by clear * - heavy hu; omega
            have odd : e=1 ∧ i=0 := by
              clear * - shape av even nz hi parity
              by_cases mm : 2< m <;> omega
            have y1 : y=1 := by rw [node odd.1,if_pos (eg odd.1)]
            clear * - cheap av odd y1 bs shape
            omega
      · have lo : (m+1)/2-i ≤ a+2*R := by clear * - heavy pl; omega
        have cheap : 26*(k+2*i-m)+9*a-10*(a%2)+i-8*b+24*g-5*y < 0 := by
          clear * - bill heavy lo hθ ho; omega
        have shape : k+2*i=m ∧ a≤1 ∧ g=0 := by clear * - cheap low hi hy ha bs g0; omega
        have ny : e=1 → y=0 := by intro eq; rw [node eq,if_neg (by clear * - shape; omega)]
        by_cases aa : a=0
        · have ff := base aa
          clear * - bill aa ff shape hi hy even lo heavy hθ ho ny
          by_cases ii : i=0 <;> omega
        · have av : a=1 := by clear * - shape aa ha; omega
          have iv : i=1 := by
            by_contra ne
            have iy : i=0 := by clear * - ne hi; omega
            have en : e=1 := by
              clear * - shape av even hi parity iy pos hg
              by_cases mm : 1< m <;> omega
            have y0 := ny en
            clear * - shape av iy y0 bill even lo heavy hθ ho bs
            omega
          have mm : m=0 ∧ i=1 ∧ b=1 := by
            clear * - shape av even hi parity cheap ny hm pos hg bs iv
            by_cases mm : 1< m <;> omega
          have rn := one mm.2.2 av (by clear * - mm shape; omega)
          clear * - rn flat tp bad mm shape av h1 hz pos hg fee ny hy hi bs ha
          omega
  · have small : 52*(k+2*i-m)+17*m+20*i+24*d+20*y-20*(a%2)-16*b < 0 := by
      have zc : 2*Z ≤ m+a+i-2*d-2*y := by clear * - bb h4 fac; omega
      clear * - cheap zc fee
      omega
    clear * - small hm hi hy bs fee ha low boost corner even
    by_cases aa : a=0 <;> by_cases yy : y=0 <;> omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitOfNativeCompanionEvenScalar6432

-- Source unit TiltPlus45.lean
section UnitOfTiltPlus45
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem tiltplus45 (p : Rows) (yy : y=j) (gg : G=g) (g0 : 0≤ g)
    (rel : l ≤ 2*Z-o) (par : l%2=y) (even : (k+2*a)%4=0) (tp : 0≤ T+k+3*i)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q)
    (node : e=1 → y=(if 0< g then 1 else 0))
    (flat : (R-T)%4=0) (go : (g-zd)%4=0) (H ξ ψ : ℤ) (hn : 0≤ H) (hc : H+i≤1)
    (xe : 4*ξ=k+4*H-2*a-4*R) (ye : 4*ψ=θ-l-2*a-4*R)
    (lc : T-ψ%2≤ v) (lv : T+ξ-ξ%2-ψ≤ v) :
    0 ≤ 17*k-6*l+4*a-4*(a%2)+58*i+4*zd+8*v+4*T := by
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
  have base : a%2≤ a := by clear * - ha; omega
  have two : (k+2*i)%2=0 := by clear * - even;omega
  have tight : 0≤ k+2*i ∧ m ≤ k+2*i := by clear * - kk hm;omega
  have fake : 0<2*m-θ ∨ k+2*i=0 := by
    clear * - hl even base hm kk lc tp bad hi hz
    omega
  have fee : a≤2*o+y+i := by clear * - hh hf; omega
  have node' : i=1 → y=(if 0< g then 1 else 0) := by
    intro ii; exact node (by clear * - ii hi; omega)
  have pz : 0< Z → Z ≤ max (-(zd+R)) (-(g+T)) := by intro z; have h := (p.second_companion z).1; rwa [gg] at h
  rcases fake with heavy|shallow
  · rw [max_eq_right heavy.le] at hl
    have sim : 7*(k+2*i-m)+4*(2*m-θ+2*i-l)+(2*θ-m)+4*(a-a%2)+4*zd+8*H+12*(T+k+3*i)<8 :=
      by clear * - lv bad xe ye; omega
    have hn0 : H=0 ∧ T= -k-3*i ∧ a≤1 ∧ zd≤1 := by
      clear * - sim x0 ha base hl tight hz hn tp; omega
    have lim : k+2*i=m ∧ l=2*m-θ+2*i := by
      clear * - sim x0 ha base hl tight hz hn tp heavy kd even hi par hθ ho;omega
    have pr := p.polar
    have hq := p.second_wronskian
    have pol := p.polar_lower
    have du : 0 ≤ 2*θ-m ∧ 2*θ-m+4*zd<8 := by
      clear * - sim lim x0 hz hn0 ha; omega
    by_cases heavyM : θ-m < (m+1)/2
    · have hpol := pr heavyM
      have c : 2*o-(2*θ-m) ≤ a-i-y ∨ 3*(2*o-(2*θ-m))≤2*o-2*y+2-2*i := by
        clear * - sharp hq gg hθ ho hpol hi
        by_cases pos : 0 < θ-(m+1)/2-a-e+i
        · right
          have b : 2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2) ≤ θ-(m+1)/2-a-e+i+1 := by
            clear * - pos; omega
          omega
        · left
          have b : (max 0 (θ-(m+1)/2-a-e+i)+1)/2=0 := by clear * - pos; omega
          rw [b] at sharp
          omega
      have ff : (3*o+6*zd-(2*θ-m)+i-a)%8=0 := by
        clear * - flat hpol hn0 lim hθ go; omega
      have ek : (2*o-(2*θ-m)-2*i+2*a)%4=0 := by
        clear * - even lim hθ; omega
      have f4 : (4*o-3*(2*θ-m))%8=4 := by
        have xi : ξ%2=1 := by clear * - lv bad xe ye sim x0 lim hz hn0 ha; omega
        clear * - xi lim hθ xe hpol hn0; omega
      have a1 := hn0.2.2.1
      clear * - hy hi ho fee ha hz du c ff ek f4 a1
      generalize 2*θ-m = d0 at du c ff ek f4
      have oo : -1≤ o ∧ o≤6 := by clear * - du c hy hi ha hz fee a1;omega
      obtain ⟨ol,ou⟩ := oo
      interval_cases o <;> by_cases it : i=0 <;> omega
    · have mb : m≤3 := by clear * - heavyM hz du;omega
      have fixed : m=2 ∧ θ=3 ∧ zd=0 := by
        clear * - heavyM mb hm even heavy lim du hz; omega
      have fixg : g=0 ∧ o=3 ∧ y=1 := by
        clear * - fixed go hθ hy ho fee hi ha g0; omega
      have ix : i=0 ∧ k=2 ∧ l=1 ∧ a=1 := by
        clear * - fixed fixg node' hi even lim hn0 ha
        obtain ⟨eq,_,_⟩ := fixg
        rw [eq] at node'
        simp at node'
        omega
      have P := pz (by clear * - ix rel fixg; omega)
      have pr := p.polar_lower
      clear * - fixed fixg ix P hn0 sharp gg hq ho hi flat bad xe ye lc lv pr rel
      omega
  · have m0 : m=0 := by clear * - kk hm shallow; omega
    have shape : l≤2*i ∧ a-a%2+zd≤2 := by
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
end UnitOfTiltPlus45

-- Source unit CutTilt45.lean
section UnitOfCutTilt45
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem tilt45 (p : Rows) (yy : y=j) (gg : G=g) (g0 : 0≤ g)
    (rel : l ≤ 2*Z-o) (par : l%2=y) (even : (k+2*a)%4=0) (tp : 0≤ T+k+3*i)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q)
    (node : e=1 → y=(if 0< g then 1 else 0))
    (flat : (R-T)%4=0) (go : (g-zd)%4=0) (H ξ ψ : ℤ) (hn : 0≤ H) (hc : H+i≤1)
    (xe : 4*ξ=k+4*H-2*a-4*R) (ye : 4*ψ=θ-l-2*a-4*R)
    (lc : T-ψ%2≤ v) (lv : T+ξ-ξ%2-ψ≤ v) :
    0 ≤ 5*k-l+o+16*i+2*zd+4*v := by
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
  have bound : -i≤ o := by clear * - ha hh hf hy hi ho; omega
  have tight : 0≤ k+2*i ∧ m ≤ k+2*i := by clear * - kk hm; omega
  have less : k+2*i≤ g-zd := by clear * - lv xe ye bad hθ hn tp even go; omega
  have stronger : 5*k-l+o+16*i+2*zd+4*v≤ -4 := by
    clear * - bad hθ ye even go
    omega
  have lo : k-l+o+4*i+2*zd≤0 := by clear * - lc tp stronger; omega
  have upper : k+2*i≤2 := by
    clear * - less lo bound tight hl hθ even hi hz go
    by_cases heavy : 0 < 2*m-θ <;> omega
  have pol := p.polar_lower
  have cone := p.leading_odd
  have hd := p.second_wronskian
  clear * - lv xe ye lc sharp hd gg hz pol less lo bound tight hl hθ even hi go hm stronger ha hh hy ho hf upper tp hn node g0 flat
  by_cases it : i=0 <;> by_cases he : k+2*i=0 <;> lia

theorem product45 (p : Rows) (yy : y=j) (bs : 0≤ b ∧ b≤ i) (even : k%2=0)
    (prior : 0 ≤ 6*k+3*a-a%2+20*i-2*b+4*v) :
    0 ≤ 6*k+4*a+2*d-4*(a%2)+22*i-2*b+4*v := by
  have hh := p.middle
  have hf := p.factor
  have ha := p.leading
  have hy := p.source
  have hi := p.site
  have ho := p.second_factor
  have fee : -i≤ d := by clear * - hh hf ha hy hi ho yy; omega
  by_cases odd : a%2=1 <;> by_cases it : i=0 <;> omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitOfCutTilt45

-- Source unit CrossHeavy41.lean
section UnitOfCrossHeavy41
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {a d b i e y r s : ℤ}

theorem root_heavy41 (ha : 0 ≤ a) (fee : a ≤ 4*d+3*y+i) (hi : 0 ≤ i ∧ i ≤ e ∧ e ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) (bs : 0 ≤ b ∧ b ≤ i) (boost : b=1 → a ≠ 0)
    (cut : r ≤ a-y-i ∨ 3*r ≤ 4*d+2-2*e)
    (se : 0 ≤ s ∧ s ≤ 3) (even : (r-2*i+2*a)%4=0)
    (flat : (6*s+r+2*d+y+i-a)%8=0)
    (pm : a+e-i<2 ∨ a+e-i< r+4*s → (a+e-i)%2=0)
    (node : e=1 → y=0 → s=0 ∧ 0< r)
    (root : 2*a+5*d+2*i-4*b-3*r-s<0)
    (small : 2*a+5*d+2*i-4*b-3*r-2<0) : False := by
  rcases cut with h|h
  · have eq : r=a-y-i ∧ (d=0 ∨ d=1) ∧ i=b ∧ (a=4*d+3*y+i ∨ a=3*y+i-1) := by
      clear * - ha fee hi hy bs boost small h
      by_cases it : i=0 <;> by_cases y0 : y=0 <;> omega
    rcases eq with ⟨eq,ed,bi,ea⟩
    rcases ed with ed|ed <;> rcases ea with ea|ea <;> by_cases it : i=0 <;> grind (liaSteps := 1000) -ring
  · have eq : (a=0 ∨ a=1) ∧ 0≤ d ∧ d≤3 ∧ (r=0 ∨ r=2) := by
      clear * - ha fee hi hy bs boost small h even
      by_cases it : i=0 <;> by_cases a0 : a=0 <;> omega
    rcases eq with ⟨ea,dp,dl,er⟩
    rcases ea with ea|ea <;> rcases er with er|er <;> by_cases it : i=0 <;> grind (liaSteps := 1200) -ring

theorem flat_heavy41 {H Ex : ℤ}
    (ha : 0 ≤ a) (fee : a ≤ 4*d+3*y+i) (hi : 0 ≤ i ∧ i ≤ e ∧ e ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) (bs : 0 ≤ b ∧ b ≤ i) (boost : b=1 → a ≠ 0)
    (cut : r ≤ a-y-i ∨ 3*r ≤ 4*d+2-2*e)
    (se : 0 ≤ s ∧ s ≤ 3) (even : (r-2*i+2*a)%4=0)
    (flat : (6*s+r+2*d+y+i-a)%8=0)
    (pm : a+e-i<2 ∨ a+e-i< r+4*s → (a+e-i)%2=0)
    (node : e=1 → y=0 → s=0 ∧ 0< r)
    (hc : 0 ≤ H ∧ H ≤ Ex ∧ H+i ≤ 1) (site : e=1 → i=0 → 0< a → 1 ≤ Ex)
    (hx : (5*r+4*s+2*i-2*a+4*H)%8=0)
    (bad : 13*a+26*d-6*(a%2)+y-7*i-8*b+4*Ex-19*r<0) :
    False := by
  rcases cut with h|h
  · have eq : r=a-y-i ∧ 0≤ d ∧ d≤3 ∧ (a=4*d+3*y+i ∨ a=4*d+3*y+i-1) := by
      clear * - ha fee hi hy bs boost bad h hc
      by_cases it : i=0 <;> by_cases y0 : y=0 <;> omega
    rcases eq with ⟨eq,dp,dl,ea⟩
    rcases ea with ea|ea <;> by_cases it : i=0 <;> by_cases yt : y=0 <;> grind (liaSteps := 1000) -ring
  · have eq : (a=0 ∨ a=1) ∧ 0≤ d ∧ d≤19 ∧ 0≤ r ∧ r≤24 := by
      clear * - ha fee hi hy bs boost bad h hc even
      by_cases it : i=0 <;> by_cases a0 : a=0 <;> omega
    rcases eq with ⟨ea,dp,dl,rl,ru⟩
    have ed : 4*d+2-2*e-3*r≤2 := by
      clear * - ha fee hi hy bs boost bad h hc even ea dp
      rcases ea with ea|ea <;> by_cases it : i=0 <;> omega
    rcases ea with ea|ea <;> by_cases it : i=0 <;> by_cases yt : y=0 <;> grind (liaSteps := 2100) -ring
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitOfCrossHeavy41

-- Source unit CutC45.lean
section UnitOfCutC45
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

private theorem heavyC45 {N : ℤ}
    (hi : 0≤ i ∧ i≤ e ∧ e≤1) (hy : 0≤ y ∧ y≤1) (ha : 0≤ a) (fee : a≤4*d+3*y+i)
    (bs : 0≤ b ∧ b≤ i) (bt : a=0→ b≤0)
    (H : ℤ) (hn : 0≤ H) (hc : H+i≤1)
    (m4 : (3*N+4*H-4*d-2*y)%8=0) (m2 : (N-2*i+2*a)%4=0)
    (cut : N+i+y≤ a ∨ 3*N≤4*d+2-2*e)
    (pay : 5*a+10*d-4*(a%2)-8*b+y-i+2*H<7*N)
    (par : a+e-i< N→(a+e-i-N)%2=0)
    (hard : i=1 → y=0 → (N+2*d+y+i-a)%8=0)
    (exclude : ¬ (i=1 ∧ N=0 ∧ a=1 ∧ b=1 ∧ y=0)) : False := by
  have cheap : -i≤ d := by clear * - ha fee hy hi;omega
  have de : d+1≥0 := by omega
  have asmall : a%2 ≤ a := by omega
  have it : i=0 ∨ i=1 := by omega
  have yt : y=0 ∨ y=1 := by omega
  have b1 : b=0 ∨ b=1 := by omega
  have hx : H=0 ∨ H=1 := by omega
  have exc : e=0 → a=1 → N=2 → False := by
    intro ee aa nn
    have := par (by omega)
    omega
  clear par
  rcases cut with j|j
  · have dc : d≤5 := by
      clear * - j pay ha fee hy bs hi hn
      by_cases it : i=0 <;> by_cases yt : y=0 <;> omega
    have dl : -1≤ d := by omega
    interval_cases d <;> rcases it with rfl|rfl <;> rcases yt with rfl|rfl <;>
      omega
  · have ac : a≤4 := by
      clear * - j pay ha fee hy bs hi hn cheap
      by_cases it : i=0 <;> by_cases yt : y=0 <;> omega
    interval_cases a <;> rcases it with rfl|rfl <;> rcases yt with rfl|rfl <;>
      first | omega | grind (liaSteps := 3000) -ring

theorem cutC45 (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (even : (k+2*a)%4=0) (node : e=1 → y=(if 0< g then 1 else 0))
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q)
    (bs : 0 ≤ b ∧ b ≤ i)
    (boost : b=1 → a=0 → m+1 ≤ k+2*i)
    (one : b=1 → a=1 → k= -2 → 0≤ R) (flat : (R-T)%4=0)
    (tp : 0 ≤ T+k+3*i) (ro : -π₀-1+e ≤ 4*R)
    (H : ℤ) (hn : 0≤ H) (hc : H+i≤1) (angle : (k+4*H-2*a-4*R)%8=0) :
    0 ≤ 10*k-13*Z+3*a+4*d-2*(a%2)+33*i-4*b+R+H := by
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
  have base : a%2 ≤ a := by clear * - ha; omega
  have two : (k + 2*i)%2=0 := by clear * - even; omega
  have rem : k+2*i=m → (m+2*a-2*i)%4=0 := by clear * - even; omega
  have base0 (aa : a=0) : b ≤ k+2*i-m := by clear * - aa boost bs hi low; omega
  by_contra! bad
  have pos : 0 < Z := by
    clear * - bad low hm hi ha hy fee dd even bs base0 rl hn
    by_cases aa : a=0 <;> omega
  have hp := p.quartic
  have ft := p.fourth
  obtain ⟨h1,h2⟩ := p.second_companion pos
  have h4 : 4*Z ≤ π₀+1-y := by clear * - h2 ft hz hy; omega
  have cc : π₀=a+3*i ∨ π₀=4*m+4*i-e ∨ π₀=2*m+a+2*i-h := by clear * - hp; omega
  have parity := p.parity37
  have corner : ¬ (i=1 ∧ k= -2 ∧ a=1 ∧ b=1) := by
    rintro ⟨iv,kv,av,bo⟩
    have rn := one bo av kv
    have tz : T= -1 ∧ Z=1 := by clear * - rn h1 hz tp g0 iv kv pos; omega
    have dn : 0≤ d := by clear * - av fee hy hi; omega
    clear * - iv kv av bo rn flat tz dn bad hn
    omega
  have pe (small : a+e-i< m) : (a+e-i-m)%2=0 := parity (by omega) small
  have ee : e=0 ∨ e=1 := by omega
  have ha0 : 0≤ a-a%2 := by omega
  have pz : 0≤ k+2*i := by omega
  have kv : k+2*i≤ m ∨ m+1≤ k+2*i := by omega
  have slim (pp : π₀≤2*m+a+3*i) : False := by
    have bd : 40*(k+2*i-m)+12*m+2*a+6*i-8*(a%2)-16*b+4*H+y+e < 14 := by
      clear * - pp ro h4 bad fee
      omega
    have km : k+2*i=m ∧ m=0 := by
      clear * - bd low even hm hi ha hy bs hn
      by_cases it : i=0 <;> by_cases ao : a%2=0 <;> omega
    have za : a%2=i := by clear * - km even hi; omega
    have extra : -i≤ T := by clear * - tp km;omega
    have bnd : Z≤ -R ∨ Z≤ i := by clear * - extra h1 hz g0;omega
    clear * - pp ro h4 bad pos hi ha fee hy bs corner even hn hc km za bnd angle
    by_cases it : i=0
    · clear angle; omega
    have ar : a≤17 := by clear * - pp ro h4 bad km hi ha fee hy bs hn; omega
    have eq : k= -2 ∧ H=0 := by clear * - it hi hn hc km; omega
    obtain ⟨eqk,eqH⟩ := eq
    rw [eqk,eqH] at angle
    by_cases bb : b=0 <;> omega
  rcases cc with aa|mm|bb
  · exact slim (by clear * - aa hm;omega)
  · have tl : -m-i ≤ T := by clear * - mm ft hi; omega
    have zm : Z ≤ m+i := by clear * - mm h4 hi hy; omega
    rcases le_max_iff.mp h1 with left|right
    · have less : Z≤ -R := by clear * - left hz; omega
      have dd0 : 10*(k+2*i-m)+2*m+2*i-2*(a%2)-4*b+H < 3*y := by
        clear * - less rl zm bad fee; omega
      have lim : k+2*i=m ∧ m≤2 := by
        clear * - dd0 low hm hi even bs hn hy; omega
      have ac : a≤7 := by clear * - bad lim hi ha fee hy bs hn less zm ro mm; omega
      clear * - mm less ro pos zm h4 hm hi ha hy fee even corner bs rl angle hc hn bad base0 pe dd lim ac
      interval_cases a <;> by_cases it : i=0 <;> omega
    have upper : Z+g ≤ m+i := by clear * - right tl; omega
    have bill : 10*(k+2*i-m)+3*a+4*d-2*(a%2)-4*b+R+H+13*(m+i-Z-g) < 3*m-13*g := by
      clear * - bad; omega
    have rt : T≤ -(Z+g) := by clear * - right; omega
    by_cases heavy : θ-m < (m+1)/2
    · obtain ⟨pol,aux⟩ := hard heavy
      have gap : 20*(k+2*i-m)+5*a+10*d-4*(a%2)-8*b+y-i+2*H+26*(m+i-Z-g) < 7*(m-4*g) := by
        clear * - bill pol ho hθ; omega
      have cd : m-4*g+i+y≤ a ∨ 3*(m-4*g)≤4*d+2-2*e := by clear * - aux;omega
      have cap : k+2*i=m ∧ Z+g=m+i := by
        clear * - gap cd hm low ha fee hy base0 bs hi dd upper hn
        by_cases it : i=0 <;> by_cases ab : a=0 <;> omega
      obtain ⟨ku,zz⟩ := cap
      rw [zz] at rt
      have tx : T= -m-i := by clear * - tl rt;omega
      rw [tx] at flat
      have m4 : (3*(m-4*g)+4*H-4*d-2*y)%8=0 := by
        clear * - angle pol ho hθ ku; omega
      have m2 : (m-4*g-2*i+2*a)%4=0 := by clear * - ku even; omega
      have ih : i=1 → y=0 → g=0 := by
        intro ii yy
        have nd := node (by clear * - ii hi; omega)
        clear * - yy nd g0
        split_ifs at nd <;> omega
      apply heavyC45 hi hy ha fee bs (fun a0 => by have hi := base0 a0; clear * - hi ku;omega) H hn hc m4 m2 cd
      · clear * - gap ku zz; omega
      · intro lt
        have hh := pe (by clear * - lt g0;omega)
        clear * - hh; omega
      · intro ii yy
        have gg := ih ii yy
        clear * - flat pol hθ ho gg; omega
      · rintro ⟨ii,zi,aa,bo,yy⟩
        have gg := ih ii yy
        clear * - corner gg zi ii aa bo ku; omega
    · have lr : (m+1)/2-i ≤ a+2*R := by clear * - heavy pl; omega
      have lite : 40*(k+2*i-m)+10*a-8*(a%2)-16*b+m-2*i+4*H+52*(m+i-Z-g)+36*g<8*y := by
        clear * - bill heavy lr ho hθ; omega
      have bound : k+2*i=m ∧ Z=m+i ∧ g=0 ∧ a≤3 := by
        clear * - lite hi hy bs hm low upper ha hn g0; omega
      obtain ⟨ku,zz,gz,ac⟩ := bound
      have tx : T= -m-i := by clear * - tl rt gz zz; omega
      have hyi : y+i≤1 := by clear * - h4 mm zz hi;omega
      rw [tx] at flat
      have pay : 3*a-2*(a%2)-4*b+R+H<2*y := by
        clear * - heavy hθ ho gz bill ku zz; omega
      have bt : a=0 → b≤0 := by clear * - base0 ku; omega
      clear * - hi hy bs hm ha hn hc pay ku zz pos flat hyi angle even lr corner bt ac
      interval_cases a <;> by_cases it : i=0 <;> omega
  · exact slim (by clear * - bb hh;omega)
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitOfCutC45

import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e


theorem row51EC (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (loc : (0<g → zd=0 ∧ y=e) ∧ (0<zd → y=0))
    (zp : zd+R≠g+T → Z=max 0 (-(min (zd+R) (g+T))))
    (pole : 0<Z → l=2*Z-o)
    (ju : (o-l+2*zd-2*a)%4=0) (go : (g-zd)%2=0)
    (at_node : e=1 → y=(if 0 < g then 1 else 0))
    (ro : -π₀-1+e ≤ 4*R)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q)
    (even : (k+2*a)%4=0) (eq : 2*U=R-T) (pay : T+U-U%2≤ v) :
    0 ≤ 3*k-Z+a-a%2+10*i+3*v := by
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
  have base : 4*Z ≤ π₀+1-y := by
    by_cases q : 0< Z
    · exact h4 q
    · clear * - hp ha hi hy q; omega
  have sq : π₀≤2*m+a+3*i ∨ π₀=4*m+4*i-e := by clear * - hm hh hp; omega
  have k2 : k%2=0 := by clear * - even; omega
  have price : 4*R+4*T-8 ≤ 8*v := by clear * - pay eq; omega

  have vp : min R T ≤ v := by clear * - eq pay; omega
  by_contra! bad
  rcases sq with light|heavy
  · clear * - bad kk base ft ro vp light hi hy ha even hm
    grind (liaSteps := 3000) -ring
  have tlo : -m-i≤ T := by clear * - heavy ft hi; omega
  have zz : Z≤ m+i := by clear * - heavy base hi hy;omega
  have nz : 0< Z := by clear * - bad kk ro heavy hi vp tlo az;omega
  have top : k+2*i=m := by clear * - bad kk rl price tlo zz hi ha hm; omega
  have narrow : a≤12 ∧ m≤24 ∧ m+i-2≤Z := by
    clear * - bad top rl price tlo zz hi ha hm; omega
  have alt : Z≤ -R ∨ Z≤ -g-T := by
    have := (pc nz).1
    clear * - this hz; omega
  have ru : 4*R≥4*d+2*y+4*g-2*m-2*i-2*a ∨ 4*R≥ m-2*i-2*a := by
    clear * - po pl ho hθ
    by_cases up : θ-m<(m+1)/2 <;> omega


  have vlo : -m-i≤v := by clear * - heavy hi ro tlo vp;omega
  have force : -R<Z := by
    clear * - bad top narrow price tlo vlo zz hi even hm eq pay rl ha
    grind (liaSteps := 3200) -ring
  have forced : Z= -g-T := by
    have : zd+R≠g+T := by clear * - force alt hz;omega
    have := zp this
    clear * - this force hz alt nz;omega
  have evg : g=0 ∨ g=2 := by
    by_cases gt : 0<g
    · have := (loc.1 gt).1
      clear * - this forced narrow tlo go gt; omega
    · clear * - g0 gt;omega
  have jp : (o-Z-a)%2=0 := by
    have := pole nz
    clear * - this ju go evg;omega

  have mp : 2 ≤ m := by clear * - bad vlo zz top even hm az;omega
  have small : a < m+i := by clear * - bad top vlo zz hi even; grind -ring
  rcases evg with eg|eg
  · have strong : m-2*i-2*a-2 ≤ 4*R := by
      by_cases up : θ-m<(m+1)/2
      · have := po up
        clear * - this sharp hθ hq ho eg small hy hi
        by_cases pos : 0≤θ-(m+1)/2-a-e+i <;> omega
      · clear * - up pl;omega
    have tight : m=2 ∧ i=0 ∧ a=1 ∧ Z=2 := by
      clear * - bad top price tlo vlo zz mp small hi even forced eg strong ha
      grind (liaSteps := 2200) -ring
    clear * - tight at_node jp eg pe hi ho
    grind -ring
  · have tiny : m=6 ∧ i=0 ∧ a=1 ∧ R= -2 := by
      clear * - bad top mp price tlo vlo forced eg nz hi even ha rl
      grind (liaSteps := 2200) -ring
    clear * - tiny fee hy ru eg;omega

theorem row51EB (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (bs : 0 ≤ b ∧ b ≤ i) (boost : b=1 → (a=0 ∨ 0<m) → m+1 ≤ k+2*i)
    (ro : -π₀-1+e ≤ 4*R)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q)
    (even : (k+2*a)%4=0) (eq : 2*U=R-T) (pay : T+U-U%2≤ v) :
    0 ≤ 3*k+a+a%2+12*i-4*b+4*v := by
  subst G j
  have ha := p.leading
  have hh := p.middle
  have hf := p.factor
  have ho := p.second_factor
  have hm := p.plane
  have hu := p.plane_upper
  have kd := p.determinant
  have hθ := p.wronskian
  have hq := p.second_wronskian
  have hp := p.quartic
  have ft := p.fourth
  have pl := p.polar_lower
  have po := p.polar
  have hy : 0≤ y ∧ y≤1 := by have := p.source; omega
  have hi : 0≤ i ∧ i≤ e ∧ e≤1 := by have := p.site; omega
  have kk : m-2*i≤ k := by clear * - kd; omega
  have rl : -m-2*i-2*a ≤ 4*R := by clear * - pl hu hm; omega
  have sq : π₀≤2*m+a+3*i ∨ π₀=4*m+4*i-e := by clear * - hm hh hp; omega
  have price : 4*R+4*T-8 ≤ 8*v := by clear * - pay eq; omega
  have vp : min R T ≤ v := by clear * - eq pay; omega
  by_contra! bad
  rcases sq with light|heavy
  · clear * - bad kk ft ro vp light hi ha even hm bs
    grind (liaSteps := 2700) -ring
  have tlo : -m-i≤ T := by clear * - heavy ft hi; omega
  have vlo : -m-i≤ v := by clear * - heavy hi ro tlo vp;omega
  have lone : m=4 ∧ i=0 ∧ a=2 ∧ R= -2 := by
    clear * - bad kk price rl tlo vlo hi ha even hm bs boost
    grind (liaSteps := 4100) -ring
  clear * - lone sharp hu hh hf ho hθ hq hy g0 hi pl
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

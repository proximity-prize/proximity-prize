import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem row47T (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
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
    0 ≤ 3*k-l-2*Z+a+4*d-2*o+9*i+zd := by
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
  have lean : 3*k-4*Z+a+2*d-y+9*i+zd ≤ 3*k-l-2*Z+a+4*d-2*o+9*i+zd := by
    clear * - rel ho;omega
  by_contra! bad
  have loss : 3*k-4*Z+a+2*d-y+9*i+zd < 0 := lean.trans_lt bad
  have mid : 3*k-l-2*Z+a-2*y+9*i+zd<0 := by clear * - bad ho;omega
  have high : m+a≤5 ∨ l≤2*m-θ+2*i := by
    clear * - sq mid base hl kk hi hm hy ha hz
    grind (liaSteps := 2400) -ring
  rcases sq with light|heavy
  · have small : m≤2 ∧ k+2*i=m ∧ d≤1 := by
      clear * - loss kk k2 base light hi hy hz dd hm
      grind (liaSteps := 2600) -ring
    clear * - small mid loss kk base light hi hy hz fee dd hm ha g0 hθ ho hq bo pc ft hl even ye flat go
    have le := small.1
    interval_cases m <;> grind (liaSteps := 6800) (splits := 40) -ring
  have alt : Z=0 ∨ Z≤ -R ∨ Z≤ -g-T := by
    by_cases pos : 0< Z
    · have := (pc pos).1
      clear * - this hz; omega
    · clear * - z0 pos;omega
  have tlo : -m-i≤ T := by clear * - heavy ft hi; omega
  have zz : Z≤ m+i := by clear * - heavy base hi hy;omega
  have bound : 3*m≤4*d+2*y+4*g ∨
      m+y+i-a≤4*g ∨ m+(m+1)/2+e≤6*g+2*d+1 := by
    by_cases up : θ-m<(m+1)/2
    · have := po up
      clear * - this sharp hθ hq ho
      by_cases pos : 0≤θ-(m+1)/2-a-e+i <;> omega
    · clear * - up hθ ho; omega
  have small : a≤5 ∧ d≤5 ∧ k+2*i≤ m+2 := by
    clear * - loss kk zz tlo alt bound rl hi hy dd ha hm bs g0 hz fee base heavy
    grind (liaSteps := 5200) -ring
  have tight : k+2*i=m ∧ m+i-g-2≤ Z := by
    clear * - loss kk zz tlo alt bound rl hi hy dd ha hm bs g0 hz fee base heavy even small
    grind (liaSteps := 4200) -ring
  have angle : (o+2*zd-l-2*a)%4=0 := by clear * - ye go;omega
  have nt : 0< Z := by
    clear * - loss mid tight even ha hm dd hy hi hz angle rel ho
    grind (liaSteps := 3400) -ring
  rcases alt with z|zr|zt
  · omega
  · have m5 : m≤5 := by
      clear * - loss zr tight ha hm dd hy hi hz rl small;omega
    clear * - nt zr m5 loss mid high tight small hi hy fee dd ha hm g0 hθ ho hq bo pc ft hl even ye flat go hz pl po base heavy tlo zz bound rl angle
    interval_cases m <;> grind (liaSteps := 3900) (splits := 50) -ring
  have u : 4*g+a+2*d-y-i+zd< m := by clear * - zt loss tight tlo;omega
  have n : m-4*g≤5 ∧ zd≤4 := by
    clear * - u small bound hi hy dd ha hz fee g0 hm
    grind (liaSteps := 2100) -ring
  have cases : m=4*g-2 ∨ m=4*g ∨ m=4*g+2 ∨ m=4*g+4 := by
    clear * - u n even tight hi hy dd ha hz; omega
  have slack : 3*m+a+2*d-y+3*i+zd+4*g+4*T<0 := by
    clear * - loss tight zt; omega
  by_cases near : θ-m<(m+1)/2
  · have eq := po near
    have low : m+y+i-a≤4*g ∨ m+(m+1)/2+e≤6*g+2*d+1 := by
      clear * - eq sharp hθ hq ho
      by_cases pos : 0≤θ-(m+1)/2-a-e+i <;> omega
    have phase : (2*d+y+2*zd-m-i-a-2*T)%8=0 := by
      clear * - eq flat go ho hθ;omega
    clear * - cases u n slack tlo low hi hy dd ha hz fee even tight phase go nt hm g0
    rcases cases with eq|eq|eq|eq <;> subst m <;> grind (liaSteps := 3400) -ring
  have sm : m≤6 := by
    clear * - near u hi hy ha hz ho hθ dd small
    omega
  clear * - near sm cases u n slack tlo zt loss mid high tight small hi hy fee dd ha hm g0 hθ ho hq bo pc ft hl even ye flat go hz pl base heavy rl angle nt rel
  interval_cases m <;> grind (liaSteps := 15800) (splits := 50) -ring

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e


private theorem low49E (ha : 0≤ a) (fee : a≤4*d+3*y+i) (hi : 0≤ i ∧ i≤ e ∧ e≤1)
    (hy : 0≤ y ∧ y≤1) (hm : 0≤ m) (bs : 0≤ b ∧ b≤ i)
    (kk : m-2*i≤ k) (even : (k+2*a)%4=0)
    (light : 4*Z≤2*m+a+3*i+1-y) (vv : -(2*m+a+3*i+1)≤4*v)
    (ba : 18*k-8*Z+5*a+4*d-(a%2)+68*i-12*b+16*v<0) : False := by
  have cap : 6*m+18*(k+2*i-m)< y-13*i+12*b+6+a%2 := by
    omega
  have mz : m=0 ∧ k= -2*i := by clear * - cap kk hi hy bs hm even; omega
  have ev : (a+3*i)%2=0 := by clear * - even mz;omega
  have b1 : 4*Z≤ a+3*i ∧ -(a+3*i)≤4*v := by clear * - light ev vv mz hy;omega
  have tt : (a+3*i)%4=0 := by
    clear * - ba hi fee hy bs b1 mz
    by_contra nx
    have := show 4*Z+1≤ a+3*i ∧ -(a+3*i)+1≤4*v by omega
    omega
  have hh : a≤4*d+i := by clear * - fee hy tt;omega
  have aa : a%2=i := by clear * - ev hi;omega
  clear * - ba b1 aa hh bs mz;omega

private theorem high49E (ha : 0≤ a) (fee : a≤4*d+3*y+i) (hi : 0≤ i ∧ i≤ e ∧ e≤1)
    (hy : 0≤ y ∧ y≤1) (hm : 0≤ m) (bs : 0≤ b ∧ b≤ i)
    (g0 : 0≤ g) (dd : 0≤ d) (w : ℤ)
    (wa : w=0 ∨ w=4)
    (force : 2*w+12*(i-b)+8*g+a+4*d-a%2<16)
    (sh : (w+3*m+2*i-2*a)%16=8)
    (pr : (2*m≤ w ∧ 3*m≤4*d+2*y+4*g) ∨ 4*d+2*y+4*g=m+w)
    (sx : 4*d+4*y-4*g-2*a-w+m+2*i≤0 ∨ 2*y-8*g-w+2*m+2*e-2≤0)
    (ro : 2*a+2*e≤ w+3*m+2*i+1)
    (pe : 0< m → a+e-i< m → (a+e-i-m)%2=0) : False := by
  have g1 : g≤1 := by clear * - g0 ha wa dd bs force;omega
  have d3 : d≤3 := by clear * - g0 ha wa dd bs force;omega
  rcases wa with rfl|rfl
  · rcases pr with small|eqm
    · clear * - small hi hm ha ro sh; omega
    rcases sx with aa|zz
    · have eq : a=4*d+3*y+i := by clear * - fee eqm aa;omega
      have dg : d+g≤1 := by clear * - eq force bs hi hy;omega
      clear * - dg dd g0 eq eqm sh;omega
    · have dz : d=0 ∧ y=0 := by clear * - zz eqm dd hy hi;omega
      clear * - sh dz eqm g0 g1 ha fee hi;omega
  · have zz : g=0 ∧ d≤1 := by clear * - force bs ha dd g0;omega
    have m2 : m≤2 := by clear * - zz pr hy;omega
    have z8 : 4+3*m+2*i-2*a=8 := by
      have lo : -1≤4+3*m+2*i-2*a := by clear * - hi ro;omega
      have up : 4+3*m+2*i-2*a≤12 := by clear * - m2 ha hi;omega
      clear * - lo up sh;omega
    have am : m=2 ∧ a=i+1 := by clear * - z8 m2 ha hi; omega
    have dy : d=1 ∧ y=1 := by clear * - am pr zz hy;omega
    have ev : e=0 := by clear * - am dy sx zz hi;omega
    clear * - am pe ev hi;omega

theorem row49E (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (bs : 0 ≤ b ∧ b ≤ i) (at_node : e=1 → y=(if 0 < g then 1 else 0))
    (rel : l ≤ 2*Z-o) (par : l%2=y) (z0 : 0 ≤ Z)
    (boost : b=1 → a=0 → m+1 ≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2 ≤ k)
    (hn : 0 ≤ H) (hc : H+i≤1) (ex : 0 ≤ Ex) (hex : H≤ Ex) (site : e=1 → i=0 → 0< a → 1 ≤ Ex)
    (tp : 0 ≤ T+k+3*i) (ro : -π₀-1+e ≤ 4*R)
    (one : b=1 → a=1 → k= -2 → 0≤ R)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q)
    (even : (k+2*a)%4=0) (eq : 2*U=R-T) (pay : T+U-U%2≤ v) :
    0 ≤ 18*k-l-6*Z+5*a+4*d-o-(a%2)+68*i-12*b+16*v := by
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
  have hy : 0≤ y ∧ y≤1 := by have := p.source; clear * - this;omega
  have hi : 0≤ i ∧ i≤ e ∧ e≤1 := by have := p.site; clear * - this;omega
  have fac : a+h=4*d+3*y := by clear * - hf ho; omega
  have fee : a≤4*d+3*y+i := by clear * - fac hh; omega
  have dd : -i≤ d := by clear * - fee ha hi hy; omega
  have kk : m-2*i≤ k := by clear * - kd; omega
  have az : a%2≤ a := by clear * - ha; omega
  have rl : -m-2*i-2*a ≤ 4*R := by clear * - pl hu hm; omega
  have h4 : 0< Z → 4*Z≤π₀+1-y := by
    intro pos
    have := (pc pos).2
    clear * - this ft hz hy; omega
  have tight : 4*Z≤π₀+1-y := by
    by_cases hz : 0< Z
    · exact h4 hz
    · clear * - hz hp hy ha hi;omega

  have vv : -(π₀+1) ≤ 4*v := by
    clear * - ft ro eq hi pay
    by_cases su : U<0 <;> omega
  by_contra! bad
  have ba : 18*k-8*Z+5*a+4*d-(a%2)+68*i-12*b+16*v < 0 := by
    clear * - bad rel; omega
  have sq : π₀≤2*m+a+3*i ∨ π₀=4*m+4*i-e := by clear * - hm hh hp; omega
  rcases sq with light|heavy
  · exact low49E ha fee hi hy hm bs kk even (by clear * - tight light;omega) (by clear * - vv light;omega) ba
  have vt : -m-i ≤ v := by clear * - vv heavy hi;omega
  have tt : -m-i ≤ T := by clear * - ft heavy hi;omega
  have mid : m+2*i+2*a < 4*Z := by
    clear * - ba hi hy hm ha kk fee az dd bs boost vt
    have d1 : d<0 → i=1 ∧ a=0 := by clear * - dd hi ha fee hy;omega
    by_cases d0 : d<0
    · obtain ⟨il,al⟩:=d1 d0
      by_cases it : b=1
      · have : m+1≤ k+2*i:=boost it al
        omega
      · omega
    · omega
  have gr : Z+g+T≤0 := by
    have := (pc (by clear * - ha hm hi mid;omega)).1
    clear * - this mid rl hz; omega
  let w := m+2*a+2*i+4*R
  have wn : 0≤ w := by unfold w;clear * - rl;omega
  have fb : 2*w+18*(k+2*i-m)+12*(i-b)+8*g+16*(T+m+i)+a+4*d-a%2<16*(U%2) := by
    unfold w
    clear * - ba eq pay gr
    omega
  have dn : 0≤ d := by
    have gg : i=1 → y=1 → 0< g := by
      intro ii yy'
      have v := at_node (by clear * - ii hi;omega)
      clear * - v yy'
      split at v <;> omega
    clear * - dd ha fee hy bs gg hi boost wn fb tt kk g0
    by_contra! h
    have ca : i=1 ∧ a=0 ∧ y=1 := by clear * - dd hi ha fee hy h;omega
    have := gg ca.1 ca.2.2
    by_cases bb : b=1
    · have := boost bb ca.2.1;omega
    · omega
  have clean : k=m-2*i ∧ T= -m-i ∧ U%2=1 ∧ w≤7 ∧ 2*w+12*(i-b)+8*g+a+4*d-a%2<16 := by
    clear * - fb wn hi bs az kk tt g0 dn
    clear_value w
    omega
  obtain ⟨kd,td,eq1,w7,ff⟩ := clean
  have ww : w=0 ∨ w=4 := by clear * - wn w7 even kd;unfold w at *;omega
  have sh : (w+3*m+2*i-2*a)%16=8 := by unfold w; clear * - eq1 eq td;omega
  have pr : (2*m≤ w ∧ 3*m≤4*d+2*y+4*g) ∨ 4*d+2*y+4*g=m+w := by
    unfold w
    by_cases q : θ-m<(m+1)/2
    · have eq := po q
      right; clear * - eq hθ ho;omega
    · left;clear * - q pl ho hθ;omega
  have sx : 4*d+4*y-4*g-2*a-w+m+2*i≤0 ∨ 2*y-8*g-w+2*m+2*e-2≤0 := by
    unfold w
    clear * - sharp hq hθ ho
    by_cases pos : 0 < θ-(m+1)/2-a-e+i
    · right
      have c : 2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2) ≤ θ-(m+1)/2-a-e+i+1 := by
        clear * - pos; omega
      omega
    · left;omega
  have rr : 2*a+2*e≤ w+3*m+2*i+1 := by unfold w;clear * - heavy ro;omega
  exact high49E ha fee hi hy hm bs g0 dn w ww ff sh pr sx rr pe

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

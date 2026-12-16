import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e


private theorem low49F (fee : a≤4*d+3*y+i) (hi : 0≤ i ∧ i≤ e ∧ e≤1)
    (hy : 0≤ y ∧ y≤1) (hm : 0≤ m) (hn : 0≤ H)
    (kk : m-2*i≤ k) (even : (k+2*a)%4=0)
    (light : 4*Z≤2*m+a+3*i+1-y)
    (ba : 9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H<0) : False := by
  have cap : 3*m+9*(k+2*i-m)<3*(a%2)+3-3*i := by omega
  have mz : m=0 ∧ k= -2*i := by clear * - cap kk hi hm even; omega
  have ev : (a+3*i)%2=0 := by clear * - even mz;omega
  have b1 : 4*Z≤ a+3*i := by clear * - light ev mz hy;omega
  have aa : a%2=i := by clear * - ev hi;omega
  have tt : (a+3*i)%4=0 := by
    clear * - ba hi fee hy b1 mz aa hn
    by_contra nx
    have := show 4*Z+1≤ a+3*i by omega
    omega
  have hh : a≤4*d+i := by clear * - fee hy tt;omega
  clear * - ba b1 aa hh hn mz;omega

private theorem medium49F (ha : 0≤ a) (fee : a≤4*d+3*y+i) (hi : 0≤ i ∧ i≤ e ∧ e≤1)
    (hy : 0≤ y ∧ y≤1) (hm : 0≤ m) (hn : 0≤ H)
    (kk : m-2*i≤ k) (even : (k+2*a)%4=0)
    (z : Z≤ m+i) (zr : Z≤ -R) (rl : -m-2*i-2*a≤4*R)
    (angle : (k+4*H-2*a-4*R)%8=0)
    (ba : 9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H<0) : False := by
  have cap : 4*d-3*(a%2)+3*i+9*(k+2*i-m)+3*H<0 := by clear * - z zr rl ba;omega
  have dn : 0≤ d := by
    by_contra! h
    have : a=0 ∧ i=1 := by clear * - ha fee hy hi h;omega
    clear * - this fee hm kk hn hy ba zr rl;omega
  have eq : d=0 ∧ a%2=1 ∧ i=0 ∧ H=0 ∧ k=m := by clear * - cap kk hi hn dn;omega
  have km : m=2 ∧ a=3 := by clear * - eq kk even ba fee hy hm ha zr rl;omega
  clear * - eq km angle ba zr rl;omega

private theorem upper49F (ha : 0≤ a) (fee : a≤4*d+3*y+i) (hi : 0≤ i ∧ i≤ e ∧ e≤1)
    (hy : 0≤ y ∧ y≤1) (hm : 0≤ m) (hn : 0≤ H)
    (kk : m-2*i≤ k) (even : (k+2*a)%4=0)
    (pe : 0< m → a+e-i< m → (a+e-i-m)%2=0)
    (angle : (k+4*H-2*a-4*R)%8=0)
    (hg : Z+g≤ m+i)
    (cut : ((m-4*g≤ a-y-i) ∧ 2*R=2*d+y+2*g-m-i-a) ∨ 3*(m-4*g)≤4*d+2-2*e)
    (ba : 9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H<0) : False := by
  have nn : 9*(k+2*i-m)-3*(m-4*g)+2*a+4*d-3*(a%2)+i+3*H<0 := by clear * - ba hg;omega
  rcases cut with ⟨le,eq⟩|le
  · have eq1 : i=0 ∧ a%2=1 ∧ H=0 ∧ k=m ∧ m-4*g=a-y :=
      by clear * - le nn kk hi fee hn;omega
    have eq2 : y=1 ∧ a=4*d+3 := by clear * - le nn eq1 even fee hy;omega
    clear * - angle eq1 eq2 eq;omega
  · have eq1 : i=0 ∧ H=0 ∧ k=m ∧ a=1 ∧ e=0 ∧ 3*(m-4*g)=4*d+2 := by
      clear * - le nn kk hi ha hn even
      have low : k=m-2*i ∧ H=0 ∧ a≤1 := by omega
      by_cases z : a=0 <;> by_cases q : i=0 <;> omega
    have mm : 2≤ m := by clear * - hm eq1 even;omega
    have := pe (by omega) (by omega)
    clear * - this eq1 even;omega

theorem row49F (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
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
    0 ≤ 9*k-l-10*Z+2*a+4*d-o-3*(a%2)+31*i+3*H := by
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
  have hi : 0≤ i ∧ i≤ e ∧ e≤1 := by have := p.site;clear * - this;omega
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
  have tight : 4*Z≤π₀+1-y := by
    by_cases hz : 0< Z
    · exact h4 hz
    · clear * - hz hp hy ha hi;omega

  by_contra! bad
  have ba : 9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H < 0 := by
    clear * - bad rel; omega
  have sq : π₀≤2*m+a+3*i ∨ π₀=4*m+4*i-e := by clear * - hm hh hp; omega
  rcases sq with light|heavy
  · exact low49F fee hi hy hm hn kk even (by clear * - tight light;omega) ba
  have tt : -m-i ≤ T := by clear * - ft heavy hi;omega
  have hz0 : Z≤ m+i := by clear * - tight heavy hi hy;omega
  have pos : 0< Z := by
    clear * - ba kk ha hm hi hn fee hy dd even
    by_cases ii : i=0 <;> by_cases aa : a=1 <;> omega
  have hg : Z+g≤ m+i := by
    rcases le_max_iff.mp (pc pos).1 with h|h
    · exact (medium49F ha fee hi hy hm hn kk even hz0 (by clear * - h hz;omega) rl angle ba).elim
    · clear * - h tt; omega
  apply upper49F ha fee hi hy hm hn kk even pe angle hg _ ba
  by_cases q : θ-m<(m+1)/2
  · have eq := po q
    clear * - sharp hq hθ ho eq
    by_cases pos : 0 < θ-(m+1)/2-a-e+i
    · right
      have c : 2*((max 0 (θ-(m+1)/2-a-e+i)+1)/2) ≤ θ-(m+1)/2-a-e+i+1 := by
        clear * - pos; omega
      omega
    · left;omega
  · right
    have eg : e=1 → y=1 → 0< g := by
      intro ee yy
      have := at_node ee
      clear * - this yy;split at this <;> omega
    clear * - eg hi hy ho hθ g0 q
    by_cases ee : e=1 <;> by_cases yy : y=1 <;> omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

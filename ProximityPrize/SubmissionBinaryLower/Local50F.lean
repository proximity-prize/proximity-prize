import ProximityPrize.SubmissionBinaryLower.Local48F
import ProximityPrize.SubmissionBinaryLower.Local49F
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import Mathlib.Tactic.IntervalCases
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b v H Ex U ξ ψ : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

theorem row50F (p : Rows) (g0 : 0 ≤ g) (gg : g=G) (yy : y=j)
    (bs : 0 ≤ b ∧ b ≤ i) (at_node : e=1 → y=(if 0 < g then 1 else 0))
    (rel : l ≤ 2*Z-o) (par : l%2=y) (z0 : 0 ≤ Z)
    (boost : b=1 → (a=0 ∨ 0< m) → m+1 ≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2 ≤ k)
    (hn : 0 ≤ H) (hc : H+i≤1) (ex : 0 ≤ Ex) (hex : H≤ Ex) (site : e=1 → i=0 → 0< a → 1 ≤ Ex)
    (tp : 0 ≤ T+k+3*i) (ro : -π₀-1+e ≤ 4*R)
    (one : b=1 → a=1 → k= -2 → 0≤ R)
    (sharp : o+g-a-R-(max 0 (θ-(m+1)/2-a-e+i)+1)/2 ≤ Q)
    (even : (k+2*a)%4=0) (flat : (R-T)%4=0) (go : (g-zd)%4=0)
    (angle : (k+4*H-2*a-4*R)%8=0) (tilt : (o+2*g-l-2*a-4*R)%8=0)
    (pole : 0< Z → l=2*Z-o) :
    0 ≤ 17*k-l-20*Z+5*a+10*d-3*o-3*(a%2)+56*i-8*b+zd+2*R+4*H := by
  have old := row48F p g0 gg yy bs at_node rel par z0 boost tiny hn hc ex hex site tp ro one sharp even flat go angle tilt pole
  have prior := row49F p g0 gg yy bs at_node rel par z0 (fun u v => boost u (.inl v)) tiny hn hc ex hex site tp ro one sharp even flat go angle tilt pole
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

  by_contra! neg
  have bad : 17*k-22*Z+5*a+6*d-2*y-3*(a%2)+56*i-8*b+zd+2*R+4*H<0 := by
    clear * - neg rel ho;omega
  have pos : 0< Z := by
    by_contra! z1
    have low : k=m ∧ m=0 ∧ i=0 ∧ d=0 ∧ a=0 ∧ R=0 ∧ zd≤1 ∧ y=1 := by
      clear * - z1 z0 bad rl kk bs hy hi hz hn ha az fee hm even;omega
    clear * - z1 z0 low go tilt ho neg rel bs hz hn
    omega
  have lz := pole pos
  have owe : 8*k-10*Z+3*a+2*d-2*y+25*i-8*b+zd+2*R+H<0 := by
    clear * - neg prior ho;omega
  have od : a%2≤1 := by omega
  have step : m+b ≤ k+2*i ∨ m=0 := by clear * - hm hi bs boost kk;omega
  have sq : π₀≤2*m+a+3*i ∨ π₀=4*m+4*i-e := by clear * - hm hh hp;omega
  by_cases light : π₀≤2*m+a+3*i
  · have mz : m=0 ∧ k= -2*i := by
      have cap : 34*(k-m+2*i)+10*m+4*d+6*i-16*b+y+e < 18 := by
        clear * - bad ro tight light fee hz hn od;omega
      clear * - cap kk step hm bs hi hy dd even;omega
    have ev : a%2=i ∧ (a+3*i)%2=0 := by clear * - even mz hi;omega
    have exactz : 4*Z=a+3*i := by
      have ce : 4*Z≤ a+3*i := by clear * - light tight mz hy ev;omega
      by_contra ne
      have tiny : 4*Z+2≤ a+3*i := by clear * - ne ce ev;omega
      have dn : d≥0 := by clear * - pos tiny fee hi hy;omega
      clear * - tiny dn bad ro light mz ev hz hn bs hi hy fee;omega
    have rl0 : -Z≤ R ∧ -Z≤ T := by clear * - exactz light mz ro ft hi;omega
    have dd0 : Z≤ d+i := by clear * - exactz fee hy;omega
    have il : i=1 ∧ H=0 := by
      clear * - exactz pos dd0 mz ev rl0 bad hz hn hi bs hy hc;omega
    have cp : g%4=0 ∧ (R+Z)%4=0 := by
      have := (pc pos).1
      clear * - this flat go rl0 g0 hz;omega
    have congr : Z%2=1 ∧ y=0 ∧ (2*d+Z+3)%4=0 := by
      clear * - exactz il mz cp tilt angle hy ho lz;omega
    have b1 : b=1 := by clear * - congr bad il mz ev exactz dd0 rl0 cp hz pos bs;omega
    have rr : R= -Z ∧ d≤3 := by
      clear * - congr bad il mz ev exactz dd0 rl0 cp hz pos b1;omega
    have dn : 0≤ d := by clear * - dd0 il pos;omega
    clear * - rr congr il mz ev exactz dd0 pos bad hz old ho lz b1 dn
    have du := rr.2
    interval_cases d <;> omega
  have heavy := sq.resolve_left light
  have tt : -m-i ≤ T := by clear * - heavy ft hi;omega
  have zz : Z≤ m+i := by clear * - heavy tight hi hy;omega
  have pm : 0< m := by clear * - light heavy hm hi ha;omega
  have sk := step.resolve_right (ne_of_gt pm)
  have hg : Z+g≤ m+i := by
    rcases le_max_iff.mp (pc pos).1 with r|r
    · have br : m+28*(m+i-Z)+6*i+18*b+34*(k-m+2*i-b)+5*(4*R+m+2*i+2*a)+
            12*d+18*zd+8*H < 10 := by
        clear * - bad r od hy;omega
      have n : 0≤ d := by
        by_contra! h
        have a0 : a=0 := by clear * - fee ha h hi hy;omega
        clear * - a0 br zz sk dd hz hn rl hi bs pm r pos h
        omega
      have fix : d=0 ∧ Z=m+i ∧ H=0 ∧ k=m-2*i ∧ zd=0 ∧ 4*R+m+2*i+2*a≤1 ∧ a≤3+i := by
        clear * - br zz sk hz hn rl hi bs pm n fee hy even
        omega
      have eq : m=2 ∧ R= -m-i ∧ a=3+i := by
        clear * - fix r pm rl even hi;omega
      clear * - eq fix angle;omega
    · clear * - r tt;omega
  let w := 4*R+m+2*i+2*a
  have wn : 0≤ w := by unfold w;clear * - rl;omega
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
  have old2 : 0≤12*k-15*Z+5*a+3*d-2*y-2*(a%2)+39*i-12*b+zd+3*R+H := by
    clear * - lz old ho;omega
  have pr2 : 0≤9*k-12*Z+2*a+4*d-3*(a%2)+31*i+3*H := by
    clear * - lz prior;omega
  have gap : 4+4*d+4*g+2*(a%2) ≤ m+2*a+w := by
    unfold w
    clear * - pr2 old2 bad hg sk hn bs
    omega
  have cap : 34*(k-m+2*i-b)+44*(m+i-g-Z)+18*b+44*g+8*a+12*d+w <
        11*m+2*i+4*y+6*(a%2) := by
    unfold w
    clear * - bad hz hn
    omega
  rcases pr with small|eqm
  · have eq : k=m-2*i ∧ g=0 ∧ Z=m+i ∧ a≤1 := by
      clear * - cap small sk hg ha az bs hi hy g0
      by_cases aa:2≤ a <;> omega
    have y1 : y=1 := by
      clear * - eq cap gap small sk hi hy ha bs
      omega
    have e0 : e=0 ∧ i=0 := by
      by_contra x
      have := at_node (by clear * - x hi;omega)
      clear * - this y1 eq;split at this <;> omega
    have am : a=1 ∧ m≥2 ∧ m%2=0 := by
      clear * - eq e0 tilt even ho lz y1 pm ha;omega
    have := pe pm (by clear * - e0 am;omega)
    clear * - this am e0;omega
  rcases sx with small|large
  · have mg : m-4*g≤ a-y-i := by clear * - small eqm;omega
    have lo : y=1 ∧ a=4*d+3+i ∧ k=m-2*i+b ∧ Z=m+i-g ∧ m-4*g=a-y-i ∧ H=0 := by
      unfold w at eqm
      clear * - owe eqm mg sk hg fee hz hn hy
      omega
    have sharp0 : 0≤3*i+9*b-3*(a%2) ∧ 3*i+9*b-3*(a%2)<1 := by
      unfold w at eqm
      clear * - lo eqm pr2 bad hz
      omega
    clear * - lo sharp0 bs hi;omega
  · have ea : a≤1 := by
      clear * - cap eqm large hg sk ha g0 bs hi hy od
      omega
    clear * - ea gap eqm hy ha;omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

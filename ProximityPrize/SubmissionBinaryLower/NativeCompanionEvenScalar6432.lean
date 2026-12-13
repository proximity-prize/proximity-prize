import ProximityPrize.SubmissionBinaryLower.NativeCompanionCuts6430
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

private theorem evenSlope6437
    (ai : 0≤a) (di : -1≤d) (dg : 0≤d+i) (ae : a ≤ 4*d+4) (ii : 0≤i) (ie : i≤e) (ee : e≤1)
    (mm : 0≤m) (det : m≤k+2*i) (parity : (k+2*a)%4=0)
    (lead : a+e-i-m < 0 → (a+e-i-m)%2=0)
    (room : Z ≤ m+i-g) (slack : 3*m ≤ 12*g+4*d+2*(1-e)+2*(m+i-g-Z)) :
    0 ≤ 15*k-20*Z+4*a+7*d-2*(a%2)+48*i := by
  have ap : a%2 ≤ a := by omega
  have bound :
      45*(k+2*i-m)+d+10*e-10-6*i+3*(4*a-2*(a%2))+50*(m+i-g-Z)
      ≤ 3*(15*k-20*Z+4*a+7*d-2*(a%2)+48*i) := by
    linarith only [slack]
  by_contra! bad
  have deficit : 45*(k+2*i-m)+d+10*e-10-6*i+3*(4*a-2*(a%2))+50*(m+i-g-Z)<0 :=
    lt_of_le_of_lt bound (by linarith only [bad])
  have dx : k+2*i=m ∧ Z=m+i-g ∧ a≤1 := by
    clear * - deficit det room ai ii ie di ap
    omega
  have az : a=0 := by
    by_contra hn
    have ae : a=1 ∧ e=0 ∧ i=0 := by
      clear * - dx deficit dg ii ie ee ai hn ae
      obtain rfl : a=1 := by omega
      have dn : 0≤d := by omega
      omega
    have neg : a+e-i-m < 0 := by clear * - ae dx parity mm; omega
    have h := lead neg
    clear * - ae dx h parity
    omega
  have paid : 3*m+2*i ≤ 12*g+4*d := by
    clear * - slack dx parity az ii ie
    omega
  linarith only [paid,dg,ii,dx.1,dx.2.1,az,show a%2=0 by simp [az],bad]

private theorem evenPolar6437
    (ai : 0≤a) (di : -1≤d) (ii : 0≤i) (ie : i≤e) (ee : e≤1)
    (mm : 0≤m) (det : m≤k+2*i) (parity : (k+2*a)%4=0)
    (lead : a+e-i-m < 0 → (a+e-i-m)%2=0)
    (room : Z ≤ m+i-g) (hi : 4*Z ≤ 4*m+4*i-e+1-y)
    (ag : a ≤ 4*d+3*y+i) (yy : 0≤y ∧ y≤1) (gg : 0≤g)
    (th : θ=2*d+y+2*g)
    (polar : θ-m<(m+1)/2 → θ-m-i-a=2*R)
    (sharp : 2*d+y+g-a-R-(max 0 (θ-(m+1)/2-a-(e-i))+1)/2 ≤ d+2*g) :
    0 ≤ 15*k-20*Z+4*a+7*d-2*(a%2)+48*i := by
  have dg : 0≤d+i := by clear * - ai ag yy ii; omega
  have solve := evenSlope6437 ai di dg (by linarith only [ag,yy.2,ie,ee]) ii ie ee mm det parity lead room
  by_cases heavy : θ-m<(m+1)/2
  · have hs : y+m+i-a ≤ 4*g+2*((max 0 (θ-(m+1)/2-a-(e-i))+1)/2) := by
      linarith only [sharp,th,polar heavy]
    by_cases lp : θ-(m+1)/2-a-(e-i) ≤ 0
    · rw [max_eq_left lp,show ((0:ℤ)+1)/2=0 by decide] at hs
      have good : 0 ≤ 2*y+2*i+3*d-2*(a%2) := by
        clear * - ag yy ai ii di ee ie
        by_cases neg : d<0
        · have hz : a=0 := by omega
          rw [hz]
          omega
        · by_cases pos : 0<d
          · omega
          by_cases zero : a=0
          · omega
          have ys : 1≤y+i := by omega
          omega
      linarith only [ag,good,hs,room,det]
    · apply solve
      rw [max_eq_right (by omega : 0 ≤ θ-(m+1)/2-a-(e-i))] at hs
      clear * - th hs room
      omega
  · apply solve
    clear * - heavy th hi room yy gg ee
    omega

theorem rowEven (p : Rows) (bs : 0≤b ∧ b≤i)
    (g0 : 0≤g) (gg : g=G) (yy : y=j)
    (at_node : e=1 → y=(if 0<g then 1 else 0) ∧ j=(if 0<G then 1 else 0))
    (rel : l≤2*Z-o) (par : l%2=y) (z0 : 0≤Z)
    (boost : b=1 → a=0 → m+1≤k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
    (even : (k+2*a)%4=0) :
    0 ≤ 15*k-20*Z+4*a+7*d-2*(a%2)+48*i := by
  subst G j
  have s0 : 0≤i ∧ i≤e ∧ e≤1 := by have hx := p.site; clear * - hx; omega
  obtain ⟨ii,ie,ee⟩ := s0
  have ai := p.leading
  have mm := p.plane
  have det : m≤k+2*i := by have hk := p.determinant; clear * - hk; omega
  have yy : 0≤y ∧ y≤1 := by have hx := p.source; clear * - hx; omega
  have ag : a ≤ 4*d+3*y+i := by linarith only [p.factor,p.second_factor,p.middle]
  have dg : 0≤d+i := by clear * - ai ag yy ii; omega
  have di : -1≤d := by linarith only [dg,ie,ee]
  have rem : a%2≤a := by clear * - ai; omega
  have th : θ=2*d+y+2*g := by rw [p.wronskian,p.second_factor]
  by_cases zi : 0 < Z
  case neg =>
    have zn : Z ≤ 0 := le_of_not_gt zi
    linarith only [det,mm,ii,dg,ai,rem,zn]
  have hz := p.denominator
  have ht := p.fourth
  obtain ⟨pr,pq⟩ := p.second_companion zi
  have za : 4*Z ≤ π₀+1-y := by clear * - pq yy hz ht; omega
  have shape : π₀ ≤ 2*m+a+3*i ∨ π₀=4*m+4*i-e := by
    have hp := p.quartic
    have hh := p.middle
    clear * - hp hh mm
    omega
  rcases shape with cap | cap
  · have up : 4*Z ≤ 2*m+a+3*i+1-y := by linarith only [cap,za]
    by_cases large : 2 ≤ k+2*i
    · have rt : a%2 ≤ 1 := by omega
      linarith only [rt,up,det,ag,di,ii,yy.1,large]
    · have zero : k+2*i=0 ∧ m=0 ∧ a%2=i := by
        clear * - even ii ie ee large det mm
        omega
      have ac : 4*Z-3*i ≤ a := by clear * - zero up yy; omega
      have dc : Z-i ≤ d := by clear * - ag ac yy; omega
      linarith only [ac,dc,zero.1,zero.2.2,zi,ie,ee]
  · rw [cap] at za
    have zm : Z ≤ m+i := by clear * - za yy ii ie; omega
    have split : Z ≤ -R ∨ Z ≤ -T-g := by clear * - pr hz; omega
    rcases split with zr | zt
    · have rel : 4*Z ≤ m+2*i+2*a := by
        have hl := p.polar_lower
        have hu := p.plane_upper
        clear * - zr hl hu mm
        omega
      by_cases dc : d<0
      · have ac : a=0 := by clear * - ag ai dc ie ee yy; omega
        linarith only [show a%2=0 by simp [ac],ac,rel,dg,ii,mm,det]
      · have rt : 2*(a%2) ≤ 15*(k+2*i-m)+m+2*i := by
          clear * - det even mm zi zm ii
          omega
        linarith only [rt,show 0≤d from le_of_not_gt dc,rel,zm]
    · have room : Z ≤ m+i-g := by clear * - ht cap ii ie zt; omega
      exact evenPolar6437 ai di ii ie ee mm det even p.leading_parity room za ag yy g0 th
        p.polar (by rw [← p.second_factor, ← p.second_wronskian]; exact p.leading_sharp)

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

import ProximityPrize.SubmissionBinaryLower.NativeCompanionProductScalar6432
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 6500
variable {o g a h y m k Q l R T θ G j d Z π₀ zd i e b : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d Z π₀ zd i e

private theorem slopeProduct6437 {v : ℤ}
    (bs : 0≤b ∧ b≤i) (gg : 0≤g) (ii : 0≤i) (ie : i≤e) (ee : e≤1)
    (ai : 0≤a) (di : -1≤d) (ag : a≤4*d+4)
    (det : 2*((m+1)/2)≤k+2*i) (lead : a+e-i-m < 0 → (a+e-i-m)%2=0)
    (boost : b=1 → a=0 → m+1≤k+2*i)
    (room : Z ≤ m+i-g) (zi : 0<Z) (slack : 3*m ≤ 12*g+4*d+2*(1-e)+2*(m+i-g-Z))
    (rl : -m-2*i-2*a ≤ 4*R) (tl : -m-i ≤ T) (prod : R+T-(R+T)%2 ≤ v)
    (bad : 15*k-20*Z+4*a+7*d-2*(a%2)+50*i-2*b<0) :
    0 ≤ 51*k-56*Z+16*a+22*d-8*(a%2)+170*i-8*b+6*v := by
  have ap : a%2 ≤ a := by clear * - ai; omega
  have low : 45*(k+2*i-m)+d+10*e-10+3*(4*a-2*(a%2))+50*(m+i-g-Z)-6*b<0 := by
    linarith only [bad,slack]
  have dx : k+2*i=m ∧ Z=m+i-g ∧ a≤1 := by
    clear * - low det room ai ii ie di ap bs
    omega
  have az : a=0 := by
    by_contra hn
    have ae : a=1 ∧ e=0 ∧ i=0 := by
      clear * - dx low bs ii ie ee ai hn ag
      have ax : a=1 := by omega
      have dn : 0≤d := by omega
      omega
    have neg : a+e-i-m < 0 := by clear * - ae dx det zi gg; omega
    have h := lead neg
    clear * - ae dx h det
    omega
  have bz : b=0 := by clear * - boost dx az bs ie ee; omega
  have tight : i=0 ∧ 3*m=12*g+4*d+2 := by
    rw [az, bz] at bad
    clear * - slack dx bad ii ie det di
    omega
  let n := (d-1)/3
  have form : 0≤n ∧ d=3*n+1 ∧ m=4*g+4*n+2 := by
    clear * - tight di
    unfold n
    omega
  have vv : -6*g-6*n-2 ≤ v := by
    clear * - form gg az tight rl tl prod
    omega
  rw [az,bz]
  norm_num
  linarith only [vv,form.1,form.2.1,form.2.2,dx.1,dx.2.1,tight.1]

private theorem smallProduct6437
    (bs : 0≤b ∧ b≤i) (ai : 0≤a)
    (ii : 0≤i) (ii' : i≤1) (yy : 0≤y ∧ y≤1) (zi : 0<Z)
    (fac : a+h=4*d+3*y) (ag : a≤4*d+3*y+i)
    (det : 2*((m+1)/2)≤k+2*i) (mm : 0≤m)
    (boost : b=1 → a=0 → m+1≤k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
    (up : 4*Z ≤ 2*m+a+3*i+1-y) :
    0≤15*k-20*Z+4*a+7*d-2*(a%2)+50*i-2*b := by
  have di : -1≤d := by clear * - ii' ag yy ai; omega
  have rt : a%2 ≤ 1 := by omega
  by_cases large : 10 ≤ 15*(k+2*i)-10*m
  · linarith only [rt,up,ag,di,ii,yy.1,large,bs.2]
  have zero : k+2*i=0 ∧ m=0 := by clear * - large det mm; omega
  have ac : 4*Z-3*i-1+y ≤ a := by linarith only [zero.2,up]
  have dc : Z-i≤d := by clear * - ag ac yy; omega
  by_cases ix : i=0
  · by_contra! bad
    have eq : Z=1 ∧ d=1 ∧ a=3 ∧ y=0 := by
      clear * - ac dc bad ix bs yy zi zero
      omega
    have hz : h=1 := by linarith only [fac,eq.2.1,eq.2.2.1,eq.2.2.2]
    linarith only [bad,tiny ix zero.2 eq.2.2.1 hz eq.1,ix,zero.1]
  · have ix' : i=1 := by clear * - ix ii ii'; omega
    by_cases az : a=0
    · have bz : b=0 := by clear * - boost az bs ix' zero; omega
      clear * - dc zero ix' az bz ac yy zi
      omega
    · clear * - ac dc zero ix' bs ai az yy zi
      omega

theorem rowProduct6437 (p : Rows) (bs : 0≤b ∧ b≤i)
    (g0 : 0≤g) (gg : g=G) (yy : y=j)
    (at_node : e=1 → y=(if 0<g then 1 else 0) ∧ j=(if 0<G then 1 else 0))
    (rel : l≤2*Z-o) (par : l%2=y) (z0 : 0≤Z)
    (boost : b=1 → a=0 → m+1≤k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → Z=1 → 2≤k)
    (v : ℤ) (prod : R+T-(R+T)%2 ≤ v) :
    0 ≤ 51*k-56*Z+16*a+22*d-8*(a%2)+170*i-8*b+6*v := by
  have prior := rowProduct p bs g0 gg yy at_node rel par z0 boost tiny v prod
  by_cases aux : 0≤15*k-20*Z+4*a+7*d-2*(a%2)+50*i-2*b
  · linarith only [aux,prior]
  have bad := lt_of_not_ge aux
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
    linarith only [det,mm,ii,dg,ai,rem,zn,bs.2,bad]
  have hz := p.denominator
  have ht := p.fourth
  obtain ⟨pr,pq⟩ := p.second_companion zi
  have za : 4*Z ≤ π₀+1-y := by clear * - pq yy hz ht; omega
  have shape : π₀ ≤ 2*m+a+3*i ∨ π₀=4*m+4*i-e := by
    have hp := p.quartic
    have hh := p.middle
    clear * - hp hh mm
    omega

  have kd : 2*((m+1)/2)≤k+2*i := by linarith only [p.determinant]
  rcases shape with cap | cap
  · have up : 4*Z ≤ 2*m+a+3*i+1-y := by linarith only [cap,za]
    have fac : a+h=4*d+3*y := by linarith only [p.factor,p.second_factor]
    exact (aux (smallProduct6437 bs ai ii (ie.trans ee) yy zi fac ag kd mm boost tiny up)).elim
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
        linarith only [show a%2=0 by simp [ac],ac,rel,dg,ii,mm,det,bs.2,bad]
      · have rt : 2*(a%2) ≤ 15*(k+2*i-m)+m+2*i := by
          have kd := p.determinant
          clear * - kd mm zi zm ii
          omega
        linarith only [rt,show 0≤d from le_of_not_gt dc,rel,zm,bs.2,bad]
    · have room : Z ≤ m+i-g := by clear * - ht cap ii ie zt; omega
      have tl : -m-i ≤ T := by clear * - ht cap ii ie; omega
      have rl : -m-2*i-2*a ≤ 4*R := by
        have hl := p.polar_lower
        have hu := p.plane_upper
        clear * - hl hu mm
        omega
      have solve := slopeProduct6437 (R := R) (T := T) (v := v) bs g0 ii ie ee ai di (by linarith only [ag,yy.2,ie,ee])
        kd p.leading_parity boost room zi
      suffices 3*m ≤ 12*g+4*d+2*(1-e)+2*(m+i-g-Z) from solve this rl tl prod bad
      by_cases heavy : θ-m<(m+1)/2
      · have hs : y+m+i-a ≤ 4*g+2*((max 0 (θ-(m+1)/2-a-(e-i))+1)/2) := by
          linarith only [p.leading_sharp,p.second_wronskian,p.wronskian,p.second_factor,p.polar heavy]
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
          linarith only [ag,good,hs,room,det,bad,bs.2]
        · rw [max_eq_right (by omega : 0 ≤ θ-(m+1)/2-a-(e-i))] at hs
          clear * - th hs room
          omega
      · clear * - heavy th za room yy g0 ee
        omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

import ProximityPrize.SubmissionBinaryLower.EvenReal48
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 7000
namespace AstraLog6430
variable {P i b v kd r e w a G c : ℤ}

theorem plus128Lower49 (pp : P=128) (st : EvenReal48 P i b v kd r e w a G c) :
    6011*v-6266*i+4578*b ≤ 2968*kd+2034*r-2875*w-2093*e+284*(a-a%2)+753*c+7104*(if 0< G then e else 0) := by
  rcases st with ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,cases⟩,gn,zi,zneg,zv,ze,sg⟩
  have pos : 0< P := by clear * - pp; omega
  have emod : a%2≤1 := by clear * - a; omega
  have ae : 0≤ a-a%2 := by clear * - an;omega
  rcases cases with hw|⟨we,wu,wp,gr⟩
  · have jt : 0≤(if 0< G then e else 0) := by clear * - en; split <;> omega
    rcases split48 pos hm with ht|ht|ht
    · by_cases gp : 0< G
      · rw [ite_eq_left gp]
        have :=sg gp
        linarith only [ht,so,ii,bn,bi,iv,vn,rn,ae,cn,this,en]
      rw [ite_eq_right gp]
      have g0:G=0:=by omega
      have ei:=zi g0
      have ev:=zv g0
      have egw:=ze g0
      clear * - ii bi bn vn iv en eu er rn kn so ei ev egw ht hw ae cn
      by_cases vv:v=1
      · obtain ⟨eq,r2,w0,_⟩:=ev vv
        omega
      by_cases iz:i=1
      · have := ei iz
        by_cases bb:b=1 <;> by_cases rr:r=0 <;> omega
      by_cases ee:e=1
      · by_cases rr:r=1 <;> omega
      omega
    · linarith only [ht,pp,so,hw,ii,bn,bi,iv,vn,eu,rn,ae,cn,jt]
    linarith only [ht,pp,so,hw,ii,bn,bi,iv,vn,eu,rn,ae,cn,jt]
  have gp : 0< G := by clear * - gr pos; omega
  rw [ite_eq_left gp]
  have src:=sg gp
  rcases gr with ge|⟨gg,gc⟩
  · subst G
    have gap0 := splitU48 pos hm
    have gh : (2*(kd-r+w)≤ P ∨ kd-r+w=P) ∨ 3*P≤2*(kd-r+w) := by clear * - gap0; tauto
    let s:=2*kd-w+3*i-4*v-b
    let x:=5*r-4*P
    let y:=3*r-2*P
    have s0 : 0≤ s := by unfold s; linarith only [so]
    have sx : (s-e-a-i-b)%2=0 := by unfold s; clear * - er we; omega
    have x5 : (x+4*P)%5=0 := by unfold x; clear * - r; omega
    have xe : (x-e)%2=0 := by unfold x; clear * - er; omega
    have y3 : (y+2*P)%3=0 := by unfold y; clear * - r; omega
    have ye : (y-e)%2=0 := by unfold y; clear * - er; omega
    have hy : a-i+4*v≤ y := by unfold y; linarith only [we,wu]
    have hy' : 5*a+2*e-5*i-2≤3*y := by unfold y; linarith only [we,wp]
    rcases gh with gap|big
    · rcases gap with lt|eq
      · linarith only [so,we,lt,an,emod,cn,ii,iv,vn,bn,bi,eu,en,pp,src]
      have upper : x=s+3*a-3*i+4*v+b := by unfold x s; linarith only [eq,we]
      have cut : 0≤14840*s+6850*x-420*P-11070*a-2840*(a%2)+50110*e-750*v+18140*i-30940*b := by
        clear * - s0 upper sx x5 xe pp ii iv vn eu en bn bi src an av
        clear_value s x
        have cs : (i=0 ∧ v=0 ∧ b=0 ∧ e=0) ∨ (i=0 ∧ v=0 ∧ b=0 ∧ e=1) ∨ (i=0 ∧ v=1 ∧ b=0 ∧ e=1) ∨ (i=1 ∧ v=0 ∧ b=0 ∧ e=1) ∨ (i=1 ∧ v=0 ∧ b=1 ∧ e=1) := by
          clear * - ii iv vn eu en bn bi src
          omega
        rcases cs with h|h|h|h|h
        · have step : x=8 ∨ 18≤ x := by clear * - s0 upper x5 xe pp h an; omega
          rcases step with jump|jump
          · clear * - s0 upper pp h an jump sx; omega
          have pm : a%2≤1 := by clear * - a; omega
          obtain ⟨h1,h2,h3,h4⟩:=h
          linarith only [h1,h2,h3,h4,pm,pp,s0,upper,jump]
        · have step : 3≤ x := by clear * - s0 upper x5 xe pp h an; omega
          have pm : a%2≤1 := by clear * - a; omega
          obtain ⟨h1,h2,h3,h4⟩:=h
          linarith only [h1,h2,h3,h4,pm,pp,s0,upper,step]
        · have step : -2≤ x := by clear * - s0 upper x5 xe pp h an; omega
          have pm : a%2≤1 := by clear * - a; omega
          obtain ⟨h1,h2,h3,h4⟩:=h
          linarith only [h1,h2,h3,h4,pm,pp,s0,upper,step]
        · have step : 0≤ x := by clear * - s0 upper x5 xe pp h an; omega
          have pm : a%2≤1 := by clear * - a; omega
          obtain ⟨h1,h2,h3,h4⟩:=h
          linarith only [h1,h2,h3,h4,pm,pp,s0,upper,step]
        · have step : x=3 ∨ 9≤ x := by clear * - s0 upper x5 xe pp h an; omega
          rcases step with jump|jump
          · clear * - s0 upper pp h an jump sx; omega
          have pm : a%2≤1 := by clear * - a; omega
          obtain ⟨h1,h2,h3,h4⟩:=h
          linarith only [h1,h2,h3,h4,pm,pp,s0,upper,jump]
      unfold x s at cut
      linarith only [cut,we,cn]
    · have cut : 0≤21690*y-24*P-33354*a-1704*(a%2)+30066*e-36066*v+37596*i-27468*b := by
        clear * - y3 ye hy hy' pp ii iv vn eu en bn bi src an av
        clear_value y
        have cs : (i=0 ∧ v=0 ∧ b=0 ∧ e=0) ∨ (i=0 ∧ v=0 ∧ b=0 ∧ e=1) ∨ (i=0 ∧ v=1 ∧ b=0 ∧ e=1) ∨ (i=1 ∧ v=0 ∧ b=0 ∧ e=1) ∨ (i=1 ∧ v=0 ∧ b=1 ∧ e=1) := by
          clear * - ii iv vn eu en bn bi src
          omega
        rcases cs with h|h|h|h|h
        · have step : y=2 ∨ y=8 ∨ 11≤ y := by clear * - y3 ye hy hy' pp h an; omega
          rcases step with jump|jump|jump
          · clear * - hy hy' pp h an jump; omega
          · clear * - hy hy' pp h an jump; omega
          have pm : a%2≤1 := by clear * - a; omega
          obtain ⟨h1,h2,h3,h4⟩:=h
          linarith only [h1,h2,h3,h4,pm,pp,hy',jump]
        · have step : -15≤ y := by clear * - y3 ye hy hy' pp h an; omega
          have pm : a%2≤1 := by clear * - a; omega
          obtain ⟨h1,h2,h3,h4⟩:=h
          linarith only [h1,h2,h3,h4,pm,pp,hy',step]
        · have step : y=5 ∨ 7≤ y := by clear * - y3 ye hy hy' pp h an; omega
          rcases step with jump|jump
          · have av0 := av h.2.1; clear * - hy hy' pp h an jump av0; omega
          have pm : a%2≤1 := by clear * - a; omega
          obtain ⟨h1,h2,h3,h4⟩:=h
          linarith only [h1,h2,h3,h4,pm,pp,hy',jump]
        · have step : -17≤ y := by clear * - y3 ye hy hy' pp h an; omega
          have pm : a%2≤1 := by clear * - a; omega
          obtain ⟨h1,h2,h3,h4⟩:=h
          linarith only [h1,h2,h3,h4,pm,pp,hy',step]
        · have step : -1≤ y := by clear * - y3 ye hy hy' pp h an; omega
          have pm : a%2≤1 := by clear * - a; omega
          obtain ⟨h1,h2,h3,h4⟩:=h
          linarith only [h1,h2,h3,h4,pm,pp,hy',step]
      unfold y at cut
      linarith only [cut,we,cn,big]
  linarith only [pp,gg,gc,ii,bi,bn,vn,iv,en,eu,src,so,an,ae,emod,we,wu,wp]

end AstraLog6430

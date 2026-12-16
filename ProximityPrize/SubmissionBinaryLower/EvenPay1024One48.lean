import ProximityPrize.SubmissionBinaryLower.EvenReal48
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 7000
namespace AstraLog6430
variable {P i b v kd r e w a G c : ℤ}

theorem pay1024One48 (pp : P=1024) (st : EvenReal48 P i b v kd r e w a G c) :
    1186*v-2579*i+1289*b ≤ 564*kd+424*r-565*w-705*e+71*(a-a%2)+145*c+705*(if 0< G then e else 0) := by
  rcases st with ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,cases⟩,gn,zi,zneg,zv,ze,sg⟩
  have pos : 0< P := by clear * - pp; omega
  have emod : a%2≤1 := by clear * - a; omega
  have ae : 0≤ a-a%2 := by clear * - an;omega
  rcases cases with hw|⟨we,wu,wp,gr⟩
  · have jt : 0≤(if 0< G then e else 0) := by clear * - en; split <;> omega
    rcases split48 pos hm with ht|ht|ht
    · by_cases rr : 3≤ r
      · linarith only [ht,so,ii,bn,bi,iv,vn,eu,rr,ae,cn,jt]
      have r2 : r≤2 := by clear * - rr; omega
      have re : (r=0 ∧ e=0) ∨ (r=1 ∧ e=1) ∨ (r=2 ∧ e=0) := by clear * - rn r2 er en eu; omega
      have low : 1186*v-2579*i+1289*b ≤ 564*kd+424*r-565*w-705*e := by
        clear * - rn re ht hw ii bn bi vn iv so
        rcases re with h|h|h <;> by_cases vv:v=1 <;> by_cases iz:i=1 <;> omega
      linarith only [low,ae,cn,jt]
    · linarith only [ht,pp,so,hw,ii,bn,bi,iv,vn,eu,rn,ae,cn,jt]
    linarith only [ht,pp,so,hw,ii,bn,bi,iv,vn,eu,rn,ae,cn,jt]
  have gp : 0< G := by clear * - gr pos; omega
  rw [ite_eq_left gp]
  have src:=sg gp
  rcases gr with ge|⟨gg,gc⟩
  · subst G
    have gh := gap47 pos hm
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
    · have upper : s+3*a-3*i+4*v+b≤ x := by unfold x s; linarith only [gap,we]
      have cut : 0≤2820*s+1414*x-4*P-2120*a-710*(a%2)-580*v+17330*i-10070*b := by
        clear * - s0 upper sx x5 xe pp ii iv vn eu en bn bi src an av
        clear_value s x
        have cs : (i=0 ∧ v=0 ∧ b=0 ∧ e=0) ∨ (i=0 ∧ v=0 ∧ b=0 ∧ e=1) ∨ (i=0 ∧ v=1 ∧ b=0 ∧ e=1) ∨ (i=1 ∧ v=0 ∧ b=0 ∧ e=1) ∨ (i=1 ∧ v=0 ∧ b=1 ∧ e=1) := by
          clear * - ii iv vn eu en bn bi src
          omega
        rcases cs with h|h|h|h|h
        · have step : x=4 ∨ 7≤ x := by clear * - s0 upper x5 xe pp h an; omega
          rcases step with jump|jump
          · clear * - s0 upper pp h an jump sx; omega
          have pm : a%2≤1 := by clear * - a; omega
          obtain ⟨h1,h2,h3,h4⟩:=h
          linarith only [h1,h2,h3,h4,pm,pp,s0,upper,jump]
        · have step : 7≤ x := by clear * - s0 upper x5 xe pp h an; omega
          have pm : a%2≤1 := by clear * - a; omega
          obtain ⟨h1,h2,h3,h4⟩:=h
          linarith only [h1,h2,h3,h4,pm,pp,s0,upper,step]
        · have step : 4≤ x := by clear * - s0 upper x5 xe pp h an; omega
          have pm : a%2≤1 := by clear * - a; omega
          obtain ⟨h1,h2,h3,h4⟩:=h
          linarith only [h1,h2,h3,h4,pm,pp,s0,upper,step]
        · have step : -14≤ x := by clear * - s0 upper x5 xe pp h an; omega
          have pm : a%2≤1 := by clear * - a; omega
          obtain ⟨h1,h2,h3,h4⟩:=h
          linarith only [h1,h2,h3,h4,pm,pp,s0,upper,step]
        · have step : -1≤ x := by clear * - s0 upper x5 xe pp h an; omega
          have pm : a%2≤1 := by clear * - a; omega
          obtain ⟨h1,h2,h3,h4⟩:=h
          linarith only [h1,h2,h3,h4,pm,pp,s0,upper,step]
      unfold x s at cut
      linarith only [cut,we,cn]
    · have cut : 0≤4234*y-4*P-6348*a-426*(a%2)-7116*v+15474*i-7734*b := by
        clear * - y3 ye hy hy' pp ii iv vn eu en bn bi src an av
        clear_value y
        have cs : (i=0 ∧ v=0 ∧ b=0 ∧ e=0) ∨ (i=0 ∧ v=0 ∧ b=0 ∧ e=1) ∨ (i=0 ∧ v=1 ∧ b=0 ∧ e=1) ∨ (i=1 ∧ v=0 ∧ b=0 ∧ e=1) ∨ (i=1 ∧ v=0 ∧ b=1 ∧ e=1) := by
          clear * - ii iv vn eu en bn bi src
          omega
        rcases cs with h|h|h|h|h
        · have step : y=4 ∨ y=10 ∨ y=16 ∨ 17≤ y := by clear * - y3 ye hy hy' pp h an; omega
          rcases step with jump|jump|jump|jump
          · clear * - hy hy' pp h an jump; omega
          · clear * - hy hy' pp h an jump; omega
          · clear * - hy hy' pp h an jump; omega
          have pm : a%2≤1 := by clear * - a; omega
          obtain ⟨h1,h2,h3,h4⟩:=h
          linarith only [h1,h2,h3,h4,pm,pp,hy',jump]
        · have step : y=1 ∨ y=7 ∨ 11≤ y := by clear * - y3 ye hy hy' pp h an; omega
          rcases step with jump|jump|jump
          · clear * - hy hy' pp h an jump; omega
          · clear * - hy hy' pp h an jump; omega
          have pm : a%2≤1 := by clear * - a; omega
          obtain ⟨h1,h2,h3,h4⟩:=h
          linarith only [h1,h2,h3,h4,pm,pp,hy',jump]
        · have step : y=7 ∨ y=13 ∨ y=19 ∨ y=25 ∨ 28≤ y := by clear * - y3 ye hy hy' pp h an; omega
          rcases step with jump|jump|jump|jump|jump
          · have av0 := av h.2.1; clear * - hy hy' pp h an jump av0; omega
          · have av0 := av h.2.1; clear * - hy hy' pp h an jump av0; omega
          · have av0 := av h.2.1; clear * - hy hy' pp h an jump av0; omega
          · have av0 := av h.2.1; clear * - hy hy' pp h an jump av0; omega
          have pm : a%2≤1 := by clear * - a; omega
          obtain ⟨h1,h2,h3,h4⟩:=h
          linarith only [h1,h2,h3,h4,pm,pp,hy',jump]
        · have step : -10≤ y := by clear * - y3 ye hy hy' pp h an; omega
          have pm : a%2≤1 := by clear * - a; omega
          obtain ⟨h1,h2,h3,h4⟩:=h
          linarith only [h1,h2,h3,h4,pm,pp,hy',step]
        · have step : y=1 ∨ y=7 ∨ 8≤ y := by clear * - y3 ye hy hy' pp h an; omega
          rcases step with jump|jump|jump
          · clear * - hy hy' pp h an jump; omega
          · clear * - hy hy' pp h an jump; omega
          have pm : a%2≤1 := by clear * - a; omega
          obtain ⟨h1,h2,h3,h4⟩:=h
          linarith only [h1,h2,h3,h4,pm,pp,hy',jump]
      unfold y at cut
      linarith only [cut,we,cn,big]
  linarith only [pp,gg,gc,ii,bi,bn,vn,iv,en,eu,src,so,an,ae,emod,we,wu,wp]

end AstraLog6430

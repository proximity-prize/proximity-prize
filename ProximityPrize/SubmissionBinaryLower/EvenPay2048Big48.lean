import ProximityPrize.SubmissionBinaryLower.EvenReal48
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 7000
namespace AstraLog6430
variable {P i b v kd r e w a G c : ℤ}

theorem pay2048Big48 (pp : 2048≤ P) (st : EvenReal48 P i b v kd r e w a G c) :
    590*v-1295*i+647*b ≤ 283*kd+212*r-282*w-353*e+0*(a-a%2)+74*c+0*(if 0< G then e else 0) := by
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
      have low : 590*v-1295*i+647*b ≤ 283*kd+212*r-282*w-353*e := by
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
      have cut : 0≤1415*s+705*x+10*P-1405*a-3530*e-240*v+8705*i-5055*b := by
        clear * - s0 upper sx x5 xe pp ii iv vn eu en bn bi src an av
        clear_value s x
        by_cases vv : v=1
        · have := av vv
          omega
        by_cases iz : i=1
        · by_cases bb : b=1 <;> omega
        by_cases ee : e=1 <;> omega
      unfold x s at cut
      linarith only [cut,we,cn]
    · have cut : 0≤2120*y+7*P-3390*a-2118*e-3540*v+7770*i-3882*b := by
        clear * - y3 ye hy hy' pp ii iv vn eu en bn bi src an av
        clear_value y
        by_cases vv : v=1
        · have := av vv
          omega
        by_cases iz : i=1
        · by_cases bb : b=1 <;> omega
        by_cases ee : e=1 <;> omega
      unfold y at cut
      linarith only [cut,we,cn,big]
  linarith only [pp,gg,gc,ii,bi,bn,vn,iv,en,eu,src,so,an,ae,emod,we,wu,wp]

end AstraLog6430

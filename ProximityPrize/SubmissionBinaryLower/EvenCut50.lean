import ProximityPrize.SubmissionBinaryLower.EvenReal48
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 6300
namespace AstraLog6430
variable {P i b v kd r e w a G c:ℤ}

theorem evenCut50 (wide:P=128∨130≤ P) (st:EvenReal48 P i b v kd r e w a G c)
    {ρ:ℤ} (nn:0≤ρ) (rb:8*kd-4*w-34-31*i≤ρ):
    224*v-251*i+28*b≤102*kd+84*r-107*w-14*e+28*c+2*ρ:=by
  rcases st with ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,cases⟩,gn,zi,zneg,zv,ze,sg⟩
  have hP:128≤ P:=by omega
  have pos:0< P:=by omega
  rcases cases with hw|⟨we,wu,wp,gr⟩
  · rcases split48 pos hm with ht|ht|ht
    · clear * - ii bi bn vn iv en eu er rn kn so hw cn ht nn
      by_cases vv:v=1 <;> by_cases iz:i=1 <;> by_cases ey:e=1 <;> omega
    · linarith only [ht,hP,so,hw,ii,bn,bi,iv,vn,eu,rn,cn,nn,rb]
    linarith only [ht,hP,so,hw,ii,bn,bi,iv,vn,eu,rn,cn,nn,rb]
  have gp:0< G:=by omega
  have src:=sg gp
  clear * - ii bi bn vn iv en eu er rn kn so src hP we wu wp gr an av cn nn rb pos hm wide
  rcases gr with ge|⟨gg,gc⟩
  · rcases splitU48 pos hm with ht|ht|ht
    · linarith only [ht,ge,hP,so,we,wu,wp,ii,bn,bi,iv,vn,eu,en,src,rn,cn,an,nn,rb]
    · let x:=5*r-4*P
      have lo:3*a-3*i+4*v+b≤ x:=by unfold x;linarith only [ge,ht,we,so]
      have par:(x-e)%2=0:=by unfold x;clear * - er;omega
      have cut:224*v-251*i+28*b+14*e≤79*x-209*a:=by
        clear * - ii bi bn vn iv en eu an lo par
        clear_value x
        by_cases aa:a=0 <;> by_cases ey:e=1 <;> by_cases iz:i=1 <;> omega
      unfold x at cut
      linarith only [ht,cut,we,ge,cn,nn]
    let y:=3*r-2*P
    have yl:a-i+4*v≤ y:=by unfold y;linarith only [ge,we,wu]
    have yh:5*a+2*e-5*i-2≤3*y:=by unfold y;linarith only [ge,we,wp]
    have par:(y-e)%2=0:=by unfold y;clear * - er;omega
    have y6:y=6→130≤ P:=by unfold y;clear * - wide;omega
    have cut:3*(224*v-251*i+28*b+14*e)≤435*y+3*P-699*a-204-186*i:=by
      clear * - ii bi bn vn iv en eu an av yl yh par src hP y6
      clear_value y
      by_cases vv:v=1
      · have:=av vv;omega
      by_cases aa:5≤ a
      · by_cases iz:i=1 <;> by_cases ey:e=1 <;> omega
      have:a≤4:=by omega
      interval_cases a <;> by_cases iz:i=1 <;> by_cases ey:e=1 <;> omega
    unfold y at cut
    linarith only [ht,we,ge,cut,rb,hP,cn]
  by_cases vv:v=1 <;> by_cases iz:i=1 <;> by_cases ey:e=1 <;> omega
end AstraLog6430

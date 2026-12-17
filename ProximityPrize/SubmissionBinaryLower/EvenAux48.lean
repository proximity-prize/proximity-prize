import ProximityPrize.SubmissionBinaryLower.EvenGap47
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace AstraLog6430
variable {P i b v kd r e w a G c:ℤ}

theorem evenAux48 (p:P=8) (s:EvenSite47 P i b v kd r e w a G c):
    15*v-13*i≤6*kd+6*r-7*w-2*e+(a-a%2)+2*c:=by
  rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
  · clear hg
    have re:e≤ r:=by omega
    have am:0≤ a-a%2:=by omega
    by_cases vv:v=1
    · subst P
      by_cases large:2≤ r
      · have re4:4≤2*r-2*e:=by omega
        linarith only [re4,so,ii,bn,cn,hw,am,vv]
      have disj:kd-r+w=0∨4≤ kd-r+w∨kd-r+w≤ -4:=by omega
      clear hm
      interval_cases r <;> rcases disj with hh|hh|hh <;> omega
    have:=show v=0 by omega
    linarith only [re,am,so,ii,bn,cn,hw,this]
  clear hg
  rcases gr with ge|⟨gg,gc⟩
  · have gap:=gap47 (show 0< P by clear * - p;omega) hm
    clear hm
    subst G
    subst P <;> rcases gap with lt|gt <;>
      by_cases vv:v=1 <;> by_cases iz:i=1 <;> grind
  by_cases bad:a=0∧i=1∧e=1∧3*r-2*G= -1
  · have grow:1≤2*kd-w+3*i-4*v:=by subst P; omega
    linarith only [bad.1,bad.2.1,bad.2.2.1,bad.2.2.2,show a%2=0 by rw [bad.1];decide,grow,gc,we,iv,vn]
  clear hm p gg
  have pos:0≤10*(3*r-2*G)-9*a-3*(a%2)-6*e+12*i-9*v:=by
    have hy:3*(3*r-2*G)≥5*a+2*e-5*i-2:=by linarith only [we,wp]
    have hy':3*r-2*G≥ a-i+4*v:=by linarith only [we,wu,vn]
    let y:=3*r-2*G
    have py:(y-e)%2=0:=by unfold y;omega
    change 3*y≥_ at hy
    change y≥_ at hy'
    change 0≤10*y-9*a-3*(a%2)-6*e+12*i-9*v
    have iu:i≤1:=by omega
    change ¬(a=0∧i=1∧e=1∧y= -1) at bad
    clear * - hy hy' ii iu eu en py an av v iv vn bad
    clear_value y
    by_cases vv:v=1
    · have:=av vv;omega
    by_cases small:a≤1
    · interval_cases a <;> interval_cases i <;> interval_cases e <;> omega
    omega
  linarith only [so,we,pos,bn,gc]

end AstraLog6430

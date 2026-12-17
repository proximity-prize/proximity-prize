import ProximityPrize.SubmissionBinaryLower.EvenGap47
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace AstraLog6430
variable {P i b v kd r e w a G c:ℤ}


theorem evenSmall16 (p:P=16) (s:EvenSite47 P i b v kd r e w a G c):
    14*v-14*i+0*b≤7*kd+5*r-7*w-2*e+1*(a-a%2)+2*c:=by
  subst P
  rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
  · have am:0≤ a-a%2:=by omega
    by_cases rr:2≤r
    · linarith only [ii,bi,bn,vn,iv,eu,so,cn,hw,am,rr]
    have q:kd-r+w≤0∨8≤kd-r+w:=by omega
    clear hg hm
    interval_cases r <;> rcases q with q|q <;> omega
  clear hg
  rcases gr with ge|⟨gg,gc⟩
  · have gap:=gap47 (by decide:0<(16:ℤ)) hm
    clear hm
    subst G
    rcases gap with lt|gt <;>
      by_cases vv:v=1 <;> by_cases iz:i=1 <;> by_cases bo:b=1 <;> grind
  by_cases bad:a=0∧i=1∧e=1∧3*r-2*G= -1
  · have grow:1≤2*kd-w+3*i-4*v:=by omega
    linarith only [bad.1,bad.2.1,bad.2.2.1,bad.2.2.2,show a%2=0 by rw [bad.1];decide,grow,gc,we,iv,vn]
  have pos:0≤17*(3*r-2*G)-15*a-6*(a%2)-12*e+21*i+21*b+0*v+0:=by
    have hy:3*(3*r-2*G)≥5*a+2*e-5*i-2:=by linarith only [we,wp]
    have hy':3*r-2*G≥ a-i+4*v:=by linarith only [we,wu,vn]
    let y:=3*r-2*G
    have py:(y-e)%2=0:=by unfold y;omega
    change 3*y≥_ at hy
    change y≥_ at hy'
    change 0≤17*y-15*a-6*(a%2)-12*e+21*i+21*b+0*v+0
    change ¬(a=0∧i=1∧e=1∧y= -1) at bad
    clear * - hy hy' ii bi bn eu en py an av v iv vn bad
    clear_value y
    by_cases vv:v=1
    · have:=av vv;omega
    by_cases small:a≤1
    · interval_cases a <;> by_cases iz:i=1 <;> by_cases bo:b=1 <;> interval_cases e <;> omega
    omega
  linarith only [so,we,pos,gc,gg]


theorem evenSmall32 (p:P=32) (s:EvenSite47 P i b v kd r e w a G c):
    1037*v-2254*i+1126*b≤528*kd+336*r-500*w-111*e+71*(a-a%2)+137*c:=by
  subst P
  rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
  · have am:0≤ a-a%2:=by omega
    by_cases rr:2≤r
    · linarith only [ii,bi,bn,vn,iv,eu,so,cn,hw,am,rr]
    have q:kd-r+w≤0∨16≤kd-r+w:=by omega
    clear hg hm
    interval_cases r <;> rcases q with q|q <;> omega
  clear hg
  rcases gr with ge|⟨gg,gc⟩
  · have gap:kd-r+w≤16∨kd-r+w=32∨48≤kd-r+w:=by omega
    clear hm
    subst G
    rcases gap with lt|eq|gt <;>
      by_cases vv:v=1 <;> by_cases iz:i=1 <;> by_cases bo:b=1 <;> grind
  have pos:0≤1144*(3*r-2*G)-990*a-426*(a%2)-666*e+8772*i-5172*b+114*v+256:=by
    have hy:3*(3*r-2*G)≥5*a+2*e-5*i-2:=by linarith only [we,wp]
    have hy':3*r-2*G≥ a-i+4*v:=by linarith only [we,wu,vn]
    let y:=3*r-2*G
    have py:(y-e)%2=0:=by unfold y;omega
    change 3*y≥_ at hy
    change y≥_ at hy'
    change 0≤1144*y-990*a-426*(a%2)-666*e+8772*i-5172*b+114*v+256
    clear * - hy hy' ii bi bn eu en py an av v iv vn
    clear_value y
    by_cases vv:v=1
    · have:=av vv;omega
    by_cases small:a≤1
    · interval_cases a <;> by_cases iz:i=1 <;> by_cases bo:b=1 <;> interval_cases e <;> omega
    omega
  linarith only [so,we,pos,gc,gg]

theorem evenSmall64 (p:P=64) (s:EvenSite47 P i b v kd r e w a G c):
    1052*v-2287*i+1140*b≤497*kd+381*r-500*w-636*e+72*(a-a%2)+132*c:=by
  subst P
  rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
  · have am:0≤ a-a%2:=by omega
    by_cases rr:6≤r
    · linarith only [ii,bi,bn,vn,iv,eu,so,cn,hw,am,rr]
    have q:kd-r+w≤-32∨kd-r+w=0∨32≤kd-r+w:=by omega
    clear hg hm
    interval_cases r <;> rcases q with q|q|q <;> by_cases iz:i=1 <;>
      first | omega | (by_cases vv:v=1 <;> by_cases wz:w≤0 <;> omega)
  clear hg
  rcases gr with ge|⟨gg,gc⟩
  · have gap:kd-r+w≤32∨kd-r+w=64∨96≤kd-r+w:=by omega
    clear hm
    subst G
    rcases gap with lt|eq|gt <;>
      by_cases vv:v=1 <;> by_cases iz:i=1 <;> by_cases bo:b=1 <;> grind
  have pos:0≤1265*(3*r-2*G)-1077*a-432*(a%2)-3816*e+9249*i-5349*b-348*v+5120:=by
    have hy:3*(3*r-2*G)≥5*a+2*e-5*i-2:=by linarith only [we,wp]
    have hy':3*r-2*G≥ a-i+4*v:=by linarith only [we,wu,vn]
    let y:=3*r-2*G
    have py:(y-e)%2=0:=by unfold y;omega
    change 3*y≥_ at hy
    change y≥_ at hy'
    change 0≤1265*y-1077*a-432*(a%2)-3816*e+9249*i-5349*b-348*v+5120
    clear * - hy hy' ii bi bn eu en py an av v iv vn
    clear_value y
    by_cases vv:v=1
    · have:=av vv;omega
    by_cases small:a≤1
    · interval_cases a <;> by_cases iz:i=1 <;> by_cases bo:b=1 <;> interval_cases e <;> omega
    omega
  linarith only [so,we,pos,gc,gg]


theorem evenJoint64 (p:P=64) (s:EvenSite47 P i b v kd r e w a G c):
    20732*v-45033*i+22517*b≤9818*kd+7445*r-10000*w-3754*e+1411*(a-a%2)+2738*c+3489*(if 0<G then e else 0):=by
  subst P
  rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
  · have am:0≤ a-a%2:=by omega
    have gp:0≤(if 0<G then e else 0):=by split<;>omega
    by_cases rr:3≤r
    · linarith only [ii,bi,bn,vn,iv,eu,so,cn,hw,am,rr,gp]
    have q:kd-r+w≤0∨32≤kd-r+w:=by omega
    clear hg hm
    interval_cases r <;> rcases q with q|q <;> omega
  rw [ite_eq_left (by omega:0<G)]
  clear hg
  rcases gr with ge|⟨gg,gc⟩
  · have gap:kd-r+w≤32∨kd-r+w=64∨96≤kd-r+w:=by omega
    clear hm
    subst G
    rcases gap with lt|eq|gt <;>
      by_cases vv:v=1 <;> by_cases iz:i=1 <;> by_cases bo:b=1 <;> grind
  have pos:0≤25072*(3*r-2*G)-22080*a-8466*(a%2)-1590*e+181836*i-105648*b-6576*v+512:=by
    have hy:3*(3*r-2*G)≥5*a+2*e-5*i-2:=by linarith only [we,wp]
    have hy':3*r-2*G≥ a-i+4*v:=by linarith only [we,wu,vn]
    let y:=3*r-2*G
    have py:(y-e)%2=0:=by unfold y;omega
    change 3*y≥_ at hy
    change y≥_ at hy'
    change 0≤25072*y-22080*a-8466*(a%2)-1590*e+181836*i-105648*b-6576*v+512
    clear * - hy hy' ii bi bn eu en py an av v iv vn
    clear_value y
    by_cases vv:v=1
    · have:=av vv;omega
    by_cases small:a≤1
    · interval_cases a <;> by_cases iz:i=1 <;> by_cases bo:b=1 <;> interval_cases e <;> omega
    omega
  linarith only [so,we,pos,gc,gg]
end AstraLog6430

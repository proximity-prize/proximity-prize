import ProximityPrize.SubmissionBinaryLower.EvenGap47
set_option Elab.async false
set_option maxHeartbeats 5500000
namespace AstraLog6430
variable {P i b v kd r e w a G c:ℤ}
theorem evenSmall16 (p:P=16) (s:EvenSite47 P i b v kd r e w a G c):
  14*v-14*i+0*b≤7*kd+5*r-7*w-2*e+1*(a-a%2)+2*c:=by
 subst P
 rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
 ·have am:0≤ a-a%2:=by omega
  by_cases rr:2≤r
  ·linarith only [ii,bi,bn,vn,iv,eu,so,cn,hw,am,rr]
  have q:kd-r+w≤0∨8≤kd-r+w:=by omega
  clear hg hm
  interval_cases r <;> rcases q with q|q <;> omega
 clear hg
 rcases gr with ge|⟨gg,gc⟩
 ·have gap:=gap47 (by decide:0<(16:ℤ)) hm
  clear hm
  subst G
  rcases gap with lt|gt <;>
   by_cases vv:v=1 <;> by_cases iz:i=1 <;> by_cases bo:b=1 <;> grind
 by_cases bad:a=0∧i=1∧e=1∧3*r-2*G= -1
 ·have grow:1≤2*kd-w+3*i-4*v:=by omega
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
  ·have:=av vv;omega
  by_cases small:a≤1
  ·interval_cases a <;> by_cases iz:i=1 <;> by_cases bo:b=1 <;> interval_cases e <;> omega
  omega
 linarith only [so,we,pos,gc,gg]
theorem evenJoint32 (p:P=32) (s:EvenSite47 P i b v kd r e w a G c):
  20656*v-44882*i+22451*b≤10533*kd+6666*r-10000*w-3163*e+1407*(a-a%2)+2801*c+2644*(if 0<G then e else 0):=by
 subst P
 rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
 ·have am:0≤ a-a%2:=by omega
  have gp:0≤(if 0<G then e else 0):=by split<;>omega
  by_cases rr:2≤r
  ·linarith only [ii,bi,bn,vn,iv,eu,so,cn,hw,am,rr,gp]
  have q:kd-r+w≤-16∨kd-r+w=0∨16≤kd-r+w:=by omega
  clear hg hm
  interval_cases r <;> rcases q with q|q|q <;> by_cases iz:i=1 <;>
   first | omega | (by_cases vv:v=1 <;> by_cases wz:w≤0 <;> omega)
 rw [ite_eq_left (by omega:0<G)]
 clear hg
 rcases gr with ge|⟨gg,gc⟩
 ·have gap:kd-r+w≤16∨kd-r+w=32∨48≤kd-r+w:=by omega
  clear hm
  subst G
  rcases gap with lt|eq|gt <;>
   by_cases vv:v=1 <;> by_cases iz:i=1 <;> by_cases bo:b=1 <;> grind
 have pos:0≤22799*(3*r-2*G)+174495*i-103107*b+2460*v-19959*a-8442*(a%2)-3114*e+0:=by
  have hy:3*(3*r-2*G)≥5*a+2*e-5*i-2:=by linarith only [we,wp]
  have hy':3*r-2*G≥ a-i+4*v:=by linarith only [we,wu,vn]
  let y:=3*r-2*G
  have py:(y-e)%2=0:=by unfold y;omega
  change 3*y≥_ at hy
  change y≥_ at hy'
  change 0≤22799*y+174495*i-103107*b+2460*v-19959*a-8442*(a%2)-3114*e+0
  clear * - hy hy' ii bi bn eu en py an av v iv vn
  clear_value y
  by_cases vv:v=1
  ·have:=av vv;omega
  by_cases small:a≤1
  ·interval_cases a <;> by_cases iz:i=1 <;> by_cases bo:b=1 <;> interval_cases e <;> omega
  omega
 linarith only [so,we,pos,gc,gg]
theorem evenSmall32 (p:P=32) (s:EvenSite47 P i b v kd r e w a G c):
  21210*v-46067*i+23035*b≤10655*kd+7005*r-10000*w-11670*e+1443*(a-a%2)+2523*c:=by
 subst P
 rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
 ·have am:0≤ a-a%2:=by omega
  by_cases rr:6≤r
  ·linarith only [ii,bi,bn,vn,iv,eu,so,cn,hw,am,rr]
  have q:kd-r+w≤-16∨kd-r+w=0∨16≤kd-r+w:=by omega
  clear hg hm
  interval_cases r <;> rcases q with q|q|q <;> by_cases iz:i=1 <;>
   first | omega | (by_cases vv:v=1 <;> by_cases wz:w≤0 <;> omega)
 clear hg
 rcases gr with ge|⟨gg,gc⟩
 ·have gap:kd-r+w≤16∨kd-r+w=32∨48≤kd-r+w:=by omega
  clear hm
  subst G
  rcases gap with lt|eq|gt <;>
   by_cases vv:v=1 <;> by_cases iz:i=1 <;> by_cases bo:b=1 <;> grind
 have pos:0≤23355*(3*r-2*G)+180507*i-106245*b+600*v-19377*a-8658*(a%2)-70020*e+46848:=by
  have hy:3*(3*r-2*G)≥5*a+2*e-5*i-2:=by linarith only [we,wp]
  have hy':3*r-2*G≥ a-i+4*v:=by linarith only [we,wu,vn]
  let y:=3*r-2*G
  have py:(y-e)%2=0:=by unfold y;omega
  change 3*y≥_ at hy
  change y≥_ at hy'
  change 0≤23355*y+180507*i-106245*b+600*v-19377*a-8658*(a%2)-70020*e+46848
  clear * - hy hy' ii bi bn eu en py an av v iv vn
  clear_value y
  by_cases vv:v=1
  ·have:=av vv;omega
  by_cases small:a≤1
  ·interval_cases a <;> by_cases iz:i=1 <;> by_cases bo:b=1 <;> interval_cases e <;> omega
  omega
 linarith only [so,we,pos,gc,gg]
theorem evenJoint64 (p:P=64) (s:EvenSite47 P i b v kd r e w a G c):
  20726*v-45015*i+22510*b≤9793*kd+7463*r-10000*w-11221*e+1409*(a-a%2)+2744*c+11490*(if 0<G then e else 0):=by
 subst P
 rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
 ·have am:0≤ a-a%2:=by omega
  have gp:0≤(if 0<G then e else 0):=by split<;>omega
  by_cases rr:6≤r
  ·linarith only [ii,bi,bn,vn,iv,eu,so,cn,hw,am,rr,gp]
  have q:kd-r+w≤-32∨kd-r+w=0∨32≤kd-r+w:=by omega
  clear hg hm
  interval_cases r <;> rcases q with q|q|q <;> by_cases iz:i=1 <;>
   first | omega | (by_cases vv:v=1 <;> by_cases wz:w≤0 <;> omega)
 rw [ite_eq_left (by omega:0<G)]
 clear hg
 rcases gr with ge|⟨gg,gc⟩
 ·have gap:kd-r+w≤32∨kd-r+w=64∨96≤kd-r+w:=by omega
  clear hm
  subst G
  rcases gap with lt|eq|gt <;>
   by_cases vv:v=1 <;> by_cases iz:i=1 <;> by_cases bo:b=1 <;> grind
 have pos:0≤25133*(3*r-2*G)+181953*i-105681*b-6840*v-22167*a-8454*(a%2)+1614*e+0:=by
  have hy:3*(3*r-2*G)≥5*a+2*e-5*i-2:=by linarith only [we,wp]
  have hy':3*r-2*G≥ a-i+4*v:=by linarith only [we,wu,vn]
  let y:=3*r-2*G
  have py:(y-e)%2=0:=by unfold y;omega
  change 3*y≥_ at hy
  change y≥_ at hy'
  change 0≤25133*y+181953*i-105681*b-6840*v-22167*a-8454*(a%2)+1614*e+0
  clear * - hy hy' ii bi bn eu en py an av v iv vn
  clear_value y
  by_cases vv:v=1
  ·have:=av vv;omega
  by_cases small:a≤1
  ·interval_cases a <;> by_cases iz:i=1 <;> by_cases bo:b=1 <;> interval_cases e <;> omega
  omega
 linarith only [so,we,pos,gc,gg]
theorem evenSmall64 (p:P=64) (s:EvenSite47 P i b v kd r e w a G c):
  21048*v-45716*i+22860*b≤9924*kd+7600*r-10000*w-12696*e+1432*(a-a%2)+2576*c:=by
 subst P
 rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
 ·have am:0≤ a-a%2:=by omega
  by_cases rr:6≤r
  ·linarith only [ii,bi,bn,vn,iv,eu,so,cn,hw,am,rr]
  have q:kd-r+w≤-32∨kd-r+w=0∨32≤kd-r+w:=by omega
  clear hg hm
  interval_cases r <;> rcases q with q|q|q <;> by_cases iz:i=1 <;>
   first | omega | (by_cases vv:v=1 <;> by_cases wz:w≤0 <;> omega)
 clear hg
 rcases gr with ge|⟨gg,gc⟩
 ·have gap:kd-r+w≤32∨kd-r+w=64∨96≤kd-r+w:=by omega
  clear hm
  subst G
  rcases gap with lt|eq|gt <;>
   by_cases vv:v=1 <;> by_cases iz:i=1 <;> by_cases bo:b=1 <;> grind
 have pos:0≤25276*(3*r-2*G)+184980*i-107388*b-7200*v-21636*a-8592*(a%2)-76176*e+51200:=by
  have hy:3*(3*r-2*G)≥5*a+2*e-5*i-2:=by linarith only [we,wp]
  have hy':3*r-2*G≥ a-i+4*v:=by linarith only [we,wu,vn]
  let y:=3*r-2*G
  have py:(y-e)%2=0:=by unfold y;omega
  change 3*y≥_ at hy
  change y≥_ at hy'
  change 0≤25276*y+184980*i-107388*b-7200*v-21636*a-8592*(a%2)-76176*e+51200
  clear * - hy hy' ii bi bn eu en py an av v iv vn
  clear_value y
  by_cases vv:v=1
  ·have:=av vv;omega
  by_cases small:a≤1
  ·interval_cases a <;> by_cases iz:i=1 <;> by_cases bo:b=1 <;> interval_cases e <;> omega
  omega
 linarith only [so,we,pos,gc,gg]
end AstraLog6430

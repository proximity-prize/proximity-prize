import ProximityPrize.SubmissionBinaryLower.EvenPay128Lower48

set_option Elab.async false
set_option maxHeartbeats 5600000
set_option maxRecDepth 5400
namespace AstraLog6430
variable {P i b v kd r e w a G c:ℤ}
theorem evenSmall16_63 (p:P=16) (s:EvenSite47 P i b v kd r e w a G c):
  159*v-159*i-12*b≤70*kd+62*r-78*w-24*e+8*(a-a%2)+24*c:=by
 subst P
 rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
 ·have am:0≤ a-a%2:=by omega
  by_cases rr:3≤r
  ·linarith only[ii,bi,bn,vn,iv,eu,so,cn,hw,am,rr]
  have q:kd-r+w≤0∨8≤kd-r+w:=by omega
  clear hg hm
  interval_cases r<;>rcases q with q|q<;>omega
 rcases gr with ge|⟨gg,gc⟩
 ·clear hg
  subst G
  have gap:kd-r+w≤8∨kd-r+w=16∨24≤kd-r+w:=by omega
  clear hm
  rcases gap with lt|eq|gt <;>
   by_cases vv:v=1<;>by_cases iz:i=1<;>by_cases bo:b=1<;>first | omega | (interval_cases e<;>grind)
 let y:=3*r-2*G
 let d:=2*kd-w+3*i-b-4*v
 have hy:3*y≥5*a+2*e-5*i-2:=by unfold y;linarith only[we,wp]
 have hy':y≥a-i+4*v:=by unfold y;linarith only[we,wu]
 have py:(y-e)%2=0:=by unfold y;omega
 have dn:0≤d:=by unfold d;omega
 have side:y= -1→i=1→e=1→a=0→b=0→1≤d:=by
  intro ey hi he ha hb
  have ww:w=2*r+1:=by unfold y at ey;linarith only[ey,we,ha]
  have kd0:kd-r+1≠0:=by clear * - ww hm er he;omega
  unfold d at dn ⊢
  clear * - ww kd0 dn iv vn hi hb
  omega
 have pos:0≤35*y-35*a-8*(a%2)-24*e+54*i+47*b-19*v+35*d:=by
  clear * - hy hy' py dn side ii bi bn eu en an av v iv vn
  clear_value y d
  by_cases vv:v=1
  ·have:=av vv;omega
  by_cases small:a≤3
  ·interval_cases a<;>by_cases iz:i=1<;>interval_cases e<;>omega
  omega
 unfold y d at pos
 linarith only[so,we,pos,gc]

import ProximityPrize.SubmissionBinaryLower.JointMain67
import ProximityPrize.SubmissionBinaryLower.EvenCoupon52Wide
import ProximityPrize.SubmissionBinaryLower.NativeEven53
import ProximityPrize.SubmissionBinaryLower.EvenPlus128Upper49
import ProximityPrize.SubmissionBinaryLower.EvenPay512Big48




set_option Elab.async false
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000
namespace AstraLog6430
variable {P i b v kd r e w a G c:ℤ}
section
theorem even51Big (lim:P=128) (st:EvenReal48 P i b v kd r e w a G c)
  {ρ:ℤ} (nn:0≤ρ) (rb:8*kd-4*w-34-31*i≤ρ) :
  180*v-217*i+27*b≤84*kd+67*r-86*w-111*e+22*c+0*(if 0<G then e else 0)+1*ρ:=by
 rcases st with ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,_,cases⟩,_,_,_,_,_,sg⟩
 have pos:0<P:=by omega
 rcases cases with hw|⟨we,wu,wp,gr⟩
 ·suffices z:180*v-217*i+27*b≤84*kd+67*r-86*w-111*e+22*c+1*ρ by split<;>omega
  rcases split48 pos hm with ht|ht|ht
  ·clear * - ii bi bn vn iv en eu er rn kn so hw cn ht nn
   have kv:kd<0∨kd=0∨(0<kd∧v=0)∨(2≤kd∧v=1):=by omega
   rcases kv with z|z|z|z<;>omega
  ·linarith only[ht,lim,so,hw,ii,bn,bi,iv,vn,eu,en,kn,rn,cn,nn,rb]
  linarith only[ht,lim,so,hw,ii,bn,bi,iv,vn,eu,en,kn,rn,cn,nn,rb]
 have gp:0<G:=by omega
 have src:=sg gp
 rw[ite_eq_left gp]
 clear * - ii bi bn vn iv en eu er rn kn so src lim we wu wp gr an av cn nn rb pos hm
 rcases gr with ge|⟨gg,gc⟩
 ·rcases splitU48 pos hm with ht|ht|ht
  ·linarith only[ht,ge,lim,so,we,wu,wp,ii,bn,bi,iv,vn,eu,en,src,rn,cn,an,nn,rb]
  ·let x:=5*r-4*P
   have lo:3*a-3*i+4*v+b≤x:=by unfold x; linarith only[ge,ht,we,so]
   have rng:(e=0∧(x=8∨18≤x))∨(e=1∧3≤x):=by
    unfold x at *
    clear * - lo lim er ii bi bn vn iv en eu an src
    by_cases ey:e=1<;>omega
   have cut:5*(180*v-217*i+27*b+(111)*e) ≤
     (4)*P+321*x-850*a:=by
    clear * - ii bi bn vn iv en eu an av lo src lim rng
    clear_value x
    rcases rng with ⟨ez,ze|ze⟩|⟨ez,ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
   unfold x at cut
   linarith only[ht,cut,we,ge,cn,nn]
  let y:=3*r-2*P
  have yl:a-i+4*v≤y:=by unfold y; linarith only[ge,we,wu]
  have yh:5*a+2*e-5*i-2≤3*y:=by unfold y; linarith only[ge,we,wp]
  have rng:(e=0∧(y=2∨y=8∨y=14∨20≤y))∨(e=1∧(y = -1∨5≤y)):=by
   unfold y at *
   clear * - yl lim ii iv vn an er eu en
   by_cases ey:e=1<;>omega
  have cut:6*(180*v-(186)*i+27*b+(111)*e+34) ≤
    (8)*P+682*y-1092*a:=by
   clear * - ii bi bn vn iv en eu an av yl yh src lim rng
   clear_value y
   rcases rng with ⟨ez,ze|ze|ze|ze⟩|⟨ez,ze|ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
  unfold y at cut
  linarith only[ht,cut,we,ge,cn,rb]
 by_cases ez:e=0
 ·by_cases wr:w=2*r
  ·have ha:a=0:=by clear * - wp we ez wr er ii vn src iv en an; omega
   linarith only[we,wr,ha,ez,nn,gc,ii,vn,bn,bi,src,so,rn]
  have ww:w≤2*r-1:=by omega
  linarith only[lim,nn,gg,gc,ii,bn,bi,vn,iv,en,eu,src,ez,so,we,ww,wp,an]
 have ey:e=1:=by omega
 linarith only[lim,nn,gg,gc,ii,bn,bi,vn,iv,ey,so,we,wu,wp,an]
end
section
theorem even51Lower (lim:P=128) (st:EvenReal48 P i b v kd r e w a G c)
  {ρ:ℤ} (nn:0≤ρ) (rb:8*kd-4*w-34-31*i≤ρ) :
  0*v-289*i+43*b≤139*kd+117*r-149*w-100*e+42*c+293*(if 0<G then e else 0)+5*ρ:=by
 rcases st with ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,_,cases⟩,_,_,_,_,_,sg⟩
 have pos:0<P:=by omega
 rcases cases with hw|⟨we,wu,wp,gr⟩
 ·suffices z:0*v-289*i+43*b≤139*kd+117*r-149*w-100*e+42*c+5*ρ by split<;>omega
  rcases split48 pos hm with ht|ht|ht
  ·clear * - ii bi bn vn iv en eu er rn kn so hw cn ht nn
   have kv:kd<0∨kd=0∨(0<kd∧v=0)∨(2≤kd∧v=1):=by omega
   rcases kv with z|z|z|z<;>omega
  ·linarith only[ht,lim,so,hw,ii,bn,bi,iv,vn,eu,en,kn,rn,cn,nn,rb]
  linarith only[ht,lim,so,hw,ii,bn,bi,iv,vn,eu,en,kn,rn,cn,nn,rb]
 have gp:0<G:=by omega
 have src:=sg gp
 rw[ite_eq_left gp]
 clear * - ii bi bn vn iv en eu er rn kn so src lim we wu wp gr an av cn nn rb pos hm
 rcases gr with ge|⟨gg,gc⟩
 ·rcases splitU48 pos hm with ht|ht|ht
  ·linarith only[ht,ge,lim,so,we,wu,wp,ii,bn,bi,iv,vn,eu,en,src,rn,cn,an,nn,rb]
  ·let x:=5*r-4*P
   have lo:3*a-3*i+4*v+b≤x:=by unfold x; linarith only[ge,ht,we,so]
   have rng:(e=0∧(x=8∨18≤x))∨(e=1∧3≤x):=by
    unfold x at *
    clear * - lo lim er ii bi bn vn iv en eu an src
    by_cases ey:e=1<;>omega
   have cut:5*(0*v-289*i+43*b+(-193)*e) ≤
     (-9)*P+544*x-1440*a:=by
    clear * - ii bi bn vn iv en eu an av lo src lim rng
    clear_value x
    rcases rng with ⟨ez,ze|ze⟩|⟨ez,ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
   unfold x at cut
   linarith only[ht,cut,we,ge,cn,nn]
  let y:=3*r-2*P
  have yl:a-i+4*v≤y:=by unfold y; linarith only[ge,we,wu]
  have yh:5*a+2*e-5*i-2≤3*y:=by unfold y; linarith only[ge,we,wp]
  have rng:(e=0∧(y=2∨y=8∨y=14∨20≤y))∨(e=1∧(y = -1∨5≤y)):=by
   unfold y at *
   clear * - yl lim ii iv vn an er eu en
   by_cases ey:e=1<;>omega
  have cut:6*(0*v-(134)*i+43*b+(-193)*e+170) ≤
    (11)*P+1288*y-2088*a:=by
   clear * - ii bi bn vn iv en eu an av yl yh src lim rng
   clear_value y
   rcases rng with ⟨ez,ze|ze|ze|ze⟩|⟨ez,ze|ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
  unfold y at cut
  linarith only[ht,cut,we,ge,cn,rb]
 by_cases ez:e=0
 ·by_cases wr:w=2*r
  ·have ha:a=0:=by clear * - wp we ez wr er ii vn src iv en an; omega
   linarith only[we,wr,ha,ez,nn,gc,ii,vn,bn,bi,src,so,rn]
  have ww:w≤2*r-1:=by omega
  linarith only[lim,nn,gg,gc,ii,bn,bi,vn,iv,en,eu,src,ez,so,we,ww,wp,an]
 have ey:e=1:=by omega
 linarith only[lim,nn,gg,gc,ii,bn,bi,vn,iv,ey,so,we,wu,wp,an]
end
section
theorem even51Mid (lim:P=128) (st:EvenReal48 P i b v kd r e w a G c)
  {ρ:ℤ} (nn:0≤ρ) (rb:8*kd-4*w-34-31*i≤ρ) :
  218*v-228*i+0*b≤102*kd+81*r-105*w-133*e+27*c+124*(if 0<G then e else 0)+1*ρ:=by
 rcases st with ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,_,cases⟩,_,_,_,_,_,sg⟩
 have pos:0<P:=by omega
 rcases cases with hw|⟨we,wu,wp,gr⟩
 ·suffices z:218*v-228*i+0*b≤102*kd+81*r-105*w-133*e+27*c+1*ρ by split<;>omega
  rcases split48 pos hm with ht|ht|ht
  ·clear * - ii bi bn vn iv en eu er rn kn so hw cn ht nn
   have kv:kd<0∨kd=0∨(0<kd∧v=0)∨(2≤kd∧v=1):=by omega
   rcases kv with z|z|z|z<;>omega
  ·linarith only[ht,lim,so,hw,ii,bn,bi,iv,vn,eu,en,kn,rn,cn,nn,rb]
  linarith only[ht,lim,so,hw,ii,bn,bi,iv,vn,eu,en,kn,rn,cn,nn,rb]
 have gp:0<G:=by omega
 have src:=sg gp
 rw[ite_eq_left gp]
 clear * - ii bi bn vn iv en eu er rn kn so src lim we wu wp gr an av cn nn rb pos hm
 rcases gr with ge|⟨gg,gc⟩
 ·rcases splitU48 pos hm with ht|ht|ht
  ·linarith only[ht,ge,lim,so,we,wu,wp,ii,bn,bi,iv,vn,eu,en,src,rn,cn,an,nn,rb]
  ·let x:=5*r-4*P
   have lo:3*a-3*i+4*v+b≤x:=by unfold x; linarith only[ge,ht,we,so]
   have rng:(e=0∧(x=8∨18≤x))∨(e=1∧3≤x):=by
    unfold x at *
    clear * - lo lim er ii bi bn vn iv en eu an src
    by_cases ey:e=1<;>omega
   have cut:5*(218*v-228*i+0*b+(9)*e) ≤
     (0)*P+390*x-1035*a:=by
    clear * - ii bi bn vn iv en eu an av lo src lim rng
    clear_value x
    rcases rng with ⟨ez,ze|ze⟩|⟨ez,ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
   unfold x at cut
   linarith only[ht,cut,we,ge,cn,nn]
  let y:=3*r-2*P
  have yl:a-i+4*v≤y:=by unfold y; linarith only[ge,we,wu]
  have yh:5*a+2*e-5*i-2≤3*y:=by unfold y; linarith only[ge,we,wp]
  have rng:(e=0∧(y=2∨y=8∨y=14∨20≤y))∨(e=1∧(y = -1∨5≤y)):=by
   unfold y at *
   clear * - yl lim ii iv vn an er eu en
   by_cases ey:e=1<;>omega
  have cut:6*(218*v-(197)*i+0*b+(9)*e+34) ≤
    (2)*P+820*y-1314*a:=by
   clear * - ii bi bn vn iv en eu an av yl yh src lim rng
   clear_value y
   rcases rng with ⟨ez,ze|ze|ze|ze⟩|⟨ez,ze|ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
  unfold y at cut
  linarith only[ht,cut,we,ge,cn,rb]
 clear hm
 by_cases vv:v=1<;>by_cases iz:i=1<;>by_cases ey:e=1<;>omega
end
section
theorem even51Upper (lim:P=128) (st:EvenReal48 P i b v kd r e w a G c)
  {ρ:ℤ} (nn:0≤ρ) (rb:8*kd-4*w-34-31*i≤ρ) :
  243*v-232*i+9*b≤114*kd+88*r-116*w-146*e+31*c+169*(if 0<G then e else 0)+1*ρ:=by
 rcases st with ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,_,cases⟩,_,_,_,_,_,sg⟩
 have pos:0<P:=by omega
 rcases cases with hw|⟨we,wu,wp,gr⟩
 ·suffices z:243*v-232*i+9*b≤114*kd+88*r-116*w-146*e+31*c+1*ρ by split<;>omega
  rcases split48 pos hm with ht|ht|ht
  ·clear * - ii bi bn vn iv en eu er rn kn so hw cn ht nn
   have kv:kd<0∨kd=0∨(0<kd∧v=0)∨(2≤kd∧v=1):=by omega
   rcases kv with z|z|z|z<;>omega
  ·linarith only[ht,lim,so,hw,ii,bn,bi,iv,vn,eu,en,kn,rn,cn,nn,rb]
  linarith only[ht,lim,so,hw,ii,bn,bi,iv,vn,eu,en,kn,rn,cn,nn,rb]
 have gp:0<G:=by omega
 have src:=sg gp
 rw[ite_eq_left gp]
 clear * - ii bi bn vn iv en eu er rn kn so src lim we wu wp gr an av cn nn rb pos hm
 rcases gr with ge|⟨gg,gc⟩
 ·rcases splitU48 pos hm with ht|ht|ht
  ·linarith only[ht,ge,lim,so,we,wu,wp,ii,bn,bi,iv,vn,eu,en,src,rn,cn,an,nn,rb]
  ·let x:=5*r-4*P
   have lo:3*a-3*i+4*v+b≤x:=by unfold x; linarith only[ge,ht,we,so]
   have rng:(e=0∧(x=8∨18≤x))∨(e=1∧3≤x):=by
    unfold x at *
    clear * - lo lim er ii bi bn vn iv en eu an src
    by_cases ey:e=1<;>omega
   have cut:5*(243*v-232*i+9*b+(-23)*e) ≤
     (-2)*P+432*x-1150*a:=by
    clear * - ii bi bn vn iv en eu an av lo src lim rng
    clear_value x
    rcases rng with ⟨ez,ze|ze⟩|⟨ez,ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
   unfold x at cut
   linarith only[ht,cut,we,ge,cn,nn]
  let y:=3*r-2*P
  have yl:a-i+4*v≤y:=by unfold y; linarith only[ge,we,wu]
  have yh:5*a+2*e-5*i-2≤3*y:=by unfold y; linarith only[ge,we,wp]
  have rng:(e=0∧(y=2∨y=8∨y=14∨20≤y))∨(e=1∧(y = -1∨5≤y)):=by
   unfold y at *
   clear * - yl lim ii iv vn an er eu en
   by_cases ey:e=1<;>omega
  have cut:6*(243*v-(201)*i+9*b+(-23)*e+34) ≤
    (2)*P+904*y-1452*a:=by
   clear * - ii bi bn vn iv en eu an av yl yh src lim rng
   clear_value y
   rcases rng with ⟨ez,ze|ze|ze|ze⟩|⟨ez,ze|ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
  unfold y at cut
  linarith only[ht,cut,we,ge,cn,rb]
 by_cases ez:e=0
 ·by_cases wr:w=2*r
  ·have ha:a=0:=by clear * - wp we ez wr er ii vn src iv en an; omega
   linarith only[we,wr,ha,ez,nn,gc,ii,vn,bn,bi,src,so,rn]
  have ww:w≤2*r-1:=by omega
  linarith only[lim,nn,gg,gc,ii,bn,bi,vn,iv,en,eu,src,ez,so,we,ww,wp,an]
 have ey:e=1:=by omega
 linarith only[lim,nn,gg,gc,ii,bn,bi,vn,iv,ey,so,we,wu,wp,an]
end
section
theorem even51Wide (lim:256≤ P) (st:EvenReal48 P i b v kd r e w a G c)
  {ρ:ℤ} (nn:0≤ρ) (rb:8*kd-4*w-34-31*i≤ρ) :
  0*v-206*i+0*b≤35*kd+52*r-52*w-87*e+18*c+39*(if 0<G then e else 0)+5*ρ:=by
 rcases st with ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,_,cases⟩,_,_,_,_,_,sg⟩
 have pos:0<P:=by omega
 rcases cases with hw|⟨we,wu,wp,gr⟩
 ·suffices z:0*v-206*i+0*b≤35*kd+52*r-52*w-87*e+18*c+5*ρ by split<;>omega
  rcases split48 pos hm with ht|ht|ht
  ·clear * - ii bi bn vn iv en eu er rn kn so hw cn ht nn
   have kv:kd<0∨kd=0∨(0<kd∧v=0)∨(2≤kd∧v=1):=by omega
   rcases kv with z|z|z|z<;>omega
  ·linarith only[ht,lim,so,hw,ii,bn,bi,iv,vn,eu,en,kn,rn,cn,nn,rb]
  linarith only[ht,lim,so,hw,ii,bn,bi,iv,vn,eu,en,kn,rn,cn,nn,rb]
 have gp:0<G:=by omega
 have src:=sg gp
 rw[ite_eq_left gp]
 clear * - ii bi bn vn iv en eu er rn kn so src lim we wu wp gr an av cn nn rb pos hm
 rcases gr with ge|⟨gg,gc⟩
 ·rcases splitU48 pos hm with ht|ht|ht
  ·linarith only[ht,ge,lim,so,we,wu,wp,ii,bn,bi,iv,vn,eu,en,src,rn,cn,an,nn,rb]
  ·let x:=5*r-4*P
   have lo:3*a-3*i+4*v+b≤x:=by unfold x; linarith only[ge,ht,we,so]
   have par:(x-e)%2=0:=by unfold x; clear * - er; omega
   have cut:5*(0*v-206*i+0*b+(48)*e) ≤
     (1)*P+174*x-435*a:=by
    clear * - ii bi bn vn iv en eu an av lo src lim par
    clear_value x
    by_cases vv:v=1<;>by_cases iz:i=1<;>by_cases ey:e=1<;>omega
   unfold x at cut
   linarith only[ht,cut,we,ge,cn,nn]
  let y:=3*r-2*P
  have yl:a-i+4*v≤y:=by unfold y; linarith only[ge,we,wu]
  have yh:5*a+2*e-5*i-2≤3*y:=by unfold y; linarith only[ge,we,wp]
  have par:(y-e)%2=0:=by unfold y; clear * - er; omega
  have cut:6*(0*v-(51)*i+0*b+(48)*e+170) ≤
    (7)*P+548*y-882*a:=by
   clear * - ii bi bn vn iv en eu an av yl yh src lim par
   clear_value y
   by_cases iz:i=1
   ·have choices:y = -1∨y=1∨y=3∨5≤y:=by omega
    rcases choices with hl|hl|hl|hl<;>omega
   omega
  unfold y at cut
  linarith only[ht,cut,we,ge,cn,rb]
 by_cases ez:e=0
 ·by_cases wr:w=2*r
  ·have ha:a=0:=by clear * - wp we ez wr er ii vn src iv en an; omega
   linarith only[we,wr,ha,ez,nn,gc,ii,vn,bn,bi,src,so,rn]
  have ww:w≤2*r-1:=by omega
  linarith only[lim,nn,gg,gc,ii,bn,bi,vn,iv,en,eu,src,ez,so,we,ww,wp,an]
 have ey:e=1:=by omega
 linarith only[lim,nn,gg,gc,ii,bn,bi,vn,iv,ey,so,we,wu,wp,an]
end
end AstraLog6430
end
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
section
open BetaKernel.Table B6430Wall1R
set_option maxHeartbeats 3600000
set_option maxRecDepth 6200
inductive EvenExtra50 (x:ℕ → ℚ) (z db dt back:ℚ):Prop where
 | tiny (paid:EvenRows49 x z db dt):EvenExtra50 x z db dt back
 | s128Lower {m:ℚ} (h0:256+4*(qDegree x-524288)≤ yDegree x) (h1:yDegree x≤2048) (h2:5*m≤4100+yDegree x)
   (pay:EvenRow49 19330 9666 8900 4407 3003 3375 4267 605 1130 11889 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
   (more:EvenRow49 6266 4578 6011 2968 2034 2093 2875 284 753 7104 x z m db dt)
   (rebate:EvenRow50 289 43 0 139 117 100 149 0 42 293 5 x z m db dt back)
   (cost52:EvenRow50 216 0 217 107 82 59 109 0 30 160 1 x z m db dt (back+8*dt)):EvenExtra50 x z db dt back
 | s128Upper {m:ℚ} (h0:256+4*(qDegree x-524288)≤ yDegree x) (h1:2304≤ yDegree x) (h2:5*m≤500+3*yDegree x)
   (pay:EvenRow49 9671 4836 4447 2108 1597 2655 2122 262 547 2655 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
   (more:EvenRow49 5914 2663 3608 1712 1289 2145 1715 89 432 1896 x z m db dt)
   (rebate:EvenRow50 232 9 243 114 88 146 116 0 31 169 1 x z m db dt back)
   (cost52:EvenRow50 195 0 192 96 76 124 99 0 27 150 1 x z m db dt (back+8*dt)):EvenExtra50 x z db dt back
 | s128Mid {m:ℚ} (h0:256+4*(qDegree x-524288)≤ yDegree x) (h1:3584≤ yDegree x) (h2:100*m≤43000+59*yDegree x)
   (pay:EvenRow49 51547 25776 23733 11231 8529 14183 11317 1615 2909 13743 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
   (more:EvenRow49 5914 2663 3608 1712 1289 2145 1715 89 432 1896 x z m db dt)
   (rebate:EvenRow50 228 0 218 102 81 133 105 0 27 124 1 x z m db dt back)
   (cost52:EvenRow50 212 0 182 92 75 120 96 0 26 97 1 x z m db dt (back+8*dt)):EvenExtra50 x z db dt back
 | s128Big {m:ℚ} (h0:256+4*(qDegree x-524288)≤ yDegree x) (h1:4608≤ yDegree x)
   (pay:EvenRow49 1933 967 890 420 321 541 421 61 108 0 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
   (more:EvenRow49 1965 886 1202 569 432 726 568 30 142 0 x z m db dt) (ym:m≤ yDegree x)
   (rebate:EvenRow50 217 27 180 84 67 111 86 0 22 0 1 x z m db dt back)
   (cost52:EvenRow50 183 0 177 90 73 123 93 0 24 0 1 x z m db dt (back+8*dt)):EvenExtra50 x z db dt back
 | s256One {m:ℚ} (h0:512+4*(qDegree x-524288)≤ yDegree x) (h1:yDegree x=512) (h2:(qDegree x-524288)=0) (h3:m≤1)
   (pay:EvenRow49 1289 644 593 281 213 353 283 40 75 364 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
   (rebate:EvenRow50 206 0 0 35 52 87 52 0 18 39 5 x z m db dt back)
   (cost52:EvenRow50 226 0 239 111 89 31 115 0 31 0 1 x z m db dt (back+8*dt)):EvenExtra50 x z db dt back
 | s256Two {m:ℚ} (h0:512+4*(qDegree x-524288)≤ yDegree x) (h1:yDegree x=1024) (h2:(qDegree x-524288)=0) (h3:m≤128)
   (pay:EvenRow49 1289 644 593 281 213 353 283 40 75 364 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
   (rebate:EvenRow50 206 0 0 35 52 87 52 0 18 39 5 x z m db dt back)
   (cost52:EvenRow50 226 0 239 111 89 31 115 0 31 0 1 x z m db dt (back+8*dt)):EvenExtra50 x z db dt back
 | s256Three {m:ℚ} (h0:512+4*(qDegree x-524288)≤ yDegree x) (h1:yDegree x=1536) (h2:(qDegree x-524288)=256) (h3:m≤480)
   (pay:EvenRow49 1289 644 593 281 213 353 283 40 75 364 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
   (rebate:EvenRow50 206 0 0 35 52 87 52 0 18 39 5 x z m db dt back)
   (cost52:EvenRow50 226 0 239 111 89 31 115 0 31 0 1 x z m db dt (back+8*dt)):EvenExtra50 x z db dt back
 | s256Four {m:ℚ} (h0:512+4*(qDegree x-524288)≤ yDegree x) (h1:yDegree x=2048) (h2:m≤880)
   (pay:EvenRow49 1289 644 593 281 213 353 283 40 75 364 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
   (rebate:EvenRow50 206 0 0 35 52 87 52 0 18 39 5 x z m db dt back)
   (cost52:EvenRow50 226 0 239 111 89 31 115 0 31 0 1 x z m db dt (back+8*dt)):EvenExtra50 x z db dt back
 | s256Five {m:ℚ} (h0:512+4*(qDegree x-524288)≤ yDegree x) (h1:yDegree x=2560) (h2:(qDegree x-524288)=512) (h3:m≤1600)
   (pay:EvenRow49 4514 2256 2075 983 747 1247 987 121 252 0 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
   (rebate:EvenRow50 206 0 0 35 52 87 52 0 18 39 5 x z m db dt back)
   (cost52:EvenRow50 226 0 239 111 89 31 115 0 31 0 1 x z m db dt (back+8*dt)):EvenExtra50 x z db dt back
 | s256Big {m:ℚ} (h0:512+4*(qDegree x-524288)≤ yDegree x) (h1:3072≤ yDegree x)
   (pay:EvenRow49 4514 2256 2075 983 747 1247 987 121 252 0 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt) (ym:m≤ yDegree x)
   (rebate:EvenRow50 206 0 0 35 52 87 52 0 18 39 5 x z m db dt back)
   (cost52:EvenRow50 226 0 239 111 89 31 115 0 31 0 1 x z m db dt (back+8*dt)):EvenExtra50 x z db dt back
 | s512One {m:ℚ} (h0:1024+4*(qDegree x-524288)≤ yDegree x) (h1:yDegree x=1024) (h2:(qDegree x-524288)=0) (h3:m≤1)
   (pay:EvenRow49 1934 967 890 426 315 523 424 54 110 672 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
   (rebate:EvenRow50 206 0 0 35 52 87 52 0 18 39 5 x z m db dt back)
   (cost52:EvenRow50 555 202 266 153 125 207 160 0 43 109 2 x z m db dt (back+8*dt)):EvenExtra50 x z db dt back
 | s512Two {m:ℚ} (h0:1024+4*(qDegree x-524288)≤ yDegree x) (h1:yDegree x=2048) (h2:(qDegree x-524288)=0) (h3:m≤256)
   (pay:EvenRow49 1934 967 890 426 315 523 424 54 110 672 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
   (rebate:EvenRow50 206 0 0 35 52 87 52 0 18 39 5 x z m db dt back)
   (cost52:EvenRow50 555 202 266 153 125 207 160 0 43 109 2 x z m db dt (back+8*dt)):EvenExtra50 x z db dt back
 | s512Big {m:ℚ} (h0:1024+4*(qDegree x-524288)≤ yDegree x) (h1:3072≤ yDegree x)
   (pay:EvenRow49 1933 967 890 425 316 527 423 61 109 0 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt) (ym:m≤ yDegree x)
   (rebate:EvenRow50 206 0 0 35 52 87 52 0 18 39 5 x z m db dt back)
   (cost52:EvenRow50 555 202 266 153 125 207 160 0 43 109 2 x z m db dt (back+8*dt)):EvenExtra50 x z db dt back
 | s1024One {m:ℚ} (h0:2048+4*(qDegree x-524288)≤ yDegree x) (h1:yDegree x=2048) (h2:(qDegree x-524288)=0) (h3:m≤1)
   (pay:EvenRow49 2579 1289 1186 564 424 705 565 71 145 705 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt)
   (rebate:EvenRow50 206 0 0 35 52 87 52 0 18 39 5 x z m db dt back)
   (cost52:EvenRow50 8 0 8 4 3 5 4 0 2 2 0 x z m db dt (back+8*dt)):EvenExtra50 x z db dt back
 | s1024Big {m:ℚ} (h0:2048+4*(qDegree x-524288)≤ yDegree x) (h1:4096≤ yDegree x)
   (pay:EvenRow49 1289 645 593 282 212 353 282 35 74 0 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt) (ym:m≤ yDegree x)
   (rebate:EvenRow50 206 0 0 35 52 87 52 0 18 39 5 x z m db dt back)
   (cost52:EvenRow50 8 0 8 4 3 5 4 0 2 2 0 x z m db dt (back+8*dt)):EvenExtra50 x z db dt back
 | s2048Big {m:ℚ} (h0:4096+4*(qDegree x-524288)≤ yDegree x)
   (pay:EvenRow49 1295 647 590 283 212 353 282 0 74 0 x z m db dt)
   (basic:EvenRow49 10 2 12 4 3 1 4 0 1 0 x z m db dt)
   (help:EvenRow49 8 6 9 4 3 0 4 0 1 5 x z m db dt) (ym:m≤ yDegree x)
   (rebate:EvenRow50 206 0 0 35 52 87 52 0 18 39 5 x z m db dt back)
   (cost52:EvenRow50 21 5 0 6 9 3 9 0 4 0 1 x z m db dt (back+8*dt)):EvenExtra50 x z db dt back
theorem EvenExtra50.rows {x:ℕ → ℚ} {z db dt back:ℚ} (h:EvenExtra50 x z db dt back) :
  EvenRows49 x z db dt:=by
 cases h with
 | tiny row => exact row
 | s128Lower h0 h1 h2 pay basic help more _ _ => exact .s128Lower h0 h1 h2 pay basic help more
 | s128Upper h0 h1 h2 pay basic help more _ _ => exact .s128Upper h0 h1 h2 pay basic help more
 | s128Mid h0 h1 h2 pay basic help more _ _ => exact .s128Mid h0 h1 h2 pay basic help more
 | s128Big h0 h1 pay basic help more ym _ _ => exact .s128Big h0 h1 pay basic help more ym
 | s256One h0 h1 h2 h3 pay basic help _ _ => exact .s256One h0 h1 h2 h3 pay basic help
 | s256Two h0 h1 h2 h3 pay basic help _ _ => exact .s256Two h0 h1 h2 h3 pay basic help
 | s256Three h0 h1 h2 h3 pay basic help _ _ => exact .s256Three h0 h1 h2 h3 pay basic help
 | s256Four h0 h1 h2 pay basic help _ _ => exact .s256Four h0 h1 h2 pay basic help
 | s256Five h0 h1 h2 h3 pay basic help _ _ => exact .s256Five h0 h1 h2 h3 pay basic help
 | s256Big h0 h1 pay basic help ym _ _ => exact .s256Big h0 h1 pay basic help ym
 | s512One h0 h1 h2 h3 pay basic help _ _ => exact .s512One h0 h1 h2 h3 pay basic help
 | s512Two h0 h1 h2 h3 pay basic help _ _ => exact .s512Two h0 h1 h2 h3 pay basic help
 | s512Big h0 h1 pay basic help ym _ _ => exact .s512Big h0 h1 pay basic help ym
 | s1024One h0 h1 h2 h3 pay basic help _ _ => exact .s1024One h0 h1 h2 h3 pay basic help
 | s1024Big h0 h1 pay basic help ym _ _ => exact .s1024Big h0 h1 pay basic help ym
 | s2048Big h0 pay basic help ym _ _ => exact .s2048Big h0 pay basic help ym
theorem ticket_rows51 {P d y m:ℤ} {x:ℕ→ℚ} {z db dt back:ℚ}
  (level:P=128∨P=256∨P=512∨P=1024∨2048≤ P)
  (fl:2*P+4*d≤ y) (dy:(d:ℚ)=qDegree x-524288) (yy:(y:ℚ)=yDegree x)
  (caps:B6444Jet.Caps48 P d y m) (mp:P%3≠0) (my:m≤ y) (paidTicket:Ticket50 P db dt x z m back):
  EvenExtra50 x z db dt back:=by
 have price:=paidTicket.old
 have rebateLower (bound:P=128):EvenRow50 289 43 0 139 117 100 149 0 42 293 5 x z m db dt back:=by
  simpa only [Int.cast_zero,zero_mul,add_zero] using paidTicket 289 43 0 139 117 100 149 0 42 293 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
   (fun st nn rb _ _ => by simpa only [zero_mul,add_zero] using AstraLog6430.even51Lower bound st nn rb)
 have rebateUpper (bound:P=128):EvenRow50 232 9 243 114 88 146 116 0 31 169 1 x z m db dt back:=by
  simpa only [Int.cast_zero,zero_mul,add_zero] using paidTicket 232 9 243 114 88 146 116 0 31 169 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
   (fun st nn rb _ _ => by simpa only [zero_mul,add_zero] using AstraLog6430.even51Upper bound st nn rb)
 have rebateMid (bound:P=128):EvenRow50 228 0 218 102 81 133 105 0 27 124 1 x z m db dt back:=by
  simpa only [Int.cast_zero,zero_mul,add_zero] using paidTicket 228 0 218 102 81 133 105 0 27 124 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
   (fun st nn rb _ _ => by simpa only [zero_mul,add_zero] using AstraLog6430.even51Mid bound st nn rb)
 have rebateBig (bound:P=128):EvenRow50 217 27 180 84 67 111 86 0 22 0 1 x z m db dt back:=by
  simpa only [Int.cast_zero,zero_mul,add_zero] using paidTicket 217 27 180 84 67 111 86 0 22 0 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
   (fun st nn rb _ _ => by simpa only [zero_mul,add_zero] using AstraLog6430.even51Big bound st nn rb)
 have rebateWide (bound:256≤P):EvenRow50 206 0 0 35 52 87 52 0 18 39 5 x z m db dt back:=by
  simpa only [Int.cast_zero,zero_mul,add_zero] using paidTicket 206 0 0 35 52 87 52 0 18 39 5 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
   (fun st nn rb _ _ => by simpa only [zero_mul,add_zero] using AstraLog6430.even51Wide bound st nn rb)
 have strongLower (bound:P=128):EvenRow50 216 0 217 107 82 59 109 0 30 160 1 x z m db dt (back+8*dt):=by
  simpa only [Int.cast_ofNat] using paidTicket 216 0 217 107 82 59 109 0 30 160 1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
   (fun st nn rb tn mid => by
    simpa only [zero_mul,add_zero] using AstraLog6430.even52Lower bound st
     (by have:=tn; omega) mid)
 have strongUpper (bound:P=128):EvenRow50 195 0 192 96 76 124 99 0 27 150 1 x z m db dt (back+8*dt):=by
  simpa only [Int.cast_ofNat] using paidTicket 195 0 192 96 76 124 99 0 27 150 1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
   (fun st nn rb tn mid => by
    simpa only [zero_mul,add_zero] using AstraLog6430.even52Upper bound st
     (by have:=tn; omega) mid)
 have strongMid (bound:P=128):EvenRow50 212 0 182 92 75 120 96 0 26 97 1 x z m db dt (back+8*dt):=by
  simpa only [Int.cast_ofNat] using paidTicket 212 0 182 92 75 120 96 0 26 97 1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
   (fun st nn rb tn mid => by
    simpa only [zero_mul,add_zero] using AstraLog6430.even52Mid bound st
     (by have:=tn; omega) mid)
 have strongBig (bound:P=128):EvenRow50 183 0 177 90 73 123 93 0 24 0 1 x z m db dt (back+8*dt):=by
  simpa only [Int.cast_ofNat] using paidTicket 183 0 177 90 73 123 93 0 24 0 1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
   (fun st nn rb tn mid => by
    simpa only [zero_mul,add_zero] using AstraLog6430.even52Big bound st
     (by have:=tn; omega) mid)
 have strongX256 (bound:P=256):EvenRow50 226 0 239 111 89 31 115 0 31 0 1 x z m db dt (back+8*dt):=by
  simpa only [Int.cast_ofNat] using paidTicket 226 0 239 111 89 31 115 0 31 0 1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
   (fun st nn rb tn mid => by
    simpa only [zero_mul,add_zero] using AstraLog6430.even52X256 bound st
     (by have:=tn; omega) mid)
 have strongX512 (bound:P=512):EvenRow50 555 202 266 153 125 207 160 0 43 109 2 x z m db dt (back+8*dt):=by
  simpa only [Int.cast_ofNat] using paidTicket 555 202 266 153 125 207 160 0 43 109 2 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
   (fun st nn rb tn mid => by
    simpa only [zero_mul,add_zero] using AstraLog6430.even52X512 bound st
     (by have:=tn; omega) mid)
 have strongX1024 (bound:P=1024):EvenRow50 8 0 8 4 3 5 4 0 2 2 0 x z m db dt (back+8*dt):=by
  simpa only [Int.cast_ofNat] using paidTicket 8 0 8 4 3 5 4 0 2 2 0 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
   (fun st nn rb tn mid => by
    simpa only [zero_mul,add_zero] using AstraLog6430.even52X1024 bound st
     (by have:=tn; omega) mid)
 have strongX2048 (bound:2048≤P):EvenRow50 21 5 0 6 9 3 9 0 4 0 1 x z m db dt (back+8*dt):=by
  simpa only [Int.cast_ofNat] using paidTicket 21 5 0 6 9 3 9 0 4 0 1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
   (fun st nn rb tn mid => by
    simpa only [zero_mul,add_zero] using AstraLog6430.even52X2048 bound st
     (by have:=tn; omega) mid)
 have pp:32≤ P:=by omega
 have basic:=price 10 2 12 4 3 1 4 0 1 0 (by decide) (by decide) (by decide) (by decide) (fun st=>by
  simp only[zero_mul,add_zero,one_mul];exact (AstraLog6430.evenCommon49 pp mp st).1)
 have help:=price 8 6 9 4 3 0 4 0 1 5 (by decide) (by decide) (by decide) (by decide) (fun st=>by
  simp only[zero_mul,add_zero,sub_zero,one_mul];exact (AstraLog6430.evenCommon49 pp mp st).2)
 have ym:(m:ℚ)≤ yDegree x:=by rw[←yy];exact_mod_cast my
 rcases level with h|h|h|h|h
 ·rcases caps.level128_48 h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|a
  ·have paid:=price 19330 9666 8900 4407 3003 3375 4267 605 1130 11889 (by decide) (by decide) (by decide) (by decide)
    (fun st=> AstraLog6430.pay128Lower48 h st)
   refine .s128Lower ?_  ?_  ?_ paid basic help (price 6266 4578 6011 2968 2034 2093 2875 284 753 7104 (by decide) (by decide) (by decide) (by decide) (fun st=> AstraLog6430.plus128Lower49 h st)) (rebateLower h) (strongLower h)
   ·have aux:256+4*d≤ y:=by omega
    rw[←dy,←yy]
    exact_mod_cast aux
   ·have aux:y≤2048:=by omega
    rw[←yy]
    exact_mod_cast aux
   ·have aux:5*m≤4100+y:=by omega
    rw[←yy]
    exact_mod_cast aux
  ·have paid:=price 9671 4836 4447 2108 1597 2655 2122 262 547 2655 (by decide) (by decide) (by decide) (by decide)
    (fun st=> AstraLog6430.pay128Upper48 h st)
   refine .s128Upper ?_  ?_  ?_ paid basic help (price 5914 2663 3608 1712 1289 2145 1715 89 432 1896 (by decide) (by decide) (by decide) (by decide) (fun st=> AstraLog6430.plus128Upper49 h st)) (rebateUpper h) (strongUpper h)
   ·have aux:256+4*d≤ y:=by omega
    rw[←dy,←yy]
    exact_mod_cast aux
   ·have aux:2304≤ y:=by omega
    rw[←yy]
    exact_mod_cast aux
   ·have aux:5*m≤500+3*y:=by omega
    rw[←yy]
    exact_mod_cast aux
  ·have paid:=price 51547 25776 23733 11231 8529 14183 11317 1615 2909 13743 (by decide) (by decide) (by decide) (by decide)
    (fun st=> AstraLog6430.pay128Mid48 h st)
   refine .s128Mid ?_  ?_  ?_ paid basic help (price 5914 2663 3608 1712 1289 2145 1715 89 432 1896 (by decide) (by decide) (by decide) (by decide) (fun st=> AstraLog6430.plus128Upper49 h st)) (rebateMid h) (strongMid h)
   ·have aux:256+4*d≤ y:=by omega
    rw[←dy,←yy]
    exact_mod_cast aux
   ·have aux:3584≤ y:=by omega
    rw[←yy]
    exact_mod_cast aux
   ·have aux:100*m≤43000+59*y:=by omega
    rw[←yy]
    exact_mod_cast aux
  ·have paid:=price 1933 967 890 420 321 541 421 61 108 0 (by decide) (by decide) (by decide) (by decide)
    (fun st=> AstraLog6430.pay128Big48 h st)
   refine .s128Big ?_  ?_ paid basic help (price 1965 886 1202 569 432 726 568 30 142 0 (by decide) (by decide) (by decide) (by decide) (fun st=> AstraLog6430.plus128Big49 h st)) ym (rebateBig h) (strongBig h)
   ·have aux:256+4*d≤ y:=by omega
    rw[←dy,←yy]
    exact_mod_cast aux
   ·have aux:4608≤ y:=by omega
    rw[←yy]
    exact_mod_cast aux
 ·rcases caps.level256 h with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,c⟩|⟨a,b,c⟩|a
  ·have paid:=price 1289 644 593 281 213 353 283 40 75 364 (by decide) (by decide) (by decide) (by decide)
    (fun st=> AstraLog6430.pay256One48 h st)
   refine .s256One ?_  ?_  ?_  ?_ paid basic help (rebateWide (by omega)) (strongX256 h)
   ·have aux:512+4*d≤ y:=by omega
    rw[←dy,←yy]
    exact_mod_cast aux
   ·have aux:y=512:=by omega
    rw[←yy]
    exact_mod_cast aux
   ·have aux:d=0:=by omega
    rw[←dy]
    exact_mod_cast aux
   ·have aux:m≤1:=by omega
    exact_mod_cast aux
  ·have paid:=price 1289 644 593 281 213 353 283 40 75 364 (by decide) (by decide) (by decide) (by decide)
    (fun st=> AstraLog6430.pay256One48 h st)
   refine .s256Two ?_  ?_  ?_  ?_ paid basic help (rebateWide (by omega)) (strongX256 h)
   ·have aux:512+4*d≤ y:=by omega
    rw[←dy,←yy]
    exact_mod_cast aux
   ·have aux:y=1024:=by omega
    rw[←yy]
    exact_mod_cast aux
   ·have aux:d=0:=by omega
    rw[←dy]
    exact_mod_cast aux
   ·have aux:m≤128:=by omega
    exact_mod_cast aux
  ·have paid:=price 1289 644 593 281 213 353 283 40 75 364 (by decide) (by decide) (by decide) (by decide)
    (fun st=> AstraLog6430.pay256One48 h st)
   refine .s256Three ?_  ?_  ?_  ?_ paid basic help (rebateWide (by omega)) (strongX256 h)
   ·have aux:512+4*d≤ y:=by omega
    rw[←dy,←yy]
    exact_mod_cast aux
   ·have aux:y=1536:=by omega
    rw[←yy]
    exact_mod_cast aux
   ·have aux:d=256:=by omega
    rw[←dy]
    exact_mod_cast aux
   ·have aux:m≤480:=by omega
    exact_mod_cast aux
  ·have paid:=price 1289 644 593 281 213 353 283 40 75 364 (by decide) (by decide) (by decide) (by decide)
    (fun st=> AstraLog6430.pay256One48 h st)
   refine .s256Four ?_  ?_  ?_ paid basic help (rebateWide (by omega)) (strongX256 h)
   ·have aux:512+4*d≤ y:=by omega
    rw[←dy,←yy]
    exact_mod_cast aux
   ·have aux:y=2048:=by omega
    rw[←yy]
    exact_mod_cast aux
   ·have aux:m≤880:=by omega
    exact_mod_cast aux
  ·have paid:=price 4514 2256 2075 983 747 1247 987 121 252 0 (by decide) (by decide) (by decide) (by decide)
    (fun st=> AstraLog6430.pay256Five48 h st)
   refine .s256Five ?_  ?_  ?_  ?_ paid basic help (rebateWide (by omega)) (strongX256 h)
   ·have aux:512+4*d≤ y:=by omega
    rw[←dy,←yy]
    exact_mod_cast aux
   ·have aux:y=2560:=by omega
    rw[←yy]
    exact_mod_cast aux
   ·have aux:d=512:=by omega
    rw[←dy]
    exact_mod_cast aux
   ·have aux:m≤1600:=by omega
    exact_mod_cast aux
  ·have paid:=price 4514 2256 2075 983 747 1247 987 121 252 0 (by decide) (by decide) (by decide) (by decide)
    (fun st=> AstraLog6430.pay256Five48 h st)
   refine .s256Big ?_  ?_ paid basic help ym (rebateWide (by omega)) (strongX256 h)
   ·have aux:512+4*d≤ y:=by omega
    rw[←dy,←yy]
    exact_mod_cast aux
   ·have aux:3072≤ y:=by omega
    rw[←yy]
    exact_mod_cast aux
 ·rcases caps.level512 h with ⟨a,b,c⟩|⟨a,b,c⟩|a
  ·have paid:=price 1934 967 890 426 315 523 424 54 110 672 (by decide) (by decide) (by decide) (by decide)
    (fun st=> AstraLog6430.pay512One48 h st)
   refine .s512One ?_  ?_  ?_  ?_ paid basic help (rebateWide (by omega)) (strongX512 h)
   ·have aux:1024+4*d≤ y:=by omega
    rw[←dy,←yy]
    exact_mod_cast aux
   ·have aux:y=1024:=by omega
    rw[←yy]
    exact_mod_cast aux
   ·have aux:d=0:=by omega
    rw[←dy]
    exact_mod_cast aux
   ·have aux:m≤1:=by omega
    exact_mod_cast aux
  ·have paid:=price 1934 967 890 426 315 523 424 54 110 672 (by decide) (by decide) (by decide) (by decide)
    (fun st=> AstraLog6430.pay512One48 h st)
   refine .s512Two ?_  ?_  ?_  ?_ paid basic help (rebateWide (by omega)) (strongX512 h)
   ·have aux:1024+4*d≤ y:=by omega
    rw[←dy,←yy]
    exact_mod_cast aux
   ·have aux:y=2048:=by omega
    rw[←yy]
    exact_mod_cast aux
   ·have aux:d=0:=by omega
    rw[←dy]
    exact_mod_cast aux
   ·have aux:m≤256:=by omega
    exact_mod_cast aux
  ·have paid:=price 1933 967 890 425 316 527 423 61 109 0 (by decide) (by decide) (by decide) (by decide)
    (fun st=> AstraLog6430.pay512Big48 h st)
   refine .s512Big ?_  ?_ paid basic help ym (rebateWide (by omega)) (strongX512 h)
   ·have aux:1024+4*d≤ y:=by omega
    rw[←dy,←yy]
    exact_mod_cast aux
   ·have aux:3072≤ y:=by omega
    rw[←yy]
    exact_mod_cast aux
 ·rcases caps.level1024 h with ⟨a,b,c⟩|a
  ·have paid:=price 2579 1289 1186 564 424 705 565 71 145 705 (by decide) (by decide) (by decide) (by decide)
    (fun st=> AstraLog6430.pay1024One48 h st)
   refine .s1024One ?_  ?_  ?_  ?_ paid basic help (rebateWide (by omega)) (strongX1024 h)
   ·have aux:2048+4*d≤ y:=by omega
    rw[←dy,←yy]
    exact_mod_cast aux
   ·have aux:y=2048:=by omega
    rw[←yy]
    exact_mod_cast aux
   ·have aux:d=0:=by omega
    rw[←dy]
    exact_mod_cast aux
   ·have aux:m≤1:=by omega
    exact_mod_cast aux
  ·have paid:=price 1289 645 593 282 212 353 282 35 74 0 (by decide) (by decide) (by decide) (by decide)
    (fun st=> AstraLog6430.pay1024Big48 h st)
   refine .s1024Big ?_  ?_ paid basic help ym (rebateWide (by omega)) (strongX1024 h)
   ·have aux:2048+4*d≤ y:=by omega
    rw[←dy,←yy]
    exact_mod_cast aux
   ·have aux:4096≤ y:=by omega
    rw[←yy]
    exact_mod_cast aux
 ·have paid:=price 1295 647 590 283 212 353 282 0 74 0 (by decide) (by decide) (by decide) (by decide)
   (fun st=> AstraLog6430.pay2048Big48 h st)
  refine .s2048Big ?_ paid basic help ym (rebateWide (by omega)) (strongX2048 h)
  ·have aux:4096+4*d≤ y:=by omega
   rw[←dy,←yy]
   exact_mod_cast aux
end
section
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 2700000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem third50 (data:A.TerminalData B r) (input:NativeInputs A r)
  (cut pole:K[X]) (cn:cut≠0) (pn:pole≠0) (moved:ChargeSupport47 data cut pole)
  (j:ℕ) (level:4≤ j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (f:EL) (hf:rho data=f^(2^(j-2))) (hdr:rationalDerivative f=0):
  (EvenSmall51 (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) ∨
  EvenRows49 (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) cut.natDegree pole.natDegree ∧
  EvenExtra50 (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) cut.natDegree pole.natDegree (rebate49 D cut pole) ∧
  ∀ (T₀:K[X]),T₀≠0 → TSupport51 data cut pole T₀ → EvenProof53 (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) cut.natDegree pole.natDegree
   (rebate49 D cut pole) T₀.natDegree:=by
 have fn:f≠0:=by
  intro z
  exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have he:EvenPowers47 data j:=by
  have fe: ∀ x:L,ord x f % 2=0:=
   (ratModel_root_relations f fn).2.2.2.2.2.1 hdr
  intro x m kind pr
  dsimp only
  have hr:=rho_order data x m pr
  dsimp only at hr
  have pow:(2:ℕ)^j=2^(j-2)*4:=by
   rw[← show (2:ℕ)^2=4 by decide,← pow_add,Nat.sub_add_cancel (by omega)]
  obtain ⟨v,hv⟩:=Int.dvd_iff_emod_eq_zero.mpr (fe x)
  rw[← hr,hf,ord_pow x fn,pow,hv]
  exact ⟨v,by push_cast;ring⟩
 have ge:16≤((2^j:ℕ):ℤ):=by
  have h:(2:ℕ)^4≤2^j:=Nat.pow_le_pow_right (by decide) level
  exact_mod_cast h
 have row:=even_global47 data input j (Or.inr ge) J e Jn en df gPow dPow he
 have fl:=even_floor47 input j J e gPow dPow
 dsimp only at fl
 by_cases sm:j=4
 ·subst j
  left
  by_cases large:31000 ≤ yDegree (terminalCoordinates A B r)
  ·right
   refine ⟨large,?_⟩
   exact row 10012 (-2040) 11065 4823 4468 7857 5177 359 1075 (by decide) (by decide)
     0 0 (fun _=>by simp)
     (fun st=>by simpa only[sub_eq_add_neg,neg_mul] using AstraLog6430.evenHigh16_64 (P:=16) rfl st)
  left
  refine ⟨le_of_not_ge large,?_⟩
  have num:2^4*J.natDegree=524288+B.den.natDegree:=by
   have d:=(A.second_G_degree B input.bn input.width).2
   rw[gPow,natDegree_pow] at d
   exact d
  refine row 10012 (-1416) 10616 4703 4108 2665 5298 760 1797 (by decide) (by decide)
    2986 _ ?_ (fun st=>by simpa only[sub_eq_add_neg,neg_mul] using AstraLog6430.evenLow16_64 (P:=16) rfl st)
  intro sites
  rw[←source_coordinate (A:=A) (B:=B) (r:=r)] at large ⊢
  rcases B6444Jet.joint16_67 A B J e Jn en gPow dPow num sites with high|low
  ·exact False.elim (large (by exact_mod_cast high))
  have qlow:=Int.cast_le (R:=ℚ).mpr low
  push_cast at qlow ⊢
  linarith only[qlow]
 have lvl:32≤((2^j:ℕ):ℤ):=by
  have hp:(32:ℕ)≤2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show 5≤j by omega)
  exact_mod_cast hp
 obtain ⟨m,cap,my,paid⟩:=even_global49 data input cut pole cn pn moved j ge J e Jn en df gPow dPow he
 have dy:(B.den.natDegree:ℚ)=qDegree (terminalCoordinates A B r)-524288:=by
  unfold qDegree
  linarith only[denominator_coordinate (A:=A) (B:=B) (r:=r)]
 have yy:=source_coordinate (A:=A) (B:=B) (r:=r)
 rw[←dy,←yy] at fl
 have mp:((2^j:ℕ):ℤ)%3≠0:=by
  intro hz
  have d:(3:ℕ)∣2^j:=by exact_mod_cast Int.dvd_iff_emod_eq_zero.mpr hz
  exact (by decide: ¬(3:ℕ)∣2) (Nat.prime_three.dvd_of_dvd_pow d)
 right
 have full:EvenExtra50 (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) cut.natDegree pole.natDegree
   (rebate49 D cut pole):=by
  have price:=paid.old
  have basic:=price 10 2 12 4 3 1 4 0 1 0 (by decide) (by decide) (by decide) (by decide) (fun st=>by
   simp only[zero_mul,add_zero,one_mul];exact (AstraLog6430.evenCommon49 lvl mp st).1)
  have help:=price 8 6 9 4 3 0 4 0 1 5 (by decide) (by decide) (by decide) (by decide) (fun st=>by
   simp only[zero_mul,add_zero,sub_zero,one_mul];exact (AstraLog6430.evenCommon49 lvl mp st).2)
  have ym:(m:ℚ)≤ yDegree (terminalCoordinates A B r):=by rw[←yy];exact_mod_cast my
  by_cases sm:j≤6
  ·have ps:((2^j:ℕ):ℤ)=32∨((2^j:ℕ):ℤ)=64:=by
    have hg:5≤j:=by omega
    interval_cases j<;>decide
   apply EvenExtra50.tiny
   rcases ps with ps|ps
   ·have pay:=price 46067 23035 21210 10655 7005 11670 10000 1443 2523 0 (by decide) (by decide) (by decide) (by decide)
     (fun st=>by simpa only [zero_mul,add_zero] using AstraLog6430.evenSmall32 ps st.toEvenSite47)
    refine .s32Tiny ?_ pay basic help ym
    rw[←dy,←yy]
    have hf:((2^j:ℕ):ℚ)=32:=by exact_mod_cast ps
    rw[hf] at fl
    exact_mod_cast fl
   ·have pay:=price 45716 22860 21048 9924 7600 12696 10000 1432 2576 0 (by decide) (by decide) (by decide) (by decide)
     (fun st=>by simpa only [zero_mul,add_zero] using AstraLog6430.evenSmall64 ps st.toEvenSite47)
    refine .s64Tiny ?_ pay basic help ym
    rw[←dy,←yy]
    have hf:((2^j:ℕ):ℚ)=64:=by exact_mod_cast ps
    rw[hf] at fl
    exact_mod_cast fl
  have mid:7≤ j:=by omega
  have ps:((2^j:ℕ):ℤ)=128∨((2^j:ℕ):ℤ)=256∨((2^j:ℕ):ℤ)=512 ∨
    ((2^j:ℕ):ℤ)=1024∨2048≤((2^j:ℕ):ℤ):=by
   by_cases h:j≤10
   ·interval_cases j<;>decide
   have big:11≤ j:=by omega
   have hp:(2048:ℕ)≤2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) big
   exact Or.inr (Or.inr (Or.inr (Or.inr (by exact_mod_cast hp))))
  refine ticket_rows51 ps ?_ ?_ ?_ cap.toCaps48 mp my paid
  ·exact_mod_cast fl
  ·push_cast; exact dy
  ·push_cast; exact yy
 refine ⟨full.rows,full,?_⟩
 intro T₀ tn move
 exact evenNative53 data input cut pole T₀ cn pn tn move j level
  lvl J e Jn en df gPow dPow he
theorem third47 (data:A.TerminalData B r) (input:NativeInputs A r)
  (cut pole:K[X]) (cn:cut≠0) (pn:pole≠0) (moved:ChargeSupport47 data cut pole)
  (j:ℕ) (level:4≤ j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (f:EL) (hf:rho data=f^(2^(j-2))) (hdr:rationalDerivative f=0):
  (EvenSmall51 (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) ∨
  EvenRows49 (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) cut.natDegree pole.natDegree:=by
 exact Or.imp_right And.left (third50 data input cut pole cn pn moved j level J e Jn en df gPow dPow f hf hdr)

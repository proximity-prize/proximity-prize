import ProximityPrize.SubmissionBinaryLower.EvenPay128Lower48
import ProximityPrize.SubmissionBinaryLower.PayD53
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 5700000
set_option maxRecDepth 6000
namespace AstraLog6430
open ProximityPrize.SubmissionBinaryLower.B6407NativePlace
variable {P i b v kd r e w a G c:ℤ}
section
theorem even52Lower (lim:P=128) (st:EvenReal48 P i b v kd r e w a G c)
  {ρ:ℤ} (nn:0≤ρ) (mid:MidBill52 i kd r w a e G ρ) :
  217*v-216*i+0*b≤107*kd+82*r-109*w-59*e+30*c+160*(if 0<G then e else 0)+1*ρ:=by
 rcases st with ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,_,cases⟩,_,_,_,_,_,sg⟩
 have pos:0<P:=by omega
 have rb:8*kd-4*w-34-31*i≤ρ:=by have:=mid.1;omega
 by_cases hw:w ≤ r+i
 ·suffices z:217*v-216*i+0*b≤107*kd+82*r-109*w-59*e+30*c+1*ρ by split<;>omega
  rcases split48 pos hm with ht|ht|ht
  ·clear * - ii bi bn vn iv en eu er rn kn so hw cn ht nn
   have kv:kd<0∨kd=0∨(0<kd∧v=0)∨(2≤kd∧v=1):=by omega
   rcases kv with z|z|z|z<;>omega
  ·linarith only[ht,lim,so,hw,ii,bn,bi,iv,vn,eu,en,kn,rn,cn,nn,rb,an]
  linarith only[ht,lim,so,hw,ii,bn,bi,iv,vn,eu,en,kn,rn,cn,nn,rb,an]
 obtain ⟨we,wu,wp,gr⟩:=cases.resolve_left hw
 have gp:0<G:=by omega
 have src:=sg gp
 rw[ite_eq_left gp]
 rcases gr with ge|⟨gg,gc⟩
 ·rcases splitU48 pos hm with ht|ht|ht
  ·linarith only[ht,ge,lim,so,we,wu,wp,ii,bn,bi,iv,vn,eu,en,src,rn,kn,cn,an,nn,rb]
  ·let x:=5*r-4*P
   have lo:3*a-3*i+4*v+b≤x:=by unfold x; linarith only[ge,ht,we,so]
   have rngx:(e=0∧(x=8∨18≤x))∨(e=1∧(3≤x)):=by
    clear * - lo lim ii iv vn an er eu en src bn
    unfold x at *
    by_cases ey:e=1<;>omega
   have cut:5*(217*v-216*i+0*b+(-101)*e) ≤
     (-5)*P+405*x-1080*a:=by
    clear * - ii bi bn vn iv en eu an av lo src lim rngx
    clear_value x
    rcases rngx with ⟨ez,ze|ze⟩|⟨ez,ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
   unfold x at cut
   linarith only[ht,cut,we,ge,cn,nn]
  let y:=3*r-2*P
  have yl:a-i+4*v≤y:=by unfold y; linarith only[ge,we,wu]
  have yh:5*a+2*e-5*i-2≤3*y:=by unfold y; linarith only[ge,we,wp]
  have rngy:(e=0∧(y=2∨y=8∨y=14∨20≤y))∨(e=1∧(-1≤y)):=by
   clear * - yl lim ii iv vn an er eu en src bn
   unfold y at *
   by_cases ey:e=1<;>omega
  by_cases gap:y<2*a+e-2*i
  ·have rise:0≤8*kd-4*w-34-31*i+a+e:=by
    linarith only[lim,ht,ge,we,wp,en,eu,iv,vn,an]
   have spend:=mid.2 gp (by omega) (by unfold y at gap;omega) rise
   have cut:18*(217*v-216*i+0*b+(-101)*e) ≤
     (13)*P+2570*y-4218*a-624-930*i:=by
    clear * - ii bi bn vn iv en eu an av yl yh src lim gap rngy
    clear_value y
    rcases rngy with ⟨ez,ze|ze|ze|ze⟩|⟨ez,ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
   unfold y at cut
   linarith only[ht,cut,we,ge,cn,spend]
  have cut:6*(217*v-216*i+0*b+(-101)*e) ≤
    (-1)*P+850*y-1362*a-204-186*i+6*e:=by
   clear * - ii bi bn vn iv en eu an av yl yh src lim gap rngy
   clear_value y
   rcases rngy with ⟨ez,ze|ze|ze|ze⟩|⟨ez,ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
  unfold y at cut
  linarith only[ht,cut,we,ge,cn,mid.1]
 linarith only[gg,gc,lim,so,we,wu,wp,ii,bn,bi,iv,vn,eu,en,src,rn,kn,cn,an,nn,rb]
theorem even52Upper (lim:P=128) (st:EvenReal48 P i b v kd r e w a G c)
  {ρ:ℤ} (nn:0≤ρ) (mid:MidBill52 i kd r w a e G ρ) :
  192*v-195*i+0*b≤96*kd+76*r-99*w-124*e+27*c+150*(if 0<G then e else 0)+1*ρ:=by
 rcases st with ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,_,cases⟩,_,_,_,_,_,sg⟩
 have pos:0<P:=by omega
 have rb:8*kd-4*w-34-31*i≤ρ:=by have:=mid.1;omega
 by_cases hw:w ≤ r+i
 ·suffices z:192*v-195*i+0*b≤96*kd+76*r-99*w-124*e+27*c+1*ρ by split<;>omega
  rcases split48 pos hm with ht|ht|ht
  ·clear * - ii bi bn vn iv en eu er rn kn so hw cn ht nn
   have kv:kd<0∨kd=0∨(0<kd∧v=0)∨(2≤kd∧v=1):=by omega
   rcases kv with z|z|z|z<;>omega
  ·linarith only[ht,lim,so,hw,ii,bn,bi,iv,vn,eu,en,kn,rn,cn,nn,rb,an]
  linarith only[ht,lim,so,hw,ii,bn,bi,iv,vn,eu,en,kn,rn,cn,nn,rb,an]
 obtain ⟨we,wu,wp,gr⟩:=cases.resolve_left hw
 have gp:0<G:=by omega
 have src:=sg gp
 rw[ite_eq_left gp]
 rcases gr with ge|⟨gg,gc⟩
 ·rcases splitU48 pos hm with ht|ht|ht
  ·linarith only[ht,ge,lim,so,we,wu,wp,ii,bn,bi,iv,vn,eu,en,src,rn,kn,cn,an,nn,rb]
  ·let x:=5*r-4*P
   have lo:3*a-3*i+4*v+b≤x:=by unfold x; linarith only[ge,ht,we,so]
   have rngx:(e=0∧(8≤x))∨(e=1∧(3≤x)):=by
    clear * - lo lim ii iv vn an er eu en src bn
    unfold x at *
    by_cases ey:e=1<;>omega
   have cut:5*(192*v-195*i+0*b+(-26)*e) ≤
     (-2)*P+367*x-975*a:=by
    clear * - ii bi bn vn iv en eu an av lo src lim rngx
    clear_value x
    rcases rngx with ⟨ez,ze⟩|⟨ez,ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
   unfold x at cut
   linarith only[ht,cut,we,ge,cn,nn]
  let y:=3*r-2*P
  have yl:a-i+4*v≤y:=by unfold y; linarith only[ge,we,wu]
  have yh:5*a+2*e-5*i-2≤3*y:=by unfold y; linarith only[ge,we,wp]
  have rngy:(e=0∧(y=2∨8≤y))∨(e=1∧(-1≤y)):=by
   clear * - yl lim ii iv vn an er eu en src bn
   unfold y at *
   by_cases ey:e=1<;>omega
  by_cases gap:y<2*a+e-2*i
  ·have rise:0≤8*kd-4*w-34-31*i+a+e:=by
    linarith only[lim,ht,ge,we,wp,en,eu,iv,vn,an]
   have spend:=mid.2 gp (by omega) (by unfold y at gap;omega) rise
   have cut:18*(192*v-195*i+0*b+(-26)*e) ≤
     (16)*P+2342*y-3840*a-624-930*i:=by
    clear * - ii bi bn vn iv en eu an av yl yh src lim gap rngy
    clear_value y
    rcases rngy with ⟨ez,ze|ze⟩|⟨ez,ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
   unfold y at cut
   linarith only[ht,cut,we,ge,cn,spend]
  have cut:6*(192*v-195*i+0*b+(-26)*e) ≤
    (0)*P+774*y-1236*a-204-186*i+6*e:=by
   clear * - ii bi bn vn iv en eu an av yl yh src lim gap rngy
   clear_value y
   rcases rngy with ⟨ez,ze|ze⟩|⟨ez,ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
  unfold y at cut
  linarith only[ht,cut,we,ge,cn,mid.1]
 linarith only[gg,gc,lim,so,we,wu,wp,ii,bn,bi,iv,vn,eu,en,src,rn,kn,cn,an,nn,rb]
theorem even52Mid (lim:P=128) (st:EvenReal48 P i b v kd r e w a G c)
  {ρ:ℤ} (nn:0≤ρ) (mid:MidBill52 i kd r w a e G ρ) :
  182*v-212*i+0*b≤92*kd+75*r-96*w-120*e+26*c+97*(if 0<G then e else 0)+1*ρ:=by
 rcases st with ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,_,cases⟩,_,_,_,_,_,sg⟩
 have pos:0<P:=by omega
 have rb:8*kd-4*w-34-31*i≤ρ:=by have:=mid.1;omega
 by_cases hw:w ≤ r+i
 ·suffices z:182*v-212*i+0*b≤92*kd+75*r-96*w-120*e+26*c+1*ρ by split<;>omega
  rcases split48 pos hm with ht|ht|ht
  ·clear * - ii bi bn vn iv en eu er rn kn so hw cn ht nn
   have kv:kd<0∨kd=0∨(0<kd∧v=0)∨(2≤kd∧v=1):=by omega
   rcases kv with z|z|z|z<;>omega
  ·linarith only[ht,lim,so,hw,ii,bn,bi,iv,vn,eu,en,kn,rn,cn,nn,rb,an]
  linarith only[ht,lim,so,hw,ii,bn,bi,iv,vn,eu,en,kn,rn,cn,nn,rb,an]
 obtain ⟨we,wu,wp,gr⟩:=cases.resolve_left hw
 have gp:0<G:=by omega
 have src:=sg gp
 rw[ite_eq_left gp]
 rcases gr with ge|⟨gg,gc⟩
 ·rcases splitU48 pos hm with ht|ht|ht
  ·linarith only[ht,ge,lim,so,we,wu,wp,ii,bn,bi,iv,vn,eu,en,src,rn,kn,cn,an,nn,rb]
  ·let x:=5*r-4*P
   have lo:3*a-3*i+4*v+b≤x:=by unfold x; linarith only[ge,ht,we,so]
   have rngx:(e=0∧(8≤x))∨(e=1∧(3≤x)):=by
    clear * - lo lim ii iv vn an er eu en src bn
    unfold x at *
    by_cases ey:e=1<;>omega
   have cut:5*(182*v-212*i+0*b+(23)*e) ≤
     (0)*P+355*x-940*a:=by
    clear * - ii bi bn vn iv en eu an av lo src lim rngx
    clear_value x
    rcases rngx with ⟨ez,ze⟩|⟨ez,ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
   unfold x at cut
   linarith only[ht,cut,we,ge,cn,nn]
  let y:=3*r-2*P
  have yl:a-i+4*v≤y:=by unfold y; linarith only[ge,we,wu]
  have yh:5*a+2*e-5*i-2≤3*y:=by unfold y; linarith only[ge,we,wp]
  have rngy:(e=0∧(2≤y))∨(e=1∧(-1≤y)):=by
   clear * - yl lim ii iv vn an er eu en src bn
   unfold y at *
   by_cases ey:e=1<;>omega
  by_cases gap:y<2*a+e-2*i
  ·have rise:0≤8*kd-4*w-34-31*i+a+e:=by
    linarith only[lim,ht,ge,we,wp,en,eu,iv,vn,an]
   have spend:=mid.2 gp (by omega) (by unfold y at gap;omega) rise
   have cut:18*(182*v-212*i+0*b+(23)*e) ≤
     (16)*P+2270*y-3714*a-624-930*i:=by
    clear * - ii bi bn vn iv en eu an av yl yh src lim gap rngy
    clear_value y
    rcases rngy with ⟨ez,ze⟩|⟨ez,ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
   unfold y at cut
   linarith only[ht,cut,we,ge,cn,spend]
  have cut:6*(182*v-212*i+0*b+(23)*e) ≤
    (0)*P+750*y-1194*a-204-186*i+6*e:=by
   clear * - ii bi bn vn iv en eu an av yl yh src lim gap rngy
   clear_value y
   rcases rngy with ⟨ez,ze⟩|⟨ez,ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
  unfold y at cut
  linarith only[ht,cut,we,ge,cn,mid.1]
 linarith only[gg,gc,lim,so,we,wu,wp,ii,bn,bi,iv,vn,eu,en,src,rn,kn,cn,an,nn,rb]
theorem even52Big (lim:P=128) (st:EvenReal48 P i b v kd r e w a G c)
  {ρ:ℤ} (nn:0≤ρ) (mid:MidBill52 i kd r w a e G ρ) :
  177*v-183*i+0*b≤90*kd+73*r-93*w-123*e+24*c+0*(if 0<G then e else 0)+1*ρ:=by
 rcases st with ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,_,cases⟩,_,_,_,_,_,sg⟩
 have pos:0<P:=by omega
 have rb:8*kd-4*w-34-31*i≤ρ:=by have:=mid.1;omega
 by_cases hw:w ≤ r+i
 ·suffices z:177*v-183*i+0*b≤90*kd+73*r-93*w-123*e+24*c+1*ρ by split<;>omega
  rcases split48 pos hm with ht|ht|ht
  ·clear * - ii bi bn vn iv en eu er rn kn so hw cn ht nn
   have kv:kd<0∨kd=0∨(0<kd∧v=0)∨(2≤kd∧v=1):=by omega
   rcases kv with z|z|z|z<;>omega
  ·linarith only[ht,lim,so,hw,ii,bn,bi,iv,vn,eu,en,kn,rn,cn,nn,rb,an]
  linarith only[ht,lim,so,hw,ii,bn,bi,iv,vn,eu,en,kn,rn,cn,nn,rb,an]
 obtain ⟨we,wu,wp,gr⟩:=cases.resolve_left hw
 have gp:0<G:=by omega
 have src:=sg gp
 rw[ite_eq_left gp]
 rcases gr with ge|⟨gg,gc⟩
 ·rcases splitU48 pos hm with ht|ht|ht
  ·linarith only[ht,ge,lim,so,we,wu,wp,ii,bn,bi,iv,vn,eu,en,src,rn,kn,cn,an,nn,rb]
  ·let x:=5*r-4*P
   have lo:3*a-3*i+4*v+b≤x:=by unfold x; linarith only[ge,ht,we,so]
   have rngx:(e=0∧(8≤x))∨(e=1∧(3≤x)):=by
    clear * - lo lim ii iv vn an er eu en src bn
    unfold x at *
    by_cases ey:e=1<;>omega
   have cut:5*(177*v-183*i+0*b+(123)*e) ≤
     (4)*P+346*x-915*a:=by
    clear * - ii bi bn vn iv en eu an av lo src lim rngx
    clear_value x
    rcases rngx with ⟨ez,ze⟩|⟨ez,ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
   unfold x at cut
   linarith only[ht,cut,we,ge,cn,nn]
  let y:=3*r-2*P
  have yl:a-i+4*v≤y:=by unfold y; linarith only[ge,we,wu]
  have yh:5*a+2*e-5*i-2≤3*y:=by unfold y; linarith only[ge,we,wp]
  have rngy:(e=0∧(2≤y))∨(e=1∧(-1≤y)):=by
   clear * - yl lim ii iv vn an er eu en src bn
   unfold y at *
   by_cases ey:e=1<;>omega
  by_cases gap:y<2*a+e-2*i
  ·have rise:0≤8*kd-4*w-34-31*i+a+e:=by
    linarith only[lim,ht,ge,we,wp,en,eu,iv,vn,an]
   have spend:=mid.2 gp (by omega) (by unfold y at gap;omega) rise
   have cut:18*(177*v-183*i+0*b+(123)*e) ≤
     (34)*P+2216*y-3624*a-624-930*i:=by
    clear * - ii bi bn vn iv en eu an av yl yh src lim gap rngy
    clear_value y
    rcases rngy with ⟨ez,ze⟩|⟨ez,ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
   unfold y at cut
   linarith only[ht,cut,we,ge,cn,spend]
  have cut:6*(177*v-183*i+0*b+(123)*e) ≤
    (6)*P+732*y-1164*a-204-186*i+6*e:=by
   clear * - ii bi bn vn iv en eu an av yl yh src lim gap rngy
   clear_value y
   rcases rngy with ⟨ez,ze⟩|⟨ez,ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
  unfold y at cut
  linarith only[ht,cut,we,ge,cn,mid.1]
 linarith only[gg,gc,lim,so,we,wu,wp,ii,bn,bi,iv,vn,eu,en,src,rn,kn,cn,an,nn,rb]
end
section
theorem even52X256 (lim:P=256) (st:EvenReal48 P i b v kd r e w a G c)
  {ρ:ℤ} (nn:0≤ρ) (mid:MidBill52 i kd r w a e G ρ) :
  239*v-226*i+0*b≤111*kd+89*r-115*w-31*e+31*c+0*(if 0<G then e else 0)+1*ρ:=by
 rcases st with ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,_,cases⟩,_,_,_,_,_,sg⟩
 have pos:0<P:=by omega
 have rb:8*kd-4*w-34-31*i≤ρ:=by have:=mid.1;omega
 by_cases hw:w ≤ r+i
 ·suffices z:239*v-226*i+0*b≤111*kd+89*r-115*w-31*e+31*c+1*ρ by split<;>omega
  rcases split48 pos hm with ht|ht|ht
  ·clear * - ii bi bn vn iv en eu er rn kn so hw cn ht nn
   have kv:kd<0∨kd=0∨(0<kd∧v=0)∨(2≤kd∧v=1):=by omega
   rcases kv with z|z|z|z<;>omega
  ·linarith only[ht,lim,so,hw,ii,bn,bi,iv,vn,eu,en,kn,rn,cn,nn,rb,an]
  linarith only[ht,lim,so,hw,ii,bn,bi,iv,vn,eu,en,kn,rn,cn,nn,rb,an]
 obtain ⟨we,wu,wp,gr⟩:=cases.resolve_left hw
 have gp:0<G:=by omega
 have src:=sg gp
 rw[ite_eq_left gp]
 rcases gr with ge|⟨gg,gc⟩
 ·rcases splitU48 pos hm with ht|ht|ht
  ·linarith only[ht,ge,lim,so,we,wu,wp,ii,bn,bi,iv,vn,eu,en,src,rn,kn,cn,an,nn,rb]
  ·let x:=5*r-4*P
   have lo:3*a-3*i+4*v+b≤x:=by unfold x; linarith only[ge,ht,we,so]
   have rngx:(e=0∧(6≤x))∨(e=1∧(x=1∨11≤x)):=by
    clear * - lo lim ii iv vn an er eu en src bn
    unfold x at *
    by_cases ey:e=1<;>omega
   have cut:5*(239*v-226*i+0*b+(31)*e) ≤
     (-1)*P+426*x-1130*a:=by
    clear * - ii bi bn vn iv en eu an av lo src lim rngx
    clear_value x
    rcases rngx with ⟨ez,ze⟩|⟨ez,ze|ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
   unfold x at cut
   linarith only[ht,cut,we,ge,cn,nn]
  let y:=3*r-2*P
  have yl:a-i+4*v≤y:=by unfold y; linarith only[ge,we,wu]
  have yh:5*a+2*e-5*i-2≤3*y:=by unfold y; linarith only[ge,we,wp]
  have rngy:(e=0∧(4≤y))∨(e=1∧(1≤y)):=by
   clear * - yl lim ii iv vn an er eu en src bn
   unfold y at *
   by_cases ey:e=1<;>omega
  by_cases gap:y<2*a+e-2*i
  ·have rise:0≤8*kd-4*w-34-31*i+a+e:=by
    linarith only[lim,ht,ge,we,wp,en,eu,iv,vn,an]
   have spend:=mid.2 gp (by omega) (by unfold y at gap;omega) rise
   have cut:18*(239*v-226*i+0*b+(31)*e) ≤
     (13)*P+2696*y-4398*a-624-930*i:=by
    clear * - ii bi bn vn iv en eu an av yl yh src lim gap rngy
    clear_value y
    rcases rngy with ⟨ez,ze⟩|⟨ez,ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
   unfold y at cut
   linarith only[ht,cut,we,ge,cn,spend]
  have cut:6*(239*v-226*i+0*b+(31)*e) ≤
    (-1)*P+892*y-1422*a-204-186*i+6*e:=by
   clear * - ii bi bn vn iv en eu an av yl yh src lim gap rngy
   clear_value y
   rcases rngy with ⟨ez,ze⟩|⟨ez,ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
  unfold y at cut
  linarith only[ht,cut,we,ge,cn,mid.1]
 linarith only[gg,gc,lim,so,we,wu,wp,ii,bn,bi,iv,vn,eu,en,src,rn,kn,cn,an,nn,rb]
theorem even52X512 (lim:P=512) (st:EvenReal48 P i b v kd r e w a G c)
  {ρ:ℤ} (nn:0≤ρ) (mid:MidBill52 i kd r w a e G ρ) :
  266*v-555*i+202*b≤153*kd+125*r-160*w-207*e+43*c+109*(if 0<G then e else 0)+2*ρ:=by
 rcases st with ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,_,cases⟩,_,_,_,_,_,sg⟩
 have pos:0<P:=by omega
 have rb:8*kd-4*w-34-31*i≤ρ:=by have:=mid.1;omega
 by_cases hw:w ≤ r+i
 ·suffices z:266*v-555*i+202*b≤153*kd+125*r-160*w-207*e+43*c+2*ρ by split<;>omega
  rcases split48 pos hm with ht|ht|ht
  ·clear * - ii bi bn vn iv en eu er rn kn so hw cn ht nn
   have kv:kd<0∨kd=0∨(0<kd∧v=0)∨(2≤kd∧v=1):=by omega
   rcases kv with z|z|z|z<;>omega
  ·linarith only[ht,lim,so,hw,ii,bn,bi,iv,vn,eu,en,kn,rn,cn,nn,rb,an]
  linarith only[ht,lim,so,hw,ii,bn,bi,iv,vn,eu,en,kn,rn,cn,nn,rb,an]
 obtain ⟨we,wu,wp,gr⟩:=cases.resolve_left hw
 have gp:0<G:=by omega
 have src:=sg gp
 rw[ite_eq_left gp]
 rcases gr with ge|⟨gg,gc⟩
 ·rcases splitU48 pos hm with ht|ht|ht
  ·linarith only[ht,ge,lim,so,we,wu,wp,ii,bn,bi,iv,vn,eu,en,src,rn,kn,cn,an,nn,rb]
  ·let x:=5*r-4*P
   have lo:3*a-3*i+4*v+b≤x:=by unfold x; linarith only[ge,ht,we,so]
   have rngx:(e=0∧(x=2∨12≤x))∨(e=1∧(x= -3∨x=7∨17≤x)):=by
    clear * - lo lim ii iv vn an er eu en src bn
    unfold x at *
    by_cases ey:e=1<;>omega
   have cut:5*(266*v-555*i+202*b+(98)*e) ≤
     (-1)*P+591*x-1565*a:=by
    clear * - ii bi bn vn iv en eu an av lo src lim rngx
    clear_value x
    rcases rngx with ⟨ez,ze|ze⟩|⟨ez,ze|ze|ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
   unfold x at cut
   linarith only[ht,cut,we,ge,cn,nn]
  let y:=3*r-2*P
  have yl:a-i+4*v≤y:=by unfold y; linarith only[ge,we,wu]
  have yh:5*a+2*e-5*i-2≤3*y:=by unfold y; linarith only[ge,we,wp]
  have rngy:(e=0∧(2≤y))∨(e=1∧(-1≤y)):=by
   clear * - yl lim ii iv vn an er eu en src bn
   unfold y at *
   by_cases ey:e=1<;>omega
  by_cases gap:y<2*a+e-2*i
  ·have rise:0≤8*kd-4*w-34-31*i+a+e:=by
    linarith only[lim,ht,ge,we,wp,en,eu,iv,vn,an]
   have spend:=mid.2 gp (by omega) (by unfold y at gap;omega) rise
   have cut:18*(266*v-555*i+202*b+(98)*e) ≤
     (35)*P+3826*y-6294*a-1248-1860*i:=by
    clear * - ii bi bn vn iv en eu an av yl yh src lim gap rngy
    clear_value y
    rcases rngy with ⟨ez,ze⟩|⟨ez,ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
   unfold y at cut
   linarith only[ht,cut,we,ge,cn,spend]
  have cut:6*(266*v-555*i+202*b+(98)*e) ≤
    (1)*P+1262*y-2010*a-408-372*i+12*e:=by
   clear * - ii bi bn vn iv en eu an av yl yh src lim gap rngy
   clear_value y
   rcases rngy with ⟨ez,ze⟩|⟨ez,ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
  unfold y at cut
  linarith only[ht,cut,we,ge,cn,mid.1]
 linarith only[gg,gc,lim,so,we,wu,wp,ii,bn,bi,iv,vn,eu,en,src,rn,kn,cn,an,nn,rb]
theorem even52X1024 (lim:P=1024) (st:EvenReal48 P i b v kd r e w a G c)
  {ρ:ℤ} (nn:0≤ρ) (mid:MidBill52 i kd r w a e G ρ) :
  8*v-8*i+0*b≤4*kd+3*r-4*w-5*e+2*c+2*(if 0<G then e else 0)+0*ρ:=by
 rcases st with ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,_,cases⟩,_,_,_,_,_,sg⟩
 have pos:0<P:=by omega
 have rb:8*kd-4*w-34-31*i≤ρ:=by have:=mid.1;omega
 by_cases hw:w ≤ r+i
 ·suffices z:8*v-8*i+0*b≤4*kd+3*r-4*w-5*e+2*c+0*ρ by split<;>omega
  rcases split48 pos hm with ht|ht|ht
  ·clear * - ii bi bn vn iv en eu er rn kn so hw cn ht nn
   have kv:kd<0∨kd=0∨(0<kd∧v=0)∨(2≤kd∧v=1):=by omega
   rcases kv with z|z|z|z<;>omega
  ·linarith only[ht,lim,so,hw,ii,bn,bi,iv,vn,eu,en,kn,rn,cn,nn,rb,an]
  linarith only[ht,lim,so,hw,ii,bn,bi,iv,vn,eu,en,kn,rn,cn,nn,rb,an]
 obtain ⟨we,wu,wp,gr⟩:=cases.resolve_left hw
 have gp:0<G:=by omega
 have src:=sg gp
 rw[ite_eq_left gp]
 rcases gr with ge|⟨gg,gc⟩
 ·rcases splitU48 pos hm with ht|ht|ht
  ·linarith only[ht,ge,lim,so,we,wu,wp,ii,bn,bi,iv,vn,eu,en,src,rn,kn,cn,an,nn,rb]
  ·let x:=5*r-4*P
   have lo:3*a-3*i+4*v+b≤x:=by unfold x; linarith only[ge,ht,we,so]
   have rngx:(e=0∧(4≤x))∨(e=1∧(x= -1∨9≤x)):=by
    clear * - lo lim ii iv vn an er eu en src bn
    unfold x at *
    by_cases ey:e=1<;>omega
   have cut:5*(8*v-8*i+0*b+(3)*e) ≤
     (0)*P+15*x-40*a:=by
    clear * - ii bi bn vn iv en eu an av lo src lim rngx
    clear_value x
    rcases rngx with ⟨ez,ze⟩|⟨ez,ze|ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
   unfold x at cut
   linarith only[ht,cut,we,ge,cn,nn]
  let y:=3*r-2*P
  have yl:a-i+4*v≤y:=by unfold y; linarith only[ge,we,wu]
  have yh:5*a+2*e-5*i-2≤3*y:=by unfold y; linarith only[ge,we,wp]
  have rngy:(e=0∧(y=4∨y=10∨16≤y))∨(e=1∧(y=1∨y=7∨y=13∨19≤y)):=by
   clear * - yl lim ii iv vn an er eu en src bn
   unfold y at *
   by_cases ey:e=1<;>omega
  by_cases gap:y<2*a+e-2*i
  ·have rise:0≤8*kd-4*w-34-31*i+a+e:=by
    linarith only[lim,ht,ge,we,wp,en,eu,iv,vn,an]
   have spend:=mid.2 gp (by omega) (by unfold y at gap;omega) rise
   have cut:18*(8*v-8*i+0*b+(3)*e) ≤
     (0)*P+90*y-144*a-0-0*i:=by
    clear * - ii bi bn vn iv en eu an av yl yh src lim gap rngy
    clear_value y
    rcases rngy with ⟨ez,ze|ze|ze⟩|⟨ez,ze|ze|ze|ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
   unfold y at cut
   linarith only[ht,cut,we,ge,cn,spend]
  have cut:6*(8*v-8*i+0*b+(3)*e) ≤
    (0)*P+30*y-48*a-0-0*i+0*e:=by
   clear * - ii bi bn vn iv en eu an av yl yh src lim gap rngy
   clear_value y
   rcases rngy with ⟨ez,ze|ze|ze⟩|⟨ez,ze|ze|ze|ze⟩<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
  unfold y at cut
  linarith only[ht,cut,we,ge,cn,mid.1]
 linarith only[gg,gc,lim,so,we,wu,wp,ii,bn,bi,iv,vn,eu,en,src,rn,kn,cn,an,nn,rb]
theorem even52X2048 (lim:2048≤P) (st:EvenReal48 P i b v kd r e w a G c)
  {ρ:ℤ} (nn:0≤ρ) (mid:MidBill52 i kd r w a e G ρ) :
  0*v-21*i+5*b≤6*kd+9*r-9*w-3*e+4*c+0*(if 0<G then e else 0)+1*ρ:=by
 rcases st with ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,_,cases⟩,_,_,_,_,_,sg⟩
 have pos:0<P:=by omega
 have rb:8*kd-4*w-34-31*i≤ρ:=by have:=mid.1;omega
 by_cases hw:w ≤ r+i
 ·suffices z:0*v-21*i+5*b≤6*kd+9*r-9*w-3*e+4*c+1*ρ by split<;>omega
  rcases split48 pos hm with ht|ht|ht
  ·clear * - ii bi bn vn iv en eu er rn kn so hw cn ht nn
   have kv:kd<0∨kd=0∨(0<kd∧v=0)∨(2≤kd∧v=1):=by omega
   rcases kv with z|z|z|z<;>omega
  ·linarith only[ht,lim,so,hw,ii,bn,bi,iv,vn,eu,en,kn,rn,cn,nn,rb,an]
  linarith only[ht,lim,so,hw,ii,bn,bi,iv,vn,eu,en,kn,rn,cn,nn,rb,an]
 obtain ⟨we,wu,wp,gr⟩:=cases.resolve_left hw
 have gp:0<G:=by omega
 have src:=sg gp
 rw[ite_eq_left gp]
 rcases gr with ge|⟨gg,gc⟩
 ·rcases splitU48 pos hm with ht|ht|ht
  ·linarith only[ht,ge,lim,so,we,wu,wp,ii,bn,bi,iv,vn,eu,en,src,rn,kn,cn,an,nn,rb]
  ·let x:=5*r-4*P
   have lo:3*a-3*i+4*v+b≤x:=by unfold x; linarith only[ge,ht,we,so]
   have par:(x-e)%2=0:=by unfold x;clear * - er;omega
   have cut:5*(0*v-21*i+5*b+(3)*e) ≤
     (0)*P+30*x-75*a:=by
    clear * - ii bi bn vn iv en eu an av lo src lim par
    clear_value x
    by_cases vv:v=1<;>by_cases iz:i=1<;>by_cases ey:e=1<;>by_cases az:a=0<;>omega
   unfold x at cut
   linarith only[ht,cut,we,ge,cn,nn]
  let y:=3*r-2*P
  have yl:a-i+4*v≤y:=by unfold y; linarith only[ge,we,wu]
  have yh:5*a+2*e-5*i-2≤3*y:=by unfold y; linarith only[ge,we,wp]
  have cut:6*(0*v-21*i+5*b+(3)*e) ≤
    (2)*P+100*y-156*a-204-186*i+6*e:=by
   clear * - ii bi bn vn iv en eu an av yl yh src lim
   clear_value y
   by_cases vv:v=1<;>by_cases iz:i=1<;>by_cases ey:e=1<;>omega
  unfold y at cut
  linarith only[ht,cut,we,ge,cn,mid.1]
 linarith only[gg,gc,lim,so,we,wu,wp,ii,bn,bi,iv,vn,eu,en,src,rn,kn,cn,an,nn,rb]

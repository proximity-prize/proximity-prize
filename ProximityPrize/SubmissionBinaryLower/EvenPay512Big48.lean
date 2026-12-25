import ProximityPrize.SubmissionBinaryLower.EvenPay128Lower48
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 7000
namespace AstraLog6430
variable {P i b v kd r e w a G c:ℤ}
section
theorem pay128Mid48 (pp:P=128) (st:EvenReal48 P i b v kd r e w a G c):
  23733*v-51547*i+25776*b≤11231*kd+8529*r-11317*w-14183*e+1615*(a-a%2)+2909*c+13743*(if 0< G then e else 0):=by
 rcases st with ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,cases⟩,gn,zi,zneg,zv,ze,sg⟩
 have pos:0< P:=by clear * - pp;omega
 have emod:a%2≤1:=by clear * - a;omega
 have ae:0≤ a-a%2:=by clear * - an;omega
 rcases cases with hw|⟨we,wu,wp,gr⟩
 ·have jt:0≤(if 0< G then e else 0):=by clear * - en;split<;>omega
  rcases split48 pos hm with ht|ht|ht
  ·by_cases rr:3≤ r
   ·linarith only[ht,so,ii,bn,bi,iv,vn,eu,rr,ae,cn,jt]
   have r2:r≤2:=by clear * - rr;omega
   have re:(r=0∧e=0)∨(r=1∧e=1)∨(r=2∧e=0):=by clear * - rn r2 er en eu;omega
   have low:23733*v-51547*i+25776*b≤11231*kd+8529*r-11317*w-14183*e:=by
    clear * - rn re ht hw ii bn bi vn iv so
    rcases re with h|h|h<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
   linarith only[low,ae,cn,jt]
  ·linarith only[ht,pp,so,hw,ii,bn,bi,iv,vn,eu,rn,ae,cn,jt]
  linarith only[ht,pp,so,hw,ii,bn,bi,iv,vn,eu,rn,ae,cn,jt]
 have gp:0< G:=by clear * - gr pos;omega
 rw[ite_eq_left gp]
 have src:=sg gp
 rcases gr with ge|⟨gg,gc⟩
 ·subst G
  have gh:=gap47 pos hm
  let s:=2*kd-w+3*i-4*v-b
  let x:=5*r-4*P
  let y:=3*r-2*P
  have s0:0≤ s:=by unfold s;linarith only[so]
  have sx:(s-e-a-i-b)%2=0:=by unfold s;clear * - er we;omega
  have x5:(x+4*P)%5=0:=by unfold x;clear * - r;omega
  have xe:(x-e)%2=0:=by unfold x;clear * - er;omega
  have y3:(y+2*P)%3=0:=by unfold y;clear * - r;omega
  have ye:(y-e)%2=0:=by unfold y;clear * - er;omega
  have hy:a-i+4*v≤ y:=by unfold y;linarith only[we,wu]
  have hy':5*a+2*e-5*i-2≤3*y:=by unfold y;linarith only[we,wp]
  rcases gh with gap|big
  ·have upper:s+3*a-3*i+4*v+b≤ x:=by unfold x s;linarith only[gap,we]
   have cut:0≤56155*s+28461*x-186*P-40865*a-16150*(a%2)-4400*e-12710*v+347005*i-201605*b:=by
    clear * - s0 upper sx x5 xe pp ii iv vn eu en bn bi src an av
    clear_value s x
    have cs:(i=0∧v=0∧b=0∧e=0)∨(i=0∧v=0∧b=0∧e=1)∨(i=0∧v=1∧b=0∧e=1)∨(i=1∧v=0∧b=0∧e=1)∨(i=1∧v=0∧b=1∧e=1):=by
     clear * - ii iv vn eu en bn bi src
     omega
    rcases cs with h|h|h|h|h
    ·have step:3≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
    ·have step:3≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
    ·have step:1≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
    ·have step: -17≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
    ·have step: -4≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
   unfold x s at cut
   linarith only[cut,we,cn]
  ·have cut:0≤84616*y-265*P-125598*a-9690*(a%2)-2640*e-142398*v+309282*i-154656*b:=by
    clear * - y3 ye hy hy' pp ii iv vn eu en bn bi src an av
    clear_value y
    have cs:(i=0∧v=0∧b=0∧e=0)∨(i=0∧v=0∧b=0∧e=1)∨(i=0∧v=1∧b=0∧e=1)∨(i=1∧v=0∧b=0∧e=1)∨(i=1∧v=0∧b=1∧e=1):=by
     clear * - ii iv vn eu en bn bi src
     omega
    rcases cs with h|h|h|h|h
    ·have step:y=2∨y=8∨11≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     rcases step with jump|jump|jump
     ·clear * - hy hy' pp h an jump;omega
     ·clear * - hy hy' pp h an jump;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',jump]
    ·have step:5≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',step]
    ·have step:y=5∨y=11∨y=17∨21≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     rcases step with jump|jump|jump|jump
     ·have av0:=av h.2.1;clear * - hy hy' pp h an jump av0;omega
     ·have av0:=av h.2.1;clear * - hy hy' pp h an jump av0;omega
     ·have av0:=av h.2.1;clear * - hy hy' pp h an jump av0;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',jump]
    ·have step: -14≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',step]
    ·have step:y=-1∨2≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     rcases step with jump|jump
     ·clear * - hy hy' pp h an jump;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',jump]
   unfold y at cut
   linarith only[cut,we,cn,big]
 linarith only[pp,gg,gc,ii,bi,bn,vn,iv,en,eu,src,so,an,ae,emod,we,wu,wp]
end
section
theorem pay128Upper48 (pp:P=128) (st:EvenReal48 P i b v kd r e w a G c):
  4447*v-9671*i+4836*b≤2108*kd+1597*r-2122*w-2655*e+262*(a-a%2)+547*c+2655*(if 0< G then e else 0):=by
 rcases st with ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,cases⟩,gn,zi,zneg,zv,ze,sg⟩
 have pos:0< P:=by clear * - pp;omega
 have emod:a%2≤1:=by clear * - a;omega
 have ae:0≤ a-a%2:=by clear * - an;omega
 rcases cases with hw|⟨we,wu,wp,gr⟩
 ·have jt:0≤(if 0< G then e else 0):=by clear * - en;split<;>omega
  rcases split48 pos hm with ht|ht|ht
  ·by_cases rr:3≤ r
   ·linarith only[ht,so,ii,bn,bi,iv,vn,eu,rr,ae,cn,jt]
   have r2:r≤2:=by clear * - rr;omega
   have re:(r=0∧e=0)∨(r=1∧e=1)∨(r=2∧e=0):=by clear * - rn r2 er en eu;omega
   have low:4447*v-9671*i+4836*b≤2108*kd+1597*r-2122*w-2655*e:=by
    clear * - rn re ht hw ii bn bi vn iv so
    rcases re with h|h|h<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
   linarith only[low,ae,cn,jt]
  ·linarith only[ht,pp,so,hw,ii,bn,bi,iv,vn,eu,rn,ae,cn,jt]
  linarith only[ht,pp,so,hw,ii,bn,bi,iv,vn,eu,rn,ae,cn,jt]
 have gp:0< G:=by clear * - gr pos;omega
 rw[ite_eq_left gp]
 have src:=sg gp
 rcases gr with ge|⟨gg,gc⟩
 ·subst G
  have gh:=gap47 pos hm
  let s:=2*kd-w+3*i-4*v-b
  let x:=5*r-4*P
  let y:=3*r-2*P
  have s0:0≤ s:=by unfold s;linarith only[so]
  have sx:(s-e-a-i-b)%2=0:=by unfold s;clear * - er we;omega
  have x5:(x+4*P)%5=0:=by unfold x;clear * - r;omega
  have xe:(x-e)%2=0:=by unfold x;clear * - er;omega
  have y3:(y+2*P)%3=0:=by unfold y;clear * - r;omega
  have ye:(y-e)%2=0:=by unfold y;clear * - er;omega
  have hy:a-i+4*v≤ y:=by unfold y;linarith only[we,wu]
  have hy':5*a+2*e-5*i-2≤3*y:=by unfold y;linarith only[we,wp]
  rcases gh with gap|big
  ·have upper:s+3*a-3*i+4*v+b≤ x:=by unfold x s;linarith only[gap,we]
   have cut:0≤10540*s+5330*x-40*P-8060*a-2620*(a%2)-2310*v+65090*i-37820*b:=by
    clear * - s0 upper sx x5 xe pp ii iv vn eu en bn bi src an av
    clear_value s x
    have cs:(i=0∧v=0∧b=0∧e=0)∨(i=0∧v=0∧b=0∧e=1)∨(i=0∧v=1∧b=0∧e=1)∨(i=1∧v=0∧b=0∧e=1)∨(i=1∧v=0∧b=1∧e=1):=by
     clear * - ii iv vn eu en bn bi src
     omega
    rcases cs with h|h|h|h|h
    ·have step:3≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
    ·have step:3≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
    ·have step:0≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
    ·have step: -18≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
    ·have step: -5≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
   unfold x s at cut
   linarith only[cut,we,cn]
  ·have cut:0≤15870*y-48*P-23808*a-1572*(a%2)-26682*v+58026*i-29016*b:=by
    clear * - y3 ye hy hy' pp ii iv vn eu en bn bi src an av
    clear_value y
    have cs:(i=0∧v=0∧b=0∧e=0)∨(i=0∧v=0∧b=0∧e=1)∨(i=0∧v=1∧b=0∧e=1)∨(i=1∧v=0∧b=0∧e=1)∨(i=1∧v=0∧b=1∧e=1):=by
     clear * - ii iv vn eu en bn bi src
     omega
    rcases cs with h|h|h|h|h
    ·have step:y=2∨y=8∨11≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     rcases step with jump|jump|jump
     ·clear * - hy hy' pp h an jump;omega
     ·clear * - hy hy' pp h an jump;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',jump]
    ·have step:5≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',step]
    ·have step:y=5∨y=11∨y=17∨22≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     rcases step with jump|jump|jump|jump
     ·have av0:=av h.2.1;clear * - hy hy' pp h an jump av0;omega
     ·have av0:=av h.2.1;clear * - hy hy' pp h an jump av0;omega
     ·have av0:=av h.2.1;clear * - hy hy' pp h an jump av0;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',jump]
    ·have step: -16≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',step]
    ·have step:y=-1∨2≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     rcases step with jump|jump
     ·clear * - hy hy' pp h an jump;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',jump]
   unfold y at cut
   linarith only[cut,we,cn,big]
 linarith only[pp,gg,gc,ii,bi,bn,vn,iv,en,eu,src,so,an,ae,emod,we,wu,wp]
end
section
theorem pay2048Big48 (pp:2048≤ P) (st:EvenReal48 P i b v kd r e w a G c):
  590*v-1295*i+647*b≤283*kd+212*r-282*w-353*e+0*(a-a%2)+74*c+0*(if 0< G then e else 0):=by
 rcases st with ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,cases⟩,gn,zi,zneg,zv,ze,sg⟩
 have pos:0< P:=by clear * - pp;omega
 have emod:a%2≤1:=by clear * - a;omega
 have ae:0≤ a-a%2:=by clear * - an;omega
 rcases cases with hw|⟨we,wu,wp,gr⟩
 ·have jt:0≤(if 0< G then e else 0):=by clear * - en;split<;>omega
  rcases split48 pos hm with ht|ht|ht
  ·by_cases rr:3≤ r
   ·linarith only[ht,so,ii,bn,bi,iv,vn,eu,rr,ae,cn,jt]
   have r2:r≤2:=by clear * - rr;omega
   have re:(r=0∧e=0)∨(r=1∧e=1)∨(r=2∧e=0):=by clear * - rn r2 er en eu;omega
   have low:590*v-1295*i+647*b≤283*kd+212*r-282*w-353*e:=by
    clear * - rn re ht hw ii bn bi vn iv so
    rcases re with h|h|h<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
   linarith only[low,ae,cn,jt]
  ·linarith only[ht,pp,so,hw,ii,bn,bi,iv,vn,eu,rn,ae,cn,jt]
  linarith only[ht,pp,so,hw,ii,bn,bi,iv,vn,eu,rn,ae,cn,jt]
 have gp:0< G:=by clear * - gr pos;omega
 rw[ite_eq_left gp]
 have src:=sg gp
 rcases gr with ge|⟨gg,gc⟩
 ·subst G
  have gh:=gap47 pos hm
  let s:=2*kd-w+3*i-4*v-b
  let x:=5*r-4*P
  let y:=3*r-2*P
  have s0:0≤ s:=by unfold s;linarith only[so]
  have sx:(s-e-a-i-b)%2=0:=by unfold s;clear * - er we;omega
  have x5:(x+4*P)%5=0:=by unfold x;clear * - r;omega
  have xe:(x-e)%2=0:=by unfold x;clear * - er;omega
  have y3:(y+2*P)%3=0:=by unfold y;clear * - r;omega
  have ye:(y-e)%2=0:=by unfold y;clear * - er;omega
  have hy:a-i+4*v≤ y:=by unfold y;linarith only[we,wu]
  have hy':5*a+2*e-5*i-2≤3*y:=by unfold y;linarith only[we,wp]
  rcases gh with gap|big
  ·have upper:s+3*a-3*i+4*v+b≤ x:=by unfold x s;linarith only[gap,we]
   have cut:0≤1415*s+705*x+10*P-1405*a-3530*e-240*v+8705*i-5055*b:=by
    clear * - s0 upper sx x5 xe pp ii iv vn eu en bn bi src an av
    clear_value s x
    by_cases vv:v=1
    ·have:=av vv
     omega
    by_cases iz:i=1
    ·by_cases bb:b=1<;>omega
    by_cases ee:e=1<;>omega
   unfold x s at cut
   linarith only[cut,we,cn]
  ·have cut:0≤2120*y+7*P-3390*a-2118*e-3540*v+7770*i-3882*b:=by
    clear * - y3 ye hy hy' pp ii iv vn eu en bn bi src an av
    clear_value y
    by_cases vv:v=1
    ·have:=av vv
     omega
    by_cases iz:i=1
    ·by_cases bb:b=1<;>omega
    by_cases ee:e=1<;>omega
   unfold y at cut
   linarith only[cut,we,cn,big]
 linarith only[pp,gg,gc,ii,bi,bn,vn,iv,en,eu,src,so,an,ae,emod,we,wu,wp]
end
section
theorem pay256Five48 (pp:P=256) (st:EvenReal48 P i b v kd r e w a G c):
  2075*v-4514*i+2256*b≤983*kd+747*r-987*w-1247*e+121*(a-a%2)+252*c+0*(if 0< G then e else 0):=by
 rcases st with ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,cases⟩,gn,zi,zneg,zv,ze,sg⟩
 have pos:0< P:=by clear * - pp;omega
 have emod:a%2≤1:=by clear * - a;omega
 have ae:0≤ a-a%2:=by clear * - an;omega
 rcases cases with hw|⟨we,wu,wp,gr⟩
 ·have jt:0≤(if 0< G then e else 0):=by clear * - en;split<;>omega
  rcases split48 pos hm with ht|ht|ht
  ·by_cases rr:3≤ r
   ·linarith only[ht,so,ii,bn,bi,iv,vn,eu,rr,ae,cn,jt]
   have r2:r≤2:=by clear * - rr;omega
   have re:(r=0∧e=0)∨(r=1∧e=1)∨(r=2∧e=0):=by clear * - rn r2 er en eu;omega
   have low:2075*v-4514*i+2256*b≤983*kd+747*r-987*w-1247*e:=by
    clear * - rn re ht hw ii bn bi vn iv so
    rcases re with h|h|h<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
   linarith only[low,ae,cn,jt]
  ·linarith only[ht,pp,so,hw,ii,bn,bi,iv,vn,eu,rn,ae,cn,jt]
  linarith only[ht,pp,so,hw,ii,bn,bi,iv,vn,eu,rn,ae,cn,jt]
 have gp:0< G:=by clear * - gr pos;omega
 rw[ite_eq_left gp]
 have src:=sg gp
 rcases gr with ge|⟨gg,gc⟩
 ·subst G
  have gh:=gap47 pos hm
  let s:=2*kd-w+3*i-4*v-b
  let x:=5*r-4*P
  let y:=3*r-2*P
  have s0:0≤ s:=by unfold s;linarith only[so]
  have sx:(s-e-a-i-b)%2=0:=by unfold s;clear * - er we;omega
  have x5:(x+4*P)%5=0:=by unfold x;clear * - r;omega
  have xe:(x-e)%2=0:=by unfold x;clear * - er;omega
  have y3:(y+2*P)%3=0:=by unfold y;clear * - r;omega
  have ye:(y-e)%2=0:=by unfold y;clear * - er;omega
  have hy:a-i+4*v≤ y:=by unfold y;linarith only[we,wu]
  have hy':5*a+2*e-5*i-2≤3*y:=by unfold y;linarith only[we,wp]
  rcases gh with gap|big
  ·have upper:s+3*a-3*i+4*v+b≤ x:=by unfold x s;linarith only[gap,we]
   have cut:0≤4915*s+2485*x+30*P-3745*a-1210*(a%2)-12470*e-1090*v+30395*i-17645*b:=by
    clear * - s0 upper sx x5 xe pp ii iv vn eu en bn bi src an av
    clear_value s x
    have cs:(i=0∧v=0∧b=0∧e=0)∨(i=0∧v=0∧b=0∧e=1)∨(i=0∧v=1∧b=0∧e=1)∨(i=1∧v=0∧b=0∧e=1)∨(i=1∧v=0∧b=1∧e=1):=by
     clear * - ii iv vn eu en bn bi src
     omega
    rcases cs with h|h|h|h|h
    ·have step: -5≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
    ·have step:x=1∨5≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     rcases step with jump|jump
     ·clear * - s0 upper pp h an jump sx;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,jump]
    ·have step:2≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
    ·have step: -16≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
    ·have step: -3≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
   unfold x s at cut
   linarith only[cut,we,cn]
  ·have cut:0≤7400*y+7*P-11094*a-726*(a%2)-7482*e-12450*v+27084*i-13536*b:=by
    clear * - y3 ye hy hy' pp ii iv vn eu en bn bi src an av
    clear_value y
    have cs:(i=0∧v=0∧b=0∧e=0)∨(i=0∧v=0∧b=0∧e=1)∨(i=0∧v=1∧b=0∧e=1)∨(i=1∧v=0∧b=0∧e=1)∨(i=1∧v=0∧b=1∧e=1):=by
     clear * - ii iv vn eu en bn bi src
     omega
    rcases cs with h|h|h|h|h
    ·have step:y=4∨5≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     rcases step with jump|jump
     ·clear * - hy hy' pp h an jump;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',jump]
    ·have step:y=1∨y=7∨9≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     rcases step with jump|jump|jump
     ·clear * - hy hy' pp h an jump;omega
     ·clear * - hy hy' pp h an jump;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',jump]
    ·have step:y=7∨y=13∨y=19∨y=25∨26≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     rcases step with jump|jump|jump|jump|jump
     ·have av0:=av h.2.1;clear * - hy hy' pp h an jump av0;omega
     ·have av0:=av h.2.1;clear * - hy hy' pp h an jump av0;omega
     ·have av0:=av h.2.1;clear * - hy hy' pp h an jump av0;omega
     ·have av0:=av h.2.1;clear * - hy hy' pp h an jump av0;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',jump]
    ·have step: -12≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',step]
    ·have step:y=1∨6≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     rcases step with jump|jump
     ·clear * - hy hy' pp h an jump;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',jump]
   unfold y at cut
   linarith only[cut,we,cn,big]
 linarith only[pp,gg,gc,ii,bi,bn,vn,iv,en,eu,src,so,an,ae,emod,we,wu,wp]
end
section
theorem pay256One48 (pp:P=256) (st:EvenReal48 P i b v kd r e w a G c):
  593*v-1289*i+644*b≤281*kd+213*r-283*w-353*e+40*(a-a%2)+75*c+364*(if 0< G then e else 0):=by
 rcases st with ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,cases⟩,gn,zi,zneg,zv,ze,sg⟩
 have pos:0< P:=by clear * - pp;omega
 have emod:a%2≤1:=by clear * - a;omega
 have ae:0≤ a-a%2:=by clear * - an;omega
 rcases cases with hw|⟨we,wu,wp,gr⟩
 ·have jt:0≤(if 0< G then e else 0):=by clear * - en;split<;>omega
  rcases split48 pos hm with ht|ht|ht
  ·by_cases rr:3≤ r
   ·linarith only[ht,so,ii,bn,bi,iv,vn,eu,rr,ae,cn,jt]
   have r2:r≤2:=by clear * - rr;omega
   have re:(r=0∧e=0)∨(r=1∧e=1)∨(r=2∧e=0):=by clear * - rn r2 er en eu;omega
   have low:593*v-1289*i+644*b≤281*kd+213*r-283*w-353*e:=by
    clear * - rn re ht hw ii bn bi vn iv so
    rcases re with h|h|h<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
   linarith only[low,ae,cn,jt]
  ·linarith only[ht,pp,so,hw,ii,bn,bi,iv,vn,eu,rn,ae,cn,jt]
  linarith only[ht,pp,so,hw,ii,bn,bi,iv,vn,eu,rn,ae,cn,jt]
 have gp:0< G:=by clear * - gr pos;omega
 rw[ite_eq_left gp]
 have src:=sg gp
 rcases gr with ge|⟨gg,gc⟩
 ·subst G
  have gh:=gap47 pos hm
  let s:=2*kd-w+3*i-4*v-b
  let x:=5*r-4*P
  let y:=3*r-2*P
  have s0:0≤ s:=by unfold s;linarith only[so]
  have sx:(s-e-a-i-b)%2=0:=by unfold s;clear * - er we;omega
  have x5:(x+4*P)%5=0:=by unfold x;clear * - r;omega
  have xe:(x-e)%2=0:=by unfold x;clear * - er;omega
  have y3:(y+2*P)%3=0:=by unfold y;clear * - r;omega
  have ye:(y-e)%2=0:=by unfold y;clear * - er;omega
  have hy:a-i+4*v≤ y:=by unfold y;linarith only[we,wu]
  have hy':5*a+2*e-5*i-2≤3*y:=by unfold y;linarith only[we,wp]
  rcases gh with gap|big
  ·have upper:s+3*a-3*i+4*v+b≤ x:=by unfold x s;linarith only[gap,we]
   have cut:0≤1405*s+711*x-6*P-1025*a-400*(a%2)+110*e-310*v+8675*i-5035*b:=by
    clear * - s0 upper sx x5 xe pp ii iv vn eu en bn bi src an av
    clear_value s x
    have cs:(i=0∧v=0∧b=0∧e=0)∨(i=0∧v=0∧b=0∧e=1)∨(i=0∧v=1∧b=0∧e=1)∨(i=1∧v=0∧b=0∧e=1)∨(i=1∧v=0∧b=1∧e=1):=by
     clear * - ii iv vn eu en bn bi src
     omega
    rcases cs with h|h|h|h|h
    ·have step:6≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
    ·have step:x=1∨5≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     rcases step with jump|jump
     ·clear * - s0 upper pp h an jump sx;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,jump]
    ·have step:3≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
    ·have step: -15≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
    ·have step: -3≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
   unfold x s at cut
   linarith only[cut,we,cn]
  ·have cut:0≤2116*y-7*P-3144*a-240*(a%2)+66*e-3558*v+7734*i-3864*b:=by
    clear * - y3 ye hy hy' pp ii iv vn eu en bn bi src an av
    clear_value y
    have cs:(i=0∧v=0∧b=0∧e=0)∨(i=0∧v=0∧b=0∧e=1)∨(i=0∧v=1∧b=0∧e=1)∨(i=1∧v=0∧b=0∧e=1)∨(i=1∧v=0∧b=1∧e=1):=by
     clear * - ii iv vn eu en bn bi src
     omega
    rcases cs with h|h|h|h|h
    ·have step:y=4∨y=10∨15≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     rcases step with jump|jump|jump
     ·clear * - hy hy' pp h an jump;omega
     ·clear * - hy hy' pp h an jump;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',jump]
    ·have step:y=1∨y=7∨9≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     rcases step with jump|jump|jump
     ·clear * - hy hy' pp h an jump;omega
     ·clear * - hy hy' pp h an jump;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',jump]
    ·have step:y=7∨y=13∨y=19∨25≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     rcases step with jump|jump|jump|jump
     ·have av0:=av h.2.1;clear * - hy hy' pp h an jump av0;omega
     ·have av0:=av h.2.1;clear * - hy hy' pp h an jump av0;omega
     ·have av0:=av h.2.1;clear * - hy hy' pp h an jump av0;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',jump]
    ·have step: -11≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',step]
    ·have step:y=1∨6≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     rcases step with jump|jump
     ·clear * - hy hy' pp h an jump;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',jump]
   unfold y at cut
   linarith only[cut,we,cn,big]
 linarith only[pp,gg,gc,ii,bi,bn,vn,iv,en,eu,src,so,an,ae,emod,we,wu,wp]
end
section
theorem pay512Big48 (pp:P=512) (st:EvenReal48 P i b v kd r e w a G c):
  890*v-1933*i+967*b≤425*kd+316*r-423*w-527*e+61*(a-a%2)+109*c+0*(if 0< G then e else 0):=by
 rcases st with ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,cases⟩,gn,zi,zneg,zv,ze,sg⟩
 have pos:0< P:=by clear * - pp;omega
 have emod:a%2≤1:=by clear * - a;omega
 have ae:0≤ a-a%2:=by clear * - an;omega
 rcases cases with hw|⟨we,wu,wp,gr⟩
 ·have jt:0≤(if 0< G then e else 0):=by clear * - en;split<;>omega
  rcases split48 pos hm with ht|ht|ht
  ·by_cases rr:3≤ r
   ·linarith only[ht,so,ii,bn,bi,iv,vn,eu,rr,ae,cn,jt]
   have r2:r≤2:=by clear * - rr;omega
   have re:(r=0∧e=0)∨(r=1∧e=1)∨(r=2∧e=0):=by clear * - rn r2 er en eu;omega
   have low:890*v-1933*i+967*b≤425*kd+316*r-423*w-527*e:=by
    clear * - rn re ht hw ii bn bi vn iv so
    rcases re with h|h|h<;>by_cases vv:v=1<;>by_cases iz:i=1<;>omega
   linarith only[low,ae,cn,jt]
  ·linarith only[ht,pp,so,hw,ii,bn,bi,iv,vn,eu,rn,ae,cn,jt]
  linarith only[ht,pp,so,hw,ii,bn,bi,iv,vn,eu,rn,ae,cn,jt]
 have gp:0< G:=by clear * - gr pos;omega
 rw[ite_eq_left gp]
 have src:=sg gp
 rcases gr with ge|⟨gg,gc⟩
 ·subst G
  have gh:=gap47 pos hm
  let s:=2*kd-w+3*i-4*v-b
  let x:=5*r-4*P
  let y:=3*r-2*P
  have s0:0≤ s:=by unfold s;linarith only[so]
  have sx:(s-e-a-i-b)%2=0:=by unfold s;clear * - er we;omega
  have x5:(x+4*P)%5=0:=by unfold x;clear * - r;omega
  have xe:(x-e)%2=0:=by unfold x;clear * - er;omega
  have y3:(y+2*P)%3=0:=by unfold y;clear * - r;omega
  have ye:(y-e)%2=0:=by unfold y;clear * - er;omega
  have hy:a-i+4*v≤ y:=by unfold y;linarith only[we,wu]
  have hy':5*a+2*e-5*i-2≤3*y:=by unfold y;linarith only[we,wp]
  rcases gh with gap|big
  ·have upper:s+3*a-3*i+4*v+b≤ x:=by unfold x s;linarith only[gap,we]
   have cut:0≤2125*s+1053*x+2*P-1495*a-610*(a%2)-5270*e-400*v+12955*i-7545*b:=by
    clear * - s0 upper sx x5 xe pp ii iv vn eu en bn bi src an av
    clear_value s x
    have cs:(i=0∧v=0∧b=0∧e=0)∨(i=0∧v=0∧b=0∧e=1)∨(i=0∧v=1∧b=0∧e=1)∨(i=1∧v=0∧b=0∧e=1)∨(i=1∧v=0∧b=1∧e=1):=by
     clear * - ii iv vn eu en bn bi src
     omega
    rcases cs with h|h|h|h|h
    ·have step:0≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
    ·have step:x=7∨9≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     rcases step with jump|jump
     ·clear * - s0 upper pp h an jump sx;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,jump]
    ·have step:6≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
    ·have step: -11≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
    ·have step:1≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
   unfold x s at cut
   linarith only[cut,we,cn]
  ·have cut:0≤3178*y+5*P-4722*a-366*(a%2)-3162*e-5340*v+11598*i-5802*b:=by
    clear * - y3 ye hy hy' pp ii iv vn eu en bn bi src an av
    clear_value y
    have cs:(i=0∧v=0∧b=0∧e=0)∨(i=0∧v=0∧b=0∧e=1)∨(i=0∧v=1∧b=0∧e=1)∨(i=1∧v=0∧b=0∧e=1)∨(i=1∧v=0∧b=1∧e=1):=by
     clear * - ii iv vn eu en bn bi src
     omega
    rcases cs with h|h|h|h|h
    ·have step:0≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',step]
    ·have step:3≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',step]
    ·have step:y=5∨y=11∨y=17∨19≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     rcases step with jump|jump|jump|jump
     ·have av0:=av h.2.1;clear * - hy hy' pp h an jump av0;omega
     ·have av0:=av h.2.1;clear * - hy hy' pp h an jump av0;omega
     ·have av0:=av h.2.1;clear * - hy hy' pp h an jump av0;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',jump]
    ·have step: -17≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',step]
    ·have step:y=-1∨0≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     rcases step with jump|jump
     ·clear * - hy hy' pp h an jump;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',jump]
   unfold y at cut
   linarith only[cut,we,cn,big]
 linarith only[pp,gg,gc,ii,bi,bn,vn,iv,en,eu,src,so,an,ae,emod,we,wu,wp]

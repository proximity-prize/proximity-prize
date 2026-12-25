import ProximityPrize.SubmissionBinaryLower.Fits60
set_option linter.all false
set_option Elab.async false
section
set_option maxHeartbeats 3600000
set_option maxRecDepth 6300
namespace AstraLog6430
structure EvenSite47 (P i b v kd r e w a G c:ℤ):Prop extends Site i b v kd r e w where
 an:0≤a
 av:v=1→a=1
 cn:0≤c
 gap:P∣2*(kd-r+w)
 gdiv:P∣G
 cases:w≤ r+i∨(w=2*G+a-r∧w≤2*r+i-4*v∧5*w≤4*G+4*r-2*e+5*i+2 ∧
  (G=P∨(2*P≤ G∧2*G≤3*c)))
end AstraLog6430
end
section
set_option maxHeartbeats 650000
namespace AstraLog6430
variable {P i b v kd r e w a G c:ℤ}
theorem gap47 (hp:0< P) (h:P∣2*(kd-r+w)):kd-r+w≤ P∨3*P≤2*(kd-r+w):=by
 obtain ⟨m,hm⟩:=h
 rcases (show m≤2∨3≤ m by omega) with u|u
 ·left;linarith only[hm,mul_le_mul_of_nonneg_left u hp.le]
 right;linarith only[hm,mul_le_mul_of_nonneg_left u hp.le]
end AstraLog6430
end
section
set_option maxHeartbeats 4500000
namespace AstraLog6430
structure EvenReal48 (P i b v kd r e w a G c:ℤ):Prop
  extends EvenSite47 P i b v kd r e w a G c where
 gnon:0≤ G
 zsrc:G=0→i=1→e=0
 zneg:G=0→w<0 → -w≤ kd
 zhv:G=0→v=1→e=0∧2≤ r∧w≤0∧(w<0→1-w≤ kd)
 zgap:G=0→e=1→w≤ r
 gsrc:0< G→i+v≤ e
variable {P i b v kd r e w a G c:ℤ}
theorem split48 (hp:0< P) (h:P∣2*(kd-r+w)):
  kd-r+w=0∨P≤2*(kd-r+w)∨2*(kd-r+w)≤-P:=by
 obtain ⟨m,hm⟩:=h
 rcases (show m=0∨1≤ m∨m≤ -1 by omega) with hz|hh|hl
 ·left;rw[hz,mul_zero] at hm;omega
 ·right;left;linarith only[hm,mul_le_mul_of_nonneg_left hh hp.le]
 right;right;linarith only[hm,mul_le_mul_of_nonneg_left hl hp.le]
theorem splitU48 (hp:0< P) (h:P∣2*(kd-r+w)):
  2*(kd-r+w)≤ P∨kd-r+w=P∨3*P≤2*(kd-r+w):=by
 obtain ⟨m,hm⟩:=h
 rcases (show m≤1∨m=2∨3≤ m by omega) with hl|hz|hh
 ·left;linarith only[hm,mul_le_mul_of_nonneg_left hl hp.le]
 ·right;left;rw[hz] at hm;omega
 right;right;linarith only[hm,mul_le_mul_of_nonneg_left hh hp.le]
end AstraLog6430
end
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 6300
namespace AstraLog6430
variable {P i b v kd r e w a G c:ℤ}
theorem evenCommon49 (hP:32≤ P) (mP:P%3≠0) (st:EvenReal48 P i b v kd r e w a G c):
  (12*v-10*i+2*b≤4*kd+3*r-4*w-e+c) ∧
  (9*v-8*i+6*b≤4*kd+3*r-4*w+c+5*(if 0< G then e else 0)):=by
 rcases st with ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,cases⟩,gn,zi,zneg,zv,ze,sg⟩
 have pos:0< P:=by omega
 rcases cases with hw|⟨we,wu,wp,gr⟩
 ·have jt:0≤(if 0< G then e else 0):=by split<;>omega
  rcases split48 pos hm with ht|ht|ht
  ·clear * - ii bi bn vn iv en eu er rn kn so hw jt cn ht
   by_cases vv:v=1
   ·by_cases rr:3≤ r
    ·omega
    interval_cases r<;>omega
   by_cases iz:i=1
   ·by_cases bb:b=1<;>omega
   omega
  ·constructor<;>linarith only[ht,hP,so,hw,ii,bn,bi,iv,vn,eu,rn,cn,jt]
  constructor<;>linarith only[ht,hP,so,hw,ii,bn,bi,iv,vn,eu,rn,cn,jt]
 have gp:0< G:=by omega
 rw[ite_eq_left gp]
 have src:=sg gp
 let y:=3*r-2*G
 have hy:a-i+4*v≤ y:=by unfold y;linarith only[we,wu]
 have hz:5*a+2*e-5*i-2≤3*y:=by unfold y;linarith only[we,wp]
 have py:(y-e)%2=0:=by unfold y;clear * - er;omega
 rcases gr with ge|⟨gg,gc⟩
 ·rcases gap47 pos hm with lo|hi
  ·have r1:4*v+b+3*a-3*i≤5*r-4*G:=by linarith only[we,so,lo,ge]
   have r2:e≤5*r-4*G+3*i-4*v-b-2*a+i:=by
    clear * - r1 er ii bi bn iv vn an en eu
    by_cases iz:i=1
    ·omega
    omega
   constructor<;>linarith only[r1,r2,we,so,vn,cn,bn,bi,ii,src,en,an]
  have my:y%3≠0:=by unfold y;clear * - mP ge;omega
  have low:12*v-10*i+2*b≤5*y-8*a-e∧9*v-8*i+6*b≤5*y-8*a+5*e:=by
   clear * - hy hz py an av ii bi bn vn iv en eu my src
   clear_value y
   by_cases vv:v=1
   ·have:=av vv;omega
   by_cases ie:i=1
   ·by_cases bb:b=1<;>omega
   by_cases aa:a≤10
   ·interval_cases a<;>by_cases ey:e=1<;>omega
   omega
  unfold y at low
  constructor<;>linarith only[low.1,low.2,hi,ge,we,cn]
 have low:12*v-10*i+2*b≤(5*y-6*a-18*i+24*v+6*b-3*e)/3 ∧
    9*v-8*i+6*b≤(5*y-6*a-18*i+24*v+6*b+15*e)/3:=by
  clear * - hy hz py an av ii bi bn vn iv en eu src
  clear_value y
  by_cases vv:v=1
  ·have:=av vv;omega
  by_cases ie:i=1
  ·by_cases bb:b=1<;>omega
  by_cases aa:a=0<;>by_cases ey:e=1<;>omega
 have h1:3*(12*v-10*i+2*b)≤5*y-6*a-18*i+24*v+6*b-3*e:=by clear * - low;omega
 have h2:3*(9*v-8*i+6*b)≤5*y-6*a-18*i+24*v+6*b+15*e:=by clear * - low;omega
 unfold y at h1 h2
 constructor<;>linarith only[h1,h2,we,so,gc]
end AstraLog6430
end
set_option maxHeartbeats 5500000
namespace AstraLog6430
variable {P i b v kd r e w a G c:ℤ}
theorem evenSmall16 (p:P=16) (s:EvenSite47 P i b v kd r e w a G c):
  47*v-44*i-6*b≤21*kd+18*r-23*w-7*e+2*(a-a%2)+7*c:=by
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
 have pos:0≤61*y-63*a-12*(a%2)-42*e+75*i+99*b-30*v+63*d:=by
  clear * - hy hy' py dn side ii bi bn eu en an av v iv vn
  clear_value y d
  by_cases vv:v=1
  ·have:=av vv;omega
  by_cases small:a≤3
  ·interval_cases a<;>by_cases iz:i=1<;>interval_cases e<;>omega
  omega
 unfold y d at pos
 linarith only[so,we,pos,gc]
theorem evenSmall32 (p:P=32) (s:EvenSite47 P i b v kd r e w a G c):
  21210*v-46067*i+23035*b≤10655*kd+7005*r-10000*w-11670*e+1443*(a-a%2)+2523*c:=by
 subst P
 rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
 ·have am:0≤ a-a%2:=by omega
  by_cases rr:6≤r
  ·linarith only[ii,bi,bn,vn,iv,eu,so,cn,hw,am,rr]
  have q:kd-r+w≤-16∨kd-r+w=0∨16≤kd-r+w:=by omega
  clear hg hm
  interval_cases r<;>rcases q with q|q|q<;>by_cases iz:i=1 <;>
   first | omega | (by_cases vv:v=1<;>by_cases wz:w≤0<;>omega)
 clear hg
 rcases gr with ge|⟨gg,gc⟩
 ·have gap:kd-r+w≤16∨kd-r+w=32∨48≤kd-r+w:=by omega
  clear hm
  subst G
  rcases gap with lt|eq|gt <;>
   by_cases vv:v=1<;>by_cases iz:i=1<;>by_cases bo:b=1<;>grind
 have pos:0≤23355*(3*r-2*G)+180507*i-106245*b+600*v-19377*a-8658*(a%2)-70020*e+46848:=by
  have hy:3*(3*r-2*G)≥5*a+2*e-5*i-2:=by linarith only[we,wp]
  have hy':3*r-2*G≥ a-i+4*v:=by linarith only[we,wu,vn]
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
  ·interval_cases a<;>by_cases iz:i=1<;>by_cases bo:b=1<;>interval_cases e<;>omega
  omega
 linarith only[so,we,pos,gc,gg]
theorem evenSmall64 (p:P=64) (s:EvenSite47 P i b v kd r e w a G c):
  21048*v-45716*i+22860*b≤9924*kd+7600*r-10000*w-12696*e+1432*(a-a%2)+2576*c:=by
 subst P
 rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
 ·have am:0≤ a-a%2:=by omega
  by_cases rr:6≤r
  ·linarith only[ii,bi,bn,vn,iv,eu,so,cn,hw,am,rr]
  have q:kd-r+w≤-32∨kd-r+w=0∨32≤kd-r+w:=by omega
  clear hg hm
  interval_cases r<;>rcases q with q|q|q<;>by_cases iz:i=1 <;>
   first | omega | (by_cases vv:v=1<;>by_cases wz:w≤0<;>omega)
 clear hg
 rcases gr with ge|⟨gg,gc⟩
 ·have gap:kd-r+w≤32∨kd-r+w=64∨96≤kd-r+w:=by omega
  clear hm
  subst G
  rcases gap with lt|eq|gt <;>
   by_cases vv:v=1<;>by_cases iz:i=1<;>by_cases bo:b=1<;>grind
 have pos:0≤25276*(3*r-2*G)+184980*i-107388*b-7200*v-21636*a-8592*(a%2)-76176*e+51200:=by
  have hy:3*(3*r-2*G)≥5*a+2*e-5*i-2:=by linarith only[we,wp]
  have hy':3*r-2*G≥ a-i+4*v:=by linarith only[we,wu,vn]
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
  ·interval_cases a<;>by_cases iz:i=1<;>by_cases bo:b=1<;>interval_cases e<;>omega
  omega
 linarith only[so,we,pos,gc,gg]
end AstraLog6430
section
set_option maxRecDepth 7000
namespace AstraLog6430
variable {P i b v kd r e w a G c:ℤ}
section
theorem pay1024Big48 (pp:P=1024) (st:EvenReal48 P i b v kd r e w a G c):
  593*v-1289*i+645*b≤282*kd+212*r-282*w-353*e+35*(a-a%2)+74*c+0*(if 0< G then e else 0):=by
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
   have low:593*v-1289*i+645*b≤282*kd+212*r-282*w-353*e:=by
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
   have cut:0≤1410*s+706*x+4*P-1060*a-350*(a%2)-3530*e-290*v+8660*i-5040*b:=by
    clear * - s0 upper sx x5 xe pp ii iv vn eu en bn bi src an av
    clear_value s x
    have cs:(i=0∧v=0∧b=0∧e=0)∨(i=0∧v=0∧b=0∧e=1)∨(i=0∧v=1∧b=0∧e=1)∨(i=1∧v=0∧b=0∧e=1)∨(i=1∧v=0∧b=1∧e=1):=by
     clear * - ii iv vn eu en bn bi src
     omega
    rcases cs with h|h|h|h|h
    ·have step: -10≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
    ·have step:0≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
    ·have step: -3≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
    ·have step: -22≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
    ·have step: -8≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
   unfold x s at cut
   linarith only[cut,we,cn]
  ·have cut:0≤2116*y+2*P-3174*a-210*(a%2)-2118*e-3558*v+7734*i-3870*b:=by
    clear * - y3 ye hy hy' pp ii iv vn eu en bn bi src an av
    clear_value y
    have cs:(i=0∧v=0∧b=0∧e=0)∨(i=0∧v=0∧b=0∧e=1)∨(i=0∧v=1∧b=0∧e=1)∨(i=1∧v=0∧b=0∧e=1)∨(i=1∧v=0∧b=1∧e=1):=by
     clear * - ii iv vn eu en bn bi src
     omega
    rcases cs with h|h|h|h|h
    ·have step: -2≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',step]
    ·have step:y=1∨2≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     rcases step with jump|jump
     ·clear * - hy hy' pp h an jump;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',jump]
    ·have step:y=7∨y=13∨19≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     rcases step with jump|jump|jump
     ·have av0:=av h.2.1;clear * - hy hy' pp h an jump av0;omega
     ·have av0:=av h.2.1;clear * - hy hy' pp h an jump av0;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',jump]
    ·have step: -20≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',step]
    ·have step: -1≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',step]
   unfold y at cut
   linarith only[cut,we,cn,big]
 linarith only[pp,gg,gc,ii,bi,bn,vn,iv,en,eu,src,so,an,ae,emod,we,wu,wp]
end
section
theorem pay1024One48 (pp:P=1024) (st:EvenReal48 P i b v kd r e w a G c):
  1186*v-2579*i+1289*b≤564*kd+424*r-565*w-705*e+71*(a-a%2)+145*c+705*(if 0< G then e else 0):=by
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
   have low:1186*v-2579*i+1289*b≤564*kd+424*r-565*w-705*e:=by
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
   have cut:0≤2820*s+1414*x-4*P-2120*a-710*(a%2)-580*v+17330*i-10070*b:=by
    clear * - s0 upper sx x5 xe pp ii iv vn eu en bn bi src an av
    clear_value s x
    have cs:(i=0∧v=0∧b=0∧e=0)∨(i=0∧v=0∧b=0∧e=1)∨(i=0∧v=1∧b=0∧e=1)∨(i=1∧v=0∧b=0∧e=1)∨(i=1∧v=0∧b=1∧e=1):=by
     clear * - ii iv vn eu en bn bi src
     omega
    rcases cs with h|h|h|h|h
    ·have step:x=4∨7≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     rcases step with jump|jump
     ·clear * - s0 upper pp h an jump sx;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,jump]
    ·have step:7≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
    ·have step:4≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
    ·have step: -14≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
    ·have step: -1≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
   unfold x s at cut
   linarith only[cut,we,cn]
  ·have cut:0≤4234*y-4*P-6348*a-426*(a%2)-7116*v+15474*i-7734*b:=by
    clear * - y3 ye hy hy' pp ii iv vn eu en bn bi src an av
    clear_value y
    have cs:(i=0∧v=0∧b=0∧e=0)∨(i=0∧v=0∧b=0∧e=1)∨(i=0∧v=1∧b=0∧e=1)∨(i=1∧v=0∧b=0∧e=1)∨(i=1∧v=0∧b=1∧e=1):=by
     clear * - ii iv vn eu en bn bi src
     omega
    rcases cs with h|h|h|h|h
    ·have step:y=4∨y=10∨y=16∨17≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     rcases step with jump|jump|jump|jump
     ·clear * - hy hy' pp h an jump;omega
     ·clear * - hy hy' pp h an jump;omega
     ·clear * - hy hy' pp h an jump;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',jump]
    ·have step:y=1∨y=7∨11≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     rcases step with jump|jump|jump
     ·clear * - hy hy' pp h an jump;omega
     ·clear * - hy hy' pp h an jump;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',jump]
    ·have step:y=7∨y=13∨y=19∨y=25∨28≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     rcases step with jump|jump|jump|jump|jump
     ·have av0:=av h.2.1;clear * - hy hy' pp h an jump av0;omega
     ·have av0:=av h.2.1;clear * - hy hy' pp h an jump av0;omega
     ·have av0:=av h.2.1;clear * - hy hy' pp h an jump av0;omega
     ·have av0:=av h.2.1;clear * - hy hy' pp h an jump av0;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',jump]
    ·have step: -10≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',step]
    ·have step:y=1∨y=7∨8≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     rcases step with jump|jump|jump
     ·clear * - hy hy' pp h an jump;omega
     ·clear * - hy hy' pp h an jump;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',jump]
   unfold y at cut
   linarith only[cut,we,cn,big]
 linarith only[pp,gg,gc,ii,bi,bn,vn,iv,en,eu,src,so,an,ae,emod,we,wu,wp]
end
section
theorem pay128Big48 (pp:P=128) (st:EvenReal48 P i b v kd r e w a G c):
  890*v-1933*i+967*b≤420*kd+321*r-421*w-541*e+61*(a-a%2)+108*c+0*(if 0< G then e else 0):=by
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
   have low:890*v-1933*i+967*b≤420*kd+321*r-421*w-541*e:=by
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
   have cut:0≤2100*s+1064*x+36*P-1500*a-610*(a%2)-5410*e-500*v+13030*i-7570*b:=by
    clear * - s0 upper sx x5 xe pp ii iv vn eu en bn bi src an av
    clear_value s x
    have cs:(i=0∧v=0∧b=0∧e=0)∨(i=0∧v=0∧b=0∧e=1)∨(i=0∧v=1∧b=0∧e=1)∨(i=1∧v=0∧b=0∧e=1)∨(i=1∧v=0∧b=1∧e=1):=by
     clear * - ii iv vn eu en bn bi src
     omega
    rcases cs with h|h|h|h|h
    ·have step: -7≤ x:=by clear * - s0 upper x5 xe pp h an;omega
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
    ·have step: -17≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
    ·have step: -5≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,step]
   unfold x s at cut
   linarith only[cut,we,cn]
  ·have cut:0≤3164*y+16*P-4680*a-366*(a%2)-3246*e-5340*v+11598*i-5802*b:=by
    clear * - y3 ye hy hy' pp ii iv vn eu en bn bi src an av
    clear_value y
    have cs:(i=0∧v=0∧b=0∧e=0)∨(i=0∧v=0∧b=0∧e=1)∨(i=0∧v=1∧b=0∧e=1)∨(i=1∧v=0∧b=0∧e=1)∨(i=1∧v=0∧b=1∧e=1):=by
     clear * - ii iv vn eu en bn bi src
     omega
    rcases cs with h|h|h|h|h
    ·have step:1≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',step]
    ·have step:5≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',step]
    ·have step:y=5∨y=11∨y=17∨20≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     rcases step with jump|jump|jump|jump
     ·have av0:=av h.2.1;clear * - hy hy' pp h an jump av0;omega
     ·have av0:=av h.2.1;clear * - hy hy' pp h an jump av0;omega
     ·have av0:=av h.2.1;clear * - hy hy' pp h an jump av0;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',jump]
    ·have step: -15≤ y:=by clear * - y3 ye hy hy' pp h an;omega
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
theorem pay128Lower48 (pp:P=128) (st:EvenReal48 P i b v kd r e w a G c):
  8900*v-19330*i+9666*b≤4407*kd+3003*r-4267*w-3375*e+605*(a-a%2)+1130*c+11889*(if 0< G then e else 0):=by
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
   have low:8900*v-19330*i+9666*b≤4407*kd+3003*r-4267*w-3375*e:=by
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
  have gap0:=splitU48 pos hm
  have gh:(2*(kd-r+w)≤ P∨kd-r+w=P)∨3*P≤2*(kd-r+w):=by clear * - gap0;tauto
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
  ·rcases gap with lt|eq
   ·linarith only[so,we,lt,an,emod,cn,ii,iv,vn,bn,bi,eu,en,pp,src]
   have upper:x=s+3*a-3*i+4*v+b:=by unfold x s;linarith only[eq,we]
   have cut:0≤22035*s+10133*x-738*P-14585*a-6050*(a%2)+85140*e-860*v+127195*i-74625*b:=by
    clear * - s0 upper sx x5 xe pp ii iv vn eu en bn bi src an av
    clear_value s x
    have cs:(i=0∧v=0∧b=0∧e=0)∨(i=0∧v=0∧b=0∧e=1)∨(i=0∧v=1∧b=0∧e=1)∨(i=1∧v=0∧b=0∧e=1)∨(i=1∧v=0∧b=1∧e=1):=by
     clear * - ii iv vn eu en bn bi src
     omega
    rcases cs with h|h|h|h|h
    ·have step:x=8∨x=18∨20≤ x:=by clear * - s0 upper x5 xe pp h an;omega
     rcases step with jump|jump|jump
     ·clear * - s0 upper pp h an jump sx;omega
     ·clear * - s0 upper pp h an jump sx;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,s0,upper,jump]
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
  ·have cut:0≤32168*y-89*P-48414*a-3630*(a%2)+51084*e-53400*v+115980*i-57996*b:=by
    clear * - y3 ye hy hy' pp ii iv vn eu en bn bi src an av
    clear_value y
    have cs:(i=0∧v=0∧b=0∧e=0)∨(i=0∧v=0∧b=0∧e=1)∨(i=0∧v=1∧b=0∧e=1)∨(i=1∧v=0∧b=0∧e=1)∨(i=1∧v=0∧b=1∧e=1):=by
     clear * - ii iv vn eu en bn bi src
     omega
    rcases cs with h|h|h|h|h
    ·have step:y=2∨y=8∨12≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     rcases step with jump|jump|jump
     ·clear * - hy hy' pp h an jump;omega
     ·clear * - hy hy' pp h an jump;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',jump]
    ·have step: -11≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',step]
    ·have step:y=5∨6≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     rcases step with jump|jump
     ·have av0:=av h.2.1;clear * - hy hy' pp h an jump av0;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',jump]
    ·have step: -33≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',step]
    ·have step: -14≤ y:=by clear * - y3 ye hy hy' pp h an;omega
     have pm:a%2≤1:=by clear * - a;omega
     obtain ⟨h1,h2,h3,h4⟩:=h
     linarith only[h1,h2,h3,h4,pm,pp,hy',step]
   unfold y at cut
   linarith only[cut,we,cn,big]
 linarith only[pp,gg,gc,ii,bi,bn,vn,iv,en,eu,src,so,an,ae,emod,we,wu,wp]

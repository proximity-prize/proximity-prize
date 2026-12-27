import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 B6407NativePlace
set_option maxRecDepth 7800
-- Keep memory bounded by checking one long certificate at a time.
set_option Elab.async false
set_option maxHeartbeats 45000000 in
theorem payA2048wx72 : Eligible53 .a 2048 ⟨110000128,10000128,-156189383,27295096,104917354,-131312370,-1000000,0,513699644,40000032,6125135,24035142,-78999936,10699181,6240359,10736404,1523292⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 rw[if_neg (by decide)]
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev div zero cost
  norm_num[Level53] at lev
  have zp:=h.cz
  have bi:=h.bi
  have nb:=h.b0
  have so:=h.so
  obtain ⟨re,un,ul,ut,uv,au,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  obtain ⟨_,cz,lf,xf,⟨en,eu⟩,ii,⟨nv,hiv⟩,rn,an,ki,hs,hv1,he1,hp⟩:=h.q
  have lim:=h.limit
  have pn:=h.pay.pos
  have fl:=h.pay.floor
  have pl:=h.pay.pole
  have f0:=h.pay.fixed
  have f1:=h.pay.fixed67
  have f2:=h.pay.large
  have hg:=h.hg
  have cg:=h.hc
  obtain ⟨ez,ezr,erz,kz,kwz,tight,_⟩:=h.noG zero
  obtain ⟨s0,hz,g0,n0,v0⟩:=zero
  have z0:=h.pay.zero rfl
  have za0:=h.pay.litZ rfl
  unfold Light54.SZ at za0
  simp only[Mode53.zero,B6430Wall1R.Point39.Zero,Mode53.spec] at cost
  have zero67:=h.zero67
  have gap:e≤0∨w+1≤r:=by clear * - g0 en eu;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have large:8*k-4*w-34-31*i≤0∨5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u):=by clear * - f2;omega
  have zpay:1≤T∨8*k-4*w-34-31*i+a+e≤ -1∨5*(8*k-4*w+a+e)-40*r+10*a-2≤3*(p+34+31*i):=by clear * - pl z0;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  have zeroC:=cost
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((110000128)*(i-b)+(10000128)*b+(-156189383)*v+(27295096)*k+(104917354)*(r-u)+(-131312370)*e+(-1000000)*(w-u)+(513699644)*c+(6125135)*p+(24035142)*T+(10699181)*z+(6240359)*L+(10736404)*xT+(1523292)*yT):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·rcases lt_or_ge (i) (1) with csplit0|csplit0
    ·linarith only[un,ut,bi,so,nv,cz,gap,pn,bad,zeroC,zp,ezr,csplit0]
    ·rcases lt_or_ge (w) (1) with csplit1|csplit1
     ·linarith only[un,ut,bi,nv,rn,cz,pn,bad,zeroC,zp,ezr,csplit0,csplit1]
     ·linarith only[ut,bi,so,nv,cz,gap,pn,bad,zeroC,zp,ez,ezr,csplit1]
   ·linarith only[un,ut,bi,nv,cz,gap,pn,bad,zeroC,zp,ez,ezr,erz]
  ·linarith only[un,ut,bi,so,nv,cz,pn,bad,rb,zeroC,lev,ez,ezr]
  ·rcases fixed with fixed|fixed
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fixed,zpay]
    ·linarith only[ut,bi,nv,en,cz,hz,tight,pn,fixed,lf,xf,bad,zeroC,zpay,zp,lev,ez]
    ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
     ·linarith only[fixed,zero67]
     ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,xf,bad,zeroC,zpay,zero67,zp,lev,ez,ezr]
     ·linarith only[ut,bi,nv,hiv,en,lim,cz,fixed,lf,xf,bad,zeroC,zpay,zero67,zp,lev,erz]
     ·linarith only[ut,bi,nv,hiv,rn,lim,cz,lf,xf,bad,zeroC,zero67,zp,lev,ez,ezr]
     ·linarith only[ut,bi,nv,hiv,rn,en,cz,hz,tight,lf,xf,bad,zeroC,zero67,zp,lev,ezr]
     ·linarith only[ut,bi,nv,hiv,rn,en,lim,cz,lf,xf,bad,zeroC,zero67,zp,lev,ezr,erz]
     ·linarith only[ut,bi,nv,hiv,rn,lim,cz,hz,lf,xf,bad,zeroC,zero67,zp,lev,ez,ezr]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[bi,nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zeroC,zp,lev,ezr,erz]
    ·linarith only[bi,nv,hiv,rn,en,cz,tight,pn,fixed67,lf,xf,bad,zeroC,zp,lev,ezr,erz]
  ·rcases fixed with fixed|fixed
   ·rcases large with large|large
    ·linarith only[ut,bi,nv,en,cz,tight,floor,fixed,lf,xf,bad,large,zeroC,lev,ez,erz]
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[ut,bi,nv,en,cz,tight,pn,fixed,lf,xf,bad,zeroC,zpay,lev,ez,erz]
     ·linarith only[ut,bi,nv,rn,en,cz,tight,lf,xf,bad,zeroC,zpay,lev,ez,ezr,erz]
   ·linarith only[bi,nv,hiv,rn,en,cz,tight,floor,fixed,lf,xf,bad,zeroC,lev,ezr,erz]
  ·linarith only[bi,nv,en,cz,hz,tight,ul,floor,lf,xf,bad,rb,zeroC,zp,lev,ez,ezr]
  ·linarith only[ut,bi,so,cz,pn,au,uk,uv,floor,lf,bad,zeroC,zp,lev,ez,kwz]
  ·rcases fixed with fixed|fixed
   ·linarith only[ut,bi,so,ii,cz,pn,uk,fixed,lf,xf,bad,zeroC,lev,ez,kwz]
   ·linarith only[ut,bi,en,cz,pn,au,uk,fixed,lf,xf,bad,zeroC,lev,ez,kz,kwz]
  ·linarith only[ut,bi,so,cz,pn,au,uk,uv,floor,lf,xf,bad,zeroC,zp,lev,ez,kwz]
 ·intro k r e w a H g c b v i p T u z L xT yT h lev div gh isrc we ff fx cost
  norm_num[Level53] at lev
  have zp:=h.cz
  have bi:=h.bi
  have nb:=h.b0
  have so:=h.so
  obtain ⟨re,un,ul,ut,uv,au,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  obtain ⟨_,cz,lf,xf,⟨en,eu⟩,ii,⟨nv,hiv⟩,rn,an,ki,hs,hv1,he1,hp⟩:=h.q
  have lim:=h.limit
  have pn:=h.pay.pos
  have fl:=h.pay.floor
  have pl:=h.pay.pole
  have f0:=h.pay.fixed
  have f1:=h.pay.fixed67
  have f2:=h.pay.large
  have hg:=h.hg
  have cg:=h.hc
  simp only[Mode53.far,Mode53.spec] at cost
  have bucket:=h.bucket gh
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fy:-6*H≤yT∨ -6*H+0*4*(k-r+w)≤yT:=by clear * - cost;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((110000128)*(i-b)+(10000128)*b+(-156189383)*v+(27295096)*k+(104917354)*(r-u)+(-131312370)*e+(-1000000)*(w-u)+(513699644)*c+(40000032)*e+(6125135)*p+(24035142)*T+(-78999936)*g+(10699181)*z+(6240359)*L+(10736404)*xT+(1523292)*yT):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fy with fy|fy
   ·linarith only[ut,bi,so,nv,hiv,eu,cz,pn,uk,uv,lf,xf,bad,gh,ff,fy,zp,lev]
   ·linarith only[ut,bi,so,nv,hiv,eu,cz,pn,uk,uv,lf,xf,bad,gh,ff,fy,zp,lev]
  ·rcases fy with fy|fy
   ·linarith only[ut,bi,so,hiv,an,eu,cz,we,pn,au,floor,lf,xf,bad,gh,ff,fy,zp,lev]
   ·linarith only[ut,bi,so,hiv,an,eu,cz,we,pn,au,floor,lf,xf,bad,gh,ff,fy,zp,lev]
 ·intro k r e w a H g c b v i p T u z L xT yT h lev gh isrc nk nw nr nl nx cost
  norm_num[Level53] at lev
  have zp:=h.cz
  have bi:=h.bi
  have nb:=h.b0
  have so:=h.so
  obtain ⟨re,un,ul,ut,uv,au,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  obtain ⟨_,cz,lf,xf,⟨en,eu⟩,ii,⟨nv,hiv⟩,rn,an,ki,hs,hv1,he1,hp⟩:=h.q
  have lim:=h.limit
  have pn:=h.pay.pos
  have fl:=h.pay.floor
  have pl:=h.pay.pole
  have f0:=h.pay.fixed
  have f1:=h.pay.fixed67
  have f2:=h.pay.large
  have hg:=h.hg
  have cg:=h.hc
  obtain ⟨M,nm,ml,mx,mg0,my0,mz0⟩:=cost
  simp only[Mode53.spec] at my0 mz0
  have step:=h.step gh
  have bucket:=h.bucket gh
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have mg:M≤4*g-H∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=H∨ -4*H+2*M≤yT:=by clear * - my0;omega
  have mz:2*H≤g∨M≤H∧ -2*H≤yT∨M≤2*H∧2*H≤L∧0≤xT∧0*H≤yT∨M≤3*H∧2*H≤L∧H≤xT∧7*H≤yT∨4*H≤L∧3*H≤xT∧15*H≤yT:=by
   rcases step with q|q
   ·exact .inr (mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((110000128)*(i-b)+(10000128)*b+(-156189383)*v+(27295096)*k+(104917354)*(r-u)+(-131312370)*e+(-1000000)*(w-u)+(513699644)*c+(40000032)*e+(6125135)*p+(24035142)*T+(-78999936)*g+(10699181)*z+(6240359)*L+(10736404)*xT+(1523292)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz,lev]
    ·linarith only[ut,bi,so,nv,hiv,an,eu,pn,au,bad,cm,nk,nl,nm,ml,mx,my,mz,zp,lev]
   ·linarith only[ut,bi,so,nv,hiv,an,eu,cz,pn,au,bad,gh,nk,nm,ml,mx,mz,zp,lev]
   ·linarith only[ut,bi,so,nv,hiv,an,eu,cz,pn,au,bad,gh,nk,nm,mx,mz,zp,lev]
   ·linarith only[ut,bi,so,nv,hiv,an,eu,cz,pn,au,bad,gh,nk,nm,ml,mx,mz,zp,lev]
   ·linarith only[ut,bi,so,nv,hiv,rn,an,eu,cz,pn,au,bad,gh,nk,nm,ml,mx,mz,zp,lev]
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[my,mz,lev]
     ·linarith only[ut,bi,so,hiv,rn,eu,pn,ue,bad,cm,nk,nm,ml,mx,mg,my,mz,zp,lev]
    ·rcases my with my|my
     ·linarith only[my,mz,lev]
     ·linarith only[ut,bi,so,hiv,rn,eu,pn,ue,bad,rb,cm,nk,mx,mg,my,mz,zp,lev]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[ut,bi,so,nv,hiv,eu,cz,pn,fixed67,bad,gh,nk,nm,ml,mx,mz,zp,lev]
    ·linarith only[ut,so,nv,hiv,an,eu,cz,pn,au,fixed67,bad,gh,nk,nm,ml,mx,mz,zp,lev]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[ut,bi,so,nv,hiv,eu,cz,pn,fixed67,bad,gh,nk,nm,mx,mz,zp,lev]
    ·linarith only[ut,so,nv,hiv,an,eu,cz,pn,au,fixed67,bad,gh,nk,nm,mx,mz,zp,lev]
   ·rcases mg with mg|mg
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[ut,bi,so,nv,hiv,eu,cz,pn,fixed67,bad,nk,nm,ml,mx,mg,mz,zp,lev]
     ·linarith only[ut,so,nv,hiv,an,eu,cz,pn,au,fixed67,bad,nk,nm,ml,mx,mg,mz,zp,lev]
    ·linarith only[gh,mg,mz,lev]
   ·rcases mg with mg|mg
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[ut,bi,so,nv,hiv,eu,cz,pn,fixed67,bad,cm,nk,nm,mg,mz,zp,lev]
     ·linarith only[ut,so,nv,hiv,an,eu,cz,pn,au,fixed67,bad,cm,nk,nm,mg,mz,zp,lev]
    ·linarith only[ut,bi,so,hiv,rn,eu,cz,pn,ue,bad,rb,cm,nk,mg,mz,zp,lev]
 ·intro k r e w a H g c b v i p T u z L xT yT h lev div high cost
  norm_num[Level53] at lev
  have zp:=h.cz
  have bi:=h.bi
  have nb:=h.b0
  have so:=h.so
  obtain ⟨re,un,ul,ut,uv,au,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  obtain ⟨_,cz,lf,xf,⟨en,eu⟩,ii,⟨nv,hiv⟩,rn,an,ki,hs,hv1,he1,hp⟩:=h.q
  have lim:=h.limit
  have pn:=h.pay.pos
  have fl:=h.pay.floor
  have pl:=h.pay.pole
  have f0:=h.pay.fixed
  have f1:=h.pay.fixed67
  have f2:=h.pay.large
  have hg:=h.hg
  have cg:=h.hc
  obtain ⟨gh,isrc,hw,we,w2,w5⟩:=high
  have lit:=h.pay.litH (by have hb:=h.q.hH;clear * - hb gh;omega) hw we
  unfold Light54.SH Light54.HighLimit at lit
  have mp:=h.pay.mid (by have hb:=h.q.hH;clear * - hb gh;omega)
  have dp:=h.pay.direct (by have hb:=h.q.hH;clear * - hb gh;omega)
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  simp only[Mode53.spec] at rest
  unfold Main at one
  simp only[Mode53.spec] at one
  have step:=h.step gh
  have bucket:=h.bucket gh
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have first:g=H∨ -4*H≤yT:=by clear * - rest step;omega
  have ma:2*H≤g∨4*(k-r+w)=0*H∧0≤L∧ -H≤xT∧ -6*H≤yT∨4*(k-r+w)=1*H∧0≤xT∧ -6*H≤yT∨4*(k-r+w)=2*H∧0≤L∧ -6*H≤yT∨4*(k-r+w)=3*H∧0*H≤yT∨4*(k-r+w)=4*H∧0≤L∧ -H≤xT∧3*H≤yT∨4*(k-r+w)=5*H∧0≤xT∧ -2*H≤yT∨4*(k-r+w)=6*H∧0≤L∧ -6*H≤yT∨7*H≤4*(k-r+w)∧ -6*H≤yT:=by
   rcases step with q|q
   ·right;simpa only [and_true] using one q
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((110000128)*(i-b)+(10000128)*b+(-156189383)*v+(27295096)*k+(104917354)*(r-u)+(-131312370)*e+(-1000000)*(w-u)+(513699644)*c+(40000032)*e+(6125135)*p+(24035142)*T+(-78999936)*g+(10699181)*z+(6240359)*L+(10736404)*xT+(1523292)*yT):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases first with first|first
   ·linarith only[first,ma,lev]
   ·linarith only[ut,bi,so,nv,hiv,an,eu,we,w2,pn,au,lf,xf,bad,cm,first,ma,zp,lev]
  ·linarith only[ut,so,nv,hiv,an,eu,cz,wh,we,pn,au,bad,gh,ma,zp,lev]
  ·linarith only[ut,so,nv,hiv,an,eu,cz,wh,we,pn,au,lf,bad,gh,ma,zp,lev]
  ·linarith only[ut,bi,so,nv,hiv,an,eu,cz,we,pn,au,xf,bad,gh,ma,zp,lev]
  ·linarith only[ut,bi,so,nv,hiv,an,eu,cz,we,pn,au,lf,xf,bad,gh,ma,zp,lev]
  ·linarith only[ut,bi,so,nv,hiv,an,eu,cz,we,pn,au,bad,gh,ma,zp,lev]
  ·linarith only[ut,bi,so,nv,hiv,an,eu,cz,we,pn,au,lf,bad,gh,ma,zp,lev]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[bi,nv,hiv,an,cz,w2,w5,pn,au,fixed67,xf,bad,cm,isrc,ma,zp,lev]
   ·linarith only[ut,bi,nv,hiv,an,eu,cz,w2,w5,au,lit0,xf,bad,cm,ma,zp,lev]
   ·rcases fixed with fixed|fixed
    ·rcases lit10 with lit10|lit10|lit10|lit10
     ·linarith only[fixed,lit10]
     ·linarith only[ut,bi,nv,hiv,eu,cz,we,w5,au,lit0,lit10,xf,bad,cm,ma,zp,lev]
     ·linarith only[ut,bi,nv,hiv,an,eu,cz,w2,w5,au,lit10,xf,bad,cm,ma,zp,lev]
     ·linarith only[ut,bi,nv,hiv,eu,cz,we,w5,au,fixed,lit10,xf,bad,cm,ma,zp,lev]
    ·linarith only[bi,nv,hiv,eu,cz,we,w5,ul,au,fixed,lit0,xf,bad,cm,ma,zp,lev]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[bi,nv,hiv,an,cz,w2,w5,pn,au,fixed67,lf,xf,bad,cm,isrc,ma,zp,lev]
   ·linarith only[ut,bi,nv,hiv,an,eu,cz,w2,w5,au,lit0,lf,xf,bad,cm,ma,zp,lev]
   ·rcases fixed with fixed|fixed
    ·rcases lit10 with lit10|lit10|lit10|lit10
     ·linarith only[fixed,lit10]
     ·linarith only[ut,bi,nv,hiv,eu,cz,we,w5,au,lit0,lit10,lf,xf,bad,cm,ma,zp,lev]
     ·linarith only[ut,bi,nv,hiv,an,eu,cz,w2,w5,au,lit10,lf,xf,bad,cm,ma,zp,lev]
     ·linarith only[ut,bi,nv,hiv,eu,cz,we,w5,au,fixed,lit10,lf,xf,bad,cm,ma,zp,lev]
    ·linarith only[bi,nv,hiv,eu,cz,we,w5,ul,au,fixed,lit0,lf,xf,bad,cm,ma,zp,lev]

set_option maxHeartbeats 45000000 in
theorem payA512wx72 : Eligible53 .a 512 ⟨101000128,101000128,-152536755,50050016,76154164,-126054100,-3739767,0,80000032,240000032,1840160,7868840,-70567996,17980223,4549849,2489367,2996703⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 rw[if_neg (by decide)]
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev div zero cost
  norm_num[Level53] at lev
  subst H
  have zp:=h.cz
  have bi:=h.bi
  have nb:=h.b0
  have so:=h.so
  obtain ⟨re,un,ul,ut,uv,au,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  obtain ⟨_,cz,lf,xf,⟨en,eu⟩,ii,⟨nv,hiv⟩,rn,an,ki,hs,hv1,he1,hp⟩:=h.q
  have lim:=h.limit
  have pn:=h.pay.pos
  have fl:=h.pay.floor
  have pl:=h.pay.pole
  have f0:=h.pay.fixed
  have f1:=h.pay.fixed67
  have f2:=h.pay.large
  have hg:=h.hg
  have cg:=h.hc
  obtain ⟨ez,ezr,erz,kz,kwz,tight,_⟩:=h.noG zero
  obtain ⟨s0,hz,g0,n0,v0⟩:=zero
  have z0:=h.pay.zero rfl
  have za0:=h.pay.litZ rfl
  unfold Light54.SZ at za0
  simp only[Mode53.zero,B6430Wall1R.Point39.Zero,Mode53.spec] at cost
  have zero67:=h.zero67
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have source:i≤0∨e=0:=by clear * - s0 hiv nv ii;omega
  have gap:e≤0∨w+1≤r:=by clear * - g0 en eu;omega
  have neg:0≤w∨0≤k+w:=by clear * - n0;omega
  have vc:v≤0∨e=0∧2≤r∧w≤0:=by clear * - v0 hiv nv ii;omega
  have vc2:v≤0∨0≤w∨1≤k+w:=by clear * - v0 hiv nv ii;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have large:8*k-4*w-34-31*i≤0∨5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u):=by clear * - f2;omega
  have fZ:T≤0∨2≤T:=by clear * - pl;omega
  have zpay:1≤T∨8*k-4*w-34-31*i+a+e≤ -1∨5*(8*k-4*w+a+e)-40*r+10*a-2≤3*(p+34+31*i):=by clear * - pl z0;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  have zeroC:=cost
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((101000128)*(i-b)+(101000128)*b+(-152536755)*v+(50050016)*k+(76154164)*(r-u)+(-126054100)*e+(-3739767)*(w-u)+(80000032)*c+(1840160)*p+(7868840)*T+(17980223)*z+(4549849)*L+(2489367)*xT+(2996703)*yT):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·linarith only[un,ut,ii,nv,hs,cz,pn,bad,zeroC,zp,ezr,erz]
  ·rcases gap with gap|gap
   ·linarith only[un,ut,ii,nv,hs,cz,gap,pn,bad,zeroC,ezr]
   ·linarith only[un,ut,ii,nv,cz,gap,pn,bad,zeroC,ezr,erz]
  ·rcases gap with gap|gap
   ·rcases fixed with fixed|fixed
    ·rcases large with large|large
     ·linarith only[ut,nv,en,cz,tight,floor,fixed,lf,xf,bad,large,zeroC,zp,ez,erz]
     ·rcases zpay with zpay|zpay|zpay
      ·linarith only[fixed,zpay]
      ·linarith only[ut,nv,en,cz,tight,pn,fixed,lf,xf,bad,zeroC,zpay,zp,ez,erz]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ii,lim,cz,gap,lf,xf,bad,large,zeroC,zpay,zero67,zp,ez,ezr]
       ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zeroC,zero67,zp,ezr,erz]
       ·linarith only[ut,nv,rn,lim,cz,lf,xf,bad,zeroC,zero67,zp,ez,ezr,erz]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,en,lim,cz,lf,xf,bad,zeroC,za,zero67,zp,ez,ezr,erz]
        ·linarith only[ut,nv,hiv,rn,cz,hz,lf,xf,bad,zeroC,za,zero67,zp,ezr,erz]
       ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zeroC,zero67,zp,ez,ezr,erz]
       ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zeroC,zero67,zp,ez,ezr,erz]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zeroC,zp,ez,ezr,erz]
     ·linarith only[nv,rn,en,cz,tight,ur,fixed,fixed67,lf,xf,bad,zeroC,zp,ezr,erz]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases large with large|large
      ·linarith only[ut,nv,en,cz,tight,gap,floor,fixed,lf,xf,bad,large,zeroC,zp,ez]
      ·rcases zpay with zpay|zpay|zpay
       ·linarith only[fixed,zpay]
       ·linarith only[ut,nv,en,cz,tight,gap,pn,fixed,lf,xf,bad,zeroC,zpay,zp,ez]
       ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
        ·linarith only[fixed,zero67]
        ·linarith only[un,ii,nv,lim,cz,lf,xf,bad,large,zeroC,zpay,zero67,zp,ez,ezr]
        ·linarith only[un,ut,ii,lim,cz,hv,gap,lf,xf,bad,zeroC,zero67,zp,ezr,erz]
        ·linarith only[un,ut,ii,nv,lim,cz,gap,lf,xf,bad,zeroC,zero67,zp,ezr,erz]
        ·linarith only[ut,an,cz,tight,gap,au,lf,xf,bad,zeroC,zero67,zp,ez,ezr,erz]
        ·linarith only[un,ut,ii,nv,lim,cz,gap,lf,xf,bad,zeroC,zero67,zp,ezr,erz]
        ·linarith only[un,ut,ii,nv,lim,cz,gap,lf,xf,bad,zeroC,zero67,zp,ezr,erz]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[nv,rn,an,cz,tight,gap,fixed,fixed67,lf,xf,bad,zeroC,zp,ezr,erz]
      ·linarith only[ii,nv,rn,cz,tight,gap,fixed,fixed67,lf,xf,bad,zeroC,zp,ezr,erz]
    ·rcases fixed with fixed|fixed
     ·rcases large with large|large
      ·linarith only[nv,en,hv,tight,gap,large,zeroC,ez]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,ii,nv,rn,cz,hv,fixed,lf,xf,bad,large,zeroC,za,zp,ezr]
       ·rcases zpay with zpay|zpay|zpay
        ·linarith only[fixed,zpay]
        ·linarith only[nv,en,hv,gap,zeroC,zpay,za,ez]
        ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
         ·linarith only[fixed,zero67]
         ·linarith only[un,ii,nv,rn,cz,hv,lf,xf,bad,large,zeroC,zpay,zero67,zp,ezr]
         ·rcases vc with vc|vc
          ·linarith only[un,ut,ii,cz,hv,gap,vc,lf,xf,bad,zeroC,zero67,zp,ezr,erz]
          ·linarith only[ut,ii,en,cz,hv,vc,lf,xf,bad,zeroC,zero67,zp,ezr,erz]
         ·linarith only[un,ut,ii,nv,cz,hv,gap,lf,xf,bad,zeroC,zero67,zp,ezr,erz]
         ·linarith only[ut,ii,nv,cz,hv,gap,lf,xf,bad,zeroC,za,zero67,zp,ezr,erz]
         ·linarith only[un,ut,ii,nv,cz,hv,gap,lf,xf,bad,zeroC,zero67,zp,ezr,erz]
         ·linarith only[un,ut,ii,nv,cz,hv,gap,lf,xf,bad,zeroC,zero67,zp,ezr,erz]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[nv,rn,an,cz,tight,gap,fixed,fixed67,lf,xf,bad,zeroC,zp,ezr,erz]
      ·linarith only[ii,nv,rn,cz,tight,gap,fixed,fixed67,lf,xf,bad,zeroC,zp,ezr,erz]
  ·linarith only[ut,nv,rn,cz,tight,pn,floor,lf,xf,bad,zeroC,ez,ezr,erz]
  ·linarith only[nv,rn,en,cz,tight,floor,lf,xf,bad,rb,zeroC,zp,ez,ezr,erz]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (((r-e)/2)) (64) with csplit1|csplit1
    ·linarith only[nv,stepR,zeroC,ez,kwz,csplit1]
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (w) (1) with csplit6|csplit6
      ·linarith only[ut,nb,so,ii,cz,stepR,hv,pn,fixed,lf,bad,zeroC,zp,csplit1,csplit6]
      ·linarith only[ut,nb,so,ii,nv,cz,pn,fixed,lf,bad,zeroC,zp,ez,csplit6]
     ·rcases source with source|source
      ·rcases fZ with fZ|fZ
       ·rcases lt_or_ge (e) (1) with csplit7|csplit7
        ·linarith only[ut,cz,source,pn,au,fixed,lf,bad,zeroC,fZ,zp,kz,kwz,csplit7]
        ·rcases za with za|za|za
         ·linarith only[fZ,za]
         ·rcases lt_or_ge (w) (1) with csplit6|csplit6
          ·linarith only[ut,ii,cz,stepR,hv,fixed,lf,bad,zeroC,fZ,za,zp,csplit7,csplit1,csplit6]
          ·linarith only[ut,nb,so,nv,cz,source,fixed,lf,bad,zeroC,fZ,za,zp,ez,csplit6]
         ·linarith only[un,nb,so,nv,cz,stepR,source,uk,fixed,lf,bad,zeroC,fZ,za,zp,ez,csplit1]
       ·rcases lt_or_ge (u) (1) with csplit2|csplit2
        ·rcases lt_or_ge ((T/4)) (1) with csplit3|csplit3
         ·linarith only[tu,fZ,csplit2,csplit3]
         ·linarith only[nb,so,ii,cz,stepR,hv,pn,tu,lf,bad,zeroC,zp,ez,csplit2,csplit3,csplit1]
        ·rcases fixed67 with fixed67|fixed67
         ·linarith only[fixed67,fZ]
         ·rcases lt_or_ge (w) (0) with csplit8|csplit8
          ·rcases lt_or_ge (e) (1) with csplit7|csplit7
           ·linarith only[cz,hv,source,au,uk,fixed67,lf,bad,zeroC,fZ,zp,kwz,csplit2,csplit7]
           ·linarith only[ii,cz,stepR,hv,au,uv,fixed,fixed67,lf,bad,zeroC,zp,csplit8,csplit7,csplit1]
          ·linarith only[ii,cz,hv,au,uk,fixed,fixed67,lf,bad,zeroC,zp,ez,csplit2,csplit8]
      ·rcases fZ with fZ|fZ
       ·rcases lt_or_ge (i) (1) with csplit0|csplit0
        ·linarith only[ut,cz,source,pn,au,fixed,lf,bad,zeroC,fZ,zp,kz,kwz,csplit0]
        ·linarith only[ut,cz,stepR,hv,source,pn,lf,bad,zeroC,fZ,zp,kz,csplit0,csplit1]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[fixed67,fZ]
        ·rcases neg with neg|neg
         ·rcases lt_or_ge (i) (1) with csplit0|csplit0
          ·linarith only[cz,hv,source,neg,pn,uk,lf,bad,zeroC,fZ,zp,kz,csplit0]
          ·rcases lt_or_ge (u) (1) with csplit2|csplit2
           ·rcases lt_or_ge ((T/4)) (1) with csplit3|csplit3
            ·linarith only[tu,fZ,csplit2,csplit3]
            ·linarith only[ki,cz,source,neg,pn,uk,tu,lf,bad,zeroC,zp,ez,kz,csplit3]
           ·linarith only[cz,hv,source,neg,au,uk,fixed67,lf,bad,zeroC,fZ,zp,ez,csplit2]
         ·linarith only[ii,cz,hv,source,neg,pn,au,uk,fixed,lf,bad,zeroC,fZ,zp]
   ·rcases fZ with fZ|fZ
    ·rcases neg with neg|neg
     ·linarith only[ut,nb,so,ii,cz,hv,neg,pn,au,lf,bad,zeroC,zp,ez]
     ·rcases vc with vc|vc
      ·rcases lt_or_ge (w) (-1) with csplit9|csplit9
       ·rcases lt_or_ge (((r-e)/2)) (64) with csplit1|csplit1
        ·linarith only[ii,nv,stepR,neg,zeroC,ez,csplit1]
        ·linarith only[ut,ii,cz,stepR,neg,vc,pn,lf,bad,zeroC,fZ,zp,csplit9,csplit1]
       ·rcases lt_or_ge (k) (2) with csplit10|csplit10
        ·linarith only[hv,csplit9,csplit10]
        ·linarith only[ut,ii,cz,vc,pn,lf,bad,zeroC,fZ,zp,ez,csplit9,csplit10]
      ·rcases vc2 with vc2|vc2|vc2
       ·linarith only[ut,ii,cz,hv,neg,vc,vc2,pn,lf,bad,zeroC,fZ,zp]
       ·linarith only[ut,nb,so,ii,cz,hv,vc2,pn,au,lf,bad,zeroC,zp,ez]
       ·linarith only[ut,ii,cz,hv,vc,vc2,pn,au,lf,bad,zeroC,zp,ez,kz]
    ·rcases fixed with fixed|fixed
     ·linarith only[fixed,fZ]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[fixed67,fZ]
      ·linarith only[ii,cz,hv,au,fixed,fixed67,lf,bad,zeroC,zp,ez,kz,kwz]
  ·linarith only[ut,nb,so,ii,cz,pn,au,uk,floor,lf,xf,bad,zeroC,ez,kwz]
  ·linarith only[ut,nb,so,ii,cz,pn,au,uk,floor,lf,xf,bad,zeroC,zp,ez,kwz]
 ·intro k r e w a H g c b v i p T u z L xT yT h lev div gh isrc we ff fx cost
  norm_num[Level53] at lev
  subst H
  have zp:=h.cz
  have bi:=h.bi
  have nb:=h.b0
  have so:=h.so
  obtain ⟨re,un,ul,ut,uv,au,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  obtain ⟨_,cz,lf,xf,⟨en,eu⟩,ii,⟨nv,hiv⟩,rn,an,ki,hs,hv1,he1,hp⟩:=h.q
  have lim:=h.limit
  have pn:=h.pay.pos
  have fl:=h.pay.floor
  have pl:=h.pay.pole
  have f0:=h.pay.fixed
  have f1:=h.pay.fixed67
  have f2:=h.pay.large
  have hg:=h.hg
  have cg:=h.hc
  simp only[Mode53.far,Mode53.spec] at cost
  have bucket:=h.bucket gh
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fy:-6*512≤yT∨ -6*512+0*4*(k-r+w)≤yT:=by clear * - cost;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((101000128)*(i-b)+(101000128)*b+(-152536755)*v+(50050016)*k+(76154164)*(r-u)+(-126054100)*e+(-3739767)*(w-u)+(80000032)*c+(240000032)*e+(1840160)*p+(7868840)*T+(-70567996)*g+(17980223)*z+(4549849)*L+(2489367)*xT+(2996703)*yT):=by clear * - contra;omega
  rcases fy with fy|fy
  ·rcases ff with ff|ff
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,fy,zp]
   ·rcases fx with fx|fx|fx
    ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,lf,xf,bad,gh,ff,fx,fy,zp]
    ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,xf,bad,gh,ff,fx,fy,zp]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,cm,ff,fx,fy,zp]
  ·rcases ff with ff|ff
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,fy,zp]
   ·rcases fx with fx|fx|fx
    ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,lf,xf,bad,gh,ff,fx,fy,zp]
    ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,xf,bad,gh,ff,fx,fy,zp]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,cm,ff,fx,fy,zp]
 ·intro k r e w a H g c b v i p T u z L xT yT h lev gh isrc nk nw nr nl nx cost
  norm_num[Level53] at lev
  subst H
  have zp:=h.cz
  have bi:=h.bi
  have nb:=h.b0
  have so:=h.so
  obtain ⟨re,un,ul,ut,uv,au,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  obtain ⟨_,cz,lf,xf,⟨en,eu⟩,ii,⟨nv,hiv⟩,rn,an,ki,hs,hv1,he1,hp⟩:=h.q
  have lim:=h.limit
  have pn:=h.pay.pos
  have fl:=h.pay.floor
  have pl:=h.pay.pole
  have f0:=h.pay.fixed
  have f1:=h.pay.fixed67
  have f2:=h.pay.large
  have hg:=h.hg
  have cg:=h.hc
  obtain ⟨M,nm,ml,mx,mg0,my0,mz0⟩:=cost
  simp only[Mode53.spec] at my0 mz0
  have step:=h.step gh
  have bucket:=h.bucket gh
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have mg:M≤4*g-512∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=512∨ -4*512+2*M≤yT:=by clear * - my0;omega
  have mz:2*512≤g∨M≤512∧ -2*512≤yT∨M≤2*512∧2*512≤L∧0≤xT∧0*512≤yT∨M≤3*512∧2*512≤L∧512≤xT∧7*512≤yT∨4*512≤L∧3*512≤xT∧15*512≤yT:=by
   rcases step with q|q
   ·exact .inr (mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((101000128)*(i-b)+(101000128)*b+(-152536755)*v+(50050016)*k+(76154164)*(r-u)+(-126054100)*e+(-3739767)*(w-u)+(80000032)*c+(240000032)*e+(1840160)*p+(7868840)*T+(-70567996)*g+(17980223)*z+(4549849)*L+(2489367)*xT+(2996703)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,rn,hs,an,en,isrc,pn,au,bad,cm,nw,nm,ml,mx,my,mz,zp]
   ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,bad,gh,nw,nm,ml,mx,mz,zp]
   ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,bad,gh,nw,nm,mx,mz,zp]
   ·rcases mg with mg|mg
    ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,bad,nw,nm,ml,mg,mz,zp]
    ·linarith only[ut,nb,so,hs,an,en,cz,isrc,pn,au,bad,gh,nw,nm,mx,mg,mz,zp]
   ·linarith only[ut,nb,so,rn,an,en,cz,isrc,pn,au,bad,rb,cm,nw,nm,ml,mx,mz,zp]
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,en,isrc,pn,uk,uv,bad,cm,nk,nm,ml,mx,mg,my,mz,zp]
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,rn,en,pn,au,uv,floor,bad,rb,cm,nk,mx,mg,my,mz,zp]
   ·linarith only[ut,nb,so,nv,en,cz,isrc,pn,uv,bad,gh,nk,nm,ml,mx,mz,zp]
   ·linarith only[ut,nb,so,nv,en,cz,isrc,pn,uv,bad,gh,nk,nm,mx,mz,zp]
   ·linarith only[ut,nb,so,nv,en,cz,isrc,pn,uv,bad,gh,nk,nm,ml,mx,mz,zp]
   ·linarith only[ut,nb,so,ii,rn,en,cz,isrc,pn,ur,bad,cm,nk,mz,zp]
 ·intro k r e w a H g c b v i p T u z L xT yT h lev div high cost
  norm_num[Level53] at lev
  subst H
  have zp:=h.cz
  have bi:=h.bi
  have nb:=h.b0
  have so:=h.so
  obtain ⟨re,un,ul,ut,uv,au,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  obtain ⟨_,cz,lf,xf,⟨en,eu⟩,ii,⟨nv,hiv⟩,rn,an,ki,hs,hv1,he1,hp⟩:=h.q
  have lim:=h.limit
  have pn:=h.pay.pos
  have fl:=h.pay.floor
  have pl:=h.pay.pole
  have f0:=h.pay.fixed
  have f1:=h.pay.fixed67
  have f2:=h.pay.large
  have hg:=h.hg
  have cg:=h.hc
  obtain ⟨gh,isrc,hw,we,w2,w5⟩:=high
  have lit:=h.pay.litH (by have hb:=h.q.hH;clear * - hb gh;omega) hw we
  unfold Light54.SH Light54.HighLimit at lit
  have mp:=h.pay.mid (by have hb:=h.q.hH;clear * - hb gh;omega)
  have dp:=h.pay.direct (by have hb:=h.q.hH;clear * - hb gh;omega)
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  simp only[Mode53.spec] at rest
  unfold Main at one
  simp only[Mode53.spec] at one
  have step:=h.step gh
  have bucket:=h.bucket gh
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have gdiv:g=512*(g/512):=by clear * - hg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  have first:g=512∨ -4*512≤yT:=by clear * - rest step;omega
  have ma:2*512≤g∨4*(k-r+w)=0*512∧0≤L∧ -512≤xT∧ -6*512≤yT∨4*(k-r+w)=1*512∧0≤xT∧ -6*512≤yT∨4*(k-r+w)=2*512∧0≤L∧ -6*512≤yT∨4*(k-r+w)=3*512∧0*512≤yT∨4*(k-r+w)=4*512∧0≤L∧ -512≤xT∧3*512≤yT∨4*(k-r+w)=5*512∧0≤xT∧ -2*512≤yT∨4*(k-r+w)=6*512∧0≤L∧ -6*512≤yT∨7*512≤4*(k-r+w)∧ -6*512≤yT:=by
   rcases step with q|q
   ·right;simpa only [and_true] using one q
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((101000128)*(i-b)+(101000128)*b+(-152536755)*v+(50050016)*k+(76154164)*(r-u)+(-126054100)*e+(-3739767)*(w-u)+(80000032)*c+(240000032)*e+(1840160)*p+(7868840)*T+(-70567996)*g+(17980223)*z+(4549849)*L+(2489367)*xT+(2996703)*yT):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases first with first|first
   ·linarith only[first,ma]
   ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,cm,first,ma,zp]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[ut,nb,so,nv,an,en,cz,we,pn,au,xf,bad,gh,isrc,ma,zp]
  ·linarith only[ut,nb,so,nv,an,en,cz,we,pn,au,lf,xf,bad,gh,isrc,ma,zp]
  ·linarith only[ut,nb,so,nv,an,en,cz,we,w2,pn,au,bad,gh,ma,zp]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (k) (334) with csplit0|csplit0
    ·rcases lt_or_ge (e) (1) with csplit1|csplit1
     ·rcases lt_or_ge (w) (666) with csplit2|csplit2
      ·linarith only[an,we,gh,ma,csplit0,csplit2]
      ·rcases lt_or_ge ((g/512)) (2) with csplit3|csplit3
       ·rcases lt_or_ge (u) (1) with csplit4|csplit4
        ·rcases lt_or_ge (((r-e)/2)) (180) with csplit5|csplit5
         ·linarith only[nb,so,nv,stepR,isrc,ma,csplit1,csplit2,csplit5]
         ·linarith only[ut,nb,so,en,cz,stepR,pn,lf,bad,cm,isrc,ma,zp,csplit0,csplit4,csplit5]
        ·linarith only[ut,nb,so,nv,en,cz,we,pn,au,lf,bad,gh,isrc,ma,zp,csplit4]
       ·linarith only[ut,nb,so,nv,an,en,we,pn,au,lf,bad,gdiv,cm,isrc,ma,zp,csplit3]
     ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,lf,bad,gh,isrc,ma,zp,csplit1]
    ·linarith only[un,ut,ii,en,cz,hv,we,pn,au,lf,bad,gh,ma,zp,csplit0]
   ·linarith only[ut,nb,so,ii,cz,hv,we,pn,au,lf,bad,gh,isrc,ma,zp]
  ·rcases fixed with fixed|fixed
   ·rcases lit0 with lit0|lit0|lit0
    ·linarith only[fixed,lit0]
    ·rcases first with first|first
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·linarith only[ut,ii,an,en,we,w2,au,lit0,lit2,xf,bad,cm,first,ma,zp]
      ·linarith only[ut,ii,we,w2,w5,au,fixed,lit0,lit2,xf,bad,cm,first,ma,zp]
      ·linarith only[ut,nv,en,we,w2,w5,au,lit2,xf,bad,cm,isrc,first,ma,zp]
     ·linarith only[ut,nv,en,we,w2,w5,pn,au,lit0,xf,bad,cm,isrc,first,ma,zp]
    ·rcases first with first|first
     ·rcases lit10 with lit10|lit10|lit10|lit10
      ·linarith only[fixed,lit10]
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·linarith only[ut,ii,an,en,we,w2,au,lit0,lit2,xf,bad,cm,first,ma,zp]
       ·linarith only[ut,ii,we,w2,w5,fixed,lit0,lit10,lit2,xf,bad,cm,first,ma,zp]
       ·linarith only[ut,nv,en,cz,we,w2,w5,au,lit2,xf,bad,isrc,first,ma,zp]
      ·linarith only[ut,nv,en,we,w2,w5,fixed,lit10,xf,bad,cm,isrc,first,ma,zp]
      ·linarith only[ut,nv,en,we,w2,w5,fixed,lit10,xf,bad,cm,isrc,first,ma,zp]
     ·linarith only[ut,en,we,w2,w5,pn,au,uv,floor,lit0,xf,bad,cm,first,ma,zp]
   ·rcases first with first|first
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,en,we,w2,w5,au,fixed,fixed67,xf,bad,cm,isrc,first,ma,zp]
     ·linarith only[ii,nv,en,we,w2,w5,au,fixed,fixed67,xf,bad,cm,first,ma,zp]
    ·linarith only[ut,ii,nv,en,we,w2,w5,pn,au,fixed,xf,bad,cm,first,ma,zp]
  ·linarith only[ut,nv,en,cz,we,w2,w5,au,floor,lf,xf,bad,cm,isrc,ma,zp]

set_option maxHeartbeats 45000000 in
theorem payA64wx72 : Eligible53 .a 64 ⟨100100128,100100128,-113899006,32913748,60231895,-93129563,-1000000,0,27734631,152670489,2132392,5596723,-55523226,13839870,3434207,2396927,2306644⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 rw[if_neg (by decide)]
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev div zero cost
  norm_num[Level53] at lev
  subst H
  have zp:=h.cz
  have bi:=h.bi
  have nb:=h.b0
  have so:=h.so
  obtain ⟨re,un,ul,ut,uv,au,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  obtain ⟨_,cz,lf,xf,⟨en,eu⟩,ii,⟨nv,hiv⟩,rn,an,ki,hs,hv1,he1,hp⟩:=h.q
  have lim:=h.limit
  have pn:=h.pay.pos
  have fl:=h.pay.floor
  have pl:=h.pay.pole
  have f0:=h.pay.fixed
  have f1:=h.pay.fixed67
  have f2:=h.pay.large
  have hg:=h.hg
  have cg:=h.hc
  obtain ⟨ez,ezr,erz,kz,kwz,tight,_⟩:=h.noG zero
  obtain ⟨s0,hz,g0,n0,v0⟩:=zero
  have z0:=h.pay.zero rfl
  have za0:=h.pay.litZ rfl
  unfold Light54.SZ at za0
  simp only[Mode53.zero,B6430Wall1R.Point39.Zero,Mode53.spec] at cost
  have zero67:=h.zero67
  have zero67plus:=h.zero67plus
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have gap:e≤0∨w+1≤r:=by clear * - g0 en eu;omega
  have neg:0≤w∨0≤k+w:=by clear * - n0;omega
  have vc:v≤0∨e=0∧2≤r∧w≤0:=by clear * - v0 hiv nv ii;omega
  have vc2:v≤0∨0≤w∨1≤k+w:=by clear * - v0 hiv nv ii;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have large:8*k-4*w-34-31*i≤0∨5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u):=by clear * - f2;omega
  have fZ:T≤0∨2≤T:=by clear * - pl;omega
  have zpay:1≤T∨8*k-4*w-34-31*i+a+e≤ -1∨5*(8*k-4*w+a+e)-40*r+10*a-2≤3*(p+34+31*i):=by clear * - pl z0;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  have zeroC:=cost
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((100100128)*(i-b)+(100100128)*b+(-113899006)*v+(32913748)*k+(60231895)*(r-u)+(-93129563)*e+(-1000000)*(w-u)+(27734631)*c+(2132392)*p+(5596723)*T+(13839870)*z+(3434207)*L+(2396927)*xT+(2306644)*yT):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·linarith only[un,ut,ii,nv,hs,cz,pn,bad,zeroC,zp,ezr,erz]
  ·linarith only[un,ut,ii,nv,hs,cz,pn,bad,zeroC,ezr,erz]
  ·rcases gap with gap|gap
   ·rcases fixed with fixed|fixed
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[ut,nv,en,cz,tight,pn,fixed,lf,xf,bad,zeroC,zpay,zp,ez,erz]
     ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
      ·linarith only[fixed,zero67plus]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,ii,lim,cz,gap,lf,xf,bad,zeroC,zpay,zero67,zp,ez,ezr]
       ·linarith only[ut,ii,en,lim,cz,uv,lf,xf,bad,zeroC,zero67plus,zero67,zp,ez,ezr]
       ·linarith only[un,ut,ii,lim,cz,lf,xf,bad,zeroC,zpay,zero67plus,zero67,zp,ez,ezr]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,hiv,en,lim,cz,lf,xf,bad,zeroC,za,zero67,zp,ezr,erz]
        ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,zeroC,za,zero67,zp,ezr,erz]
       ·linarith only[un,ut,ii,lim,cz,lf,xf,bad,zeroC,zpay,zero67plus,zero67,zp,ez,ezr]
       ·linarith only[un,ut,ii,en,lim,cz,lf,xf,bad,zeroC,zero67plus,zero67,zp,ez,ezr]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,ii,lim,cz,gap,lf,xf,bad,zeroC,zpay,zero67,zp,ez,ezr]
       ·linarith only[ut,nv,rn,en,cz,ur,lf,xf,bad,zeroC,zero67plus,zero67,zp,ezr,erz]
       ·linarith only[ut,ii,nv,rn,en,cz,lf,xf,bad,zeroC,zero67plus,zero67,zp,ezr,erz]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,hiv,en,lim,cz,lf,xf,bad,zeroC,za,zero67,zp,ezr,erz]
        ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,zeroC,za,zero67,zp,ezr,erz]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zeroC,zero67plus,zero67,zp,ezr,erz]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zeroC,zero67plus,zero67,zp,ezr,erz]
      ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,xf,bad,zeroC,zero67plus,zp,ezr,erz]
      ·linarith only[ut,nv,rn,lim,cz,lf,xf,bad,zeroC,zero67plus,zp,ez,ezr,erz]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,ii,lim,cz,gap,lf,xf,bad,zeroC,zpay,zero67,zp,ez,ezr]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,zeroC,zero67plus,zero67,zp,ezr,erz]
       ·linarith only[ut,nv,rn,en,cz,tight,lf,xf,bad,zeroC,zero67plus,zero67,zp,ezr,erz]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,hiv,en,lim,cz,lf,xf,bad,zeroC,za,zero67,zp,ezr,erz]
        ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,zeroC,za,zero67,zp,ezr,erz]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zeroC,zero67plus,zero67,zp,ezr,erz]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zeroC,zero67plus,zero67,zp,ezr,erz]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zeroC,zero67plus,zp,ez,ezr,erz]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zeroC,zero67plus,zp,ez,ezr,erz]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zeroC,zp,ezr,erz]
     ·linarith only[nv,rn,en,cz,tight,ur,floor,fixed67,lf,xf,bad,zeroC,zp,ezr,erz]
   ·rcases hv with hv|hv
    ·rcases fZ with fZ|fZ
     ·rcases zpay with zpay|zpay|zpay
      ·linarith only[fZ,zpay]
      ·linarith only[ut,nv,en,cz,tight,gap,pn,lf,xf,bad,zeroC,fZ,zpay,zp,ez]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fZ,zero67]
       ·linarith only[un,ut,ii,eu,lim,cz,lf,xf,bad,zeroC,zpay,zero67,zp,ez,ezr]
       ·linarith only[ut,ii,lim,cz,hv,gap,lf,xf,bad,zeroC,fZ,zero67,zp,ezr,erz]
       ·linarith only[un,ut,ii,nv,lim,cz,gap,lf,xf,bad,zeroC,zero67,zp,ezr,erz]
       ·linarith only[ut,an,cz,hv,tight,gap,au,lf,xf,bad,zeroC,zero67,zp,ez,erz]
       ·linarith only[un,ut,ii,nv,lim,cz,gap,lf,xf,bad,zeroC,zero67,zp,ezr,erz]
       ·linarith only[un,ut,ii,nv,lim,cz,gap,lf,xf,bad,zeroC,zero67,zp,ezr,erz]
     ·rcases fixed with fixed|fixed
      ·linarith only[fixed,fZ]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[ii,nv,rn,cz,tight,gap,fixed,fixed67,lf,xf,bad,zeroC,zp,ezr,erz]
       ·linarith only[ii,nv,rn,cz,tight,gap,floor,fixed67,lf,xf,bad,zeroC,zp,ezr,erz]
    ·rcases fixed with fixed|fixed
     ·rcases large with large|large
      ·linarith only[nv,en,hv,tight,gap,large,zeroC,ez]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,nv,rn,cz,hv,fixed,lf,xf,bad,large,zeroC,za,zp,ez,ezr]
       ·rcases zpay with zpay|zpay|zpay
        ·linarith only[fixed,zpay]
        ·linarith only[nv,en,hv,gap,zeroC,zpay,za,ez]
        ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
         ·linarith only[fixed,zero67]
         ·linarith only[un,ut,nv,rn,lim,cz,hv,lf,xf,bad,zeroC,zpay,zero67,zp,ezr]
         ·rcases vc with vc|vc
          ·linarith only[un,ut,ii,cz,hv,gap,vc,lf,xf,bad,zeroC,zero67,zp,ezr,erz]
          ·linarith only[ut,ii,en,cz,hv,vc,lf,xf,bad,zeroC,zero67,zp,ezr,erz]
         ·linarith only[un,ut,ii,nv,cz,hv,gap,lf,xf,bad,zeroC,zero67,zp,ezr,erz]
         ·rcases vc with vc|vc
          ·linarith only[ut,ii,cz,gap,vc,fixed,lf,xf,bad,zeroC,za,zero67,zp,ezr,erz]
          ·linarith only[ut,ii,en,cz,vc,lf,xf,bad,zeroC,za,zero67,zp,ezr,erz]
         ·linarith only[un,ut,ii,nv,cz,hv,gap,lf,xf,bad,zeroC,zero67,zp,ezr,erz]
         ·linarith only[un,ut,ii,nv,cz,hv,gap,lf,xf,bad,zeroC,zero67,zp,ezr,erz]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[ii,nv,rn,cz,tight,gap,fixed,fixed67,lf,xf,bad,zeroC,zp,ezr,erz]
      ·linarith only[ii,nv,rn,cz,tight,gap,floor,fixed67,lf,xf,bad,zeroC,zp,ezr,erz]
  ·linarith only[nv,rn,cz,tight,pn,floor,lf,xf,bad,rb,zeroC,ez,ezr,erz]
  ·linarith only[nv,rn,en,cz,tight,floor,lf,xf,bad,rb,zeroC,zp,ez,ezr,erz]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (((r-e)/2)) (8) with csplit0|csplit0
    ·linarith only[nv,stepR,zeroC,ez,kwz,csplit0]
    ·rcases fZ with fZ|fZ
     ·rcases za with za|za|za
      ·linarith only[fZ,za]
      ·rcases lt_or_ge (e) (1) with csplit1|csplit1
       ·linarith only[ut,ii,cz,hv,pn,lf,bad,zeroC,fZ,zp,kz,kwz,csplit1]
       ·rcases lt_or_ge (w) (1) with csplit2|csplit2
        ·linarith only[ut,ii,cz,stepR,hv,pn,lf,bad,zeroC,fZ,zp,csplit0,csplit1,csplit2]
        ·linarith only[ut,nb,so,ii,nv,cz,pn,lf,bad,zeroC,fZ,zp,ez,csplit2]
      ·rcases lt_or_ge (e) (1) with csplit1|csplit1
       ·linarith only[ut,ii,cz,hv,pn,lf,bad,zeroC,fZ,zp,kz,kwz,csplit1]
       ·rcases lt_or_ge (w) (1) with csplit2|csplit2
        ·linarith only[ut,ii,cz,stepR,hv,pn,lf,bad,zeroC,fZ,zp,csplit0,csplit1,csplit2]
        ·linarith only[ut,nb,so,ii,nv,cz,pn,lf,bad,zeroC,fZ,zp,ez,csplit2]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[fixed67,fZ]
      ·rcases lt_or_ge (u) (1) with csplit3|csplit3
       ·rcases lt_or_ge ((T/4)) (1) with csplit4|csplit4
        ·linarith only[tu,fZ,csplit3,csplit4]
        ·rcases lt_or_ge (w) (1) with csplit2|csplit2
         ·linarith only[nb,so,ii,cz,stepR,hv,pn,tu,lf,bad,zeroC,zp,csplit0,csplit3,csplit4,csplit2]
         ·linarith only[nb,so,ii,nv,cz,pn,tu,lf,bad,zeroC,zp,ez,csplit3,csplit4,csplit2]
       ·rcases lt_or_ge ((T/4)) (3) with csplit5|csplit5
        ·linarith only[ii,cz,stepR,hv,au,uk,tu,fixed67,lf,bad,zeroC,zp,ez,csplit0,csplit3,csplit5]
        ·linarith only[ii,cz,stepR,hv,pn,uk,uv,tu,lf,bad,zeroC,zp,ez,csplit0,csplit5]
   ·rcases fZ with fZ|fZ
    ·rcases neg with neg|neg
     ·linarith only[ut,nb,so,ii,cz,hv,neg,pn,au,lf,bad,zeroC,zp,ez]
     ·rcases vc with vc|vc
      ·rcases lt_or_ge (w) (-1) with csplit6|csplit6
       ·rcases lt_or_ge (((r-e)/2)) (8) with csplit0|csplit0
        ·linarith only[ii,nv,stepR,neg,zeroC,ez,csplit0]
        ·linarith only[ut,ii,cz,stepR,neg,vc,pn,lf,bad,zeroC,fZ,zp,csplit6,csplit0]
       ·rcases lt_or_ge (k) (2) with csplit7|csplit7
        ·linarith only[hv,csplit6,csplit7]
        ·linarith only[ut,ii,cz,vc,pn,lf,bad,zeroC,fZ,zp,ez,csplit6,csplit7]
      ·rcases vc2 with vc2|vc2|vc2
       ·linarith only[ut,ii,cz,hv,neg,vc,vc2,pn,lf,bad,zeroC,fZ,zp]
       ·linarith only[ut,nb,so,ii,cz,hv,vc2,pn,au,lf,bad,zeroC,zp,ez]
       ·linarith only[ut,ii,cz,hv,vc,vc2,pn,au,lf,bad,zeroC,zp,ez,kz]
    ·rcases fixed with fixed|fixed
     ·linarith only[fixed,fZ]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[fixed67,fZ]
      ·linarith only[ii,cz,hv,pn,au,fixed67,lf,bad,zeroC,zp,ez,kz,kwz]
  ·linarith only[ut,ii,cz,pn,uk,uv,lf,xf,bad,zeroC,ez,kz,kwz]
  ·linarith only[ut,ii,cz,pn,uk,uv,lf,xf,bad,zeroC,zp,ez,kz,kwz]
 ·intro k r e w a H g c b v i p T u z L xT yT h lev div gh isrc we ff fx cost
  norm_num[Level53] at lev
  subst H
  have zp:=h.cz
  have bi:=h.bi
  have nb:=h.b0
  have so:=h.so
  obtain ⟨re,un,ul,ut,uv,au,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  obtain ⟨_,cz,lf,xf,⟨en,eu⟩,ii,⟨nv,hiv⟩,rn,an,ki,hs,hv1,he1,hp⟩:=h.q
  have lim:=h.limit
  have pn:=h.pay.pos
  have fl:=h.pay.floor
  have pl:=h.pay.pole
  have f0:=h.pay.fixed
  have f1:=h.pay.fixed67
  have f2:=h.pay.large
  have hg:=h.hg
  have cg:=h.hc
  simp only[Mode53.far,Mode53.spec] at cost
  have bucket:=h.bucket gh
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fy:-6*64≤yT∨ -6*64+0*4*(k-r+w)≤yT:=by clear * - cost;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((100100128)*(i-b)+(100100128)*b+(-113899006)*v+(32913748)*k+(60231895)*(r-u)+(-93129563)*e+(-1000000)*(w-u)+(27734631)*c+(152670489)*e+(2132392)*p+(5596723)*T+(-55523226)*g+(13839870)*z+(3434207)*L+(2396927)*xT+(2306644)*yT):=by clear * - contra;omega
  rcases fy with fy|fy
  ·rcases ff with ff|ff
   ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,fy,zp]
   ·rcases fx with fx|fx|fx
    ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,xf,bad,gh,ff,fx,fy,zp]
    ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,xf,bad,gh,ff,fx,fy,zp]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,cm,ff,fx,fy,zp]
  ·rcases ff with ff|ff
   ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,fy,zp]
   ·rcases fx with fx|fx|fx
    ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,xf,bad,gh,ff,fx,fy,zp]
    ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,xf,bad,gh,ff,fx,fy,zp]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,cm,ff,fx,fy,zp]
 ·intro k r e w a H g c b v i p T u z L xT yT h lev gh isrc nk nw nr nl nx cost
  norm_num[Level53] at lev
  subst H
  have zp:=h.cz
  have bi:=h.bi
  have nb:=h.b0
  have so:=h.so
  obtain ⟨re,un,ul,ut,uv,au,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  obtain ⟨_,cz,lf,xf,⟨en,eu⟩,ii,⟨nv,hiv⟩,rn,an,ki,hs,hv1,he1,hp⟩:=h.q
  have lim:=h.limit
  have pn:=h.pay.pos
  have fl:=h.pay.floor
  have pl:=h.pay.pole
  have f0:=h.pay.fixed
  have f1:=h.pay.fixed67
  have f2:=h.pay.large
  have hg:=h.hg
  have cg:=h.hc
  obtain ⟨M,nm,ml,mx,mg0,my0,mz0⟩:=cost
  simp only[Mode53.spec] at my0 mz0
  have step:=h.step gh
  have bucket:=h.bucket gh
  have gdiv:g=64*(g/64):=by clear * - hg;omega
  have cdiv:c=128*(c/128)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have mg:M≤4*g-64∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=64∨ -4*64+2*M≤yT:=by clear * - my0;omega
  have mz:2*64≤g∨M≤64∧ -2*64≤yT∨M≤2*64∧2*64≤L∧0≤xT∧0*64≤yT∨M≤3*64∧2*64≤L∧64≤xT∧7*64≤yT∨4*64≤L∧3*64≤xT∧15*64≤yT:=by
   rcases step with q|q
   ·exact .inr (mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((100100128)*(i-b)+(100100128)*b+(-113899006)*v+(32913748)*k+(60231895)*(r-u)+(-93129563)*e+(-1000000)*(w-u)+(27734631)*c+(152670489)*e+(2132392)*p+(5596723)*T+(-55523226)*g+(13839870)*z+(3434207)*L+(2396927)*xT+(2306644)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,ii,rn,hs,an,en,pn,au,bad,cm,nw,nm,ml,mx,my,mz,zp]
   ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,bad,gh,nw,nm,ml,mx,mz,zp]
   ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,bad,gh,nw,nm,mx,mz,zp]
   ·rcases mg with mg|mg
    ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,bad,nw,nm,ml,mg,mz,zp]
    ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,bad,gh,nw,nm,mx,mg,mz,zp]
   ·linarith only[ut,nb,so,rn,an,en,cz,isrc,pn,au,bad,rb,cm,nw,nm,ml,mx,mz,zp]
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·rcases mg with mg|mg
     ·linarith only[ut,nb,so,ii,en,isrc,pn,uv,bad,cm,nk,nm,ml,mx,mg,my,mz,zp]
     ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
      ·linarith only[cm,cdiv,mz,csplit0]
      ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,cm,cdiv,nk,nm,mx,mg,my,zp,csplit0]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nk,nm,ml,mx,mz,zp]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nk,nm,mx,mz,zp]
   ·linarith only[ut,nb,so,ii,en,cz,isrc,pn,uv,bad,gh,nk,nm,ml,mx,mz,zp]
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nk,nm,mg,my,mz,zp]
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nk,nm,ml,mx,mg,my,mz,zp]
    ·rcases lt_or_ge ((g/64)) (2) with csplit1|csplit1
     ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,gdiv,cm,nk,mg,mz,zp,csplit1]
     ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
      ·linarith only[gdiv,cm,cdiv,csplit1,csplit0]
      ·rcases my with my|my
       ·linarith only[gdiv,my,csplit1]
       ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,cm,cdiv,nk,nm,mx,mg,my,zp,csplit0]
 ·intro k r e w a H g c b v i p T u z L xT yT h lev div high cost
  norm_num[Level53] at lev
  subst H
  have zp:=h.cz
  have bi:=h.bi
  have nb:=h.b0
  have so:=h.so
  obtain ⟨re,un,ul,ut,uv,au,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  obtain ⟨_,cz,lf,xf,⟨en,eu⟩,ii,⟨nv,hiv⟩,rn,an,ki,hs,hv1,he1,hp⟩:=h.q
  have lim:=h.limit
  have pn:=h.pay.pos
  have fl:=h.pay.floor
  have pl:=h.pay.pole
  have f0:=h.pay.fixed
  have f1:=h.pay.fixed67
  have f2:=h.pay.large
  have hg:=h.hg
  have cg:=h.hc
  obtain ⟨gh,isrc,hw,we,w2,w5⟩:=high
  have lit:=h.pay.litH (by have hb:=h.q.hH;clear * - hb gh;omega) hw we
  unfold Light54.SH Light54.HighLimit at lit
  have mp:=h.pay.mid (by have hb:=h.q.hH;clear * - hb gh;omega)
  have dp:=h.pay.direct (by have hb:=h.q.hH;clear * - hb gh;omega)
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  simp only[Mode53.spec] at rest
  unfold Main at one
  simp only[Mode53.spec] at one
  have step:=h.step gh
  have bucket:=h.bucket gh
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have gdiv:g=64*(g/64):=by clear * - hg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  have first:g=64∨ -4*64≤yT:=by clear * - rest step;omega
  have ma:2*64≤g∨4*(k-r+w)=0*64∧0≤L∧ -64≤xT∧ -6*64≤yT∨4*(k-r+w)=1*64∧0≤xT∧ -6*64≤yT∨4*(k-r+w)=2*64∧0≤L∧ -6*64≤yT∨4*(k-r+w)=3*64∧0*64≤yT∨4*(k-r+w)=4*64∧0≤L∧ -64≤xT∧3*64≤yT∨4*(k-r+w)=5*64∧0≤xT∧ -2*64≤yT∨4*(k-r+w)=6*64∧0≤L∧ -6*64≤yT∨7*64≤4*(k-r+w)∧ -6*64≤yT:=by
   rcases step with q|q
   ·right;simpa only [and_true] using one q
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((100100128)*(i-b)+(100100128)*b+(-113899006)*v+(32913748)*k+(60231895)*(r-u)+(-93129563)*e+(-1000000)*(w-u)+(27734631)*c+(152670489)*e+(2132392)*p+(5596723)*T+(-55523226)*g+(13839870)*z+(3434207)*L+(2396927)*xT+(2306644)*yT):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases first with first|first
   ·linarith only[first,ma]
   ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,cm,first,ma,zp]
  ·linarith only[ut,nb,so,nv,an,en,cz,wh,we,pn,au,bad,gh,ma,zp]
  ·linarith only[ut,nb,so,nv,an,en,cz,wh,we,pn,au,lf,bad,gh,ma,zp]
  ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,xf,bad,gh,ma,zp]
  ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,lf,xf,bad,gh,ma,zp]
  ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,bad,gh,ma,zp]
  ·rcases lt_or_ge ((g/64)) (2) with csplit6|csplit6
   ·rcases lt_or_ge (i) (1) with csplit3|csplit3
    ·rcases lt_or_ge (k) (42) with csplit7|csplit7
     ·linarith only[nb,so,nv,an,we,gh,ma,csplit7,csplit3]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·rcases lt_or_ge (((r-e)/2)) (23) with csplit5|csplit5
        ·linarith only[ut,ii,an,cz,stepR,hv,we,pn,au,lf,bad,gh,ma,zp,csplit7,csplit5]
        ·linarith only[ut,nb,so,ii,en,stepR,pn,lf,bad,gdiv,cm,isrc,ma,zp,csplit0,csplit5,csplit6]
       ·rcases lt_or_ge (w) (85) with csplit8|csplit8
        ·linarith only[ut,ii,en,cz,hv,we,pn,au,lf,bad,gh,ma,zp,csplit0,csplit8]
        ·linarith only[ut,nb,so,nv,en,we,pn,ul,au,lf,bad,cm,isrc,ma,zp,csplit8]
      ·linarith only[ut,nb,so,ii,cz,hv,we,pn,au,lf,bad,gh,isrc,ma,zp]
    ·rcases lt_or_ge (k) (41) with csplit9|csplit9
     ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit9]
     ·linarith only[un,ut,hiv,cz,we,pn,au,lf,bad,gh,isrc,ma,zp,csplit3,csplit9]
   ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,bad,gdiv,cm,ma,zp,csplit6]
  ·rcases lt_or_ge ((g/64)) (2) with csplit6|csplit6
   ·rcases lit0 with lit0|lit0|lit0
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[fixed67,lit0]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·linarith only[ii,nv,en,we,w2,w5,floor,fixed67,xf,bad,gdiv,cm,ma,zp,csplit0,csplit6]
       ·linarith only[en,hv,we,w5,au,floor,fixed67,xf,bad,gdiv,cm,isrc,ma,zp,csplit0,csplit6]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·linarith only[ii,nv,en,hv,w2,w5,floor,fixed67,xf,bad,gdiv,cm,ma,zp,csplit0,csplit6]
       ·linarith only[nv,hv,au,csplit0]
    ·rcases fixed with fixed|fixed
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (w) (86) with csplit11|csplit11
       ·rcases lt_or_ge (p) (195) with csplit12|csplit12
        ·rcases lt_or_ge (i) (1) with csplit3|csplit3
         ·linarith only[an,lit0,ma,csplit11,csplit12,csplit3]
         ·linarith only[un,ut,an,cz,we,au,lit0,xf,bad,gh,isrc,ma,zp,csplit11,csplit3]
        ·rcases hv with hv|hv
         ·rcases lt_or_ge (k) (55) with csplit13|csplit13
          ·rcases lt_or_ge (((r-e)/2)) (22) with csplit14|csplit14
           ·linarith only[un,ut,ii,an,cz,stepR,we,au,xf,bad,gh,ma,zp,csplit11,csplit12,csplit14]
           ·linarith only[en,stepR,ma,csplit11,csplit13,csplit14]
          ·linarith only[un,ut,ii,en,hv,we,au,lit0,xf,bad,cm,ma,zp,csplit12,csplit13]
         ·linarith only[ut,ii,cz,hv,we,w2,fixed,lit0,xf,bad,gh,isrc,ma,zp,csplit11]
       ·rcases lit10 with lit10|lit10|lit10|lit10
        ·linarith only[fixed,lit10]
        ·rcases lt_or_ge (p) (159) with csplit10|csplit10
         ·linarith only[nv,hiv,eu,we,lit0,lit10,lit2,gdiv,ma,csplit6,csplit10]
         ·rcases lt_or_ge (v) (1) with csplit15|csplit15
          ·rcases lt_or_ge (i) (1) with csplit3|csplit3
           ·linarith only[we,w5,lit10,lit2,gdiv,csplit6,csplit11,csplit3]
           ·linarith only[ut,eu,we,fixed,lit2,xf,bad,gdiv,cm,ma,zp,csplit6,csplit10,csplit11,csplit15,csplit3]
          ·linarith only[hiv,we,w2,lit10,gdiv,csplit6,csplit11,csplit15]
        ·rcases lt_or_ge (v) (1) with csplit15|csplit15
         ·rcases lt_or_ge (i) (1) with csplit3|csplit3
          ·rcases lt_or_ge (e) (1) with csplit4|csplit4
           ·rcases lt_or_ge (w) (87) with csplit17|csplit17
            ·rcases lt_or_ge (p) (190) with csplit18|csplit18
             ·linarith only[we,lit10,lit2,gdiv,ma,csplit6,csplit3,csplit4,csplit17,csplit18]
             ·linarith only[ut,ii,we,fixed,lit2,xf,bad,gdiv,cm,ma,zp,csplit6,csplit11,csplit15,csplit4,csplit18]
            ·linarith only[ut,ii,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,zp,csplit6,csplit15,csplit4,csplit17]
           ·linarith only[ut,we,w5,fixed,lit10,xf,bad,gdiv,cm,ma,zp,csplit6,csplit11,csplit15,csplit3,csplit4]
          ·linarith only[ut,eu,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,zp,csplit6,csplit11,csplit15,csplit3]
         ·linarith only[ut,ii,we,w2,fixed,lit10,lit2,xf,bad,gdiv,cm,isrc,ma,zp,csplit6,csplit15]
        ·rcases hv with hv|hv
         ·rcases lt_or_ge (i) (1) with csplit3|csplit3
          ·rcases lt_or_ge (e) (1) with csplit4|csplit4
           ·linarith only[ut,ii,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,zp,csplit6,csplit4,csplit11]
           ·rcases lt_or_ge (k) (54) with csplit19|csplit19
            ·linarith only[w5,gdiv,ma,csplit6,csplit3,csplit4,csplit11,csplit19]
            ·linarith only[ut,ii,hv,we,au,fixed,lit10,xf,bad,cm,ma,zp,csplit4,csplit11,csplit19]
          ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,zp,csplit6,csplit3,csplit11]
         ·rcases lt_or_ge (v) (1) with csplit15|csplit15
          ·rcases lt_or_ge (i) (1) with csplit3|csplit3
           ·rcases lt_or_ge (e) (1) with csplit4|csplit4
            ·linarith only[hv,we,lit2,gdiv,csplit6,csplit4,csplit11]
            ·rcases lt_or_ge (k) (54) with csplit19|csplit19
             ·linarith only[hv,we,w5,gdiv,ma,csplit6,csplit3,csplit4,csplit19]
             ·linarith only[ut,ii,cz,hv,we,fixed,lit10,xf,bad,cm,ma,zp,csplit15,csplit4,csplit19]
           ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,zp,csplit6,csplit15,csplit3]
          ·linarith only[ut,ii,hv,we,w2,fixed,lit10,xf,bad,gdiv,cm,isrc,ma,zp,csplit6,csplit15]
      ·rcases lt_or_ge (e) (1) with csplit4|csplit4
       ·linarith only[ii,lit2,isrc,csplit4]
       ·rcases lt_or_ge (i) (1) with csplit3|csplit3
        ·rcases hv with hv|hv
         ·rcases lt_or_ge (k) (54) with csplit19|csplit19
          ·linarith only[nv,w2,w5,gdiv,ma,csplit6,csplit3,csplit4,csplit19]
          ·linarith only[ut,ii,an,hv,we,au,lit0,xf,bad,gdiv,cm,ma,zp,csplit6,csplit4,csplit19]
         ·rcases lt_or_ge (v) (1) with csplit15|csplit15
          ·rcases lt_or_ge (k) (54) with csplit19|csplit19
           ·linarith only[hv,we,w5,gdiv,ma,csplit6,csplit3,csplit4,csplit19]
           ·linarith only[ut,ii,hv,we,fixed,lit0,xf,bad,gdiv,cm,ma,zp,csplit6,csplit4,csplit15,csplit19]
          ·linarith only[ut,hv,we,w2,au,lit0,xf,bad,gdiv,cm,isrc,ma,zp,csplit6,csplit4,csplit15]
        ·linarith only[hiv,eu,lit2,csplit3]
      ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,zp,csplit6]
     ·rcases fixed67 with fixed67|fixed67
      ·rcases lt_or_ge (i) (1) with csplit3|csplit3
       ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,xf,bad,gdiv,cm,ma,zp,csplit3,csplit6]
       ·linarith only[ut,nv,we,w2,w5,fixed,fixed67,xf,bad,gdiv,cm,isrc,ma,zp,csplit3,csplit6]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·linarith only[ii,nv,en,we,w2,w5,fixed67,lit0,xf,bad,gdiv,cm,ma,zp,csplit0,csplit6]
       ·linarith only[ii,en,we,w5,au,fixed67,lit0,xf,bad,gdiv,cm,isrc,ma,zp,csplit0,csplit6]
    ·rcases fixed with fixed|fixed
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (w) (86) with csplit11|csplit11
       ·rcases lt_or_ge (i) (1) with csplit3|csplit3
        ·rcases lt_or_ge (k) (54) with csplit19|csplit19
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·linarith only[nv,we,w2,w5,lit2,gdiv,ma,csplit6,csplit3,csplit19]
          ·linarith only[nv,w2,w5,lit2,gdiv,ma,csplit6,csplit3,csplit19]
          ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,zp,csplit6]
         ·rcases lt_or_ge (e) (1) with csplit4|csplit4
          ·rcases lt_or_ge (p) (215) with csplit20|csplit20
           ·linarith only[hv,we,lit0,gh,isrc,ma,csplit19,csplit11,csplit4,csplit20]
           ·rcases lt_or_ge (k) (55) with csplit13|csplit13
            ·rcases lt_or_ge (((r-e)/2)) (22) with csplit14|csplit14
             ·linarith only[an,stepR,we,gh,ma,csplit19,csplit4,csplit14]
             ·linarith only[en,stepR,ma,csplit11,csplit13,csplit14]
            ·linarith only[ut,ii,en,cz,hv,we,au,lit0,xf,bad,cm,ma,zp,csplit11,csplit13]
          ·linarith only[ut,ii,an,cz,hv,we,au,lit0,xf,bad,ma,zp,csplit19,csplit11,csplit4]
        ·linarith only[un,ut,an,cz,we,au,lit0,xf,bad,gh,isrc,ma,zp,csplit3,csplit11]
       ·rcases lt_or_ge (i) (1) with csplit3|csplit3
        ·rcases lt_or_ge (k) (54) with csplit19|csplit19
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·linarith only[nv,we,w2,w5,lit2,gdiv,ma,csplit6,csplit3,csplit19]
          ·linarith only[nv,w2,w5,lit2,gdiv,ma,csplit6,csplit3,csplit19]
          ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,zp,csplit6]
         ·linarith only[ut,ii,en,hv,we,fixed,lit0,xf,bad,gdiv,cm,ma,zp,csplit6,csplit19,csplit11]
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·linarith only[fixed,lit10]
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·rcases lt_or_ge (p) (159) with csplit10|csplit10
           ·linarith only[hiv,eu,hv,we,lit0,lit10,lit2,gdiv,ma,csplit6,csplit10]
           ·linarith only[ut,eu,hv,we,fixed,lit2,xf,bad,gdiv,cm,ma,zp,csplit6,csplit3,csplit10,csplit11]
          ·linarith only[eu,hv,lit2,csplit3]
          ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,zp,csplit6]
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,zp,csplit6,csplit11,csplit3]
          ·linarith only[eu,hv,lit2,csplit3]
          ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,zp,csplit6]
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,zp,csplit6,csplit3,csplit11]
          ·linarith only[eu,hv,lit2,csplit3]
          ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,zp,csplit6]
      ·rcases lt_or_ge (v) (1) with csplit15|csplit15
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·rcases lt_or_ge (i) (1) with csplit3|csplit3
         ·rcases lt_or_ge (k) (54) with csplit19|csplit19
          ·linarith only[hv,we,w5,lit2,gdiv,ma,csplit6,csplit3,csplit19]
          ·linarith only[ut,ii,en,cz,hv,we,fixed,lit0,xf,bad,cm,ma,zp,csplit15,csplit19]
         ·rcases lt_or_ge (p) (159) with csplit10|csplit10
          ·linarith only[hiv,eu,hv,we,lit0,lit2,gdiv,ma,csplit6,csplit3,csplit10]
          ·linarith only[ut,hiv,hv,we,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,zp,csplit6,csplit3,csplit10]
        ·rcases lt_or_ge (i) (1) with csplit3|csplit3
         ·rcases lt_or_ge (k) (54) with csplit19|csplit19
          ·linarith only[hv,we,w5,lit2,gdiv,ma,csplit6,csplit3,csplit15,csplit19]
          ·linarith only[ut,ii,cz,hv,we,fixed,lit0,lit2,xf,bad,cm,ma,zp,csplit15,csplit19]
         ·linarith only[hiv,eu,lit2,csplit3]
        ·linarith only[ut,nv,en,hv,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,zp,csplit6]
       ·linarith only[ut,ii,hv,we,w2,au,lit0,xf,bad,gdiv,cm,isrc,ma,zp,csplit6,csplit15]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,xf,bad,gdiv,cm,isrc,ma,zp,csplit6]
      ·linarith only[ii,en,we,w2,w5,au,fixed67,lit0,xf,bad,gdiv,cm,isrc,ma,zp,csplit6]
   ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,xf,bad,gdiv,cm,ma,zp,csplit6]
  ·rcases lt_or_ge ((g/64)) (2) with csplit6|csplit6
   ·rcases lit0 with lit0|lit0|lit0
    ·rcases fixed with fixed|fixed
     ·linarith only[fixed,lit0]
     ·rcases lt_or_ge (u) (1) with csplit0|csplit0
      ·linarith only[nv,en,we,w2,w5,floor,fixed,lf,xf,bad,gdiv,cm,isrc,ma,zp,csplit0,csplit6]
      ·linarith only[ii,en,we,w5,au,floor,fixed,lf,xf,bad,gdiv,cm,isrc,ma,zp,csplit0,csplit6]
    ·rcases fixed with fixed|fixed
     ·linarith only[ut,nv,en,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,ma,zp,csplit6]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,ma,zp,csplit6]
      ·linarith only[ii,nv,en,we,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,ma,zp,csplit6]
    ·rcases fixed with fixed|fixed
     ·linarith only[ut,nv,en,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,ma,zp,csplit6]
     ·linarith only[ii,we,w2,w5,au,uv,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,ma,zp,csplit6]
   ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,gdiv,cm,ma,zp,csplit6]


end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 B6407NativePlace
set_option maxRecDepth 7800
-- Keep memory bounded by checking one long certificate at a time.
set_option Elab.async false
set_option maxHeartbeats 45000000 in
theorem payP2048wx72 : Eligible53 .p 2048 ⟨120000128,20000128,-136999936,3000016,151000032,-148999968,-16226458,7119978,160368828,50000032,7582785,40000032,-78999936,0,5130342,4724798,7552506⟩:=by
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
  have ax:2*(a/2)≤a∧a≤2*(a/2)+1:=by clear * - an;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have large:8*k-4*w-34-31*i≤0∨5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u):=by clear * - f2;omega
  have zpay:1≤T∨8*k-4*w-34-31*i+a+e≤ -1∨5*(8*k-4*w+a+e)-40*r+10*a-2≤3*(p+34+31*i):=by clear * - pl z0;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  have zeroC:=cost
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((120000128)*(i-b)+(20000128)*b+(-136999936)*v+(3000016)*k+(151000032)*(r-u)+(-148999968)*e+(-16226458)*(w-u)+(7119978)*(2*(a/2)+2*T-2*u)+(160368828)*c+(7582785)*p+(40000032)*T+(5130342)*L+(4724798)*xT+(7552506)*yT):=by clear * - contra;omega
  rcases lt_or_ge ((a/2)) (0) with csplit0|csplit0
  ·linarith only[an,ax,csplit0]
  ·rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
   ·linarith only[un,ut,bi,so,ii,nv,rn,cz,pn,bad,zeroC,ezr,erz,csplit0]
   ·linarith only[un,ut,bi,so,ii,nv,rn,cz,pn,bad,zeroC,ezr,erz,csplit0]
   ·rcases fixed with fixed|fixed
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[ut,bi,nv,en,cz,hz,tight,pn,fixed,lf,xf,bad,zeroC,zpay,ax,lev,ez]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[ut,bi,nv,hiv,rn,lim,cz,lf,xf,bad,zeroC,zpay,zero67,ax,lev,ez,ezr]
      ·linarith only[ut,bi,nv,hiv,en,lim,cz,hz,fixed,lf,xf,bad,zeroC,zpay,zero67,ax,lev]
      ·linarith only[ut,bi,nv,hiv,rn,lim,cz,lf,xf,bad,zeroC,zero67,ax,lev,ez,ezr]
      ·linarith only[ut,bi,nv,hiv,rn,en,cz,hz,tight,lf,xf,bad,zeroC,zero67,ax,lev,ezr]
      ·linarith only[ut,bi,nv,hiv,rn,lim,cz,hz,lf,xf,bad,zeroC,zero67,ax,lev,ez,ezr]
      ·linarith only[ut,bi,nv,hiv,rn,lim,cz,hz,lf,xf,bad,zeroC,zero67,ax,lev,ez,ezr]
    ·linarith only[bi,nv,rn,en,cz,hz,tight,floor,fixed,lf,xf,bad,zeroC,ax,lev,ez,ezr]
   ·linarith only[bi,nv,en,cz,hz,tight,ul,floor,lf,xf,bad,rb,zeroC,ax,lev,ez,ezr]
   ·rcases fixed with fixed|fixed
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[ut,bi,nv,en,cz,hz,tight,pn,fixed,lf,xf,bad,zeroC,zpay,ax,lev,ez]
     ·rcases za with za|za|za
      ·linarith only[fixed,za]
      ·linarith only[ut,bi,nv,hiv,rn,lim,cz,lf,xf,bad,zeroC,zpay,za,ax,lev,ez,ezr]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[ut,bi,nv,hiv,rn,lim,cz,lf,xf,bad,zeroC,zpay,zero67,ax,lev,ez,ezr]
       ·linarith only[ut,bi,nv,hiv,en,lim,cz,hz,fixed,lf,xf,bad,zeroC,zpay,zero67,ax,lev]
       ·linarith only[ut,bi,nv,hiv,rn,lim,cz,lf,xf,bad,zeroC,zero67,ax,lev,ez,ezr]
       ·linarith only[ut,bi,nv,hiv,en,cz,hz,fixed,lf,xf,bad,zeroC,za,zero67,ax,lev,ezr]
       ·linarith only[ut,bi,nv,hiv,rn,lim,cz,hz,lf,xf,bad,zeroC,zero67,ax,lev,ez,ezr]
       ·linarith only[ut,bi,nv,hiv,rn,lim,cz,hz,lf,xf,bad,zeroC,zero67,ax,lev,ez,ezr]
    ·linarith only[bi,nv,rn,en,cz,hz,tight,floor,fixed,lf,xf,bad,zeroC,ax,lev,ez,ezr]
   ·linarith only[ut,bi,so,nv,cz,pn,au,uk,floor,lf,bad,zeroC,ax,lev,ez,kwz]
   ·linarith only[ut,bi,so,nv,cz,pn,au,uk,floor,lf,xf,bad,zeroC,ax,lev,ez,kwz]
   ·linarith only[ut,bi,so,ii,nv,cz,pn,au,uk,lf,xf,bad,zeroC,ax,lev,ez,kwz]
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
  have ax:2*(a/2)≤a∧a≤2*(a/2)+1:=by clear * - an;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fy:-6*H≤yT∨ -6*H+1*4*(k-r+w)≤yT:=by clear * - cost;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((120000128)*(i-b)+(20000128)*b+(-136999936)*v+(3000016)*k+(151000032)*(r-u)+(-148999968)*e+(-16226458)*(w-u)+(7119978)*(2*(a/2)+2*T-2*u)+(160368828)*c+(50000032)*e+(7582785)*p+(40000032)*T+(-78999936)*g+(5130342)*L+(4724798)*xT+(7552506)*yT):=by clear * - contra;omega
  rcases fy with fy|fy
  ·rcases ff with ff|ff
   ·linarith only[ut,bi,so,hiv,eu,cz,we,pn,ul,au,uv,lf,xf,bad,gh,ff,fy,ax,lev]
   ·rcases fx with fx|fx|fx
    ·linarith only[ut,bi,so,nv,hiv,an,eu,cz,pn,au,lf,xf,bad,gh,ff,fx,fy,ax,lev]
    ·linarith only[ut,bi,so,hiv,an,eu,cz,we,pn,au,xf,bad,gh,ff,fx,fy,ax,lev]
    ·linarith only[ut,bi,nv,hiv,an,eu,cz,we,au,floor,lf,xf,bad,gh,ff,fx,fy,ax,lev]
  ·rcases ff with ff|ff
   ·linarith only[un,ut,bi,nv,hiv,an,eu,cz,pn,uk,floor,lf,xf,bad,gh,ff,fy,ax,lev]
   ·rcases fx with fx|fx|fx
    ·linarith only[ut,bi,so,nv,hiv,an,eu,cz,pn,au,lf,xf,bad,gh,ff,fx,fy,ax,lev]
    ·linarith only[ut,bi,so,hiv,an,eu,cz,we,pn,au,xf,bad,gh,ff,fx,fy,ax,lev]
    ·linarith only[ut,bi,nv,hiv,an,eu,cz,we,au,floor,lf,xf,bad,gh,ff,fx,fy,ax,lev]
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
  have ax:2*(a/2)≤a∧a≤2*(a/2)+1:=by clear * - an;omega
  have mg:M≤4*g-H∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=H∨ -2*H+2*M≤yT:=by clear * - my0;omega
  have mz:2*H≤g∨M≤H∧ -4*H≤yT∨M≤2*H∧2*H≤L∧0≤xT∧1*H≤yT∨M≤3*H∧2*H≤L∧H≤xT∧6*H≤yT∨4*H≤L∧3*H≤xT∧6*H≤yT:=by
   rcases step with q|q
   ·exact .inr (mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((120000128)*(i-b)+(20000128)*b+(-136999936)*v+(3000016)*k+(151000032)*(r-u)+(-148999968)*e+(-16226458)*(w-u)+(7119978)*(2*(a/2)+2*T-2*u)+(160368828)*c+(50000032)*e+(7582785)*p+(40000032)*T+(-78999936)*g+(5130342)*L+(4724798)*xT+(7552506)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz,lev]
    ·linarith only[ut,bi,so,nv,hiv,an,eu,pn,au,bad,cm,nk,nl,nm,ml,mx,my,mz,ax,lev]
   ·linarith only[ut,bi,so,nv,hiv,an,eu,cz,pn,au,bad,gh,nk,nm,ml,mx,mz,ax,lev]
   ·linarith only[ut,bi,so,nv,hiv,an,eu,cz,pn,au,bad,gh,nk,nm,mx,mz,ax,lev]
   ·linarith only[ut,bi,so,nv,hiv,an,eu,cz,pn,au,bad,gh,nk,nm,ml,mx,mz,ax,lev]
   ·linarith only[ut,bi,so,hiv,rn,an,eu,cz,pn,au,bad,rb,cm,nw,nm,ml,mx,mz,ax,lev]
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[my,mz,lev]
     ·linarith only[ut,bi,so,nv,hiv,eu,pn,ul,au,bad,cm,nk,nm,ml,mx,mg,my,mz,ax,lev]
    ·rcases my with my|my
     ·linarith only[my,mz,lev]
     ·linarith only[ut,bi,so,hiv,rn,eu,pn,au,ue,bad,rb,cm,nw,mx,mg,my,mz,ax,lev]
   ·linarith only[ut,bi,so,nv,hiv,eu,cz,pn,ul,au,bad,gh,nk,nm,ml,mx,mz,ax,lev]
   ·linarith only[ut,bi,so,nv,hiv,eu,cz,pn,ul,au,bad,gh,nk,nm,mx,mz,ax,lev]
   ·rcases mg with mg|mg
    ·linarith only[ut,bi,so,nv,hiv,eu,cz,pn,ul,au,bad,nk,nm,ml,mx,mg,mz,ax,lev]
    ·linarith only[gh,mg,mz,lev]
   ·rcases mg with mg|mg
    ·linarith only[ut,bi,so,nv,hiv,eu,cz,pn,ul,au,bad,cm,nk,nm,mg,mz,ax,lev]
    ·linarith only[ut,bi,so,hiv,rn,eu,cz,pn,au,ue,bad,rb,cm,nw,mg,mz,ax,lev]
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
  have ax:2*(a/2)≤a∧a≤2*(a/2)+1:=by clear * - an;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have first:g=H∨ -2*H≤yT:=by clear * - rest step;omega
  have ma:2*H≤g∨4*(k-r+w)=0*H∧0≤L∧ -H≤xT∧ -6*H≤yT∨4*(k-r+w)=1*H∧0≤xT∧ -6*H≤yT∨4*(k-r+w)=2*H∧0≤L∧ -6*H≤yT∨4*(k-r+w)=3*H∧ -3*H≤yT∨4*(k-r+w)=4*H∧0≤L∧ -H≤xT∧ -2*H≤yT∨4*(k-r+w)=5*H∧0≤xT∧0*H≤yT∨4*(k-r+w)=6*H∧0≤L∧0*H≤yT∨7*H≤4*(k-r+w)∧ -6*H≤yT:=by
   rcases step with q|q
   ·right;simpa only [and_true] using one q
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((120000128)*(i-b)+(20000128)*b+(-136999936)*v+(3000016)*k+(151000032)*(r-u)+(-148999968)*e+(-16226458)*(w-u)+(7119978)*(2*(a/2)+2*T-2*u)+(160368828)*c+(50000032)*e+(7582785)*p+(40000032)*T+(-78999936)*g+(5130342)*L+(4724798)*xT+(7552506)*yT):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases first with first|first
   ·linarith only[first,ma,lev]
   ·linarith only[ut,bi,so,nv,hiv,an,eu,we,w2,pn,au,lf,xf,bad,cm,first,ma,ax,lev]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma,lev]
  ·linarith only[ut,so,nv,hiv,an,eu,cz,wh,we,pn,au,lf,bad,gh,ma,ax,lev]
  ·linarith only[ut,bi,so,nv,hiv,an,eu,cz,we,pn,au,xf,bad,gh,ma,ax,lev]
  ·linarith only[ut,bi,so,nv,hiv,an,eu,cz,we,pn,au,lf,xf,bad,gh,ma,ax,lev]
  ·linarith only[ut,bi,so,nv,hiv,an,eu,cz,we,pn,au,bad,gh,ma,ax,lev]
  ·linarith only[ut,bi,so,nv,hiv,an,eu,cz,we,pn,au,lf,bad,gh,ma,ax,lev]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[ut,bi,so,nv,an,eu,we,w2,w5,au,fixed67,xf,bad,cm,ma,ax,lev]
   ·linarith only[ut,bi,nv,hiv,an,eu,w2,w5,pn,au,lit0,xf,bad,cm,ma,ax,lev]
   ·linarith only[ut,bi,nv,hiv,eu,we,w2,w5,pn,au,lit0,xf,bad,cm,ma,ax,lev]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·rcases first with first|first
     ·linarith only[ut,bi,nv,an,en,cz,w2,w5,au,fixed67,lf,xf,bad,isrc,first,ma,ax,lev]
     ·linarith only[ut,bi,so,nv,an,eu,we,w2,w5,au,fixed67,lf,xf,bad,cm,first,ma,ax,lev]
   ·rcases first with first|first
    ·linarith only[ut,bi,nv,hiv,an,eu,w2,w5,au,lit0,lf,xf,bad,cm,first,ma,ax,lev]
    ·linarith only[ut,bi,nv,hiv,an,eu,w2,w5,pn,au,lit0,lf,xf,bad,cm,first,ma,ax,lev]
   ·rcases first with first|first
    ·linarith only[ut,bi,nv,hiv,eu,we,w2,w5,au,lit0,lf,xf,bad,cm,first,ma,ax,lev]
    ·linarith only[ut,bi,nv,hiv,eu,we,w2,w5,pn,au,lit0,lf,xf,bad,cm,first,ma,ax,lev]

set_option maxHeartbeats 45000000 in
theorem payP64cx72 : Eligible53 .p 64 ⟨100600128,100600128,-199699936,23371421,76662627,-99949968,-24196108,0,8760556,153456519,2627840,4775995,-36537324,0,2041006,940556,4271947⟩:=by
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
  have stepD:k-r+w=16*((k-r+w)/16):=by clear * - div;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have source:i≤0∨e=0:=by clear * - s0 hiv nv ii;omega
  have gap:e≤0∨w+1≤r:=by clear * - g0 en eu;omega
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
  have bad:0≤ -1-((100600128)*(i-b)+(100600128)*b+(-199699936)*v+(23371421)*k+(76662627)*(r-u)+(-99949968)*e+(-24196108)*(w-u)+(8760556)*c+(2627840)*p+(4775995)*T+(2041006)*L+(940556)*xT+(4271947)*yT):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·linarith only[un,ut,ii,nv,hs,cz,pn,bad,zeroC,ezr,erz]
  ·linarith only[un,ut,ii,nv,hs,cz,pn,bad,zeroC,ezr,erz]
  ·rcases fZ with fZ|fZ
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fZ,zpay]
    ·linarith only[ut,nv,hiv,cz,hz,tight,pn,lf,xf,bad,zeroC,fZ,zpay,ez]
    ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
     ·linarith only[fZ,zero67plus]
     ·linarith only[un,ut,ii,en,lim,cz,lf,xf,bad,zeroC,zpay,zero67plus,ez,ezr]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fZ,zero67]
      ·linarith only[un,ut,ii,hiv,lim,cz,lf,xf,bad,zeroC,zpay,zero67,ez,ezr]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zeroC,zero67plus,zero67,ezr,erz]
      ·linarith only[un,ut,rn,en,cz,lf,xf,bad,zeroC,zero67plus,zero67,ezr,erz]
      ·rcases za with za|za|za
       ·linarith only[fZ,za]
       ·linarith only[un,ut,hiv,en,lim,cz,lf,xf,bad,zeroC,za,zero67,ezr,erz]
       ·linarith only[ut,hiv,en,cz,hz,lf,xf,bad,zeroC,fZ,za,zero67,ezr,erz]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zeroC,zero67plus,zero67,ezr,erz]
      ·linarith only[ut,hiv,rn,en,lim,cz,hz,lf,xf,bad,zeroC,zero67,ezr,erz]
     ·linarith only[ut,nv,hiv,en,lim,cz,floor,lf,xf,bad,zeroC,fZ,zero67plus,erz]
     ·linarith only[ut,rn,en,lim,cz,lf,xf,bad,zeroC,zero67plus,ez,ezr,erz]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fZ,zero67]
      ·linarith only[un,ut,ii,hiv,lim,cz,lf,xf,bad,zeroC,zpay,zero67,ez,ezr]
      ·linarith only[ut,hiv,en,cz,hz,lf,xf,bad,zeroC,fZ,zero67plus,zero67,ezr,erz]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zeroC,zero67plus,zero67,ezr,erz]
      ·rcases za with za|za|za
       ·linarith only[fZ,za]
       ·linarith only[un,ut,hiv,en,lim,cz,lf,xf,bad,zeroC,za,zero67,ezr,erz]
       ·linarith only[ut,hiv,en,cz,hz,lf,xf,bad,zeroC,fZ,za,zero67,ezr,erz]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zeroC,zero67plus,zero67,ezr,erz]
      ·linarith only[ut,hiv,rn,en,lim,cz,hz,lf,xf,bad,zeroC,zero67,ezr,erz]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zeroC,zero67plus,ezr,erz]
     ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zeroC,zero67plus,ez,ezr,erz]
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,fZ]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zeroC,ezr,erz]
     ·linarith only[nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,xf,bad,zeroC,ezr,erz]
  ·linarith only[un,rn,an,en,cz,pn,floor,lf,xf,bad,rb,zeroC,ezr,erz]
  ·rcases fixed with fixed|fixed
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fixed,zpay]
    ·linarith only[ut,nv,hiv,cz,hz,tight,pn,fixed,lf,xf,bad,zeroC,zpay,ez]
    ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
     ·linarith only[fixed,zero67]
     ·linarith only[un,ut,ii,hiv,lim,cz,lf,xf,bad,zeroC,zpay,zero67,ez,ezr]
     ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,xf,bad,zeroC,zpay,zero67,erz]
     ·linarith only[ut,hiv,rn,en,lim,cz,lf,xf,bad,zeroC,zero67,ezr,erz]
     ·linarith only[ut,nv,hiv,rn,en,cz,tight,lf,xf,bad,zeroC,zero67,ezr,erz]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zeroC,zero67,ezr,erz]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zeroC,zero67,ezr,erz]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zeroC,ezr,erz]
    ·linarith only[rn,en,cz,hz,tight,pn,floor,fixed67,lf,xf,bad,zeroC,ezr,erz]
  ·linarith only[ut,ii,cz,pn,uk,uv,lf,bad,zeroC,ez,kz,kwz]
  ·linarith only[ut,nb,so,ii,cz,pn,uk,uv,lf,xf,bad,zeroC,ez,kwz]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (((r-e)/2)) (16) with csplit4|csplit4
    ·linarith only[nv,stepR,zeroC,ez,kwz,csplit4]
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (w) (1) with csplit5|csplit5
      ·rcases lt_or_ge (((k-r+w)/16)) (-2) with csplit6|csplit6
       ·linarith only[ut,ii,cz,stepD,hv,pn,fixed,lf,xf,bad,zeroC,ez,kz,kwz,csplit6]
       ·linarith only[ut,nb,so,ii,cz,stepR,stepD,hv,pn,fixed,lf,xf,bad,zeroC,csplit4,csplit5,csplit6]
      ·linarith only[ut,nb,so,ii,nv,cz,pn,fixed,lf,xf,bad,zeroC,ez,csplit5]
     ·rcases fZ with fZ|fZ
      ·rcases source with source|source
       ·rcases lt_or_ge (((k-r+w)/16)) (-2) with csplit6|csplit6
        ·linarith only[nb,so,ii,cz,stepD,pn,au,uk,fixed,lf,xf,bad,zeroC,fZ,ez,kwz,csplit6]
        ·linarith only[ut,nb,so,nv,cz,stepR,stepD,tight,source,fixed,lf,xf,bad,zeroC,fZ,ez,csplit4,csplit6]
       ·linarith only[ut,cz,hv,source,pn,au,fixed,lf,xf,bad,zeroC,fZ,kz,kwz]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[fixed67,fZ]
       ·rcases lt_or_ge (u) (1) with csplit8|csplit8
        ·rcases lt_or_ge ((T/4)) (1) with csplit9|csplit9
         ·linarith only[tu,fZ,csplit8,csplit9]
         ·rcases lt_or_ge (w) (0) with csplit10|csplit10
          ·linarith only[ii,cz,hv,pn,au,fixed67,lf,xf,bad,zeroC,ez,kwz,csplit8,csplit10]
          ·rcases lt_or_ge (k) (1) with csplit11|csplit11
           ·rcases source with source|source
            ·rcases lt_or_ge (e) (1) with csplit7|csplit7
             ·linarith only[nb,so,cz,source,pn,uk,tu,lf,xf,bad,zeroC,csplit8,csplit9,csplit10,csplit7]
             ·rcases lt_or_ge (((k-r+w)/16)) (-2) with csplit6|csplit6
              ·linarith only[nb,so,ii,cz,stepD,pn,uk,tu,lf,xf,bad,zeroC,fZ,ez,csplit9,csplit10,csplit6]
              ·linarith only[nb,so,nv,stepR,stepD,source,csplit11,csplit4,csplit7,csplit6]
            ·linarith only[nb,so,cz,source,pn,uk,tu,lf,xf,bad,zeroC,kz,csplit8,csplit9,csplit10]
           ·linarith only[ii,cz,hv,pn,au,fixed67,lf,xf,bad,zeroC,ez,csplit8,csplit10,csplit11]
        ·rcases lt_or_ge ((T/4)) (3) with csplit12|csplit12
         ·linarith only[ii,cz,hv,pn,au,uk,tu,fixed67,lf,xf,bad,zeroC,ez,csplit8,csplit12]
         ·rcases lt_or_ge (w) (0) with csplit10|csplit10
          ·linarith only[ii,cz,stepR,hv,pn,au,uk,tu,fixed67,lf,xf,bad,zeroC,ez,csplit12,csplit10,csplit4]
          ·linarith only[ii,cz,hv,pn,uk,tu,lf,xf,bad,zeroC,ez,csplit8,csplit12,csplit10]
   ·rcases vc2 with vc2|vc2|vc2
    ·rcases fZ with fZ|fZ
     ·rcases lt_or_ge (w) (-1) with csplit0|csplit0
      ·linarith only[ut,ii,cz,vc2,pn,lf,xf,bad,zeroC,fZ,ez,kwz,csplit0]
      ·linarith only[ut,ii,cz,hv,vc2,pn,lf,xf,bad,zeroC,fZ,ez,csplit0]
     ·rcases fixed with fixed|fixed
      ·linarith only[fixed,fZ]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[fixed67,fZ]
       ·linarith only[ii,cz,hv,vc2,pn,au,fixed67,lf,xf,bad,zeroC,ez,kwz]
    ·linarith only[ut,nb,so,ii,cz,hv,vc2,pn,au,lf,xf,bad,zeroC,ez]
    ·rcases lt_or_ge (w) (-1) with csplit0|csplit0
     ·linarith only[ut,ii,en,cz,vc2,pn,uv,lf,xf,bad,zeroC,ez,csplit0]
     ·rcases lt_or_ge (k) (3) with csplit1|csplit1
      ·rcases lt_or_ge (((r-e)/2)) (17) with csplit2|csplit2
       ·linarith only[ut,ii,cz,stepR,hv,vc2,pn,au,lf,xf,bad,zeroC,ez,csplit2]
       ·linarith only[ut,ii,en,cz,stepR,pn,uv,lf,xf,bad,zeroC,ez,kz,csplit2]
      ·linarith only[ut,ii,en,cz,pn,uv,lf,xf,bad,zeroC,ez,csplit0,csplit1]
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
  have fy:-6*64≤yT∨ -6*64+1*4*(k-r+w)≤yT:=by clear * - cost;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((100600128)*(i-b)+(100600128)*b+(-199699936)*v+(23371421)*k+(76662627)*(r-u)+(-99949968)*e+(-24196108)*(w-u)+(8760556)*c+(153456519)*e+(2627840)*p+(4775995)*T+(-36537324)*g+(2041006)*L+(940556)*xT+(4271947)*yT):=by clear * - contra;omega
  rcases fy with fy|fy
  ·rcases ff with ff|ff
   ·linarith only[ut,nb,so,hiv,cz,we,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[un,ut,nb,so,ii,an,cz,isrc,pn,au,lf,xf,bad,gh,ff,fx,fy]
    ·linarith only[un,ut,nb,so,ii,an,cz,isrc,pn,au,xf,bad,gh,ff,fx,fy]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,fx,fy]
  ·rcases ff with ff|ff
   ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,xf,bad,gh,ff,fx,fy]
    ·linarith only[un,ut,nb,so,ii,an,cz,isrc,pn,au,xf,bad,gh,ff,fx,fy]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,fx,fy]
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
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have nv2:v≤0∨2≤r:=by clear * - nr nv hiv ii;omega
  have mg:M≤4*g-64∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=64∨ -2*64+2*M≤yT:=by clear * - my0;omega
  have mz:2*64≤g∨M≤64∧ -4*64≤yT∨M≤2*64∧2*64≤L∧0≤xT∧1*64≤yT∨M≤3*64∧2*64≤L∧64≤xT∧6*64≤yT∨4*64≤L∧3*64≤xT∧6*64≤yT:=by
   rcases step with q|q
   ·exact .inr (mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((100600128)*(i-b)+(100600128)*b+(-199699936)*v+(23371421)*k+(76662627)*(r-u)+(-99949968)*e+(-24196108)*(w-u)+(8760556)*c+(153456519)*e+(2627840)*p+(4775995)*T+(-36537324)*g+(2041006)*L+(940556)*xT+(4271947)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,an,en,isrc,pn,au,floor,bad,cm,nw,nl,nm,ml,mx,my,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,nm,mx,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,nm,ml,mx,mz]
   ·rcases my with my|my
    ·linarith only[nb,so,hiv,rn,isrc,pn,au,uv,floor,bad,rb,cm,nw,nm,ml,mx,my,mz]
    ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,nm,ml,my,mz]
  ·rcases mg with mg|mg
   ·rcases my with my|my
    ·rcases mz with mz|mz|mz|mz|mz
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,bad,gh,nw,nm,ml,mx,mz]
     ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,bad,gh,nw,nm,mx,mz]
     ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,bad,nw,nm,ml,mx,mg,mz]
     ·linarith only[ut,nb,so,hiv,isrc,pn,au,uv,floor,bad,cm,nw,nm,mg,my,mz]
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,bad,gh,nw,nm,ml,mx,mg,my]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[nb,so,rn,en,isrc,pn,au,uv,floor,bad,rb,cm,nw,mx,mg,my,mz]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·rcases hv with hv|hv
     ·rcases my with my|my
      ·linarith only[ut,nb,so,ii,rn,en,hv,pn,ur,bad,cm,nw,mg,my,mz]
      ·linarith only[ut,nb,so,ii,rn,en,cz,hv,pn,ur,bad,nw,nm,mg,my,mz]
     ·rcases nv2 with nv2|nv2
      ·rcases fixed with fixed|fixed
       ·rcases my with my|my
        ·linarith only[ut,ii,en,hv,pn,fixed,bad,cm,nk,nv2,mg,my,mz]
        ·linarith only[ut,ii,en,cz,hv,pn,fixed,bad,nk,nv2,mg,my,mz]
       ·rcases fixed67 with fixed67|fixed67
        ·rcases my with my|my
         ·linarith only[ii,hv,isrc,au,fixed,fixed67,bad,cm,nw,nv2,mg,my,mz]
         ·linarith only[ii,cz,hv,isrc,au,fixed,fixed67,bad,nw,nv2,mg,my,mz]
        ·rcases my with my|my
         ·linarith only[ii,hv,isrc,pn,au,ur,fixed67,bad,cm,nk,nv2,mg,my,mz]
         ·linarith only[ii,cz,hv,isrc,pn,au,ur,fixed67,bad,nk,nv2,mg,my,mz]
      ·rcases my with my|my
       ·linarith only[ut,nb,so,ii,hiv,isrc,pn,uv,bad,cm,nw,nv2,mg,my,mz]
       ·linarith only[ut,nb,so,ii,hiv,cz,isrc,pn,uv,bad,nw,nv2,mg,my,mz]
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
  have stepD:k-r+w=16*((k-r+w)/16):=by clear * - div;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have gdiv:g=64*(g/64):=by clear * - hg;omega
  have cdiv:c=128*(c/128)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  have first:g=64∨ -2*64≤yT:=by clear * - rest step;omega
  have dbl:g≤64∨3*64≤g∨4*(k-r+w)≤9*64∨4*(k-r+w)=10*64∧0≤L∨11*64≤4*(k-r+w):=by clear * - hb2 hg bucket;omega
  have trp:g≤2*64∨4*64≤g∨4*(k-r+w)≤15*64∨4*(k-r+w)=16*64∧0≤L∧ -64≤xT∨17*64≤4*(k-r+w):=by clear * - hb3 hg bucket;omega
  have ma:2*64≤g∨4*(k-r+w)=0*64∧0≤L∧ -64≤xT∧ -6*64≤yT∨4*(k-r+w)=1*64∧0≤xT∧ -6*64≤yT∨4*(k-r+w)=2*64∧0≤L∧ -6*64≤yT∨4*(k-r+w)=3*64∧ -3*64≤yT∨4*(k-r+w)=4*64∧0≤L∧ -64≤xT∧ -2*64≤yT∨4*(k-r+w)=5*64∧0≤xT∧0*64≤yT∨4*(k-r+w)=6*64∧0≤L∧0*64≤yT∨7*64≤4*(k-r+w)∧ -6*64≤yT:=by
   rcases step with q|q
   ·right;simpa only [and_true] using one q
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((100600128)*(i-b)+(100600128)*b+(-199699936)*v+(23371421)*k+(76662627)*(r-u)+(-99949968)*e+(-24196108)*(w-u)+(8760556)*c+(153456519)*e+(2627840)*p+(4775995)*T+(-36537324)*g+(2041006)*L+(940556)*xT+(4271947)*yT):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases first with first|first
   ·linarith only[first,ma]
   ·rcases lt_or_ge ((g/64)) (4) with csplit10|csplit10
    ·rcases dbl with dbl|dbl|dbl|dbl|dbl
     ·linarith only[dbl,ma]
     ·rcases trp with trp|trp|trp|trp|trp
      ·linarith only[dbl,trp]
      ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,lf,xf,bad,cm,isrc,first,trp]
      ·linarith only[un,ut,nb,so,ii,an,we,pn,au,lf,xf,bad,cm,isrc,first,dbl,trp]
      ·linarith only[ut,nb,so,ii,en,we,w2,pn,au,uv,bad,cm,isrc,first,trp]
      ·rcases fixed with fixed|fixed
       ·linarith only[ut,ii,en,we,w2,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit10]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·linarith only[ii,nv,en,we,w2,w5,pn,fixed,lf,xf,bad,gdiv,cm,first,trp,csplit0,csplit10]
        ·linarith only[nb,so,ii,we,w5,pn,au,uv,fixed,lf,xf,bad,cm,isrc,first,trp,csplit0]
     ·linarith only[un,ut,nb,so,ii,an,we,pn,au,lf,xf,bad,cm,isrc,first,dbl,ma]
     ·linarith only[un,ut,nb,so,ii,an,we,pn,au,xf,bad,cm,isrc,first,dbl,ma]
     ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
      ·linarith only[cm,cdiv,ma,csplit2]
      ·rcases fixed with fixed|fixed
       ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
        ·linarith only[ut,ii,en,we,w2,pn,au,fixed,lf,xf,bad,gdiv,cdiv,isrc,first,dbl,csplit1,csplit2]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit1]
         ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,lf,xf,bad,cm,isrc,first,trp]
         ·linarith only[un,ut,nb,so,ii,an,we,pn,au,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit1]
         ·linarith only[ut,nb,so,ii,en,we,w2,pn,au,uv,bad,cm,isrc,first,trp]
         ·linarith only[ut,ii,en,we,w2,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit10]
       ·rcases fixed67 with fixed67|fixed67
        ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
         ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit1]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit1]
          ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,cm,first,trp]
          ·linarith only[nb,so,an,en,we,pn,au,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit1]
          ·linarith only[ut,nb,so,ii,en,we,w2,w5,pn,au,fixed,bad,cm,first,trp]
          ·linarith only[ut,nv,en,we,w2,w5,pn,fixed,fixed67,lf,xf,bad,gdiv,cm,first,trp,csplit10]
        ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·linarith only[ii,nv,en,we,w2,w5,pn,fixed,lf,xf,bad,gdiv,cdiv,first,dbl,csplit1,csplit0,csplit2]
          ·linarith only[nb,so,ii,we,w5,pn,au,uv,fixed,lf,xf,bad,gdiv,cdiv,isrc,first,csplit1,csplit0,csplit2]
         ·rcases hv with hv|hv
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit1]
           ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,cm,first,trp]
           ·linarith only[nb,so,an,en,hv,we,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit1]
           ·linarith only[ut,nb,so,ii,en,we,w2,w5,pn,au,fixed,bad,cm,first,trp]
           ·rcases lt_or_ge (u) (1) with csplit0|csplit0
            ·linarith only[ii,nv,en,we,w2,w5,pn,fixed,lf,xf,bad,gdiv,cm,first,trp,csplit0,csplit10]
            ·linarith only[nb,so,ii,en,hv,we,w5,pn,au,fixed,lf,xf,bad,cm,first,trp,csplit0]
          ·linarith only[un,ii,hv,we,w2,pn,au,fixed67,lf,xf,bad,gdiv,cm,isrc,first,csplit1]
    ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,lf,xf,bad,gdiv,cm,isrc,first,csplit10]
  ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,bad,gh,isrc,ma]
  ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,lf,bad,gh,isrc,ma]
  ·linarith only[ut,nb,so,nv,an,cz,wh,we,pn,au,xf,bad,gh,isrc,ma]
  ·linarith only[un,ut,nb,so,ii,an,cz,we,pn,au,lf,xf,bad,gh,isrc,ma]
  ·linarith only[un,ut,nb,so,ii,an,cz,we,pn,au,bad,gh,isrc,ma]
  ·rcases lt_or_ge (k) (42) with csplit5|csplit5
   ·rcases lt_or_ge (i) (1) with csplit6|csplit6
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit5,csplit6]
    ·rcases lt_or_ge (k) (41) with csplit12|csplit12
     ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit12]
     ·linarith only[un,ut,hiv,cz,we,pn,au,lf,bad,gh,isrc,ma,csplit6,csplit12]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (((r-e)/2)) (23) with csplit8|csplit8
     ·linarith only[ut,ii,an,cz,stepR,hv,we,pn,au,lf,bad,gh,ma,csplit5,csplit8]
     ·rcases lt_or_ge ((g/64)) (2) with csplit9|csplit9
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·linarith only[ut,nb,so,ii,en,stepR,hv,pn,lf,bad,gdiv,cm,ma,csplit8,csplit9,csplit0]
       ·linarith only[ut,nb,so,ii,en,cz,hv,we,pn,au,lf,bad,gh,ma,csplit0]
      ·linarith only[ut,nb,so,ii,an,en,hv,we,pn,au,lf,bad,gdiv,cm,ma,csplit9]
    ·rcases lt_or_ge (k) (44) with csplit13|csplit13
     ·linarith only[hv,we,gh,ma,csplit13]
     ·rcases lt_or_ge (w) (83) with csplit14|csplit14
      ·linarith only[un,ut,ii,hiv,cz,we,pn,au,lf,bad,gh,isrc,ma,csplit14]
      ·rcases lt_or_ge ((g/64)) (2) with csplit9|csplit9
       ·linarith only[hv,we,gdiv,ma,csplit13,csplit14,csplit9]
       ·linarith only[un,ut,nb,so,ii,hv,we,pn,au,lf,bad,gdiv,cm,isrc,ma,csplit9]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[fixed67,lit0]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge ((g/64)) (2) with csplit9|csplit9
       ·linarith only[ii,en,hv,we,w2,w5,pn,au,fixed67,xf,bad,gdiv,cm,ma,csplit9]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases first with first|first
         ·linarith only[gdiv,first,csplit9]
         ·rcases dbl with dbl|dbl|dbl|dbl|dbl
          ·linarith only[gdiv,dbl,csplit9]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[dbl,trp]
           ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,cm,first,trp]
           ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,lf,xf,bad,cm,isrc,first,dbl,trp]
           ·linarith only[ut,nb,so,ii,en,we,w2,w5,pn,au,fixed,bad,cm,first,trp]
           ·linarith only[nb,so,ii,en,hv,we,w2,pn,au,lit0,lf,xf,bad,cm,first,trp,csplit0]
          ·linarith only[nb,so,ii,an,en,hv,we,pn,au,lit0,lf,xf,bad,gdiv,cm,first,dbl,csplit9]
          ·linarith only[nb,so,ii,an,en,hv,we,pn,au,lit0,xf,bad,gdiv,cm,first,dbl,csplit9]
          ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
           ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
            ·linarith only[en,we,w2,w5,au,floor,fixed67,lf,xf,bad,cm,cdiv,isrc,first,dbl,csplit0,csplit2]
            ·linarith only[ii,nv,en,we,w2,pn,fixed,lit0,lf,xf,bad,gdiv,cdiv,first,dbl,csplit0,csplit1,csplit2]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit1]
            ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,cm,first,trp]
            ·linarith only[nb,so,ii,an,en,hv,we,pn,au,lit0,lf,xf,bad,gdiv,cm,first,trp,csplit1]
            ·linarith only[ut,nb,so,ii,en,we,w2,w5,pn,au,fixed,bad,cm,first,trp]
            ·linarith only[nb,so,ii,en,hv,we,w2,pn,au,lit0,lf,xf,bad,cm,first,trp,csplit0]
        ·rcases first with first|first
         ·linarith only[gdiv,first,csplit9]
         ·rcases dbl with dbl|dbl|dbl|dbl|dbl
          ·linarith only[gdiv,dbl,csplit9]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[dbl,trp]
           ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,cm,first,trp]
           ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,lf,xf,bad,cm,isrc,first,dbl,trp]
           ·linarith only[ut,nb,so,ii,en,we,w2,w5,pn,au,fixed,bad,cm,first,trp]
           ·linarith only[nb,so,ii,hv,we,w5,pn,au,fixed,lf,xf,bad,cm,isrc,first,trp,csplit0]
          ·linarith only[nb,so,ii,en,we,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit0,csplit9]
          ·linarith only[ut,nb,so,ii,en,hv,we,pn,au,xf,bad,gdiv,cm,first,dbl,csplit0,csplit9]
          ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
           ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
            ·linarith only[en,we,w2,w5,au,uv,floor,fixed67,lf,xf,bad,cm,cdiv,isrc,first,dbl,csplit2]
            ·linarith only[ut,nb,so,ii,en,hv,we,w5,pn,au,lf,xf,bad,gdiv,cdiv,first,csplit0,csplit1,csplit2]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit1]
            ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,cm,first,trp]
            ·linarith only[nb,so,ii,en,we,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit0,csplit1]
            ·linarith only[ut,nb,so,ii,en,we,w2,w5,pn,au,fixed,bad,cm,first,trp]
            ·linarith only[nb,so,ii,hv,we,w5,pn,au,fixed,lf,xf,bad,cm,isrc,first,trp,csplit0]
      ·rcases tv with tv|tv
       ·linarith only[tv,lit0]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases lt_or_ge ((g/64)) (2) with csplit9|csplit9
         ·linarith only[ii,en,hv,we,w2,w5,pn,fixed67,xf,bad,gdiv,cm,ma,csplit0,csplit9]
         ·linarith only[ii,en,hv,we,pn,au,tv,fixed67,xf,bad,gdiv,cm,ma,csplit9]
        ·linarith only[nv,hv,au,csplit0]
   ·rcases lt_or_ge ((g/64)) (2) with csplit9|csplit9
    ·rcases fixed with fixed|fixed
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·linarith only[ut,ii,en,we,w2,fixed,lit0,lit2,xf,bad,gdiv,cm,isrc,ma,csplit9]
      ·rcases lt_or_ge (e) (1) with csplit7|csplit7
       ·linarith only[ii,lit2,isrc,csplit7]
       ·linarith only[ut,ii,we,w2,w5,fixed,lit0,xf,bad,gdiv,cm,isrc,ma,csplit7,csplit9]
      ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit9]
     ·rcases fixed67 with fixed67|fixed67
      ·rcases lt_or_ge (i) (1) with csplit6|csplit6
       ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,xf,bad,gdiv,cm,ma,csplit6,csplit9]
       ·linarith only[ut,nv,we,w2,w5,fixed,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit6,csplit9]
      ·linarith only[ii,en,we,w2,w5,au,fixed67,lit0,xf,bad,gdiv,cm,isrc,ma,csplit9]
    ·linarith only[un,ut,nb,so,ii,an,we,pn,au,xf,bad,gdiv,cm,isrc,ma,csplit9]
   ·rcases lt_or_ge ((g/64)) (2) with csplit9|csplit9
    ·rcases fixed with fixed|fixed
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[fixed67,lit2]
       ·linarith only[ii,we,w2,w5,au,uv,fixed67,lit0,xf,bad,gdiv,cm,isrc,ma,csplit9]
      ·rcases lt_or_ge (e) (1) with csplit7|csplit7
       ·linarith only[ut,ii,we,w2,au,lit0,lit2,xf,bad,gdiv,cm,isrc,ma,csplit7,csplit9]
       ·rcases hv with hv|hv
        ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit7,csplit9]
        ·rcases lt_or_ge (v) (1) with csplit11|csplit11
         ·linarith only[ut,hv,we,w5,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit7,csplit11,csplit9]
         ·linarith only[ut,ii,hv,we,w2,au,lit0,xf,bad,gdiv,cm,ma,csplit7,csplit11,csplit9]
      ·rcases lt_or_ge (e) (1) with csplit7|csplit7
       ·linarith only[ii,lit2,isrc,csplit7]
       ·rcases hv with hv|hv
        ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit9]
        ·rcases lt_or_ge (v) (1) with csplit11|csplit11
         ·linarith only[ut,eu,we,w2,w5,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit11,csplit9]
         ·linarith only[ut,ii,hv,we,w2,au,lit0,xf,bad,gdiv,cm,ma,csplit7,csplit11,csplit9]
      ·linarith only[ut,nv,en,we,w2,w5,au,lit2,xf,bad,gdiv,cm,isrc,ma,csplit9]
     ·linarith only[ii,we,w2,w5,uv,floor,fixed,lit0,xf,bad,gdiv,cm,isrc,ma,csplit9]
    ·linarith only[un,ut,nb,so,ii,an,we,pn,au,xf,bad,gdiv,cm,isrc,ma,csplit9]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[fixed67,lit0]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge ((g/64)) (2) with csplit9|csplit9
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·linarith only[nv,en,we,w2,w5,floor,fixed67,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit9]
        ·linarith only[en,hv,we,w5,au,floor,fixed67,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit9]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases first with first|first
         ·linarith only[gdiv,first,csplit9]
         ·rcases dbl with dbl|dbl|dbl|dbl|dbl
          ·linarith only[gdiv,dbl,csplit9]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[dbl,trp]
           ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,cm,first,trp]
           ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,lf,xf,bad,cm,isrc,first,dbl,trp]
           ·linarith only[ut,nb,so,ii,en,we,w2,w5,pn,au,fixed,bad,cm,first,trp]
           ·linarith only[nb,so,ii,en,hv,we,w2,pn,au,lit0,lf,xf,bad,cm,first,trp,csplit0]
          ·linarith only[nb,so,ii,an,en,hv,we,pn,au,lit0,lf,xf,bad,gdiv,cm,first,dbl,csplit9]
          ·linarith only[nb,so,ii,an,en,hv,we,pn,au,lit0,xf,bad,gdiv,cm,first,dbl,csplit9]
          ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
           ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
            ·linarith only[en,we,w2,w5,au,floor,fixed67,lf,xf,bad,cm,cdiv,isrc,first,dbl,csplit0,csplit2]
            ·linarith only[ii,nv,en,we,w2,pn,fixed,lit0,lf,xf,bad,gdiv,cdiv,first,dbl,csplit0,csplit1,csplit2]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit1]
            ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,cm,first,trp]
            ·linarith only[nb,so,ii,an,en,hv,we,pn,au,lit0,lf,xf,bad,gdiv,cm,first,trp,csplit1]
            ·linarith only[ut,nb,so,ii,en,we,w2,w5,pn,au,fixed,bad,cm,first,trp]
            ·linarith only[nb,so,ii,en,hv,we,w2,pn,au,lit0,lf,xf,bad,cm,first,trp,csplit0]
        ·rcases first with first|first
         ·linarith only[gdiv,first,csplit9]
         ·rcases dbl with dbl|dbl|dbl|dbl|dbl
          ·linarith only[gdiv,dbl,csplit9]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[dbl,trp]
           ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,cm,first,trp]
           ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,lf,xf,bad,cm,isrc,first,dbl,trp]
           ·linarith only[ut,nb,so,ii,en,we,w2,w5,pn,au,fixed,bad,cm,first,trp]
           ·linarith only[nb,so,ii,hv,we,w5,pn,au,fixed,lf,xf,bad,cm,isrc,first,trp,csplit0]
          ·linarith only[nb,so,ii,en,we,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit0,csplit9]
          ·linarith only[ut,nb,so,ii,en,hv,we,pn,au,xf,bad,gdiv,cm,first,dbl,csplit0,csplit9]
          ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
           ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
            ·linarith only[en,we,w2,w5,au,uv,floor,fixed67,lf,xf,bad,cm,cdiv,isrc,first,dbl,csplit2]
            ·linarith only[ut,nb,so,ii,en,hv,we,w5,pn,au,lf,xf,bad,gdiv,cdiv,first,csplit0,csplit1,csplit2]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit1]
            ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,cm,first,trp]
            ·linarith only[nb,so,ii,en,we,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit0,csplit1]
            ·linarith only[ut,nb,so,ii,en,we,w2,w5,pn,au,fixed,bad,cm,first,trp]
            ·linarith only[nb,so,ii,hv,we,w5,pn,au,fixed,lf,xf,bad,cm,isrc,first,trp,csplit0]
      ·rcases tv with tv|tv
       ·linarith only[tv,lit0]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases lt_or_ge ((g/64)) (2) with csplit9|csplit9
         ·linarith only[nv,en,we,w2,w5,floor,fixed67,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit9]
         ·rcases first with first|first
          ·linarith only[gdiv,first,csplit9]
          ·rcases dbl with dbl|dbl|dbl|dbl|dbl
           ·linarith only[gdiv,dbl,csplit9]
           ·linarith only[ii,en,hv,we,w2,pn,tv,fixed67,lf,xf,bad,cm,first,dbl,csplit0]
           ·linarith only[ii,en,hv,we,pn,tv,fixed67,lf,xf,bad,gdiv,cm,first,dbl,csplit0,csplit9]
           ·linarith only[ii,en,hv,we,pn,tv,fixed67,xf,bad,gdiv,cm,first,dbl,csplit0,csplit9]
           ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
            ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
             ·linarith only[en,we,w2,w5,au,floor,fixed67,lf,xf,bad,cm,cdiv,isrc,first,dbl,csplit0,csplit2]
             ·linarith only[ii,en,hv,we,w2,pn,tv,fixed67,lf,xf,bad,gdiv,cdiv,first,csplit0,csplit1,csplit2]
            ·linarith only[ii,en,hv,we,w2,pn,tv,fixed67,lf,xf,bad,gdiv,cm,first,csplit0,csplit1]
        ·linarith only[nv,hv,au,csplit0]
   ·rcases fixed with fixed|fixed
    ·rcases lt_or_ge ((g/64)) (2) with csplit9|csplit9
     ·rcases lt_or_ge (w) (86) with csplit15|csplit15
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (p) (515) with csplit16|csplit16
        ·linarith only[un,ut,cz,hv,we,au,lit0,lf,xf,bad,gh,isrc,ma,csplit15,csplit16]
        ·rcases lt_or_ge (((k-r+w)/16)) (8) with csplit17|csplit17
         ·rcases lt_or_ge (k) (71) with csplit18|csplit18
          ·rcases lt_or_ge (((r-e)/2)) (22) with csplit19|csplit19
           ·linarith only[un,ut,ii,cz,stepR,hv,we,au,lf,xf,bad,gh,ma,csplit15,csplit16,csplit19]
           ·linarith only[en,stepR,ma,csplit15,csplit18,csplit19]
          ·linarith only[ut,ii,an,cz,hv,we,w2,au,lit0,lf,xf,bad,isrc,ma,csplit15,csplit18]
         ·linarith only[ut,ii,an,en,stepD,we,w2,au,lit0,lf,xf,bad,cm,isrc,ma,csplit15,csplit17]
       ·linarith only[ut,ii,cz,hv,we,w2,fixed,lit0,lf,xf,bad,gh,isrc,ma,csplit15]
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases hv with hv|hv
        ·rcases lt_or_ge (e) (1) with csplit7|csplit7
         ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cm,ma,csplit9,csplit15,csplit7]
         ·rcases lt_or_ge (i) (1) with csplit6|csplit6
          ·linarith only[ut,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cm,ma,csplit9,csplit15,csplit7,csplit6]
          ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cm,ma,csplit9,csplit15,csplit6]
        ·rcases lt_or_ge (v) (1) with csplit11|csplit11
         ·rcases lt_or_ge (i) (1) with csplit6|csplit6
          ·linarith only[hv,we,w5,lit2,gdiv,csplit9,csplit15,csplit6]
          ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cm,ma,csplit9,csplit11,csplit6]
         ·linarith only[hiv,hv,we,w2,gdiv,csplit9,csplit15,csplit11]
       ·rcases lt_or_ge (i) (1) with csplit6|csplit6
        ·rcases lt_or_ge (e) (1) with csplit7|csplit7
         ·linarith only[ii,lit2,isrc,csplit7]
         ·rcases hv with hv|hv
          ·linarith only[ut,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cm,ma,csplit9,csplit7,csplit6,csplit15]
          ·rcases lt_or_ge (v) (1) with csplit11|csplit11
           ·linarith only[ut,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cm,ma,csplit9,csplit7,csplit6,csplit11]
           ·linarith only[ut,hv,we,w2,au,lit0,lf,xf,bad,gdiv,cm,ma,csplit9,csplit7,csplit6,csplit11]
        ·linarith only[hiv,eu,lit2,csplit6]
       ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,ma,csplit9]
     ·rcases first with first|first
      ·linarith only[gdiv,first,csplit9]
      ·rcases dbl with dbl|dbl|dbl|dbl|dbl
       ·linarith only[gdiv,dbl,csplit9]
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[dbl,trp]
        ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,lf,xf,bad,cm,isrc,first,trp]
        ·linarith only[un,ut,nb,so,ii,an,we,pn,au,lf,xf,bad,cm,isrc,first,dbl,trp]
        ·linarith only[ut,nb,so,ii,en,we,w2,pn,au,uv,bad,cm,isrc,first,trp]
        ·rcases lt_or_ge ((g/64)) (4) with csplit10|csplit10
         ·linarith only[ut,ii,en,we,w2,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit10]
         ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,lf,xf,bad,gdiv,cm,isrc,first,csplit10]
       ·linarith only[un,ut,nb,so,ii,an,we,pn,au,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit9]
       ·linarith only[un,ut,nb,so,ii,an,we,pn,au,xf,bad,gdiv,cm,isrc,first,dbl,csplit9]
       ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
        ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·rcases lit10 with lit10|lit10|lit10|lit10
           ·linarith only[fixed,lit10]
           ·linarith only[ut,en,we,w2,fixed,lit0,lit10,lit2,lf,xf,bad,cm,cdiv,isrc,dbl,ma,csplit2]
           ·linarith only[ut,ii,en,we,w2,fixed,lit10,lit2,lf,xf,bad,cm,cdiv,isrc,dbl,ma,csplit2]
           ·rcases hv with hv|hv
            ·linarith only[ut,ii,hv,we,w2,fixed,lit0,lit10,lit2,lf,xf,bad,cm,cdiv,dbl,ma,csplit2]
            ·linarith only[ut,ii,hv,we,w2,fixed,lit0,lit10,lit2,lf,xf,bad,cm,cdiv,dbl,ma,csplit2]
          ·rcases lt_or_ge (e) (1) with csplit7|csplit7
           ·linarith only[ii,lit2,isrc,csplit7]
           ·rcases hv with hv|hv
            ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lit2,lf,xf,bad,cm,cdiv,dbl,ma,csplit7,csplit2]
            ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lit2,lf,xf,bad,cm,cdiv,dbl,ma,csplit7,csplit2]
          ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit1]
         ·linarith only[ut,ii,en,we,w2,pn,au,fixed,lf,xf,bad,gdiv,cdiv,isrc,first,dbl,csplit1,csplit2]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit1]
         ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,lf,xf,bad,cm,isrc,first,trp]
         ·linarith only[un,ut,nb,so,ii,an,we,pn,au,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit1]
         ·linarith only[ut,nb,so,ii,en,we,w2,pn,au,uv,bad,cm,isrc,first,trp]
         ·rcases lt_or_ge ((g/64)) (4) with csplit10|csplit10
          ·linarith only[ut,ii,en,we,w2,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit10]
          ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,lf,xf,bad,gdiv,cm,isrc,first,csplit10]
    ·rcases fixed67 with fixed67|fixed67
     ·rcases first with first|first
      ·linarith only[nv,an,en,w2,w5,au,fixed,fixed67,lf,xf,bad,cm,isrc,first,ma]
      ·rcases lt_or_ge ((g/64)) (2) with csplit9|csplit9
       ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,ma,csplit9]
       ·rcases lt_or_ge (i) (1) with csplit6|csplit6
        ·rcases dbl with dbl|dbl|dbl|dbl|dbl
         ·linarith only[an,en,w2,w5,au,fixed,fixed67,lf,xf,bad,cm,isrc,dbl,ma,csplit6]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[dbl,trp]
          ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,cm,first,trp]
          ·linarith only[nb,so,an,en,we,pn,au,fixed,fixed67,lf,xf,bad,cm,isrc,first,dbl,trp]
          ·linarith only[ut,nb,so,ii,en,we,w2,w5,pn,au,fixed,bad,cm,first,trp]
          ·rcases lt_or_ge ((g/64)) (4) with csplit10|csplit10
           ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,trp,ma,csplit6,csplit10]
           ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,gdiv,cm,first,csplit10]
         ·linarith only[nb,so,an,en,we,pn,au,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit9]
         ·linarith only[nb,so,an,en,we,pn,au,fixed,fixed67,xf,bad,gdiv,cm,isrc,first,dbl,csplit9]
         ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
          ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit1]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit1]
           ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,cm,first,trp]
           ·linarith only[nb,so,an,en,we,pn,au,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit1]
           ·linarith only[ut,nb,so,ii,en,we,w2,w5,pn,au,fixed,bad,cm,first,trp]
           ·rcases lt_or_ge ((g/64)) (4) with csplit10|csplit10
            ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,trp,ma,csplit6,csplit10]
            ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,gdiv,cm,first,csplit10]
        ·rcases dbl with dbl|dbl|dbl|dbl|dbl
         ·linarith only[nv,an,en,w2,w5,au,fixed,fixed67,lf,xf,bad,cm,isrc,dbl,ma]
         ·linarith only[ut,nb,so,nv,an,we,w2,pn,au,lf,xf,bad,cm,isrc,first,dbl,csplit6]
         ·linarith only[un,ut,nb,so,an,we,pn,au,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit6,csplit9]
         ·linarith only[un,ut,nb,so,an,we,pn,au,xf,bad,gdiv,cm,isrc,first,dbl,csplit6,csplit9]
         ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
          ·linarith only[ut,nv,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit6,csplit1]
          ·linarith only[ut,nb,so,nv,an,we,w2,pn,au,lf,xf,bad,gdiv,cm,isrc,first,csplit6,csplit1]
     ·rcases lt_or_ge ((g/64)) (2) with csplit9|csplit9
      ·linarith only[ii,en,we,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit9]
      ·rcases first with first|first
       ·linarith only[en,cz,we,w2,w5,au,uv,fixed67,lit0,lf,xf,bad,isrc,first,ma]
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[en,cz,we,w2,w5,au,uv,fixed67,lit0,lf,xf,bad,isrc,dbl,ma]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[dbl,trp]
         ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,cm,first,trp]
         ·linarith only[ut,nb,so,an,en,we,pn,au,fixed,fixed67,lf,xf,bad,cm,first,dbl,trp]
         ·linarith only[ut,nb,so,ii,en,we,w2,w5,pn,au,fixed,bad,cm,first,trp]
         ·rcases hv with hv|hv
          ·rcases lt_or_ge (u) (1) with csplit0|csplit0
           ·rcases lt_or_ge ((g/64)) (4) with csplit10|csplit10
            ·linarith only[ii,nv,en,we,w2,w5,pn,fixed,lf,xf,bad,gdiv,cm,first,trp,csplit0,csplit10]
            ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,gdiv,cm,first,csplit10]
           ·linarith only[nb,so,ii,en,hv,we,w5,pn,au,fixed,lf,xf,bad,cm,first,trp,csplit0]
          ·linarith only[ii,en,hv,we,w2,pn,au,fixed67,lf,xf,bad,cm,isrc,first,trp]
        ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit9]
        ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,xf,bad,gdiv,cm,isrc,first,dbl,csplit9]
        ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
           ·linarith only[ii,en,we,w2,w5,fixed67,lit0,lf,xf,bad,cm,cdiv,isrc,first,dbl,csplit0,csplit2]
           ·linarith only[ii,nv,en,we,w2,w5,pn,fixed,lf,xf,bad,gdiv,cdiv,first,dbl,csplit1,csplit0,csplit2]
          ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
           ·linarith only[ii,en,w2,w5,au,uv,fixed67,lit0,lf,xf,bad,cm,cdiv,isrc,first,dbl,csplit2]
           ·linarith only[nb,so,ii,we,w5,pn,au,uv,fixed,lf,xf,bad,gdiv,cdiv,isrc,first,csplit1,csplit0,csplit2]
         ·rcases hv with hv|hv
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit1]
           ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,cm,first,trp]
           ·linarith only[nb,so,an,en,hv,we,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit1]
           ·linarith only[ut,nb,so,ii,en,we,w2,w5,pn,au,fixed,bad,cm,first,trp]
           ·rcases lt_or_ge (u) (1) with csplit0|csplit0
            ·rcases lt_or_ge ((g/64)) (4) with csplit10|csplit10
             ·linarith only[ii,nv,en,we,w2,w5,pn,fixed,lf,xf,bad,gdiv,cm,first,trp,csplit0,csplit10]
             ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,gdiv,cm,first,csplit10]
            ·linarith only[nb,so,ii,en,hv,we,w5,pn,au,fixed,lf,xf,bad,cm,first,trp,csplit0]
          ·linarith only[un,ii,hv,we,w2,pn,au,fixed67,lf,xf,bad,gdiv,cm,isrc,first,csplit1]
   ·rcases fixed with fixed|fixed
    ·rcases lt_or_ge ((g/64)) (2) with csplit9|csplit9
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (w) (86) with csplit15|csplit15
       ·linarith only[un,ut,ii,en,cz,hv,we,au,lit0,lf,xf,bad,gh,ma,csplit15]
       ·rcases lt_or_ge (i) (1) with csplit6|csplit6
        ·rcases lt_or_ge (e) (1) with csplit7|csplit7
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cm,ma,csplit9,csplit7,csplit15]
          ·linarith only[ii,hv,lit2,csplit7]
          ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,ma,csplit9]
         ·rcases lt_or_ge (k) (70) with csplit21|csplit21
          ·linarith only[nv,w2,w5,gdiv,ma,csplit9,csplit7,csplit6,csplit21]
          ·linarith only[ut,ii,hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,ma,csplit9,csplit7,csplit21]
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cm,ma,csplit9,csplit6,csplit15]
         ·linarith only[eu,hv,lit2,csplit6]
         ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,ma,csplit9]
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (e) (1) with csplit7|csplit7
        ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cm,isrc,ma,csplit9,csplit7]
        ·rcases lt_or_ge (i) (1) with csplit6|csplit6
         ·rcases lt_or_ge (v) (1) with csplit11|csplit11
          ·rcases lt_or_ge (k) (70) with csplit21|csplit21
           ·linarith only[hv,we,w5,gdiv,ma,csplit9,csplit7,csplit6,csplit21]
           ·linarith only[ut,ii,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cm,ma,csplit9,csplit7,csplit11,csplit21]
          ·linarith only[ut,ii,hv,we,w2,fixed,lit0,lf,xf,bad,gdiv,cm,ma,csplit9,csplit7,csplit11]
         ·linarith only[ut,hiv,eu,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cm,ma,csplit9,csplit6]
       ·rcases lt_or_ge (i) (1) with csplit6|csplit6
        ·rcases lt_or_ge (e) (1) with csplit7|csplit7
         ·linarith only[ii,lit2,isrc,csplit7]
         ·rcases lt_or_ge (v) (1) with csplit11|csplit11
          ·rcases lt_or_ge (k) (70) with csplit21|csplit21
           ·linarith only[hv,we,w5,gdiv,ma,csplit9,csplit6,csplit7,csplit21]
           ·linarith only[ut,ii,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cm,ma,csplit9,csplit7,csplit11,csplit21]
          ·linarith only[ut,ii,hv,we,w2,fixed,lit0,lf,xf,bad,gdiv,cm,ma,csplit9,csplit7,csplit11]
        ·linarith only[hiv,eu,lit2,csplit6]
       ·linarith only[ut,nv,en,hv,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,ma,csplit9]
     ·rcases first with first|first
      ·linarith only[gdiv,first,csplit9]
      ·rcases lt_or_ge ((g/64)) (4) with csplit10|csplit10
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[gdiv,dbl,csplit9]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[dbl,trp]
         ·linarith only[ut,nb,so,ii,en,we,w2,pn,au,uv,lit0,lf,xf,bad,cm,first,trp]
         ·linarith only[un,ut,nb,so,an,we,pn,au,lit0,lf,xf,bad,cm,isrc,first,dbl,trp]
         ·linarith only[ut,nb,so,ii,en,we,w2,pn,au,uv,bad,cm,isrc,first,trp]
         ·linarith only[ut,ii,nv,en,we,w2,pn,fixed,lit0,lf,xf,bad,gdiv,cm,first,trp,csplit10]
        ·linarith only[un,ut,nb,so,ii,an,we,pn,au,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit9]
        ·linarith only[un,ut,nb,so,ii,an,we,pn,au,xf,bad,gdiv,cm,isrc,first,dbl,csplit9]
        ·rcases hv with hv|hv
         ·rcases lit10 with lit10|lit10|lit10|lit10
          ·linarith only[fixed,lit10]
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
            ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
             ·linarith only[ut,ii,we,w2,w5,fixed,lit0,lit10,lit2,lf,xf,bad,cm,cdiv,dbl,ma,csplit2]
             ·linarith only[ut,ii,en,we,w2,pn,au,fixed,lit0,lf,xf,bad,gdiv,cdiv,first,dbl,csplit1,csplit2]
            ·rcases trp with trp|trp|trp|trp|trp
             ·linarith only[gdiv,trp,csplit1]
             ·linarith only[ut,nb,so,ii,en,we,w2,pn,au,lit0,lit10,lf,xf,bad,cm,first,trp]
             ·linarith only[un,ut,nb,so,ii,an,we,pn,au,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit1]
             ·linarith only[ut,nb,so,ii,en,hv,we,w2,pn,au,lit10,bad,cm,first,trp]
             ·linarith only[ut,ii,en,w2,pn,au,fixed,lit0,lit2,lf,xf,bad,gdiv,cm,first,trp,csplit10]
           ·rcases lt_or_ge (e) (1) with csplit7|csplit7
            ·linarith only[ii,hv,lit2,csplit7]
            ·rcases lt_or_ge (i) (1) with csplit6|csplit6
             ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
              ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
               ·linarith only[ut,we,w2,w5,fixed,lit0,lit10,lit2,lf,xf,bad,cm,cdiv,dbl,ma,csplit6,csplit2]
               ·linarith only[ut,nb,so,ii,an,hv,we,w2,pn,au,lf,xf,bad,gdiv,cdiv,first,csplit7,csplit1,csplit2]
              ·rcases trp with trp|trp|trp|trp|trp
               ·linarith only[gdiv,trp,csplit1]
               ·linarith only[ut,nb,so,ii,en,we,w2,pn,au,lit0,lit10,lf,xf,bad,cm,first,trp]
               ·linarith only[un,ut,nb,so,ii,hv,we,pn,au,lf,xf,bad,gdiv,cm,first,trp,csplit7,csplit1]
               ·linarith only[ut,nb,so,ii,en,hv,we,w2,pn,au,lit10,bad,cm,first,trp]
               ·linarith only[ut,nb,so,ii,hv,we,w2,pn,au,fixed,lf,xf,bad,cm,first,trp,csplit7]
             ·linarith only[eu,hv,lit2,csplit6]
           ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
            ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit1]
            ·rcases trp with trp|trp|trp|trp|trp
             ·linarith only[gdiv,trp,csplit1]
             ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,lit2,lf,xf,bad,cm,first,trp]
             ·linarith only[un,ut,nb,so,ii,en,hv,we,pn,au,lf,xf,bad,gdiv,cm,first,trp,csplit1]
             ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,lit2,bad,cm,first,trp]
             ·linarith only[ut,ii,nv,en,we,w2,pn,fixed,lit2,lf,xf,bad,gdiv,cm,first,trp,csplit10]
          ·rcases lt_or_ge (e) (1) with csplit7|csplit7
           ·rcases lit2 with lit2|lit2|lit2|lit2
            ·linarith only[fixed,lit2]
            ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
             ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
              ·linarith only[ut,ii,en,we,w2,fixed,lit10,lit2,lf,xf,bad,cm,cdiv,isrc,dbl,ma,csplit2]
              ·linarith only[ut,ii,en,we,w2,pn,au,fixed,lit0,lf,xf,bad,gdiv,cdiv,first,dbl,csplit1,csplit2]
             ·rcases trp with trp|trp|trp|trp|trp
              ·linarith only[gdiv,trp,csplit1]
              ·linarith only[ut,nb,so,ii,en,we,w2,pn,au,lit0,lit10,lf,xf,bad,cm,first,trp]
              ·linarith only[ut,nb,so,ii,an,en,hv,we,pn,au,lf,xf,bad,gdiv,cm,first,trp,csplit1]
              ·linarith only[ut,nb,so,ii,en,hv,we,w2,pn,au,uv,bad,cm,first,trp]
              ·linarith only[ut,ii,en,w2,pn,au,fixed,lit0,lit2,lf,xf,bad,gdiv,cm,first,trp,csplit10]
            ·linarith only[ii,hv,lit2,csplit7]
            ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
             ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit1]
             ·rcases trp with trp|trp|trp|trp|trp
              ·linarith only[gdiv,trp,csplit1]
              ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,lit2,lf,xf,bad,cm,first,trp]
              ·linarith only[un,ut,nb,so,ii,en,hv,we,pn,au,lf,xf,bad,gdiv,cm,first,trp,csplit1]
              ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,lit2,bad,cm,first,trp]
              ·linarith only[ut,ii,nv,en,we,w2,pn,fixed,lit2,lf,xf,bad,gdiv,cm,first,trp,csplit10]
           ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
            ·linarith only[ut,hv,we,w2,w5,fixed,lit10,lf,xf,bad,cm,cdiv,isrc,dbl,ma,csplit7,csplit2]
            ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
             ·linarith only[ut,nb,so,ii,an,hv,we,w2,pn,au,lf,xf,bad,gdiv,cdiv,first,csplit7,csplit1,csplit2]
             ·rcases trp with trp|trp|trp|trp|trp
              ·linarith only[gdiv,trp,csplit1]
              ·linarith only[ut,nb,so,ii,en,we,w2,pn,au,lit0,lit10,lf,xf,bad,cm,first,trp]
              ·linarith only[ut,nb,so,ii,an,hv,we,pn,au,lf,xf,bad,gdiv,cm,first,trp,csplit7,csplit1]
              ·linarith only[ut,nb,so,ii,en,hv,we,w2,pn,au,uv,bad,cm,first,trp]
              ·linarith only[ut,nb,so,ii,hv,we,w2,pn,au,fixed,lf,xf,bad,cm,first,trp,csplit7]
          ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
           ·rcases lit2 with lit2|lit2|lit2|lit2
            ·linarith only[fixed,lit2]
            ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
             ·rcases lt_or_ge (e) (1) with csplit7|csplit7
              ·linarith only[ut,ii,hv,we,w2,fixed,lit10,lit2,lf,xf,bad,cm,cdiv,dbl,ma,csplit7,csplit2]
              ·linarith only[ut,hv,we,w2,w5,fixed,lit10,lit2,lf,xf,bad,cm,cdiv,dbl,ma,csplit7,csplit2]
             ·linarith only[ut,ii,hv,we,w2,pn,fixed,lit10,lit2,lf,xf,bad,gdiv,cdiv,first,dbl,csplit1,csplit2]
            ·rcases lt_or_ge (i) (1) with csplit6|csplit6
             ·rcases lt_or_ge (e) (1) with csplit7|csplit7
              ·linarith only[ii,hv,lit2,csplit7]
              ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
               ·linarith only[ut,hv,we,w2,w5,fixed,lit10,lit2,lf,xf,bad,cm,cdiv,first,dbl,csplit6,csplit2]
               ·linarith only[ut,nb,so,ii,an,hv,we,w2,pn,au,lf,xf,bad,gdiv,cdiv,first,csplit1,csplit7,csplit2]
             ·linarith only[eu,hv,lit2,csplit6]
            ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit1]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit1]
            ·linarith only[ut,nb,so,ii,en,we,w2,pn,au,uv,lit10,lf,xf,bad,cm,first,trp]
            ·linarith only[un,ut,nb,so,ii,an,we,pn,au,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit1]
            ·linarith only[ut,nb,so,ii,en,hv,we,w2,pn,au,uv,bad,cm,first,trp]
            ·linarith only[ut,ii,nv,en,we,w2,pn,fixed,lit10,lf,xf,bad,gdiv,cm,first,trp,csplit10]
         ·rcases lt_or_ge (v) (1) with csplit11|csplit11
          ·rcases lt_or_ge (e) (1) with csplit7|csplit7
           ·rcases lit2 with lit2|lit2|lit2|lit2
            ·linarith only[fixed,lit2]
            ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
             ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
              ·linarith only[ut,ii,hv,we,w2,w5,fixed,lit0,lit2,lf,xf,bad,cm,cdiv,dbl,ma,csplit2]
              ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,first,csplit11,csplit7,csplit1,csplit2]
             ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cm,first,csplit11,csplit7,csplit1]
            ·linarith only[ii,lit2,csplit11,csplit7]
            ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
             ·linarith only[ut,nv,en,hv,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit1]
             ·linarith only[ut,ii,en,hv,we,w2,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,first,csplit1]
           ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
            ·rcases lit2 with lit2|lit2|lit2|lit2
             ·linarith only[fixed,lit2]
             ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
              ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lit2,lf,xf,bad,cm,cdiv,dbl,ma,csplit7,csplit2]
              ·linarith only[ut,ii,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,first,csplit11,csplit7,csplit1,csplit2]
             ·rcases lt_or_ge (i) (1) with csplit6|csplit6
              ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
               ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lit2,lf,xf,bad,cm,cdiv,dbl,ma,csplit6,csplit2]
               ·linarith only[ut,ii,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,first,csplit11,csplit7,csplit1,csplit2]
              ·linarith only[eu,lit2,csplit11,csplit6]
             ·linarith only[ut,nv,hv,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit7,csplit1]
            ·linarith only[ut,ii,hv,we,w5,pn,fixed,lf,xf,bad,gdiv,cm,first,csplit11,csplit7,csplit1]
          ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
           ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
            ·linarith only[ut,ii,hv,we,w2,fixed,lit0,lf,xf,bad,cm,cdiv,isrc,dbl,ma,csplit11,csplit2]
            ·linarith only[ut,ii,hv,we,w2,pn,au,lf,xf,bad,gdiv,cdiv,isrc,first,dbl,csplit11,csplit1,csplit2]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit1]
            ·linarith only[ut,nb,so,ii,en,hv,we,w2,pn,au,lit0,lf,xf,bad,cm,first,trp]
            ·linarith only[un,ut,nb,so,ii,hv,we,pn,au,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit1]
            ·linarith only[ut,nb,so,ii,en,hv,we,w2,pn,au,bad,cm,isrc,first,trp]
            ·linarith only[ut,ii,hv,we,w2,pn,au,lf,xf,bad,cm,isrc,first,trp,csplit11]
       ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,lf,xf,bad,gdiv,cm,isrc,first,csplit10]
    ·rcases lt_or_ge (u) (1) with csplit0|csplit0
     ·rcases lt_or_ge ((g/64)) (2) with csplit9|csplit9
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,ma,csplit9]
       ·linarith only[ii,en,we,w2,w5,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit9]
      ·rcases first with first|first
       ·linarith only[gdiv,first,csplit9]
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[gdiv,dbl,csplit9]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[dbl,trp]
         ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,cm,first,trp]
         ·linarith only[nb,so,an,en,we,pn,au,fixed,lit0,lf,xf,bad,cm,isrc,first,dbl,trp]
         ·linarith only[ut,nb,so,ii,en,we,w2,w5,pn,au,fixed,bad,cm,first,trp]
         ·rcases lt_or_ge ((g/64)) (4) with csplit10|csplit10
          ·linarith only[ii,nv,en,we,w2,w5,pn,fixed,lf,xf,bad,gdiv,cm,first,trp,csplit0,csplit10]
          ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,gdiv,cm,first,csplit10]
        ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit9]
        ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,xf,bad,gdiv,cm,isrc,first,dbl,csplit9]
        ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit1]
          ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
           ·linarith only[ii,en,we,w2,w5,fixed67,lit0,lf,xf,bad,cm,cdiv,isrc,first,dbl,csplit0,csplit2]
           ·linarith only[ii,nv,en,we,w2,w5,pn,fixed,lf,xf,bad,gdiv,cdiv,first,dbl,csplit0,csplit1,csplit2]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit1]
          ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,cm,first,trp]
          ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit1]
          ·linarith only[ut,nb,so,ii,en,we,w2,w5,pn,au,fixed,bad,cm,first,trp]
          ·rcases lt_or_ge ((g/64)) (4) with csplit10|csplit10
           ·linarith only[ii,nv,en,we,w2,w5,pn,fixed,lf,xf,bad,gdiv,cm,first,trp,csplit0,csplit10]
           ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,gdiv,cm,first,csplit10]
     ·rcases lt_or_ge ((g/64)) (2) with csplit9|csplit9
      ·linarith only[ii,we,w5,au,uv,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit9]
      ·rcases first with first|first
       ·linarith only[gdiv,first,csplit9]
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[gdiv,dbl,csplit9]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[dbl,trp]
         ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,cm,first,trp]
         ·linarith only[nb,so,an,en,we,pn,au,fixed,lit0,lf,xf,bad,cm,isrc,first,dbl,trp]
         ·linarith only[ut,nb,so,ii,en,we,w2,w5,pn,au,fixed,bad,cm,first,trp]
         ·linarith only[nb,so,ii,we,w5,pn,au,uv,fixed,lf,xf,bad,cm,isrc,first,trp,csplit0]
        ·linarith only[nb,so,ii,en,we,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit0,csplit9]
        ·linarith only[ut,nb,so,ii,en,we,pn,au,xf,bad,gdiv,cm,isrc,first,dbl,csplit0,csplit9]
        ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[ut,fixed67,csplit0]
          ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
           ·linarith only[ii,en,we,w2,w5,uv,fixed67,lit0,lf,xf,bad,cm,cdiv,isrc,first,dbl,csplit2]
           ·linarith only[nb,so,ii,we,w5,pn,au,uv,fixed,lf,xf,bad,gdiv,cdiv,isrc,first,csplit0,csplit1,csplit2]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit1]
          ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,cm,first,trp]
          ·linarith only[nb,so,ii,en,we,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit0,csplit1]
          ·linarith only[ut,nb,so,ii,en,we,w2,w5,pn,au,fixed,bad,cm,first,trp]
          ·linarith only[nb,so,ii,we,w5,pn,au,uv,fixed,lf,xf,bad,cm,isrc,first,trp,csplit0]


end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

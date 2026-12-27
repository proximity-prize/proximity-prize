import ProximityPrize.SubmissionBinaryLower.TriCases72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace
set_option maxRecDepth 8200
set_option maxHeartbeats 85000000 in
theorem payG128e72 : TriEligible72 .e .psi 128 ⟨1005001000,1005001000,-2010728567,230481944,776382749,-1006464413,-169198141,0,296875661,2033229187,25017819,43063216,-435366388,10,42083487,0,5721899⟩ 25186607 16128998:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yV h lev div zero cost wu wv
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
  have hpos:(0:ℤ)<128:=by omega
  obtain ⟨ez,ezr,erz,kz,kwz,tight,_⟩:=h.noG zero
  obtain ⟨s0,hz,g0,n0,v0⟩:=zero
  have z0:=h.pay.zero rfl
  have za0:=h.pay.litZ rfl
  unfold Light54.SZ at za0
  have zeroC:=triZero72 hpos cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,firstTrial72,minusTrial72,jetSpec72,skipSpec] at zeroC
  have zero67:=h.zero67
  have zero67plus:=h.zero67plus
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have source:i≤0∨e=0:=by clear * - s0 hiv nv ii;omega
  have gap:e≤0∨w+1≤r:=by clear * - g0 en eu;omega
  have vc:v≤0∨e=0∧2≤r∧w≤0:=by clear * - v0 hiv nv ii;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have large:8*k-4*w-34-31*i≤0∨5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u):=by clear * - f2;omega
  have zpay:1≤T∨8*k-4*w-34-31*i+a+e≤ -1∨5*(8*k-4*w+a+e)-40*r+10*a-2≤3*(p+34+31*i):=by clear * - pl z0;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2010728567)*v+(230481944)*k+(776382749)*(r-u)+(-1006464413)*e+(-169198141)*(w-u)+(296875661)*c+(25017819)*p+(43063216)*T+(10)*z+(42083487)*L+(5721899)*yT+16128998*yV+25186607*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,nb,so,ii,hs,cz,gap,pn,bad,zp,ezr,erz,zeroC]
   ·linarith only[un,ut,ii,nv,cz,gap,pn,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fixed,zpay]
    ·linarith only[ut,nv,hiv,cz,hz,tight,pn,fixed,lf,bad,zpay,zp,ez,zeroC]
    ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
     ·linarith only[fixed,zero67plus]
     ·linarith only[un,ut,ii,en,lim,cz,lf,bad,zpay,zero67plus,zp,ez,ezr,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,ii,hiv,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[un,ut,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,ut,ii,hiv,lim,cz,lf,bad,za,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,bad,zero67plus,zp,ezr,erz,zeroC]
     ·linarith only[ut,rn,en,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,ii,hiv,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,hiv,en,cz,hz,fixed,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[un,ut,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,ut,ii,hiv,lim,cz,lf,bad,za,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67plus,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67plus,zp,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
    ·linarith only[nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fixed,zpay]
    ·linarith only[ut,nv,hiv,en,cz,tight,pn,fixed,lf,bad,zpay,zp,erz,zeroC]
    ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
     ·linarith only[fixed,zero67]
     ·linarith only[un,ut,ii,hiv,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
     ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,hiv,rn,an,en,cz,tight,lf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
    ·linarith only[nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
  ·linarith only[nv,hiv,rn,en,cz,tight,floor,lf,bad,rb,zp,ezr,erz,zeroC]
  ·linarith only[ut,ii,cz,pn,uk,uv,lf,bad,zp,ez,kz,kwz,zeroC]
  ·linarith only[ut,ii,cz,pn,uk,uv,lf,bad,zp,ez,kz,kwz,zeroC]
 ·intro k r e w a H g c b v i p T u z L xT yT yW yV h lev div gh isrc we ff fx cost wu wv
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
  have hpos:(0:ℤ)<128:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  simp only[jetSpec72,skipSpec] at wv
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fyU:-6*128≤yW∨ -6*128+4*(k-r+w)≤yW:=by clear * - wu;omega
  have fyV:-4*128≤yV:=by clear * - wv;omega
  have f0x:2*128≤g∨4*(k-r+w)≤128-1∨128+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2010728567)*v+(230481944)*k+(776382749)*(r-u)+(-1006464413)*e+(-169198141)*(w-u)+(296875661)*c+(2033229187)*e+(25017819)*p+(43063216)*T+(-435366388)*g+(10)*z+(42083487)*L+(5721899)*yT+16128998*yV+25186607*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uk,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,en,cz,we,isrc,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,ii,hiv,cz,we,isrc,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,ii,hiv,cz,isrc,au,uk,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,ii,hiv,cz,we,isrc,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
  ·rcases fy with fy|fy|fy|fy|fy
   ·rcases fyU with fyU|fyU
    ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
   ·rcases fx with fx|fx|fx
    ·rcases fyU with fyU|fyU
     ·linarith only[ut,nb,so,ii,an,en,cz,isrc,pn,au,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
     ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
    ·linarith only[fx,fy]
    ·linarith only[fx,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[fx,fy]
    ·rcases fyU with fyU|fyU
     ·linarith only[ut,nb,so,ii,an,en,cz,isrc,pn,au,bad,gh,ff,fx,zp,fy,fyU,fyV]
     ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,ff,fx,zp,fy,fyU,fyV]
    ·rcases fyU with fyU|fyU
     ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
     ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
   ·rcases fyU with fyU|fyU
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
   ·rcases fyU with fyU|fyU
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
 ·intro k r e w a H g c b v i p T u z L xT yT yW yV h lev gh isrc nk nw nr nl nx cost wu wv shift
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
  have hpos:(0:ℤ)<128:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2010728567)*v+(230481944)*k+(776382749)*(r-u)+(-1006464413)*e+(-169198141)*(w-u)+(296875661)*c+(2033229187)*e+(25017819)*p+(43063216)*T+(-435366388)*g+(10)*z+(42083487)*L+(5721899)*yT+16128998*yV+25186607*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,an,en,isrc,pn,au,floor,bad,rb,cm,nw,zp,nm,ml,my,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,ml,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,ml,mz]
   ·linarith only[nb,so,rn,en,cz,isrc,pn,au,uv,floor,bad,rb,cm,nw,zp,nm,ml,mz]
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nw,zp,nm,ml,mg,my,mz]
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[nb,so,rn,en,isrc,pn,au,uv,floor,bad,rb,cm,nw,zp,mg,my,mz]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mz]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,mz]
   ·rcases mg with mg|mg
    ·linarith only[ut,nb,so,ii,en,cz,isrc,pn,uv,bad,nw,zp,nm,ml,mg,mz]
    ·linarith only[gh,mg,mz]
   ·rcases mg with mg|mg
    ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nw,zp,nm,ml,mg,mz]
    ·linarith only[ut,nb,so,ii,rn,cz,isrc,pn,ur,ue,bad,cm,nw,zp,mg,mz]
 ·intro k r e w a H g c b v i p T u z L xT yT yW yV h lev div high cost ru wu rv wv shift three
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
  have hpos:(0:ℤ)<128:=by omega
  obtain ⟨gh,isrc,hw,we,w2,w5⟩:=high
  have lit:=h.pay.litH (by have := h.q.hH;omega) hw we
  unfold Light54.SH Light54.HighLimit at lit
  have mp:=h.pay.mid (by have := h.q.hH;omega)
  have dp:=h.pay.direct (by have := h.q.hH;omega)
  have step:=h.step gh
  have bucket:=h.bucket gh
  have ma:=triMain72 hpos step cost ru wu rv wv three
  simp only[jetSpec72,skipSpec,TSpec62,psiSpec,auxSpec,threeTrial72] at ma
  obtain ⟨_,hb2,hb3,_,_⟩:=cost
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2010728567)*v+(230481944)*k+(776382749)*(r-u)+(-1006464413)*e+(-169198141)*(w-u)+(296875661)*c+(2033229187)*e+(25017819)*p+(43063216)*T+(-435366388)*g+(10)*z+(42083487)*L+(5721899)*yT+16128998*yV+25186607*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·linarith only[ut,nb,so,an,en,we,w2,pn,au,floor,lf,bad,cm,isrc,zp,ma]
  ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,lf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,bad,gh,isrc,zp,ma]
  ·rcases lt_or_ge (k) (71) with csplit2|csplit2
   ·rcases lt_or_ge (i) (1) with csplit3|csplit3
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit2,csplit3]
    ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit3]
   ·rcases lt_or_ge (w) (141) with csplit4|csplit4
    ·rcases hv with hv|hv
     ·linarith only[ut,ii,an,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit4]
     ·linarith only[un,ut,ii,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit4]
    ·rcases hv with hv|hv
     ·rcases fixed with fixed|fixed
      ·linarith only[ut,ii,hv,pn,fixed,lf,bad,cm,isrc,zp,ma,csplit2,csplit4]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·rcases lt_or_ge ((T/4)) (1) with csplit1|csplit1
        ·linarith only[ii,hv,we,au,tu,fixed,lf,bad,cm,isrc,zp,ma,csplit2,csplit0,csplit1]
        ·linarith only[ii,hv,pn,tu,lf,bad,cm,isrc,zp,ma,csplit2,csplit0,csplit1,csplit4]
       ·linarith only[ut,nb,so,ii,en,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit0]
     ·linarith only[hv,we,ma,csplit4]
  ·rcases lt_or_ge (w) (154) with csplit6|csplit6
   ·rcases lt_or_ge (((r-e)/2)) (52) with csplit8|csplit8
    ·linarith only[un,ut,ii,an,cz,stepR,we,pn,au,bad,gh,zp,ma,csplit6,csplit8]
    ·linarith only[ut,ii,en,cz,stepR,we,pn,au,bad,cm,isrc,zp,ma,csplit6,csplit8]
   ·rcases lt_or_ge (i) (1) with csplit3|csplit3
    ·rcases lt_or_ge (u) (1) with csplit0|csplit0
     ·rcases lt_or_ge (((r-e)/2)) (52) with csplit8|csplit8
      ·linarith only[ut,nb,so,nv,stepR,pn,bad,cm,zp,ma,csplit6,csplit3,csplit0,csplit8]
      ·rcases lt_or_ge (w) (155) with csplit12|csplit12
       ·linarith only[ut,ii,en,stepR,pn,bad,cm,isrc,zp,ma,csplit0,csplit8,csplit12]
       ·linarith only[ut,nb,so,nv,en,pn,bad,cm,isrc,zp,ma,csplit0,csplit12]
     ·rcases lt_or_ge (k) (78) with csplit5|csplit5
      ·linarith only[nb,so,nv,we,au,gh,ma,csplit3,csplit0,csplit5]
      ·rcases fixed with fixed|fixed
       ·linarith only[ut,fixed,csplit0]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[ut,fixed67,csplit0]
        ·linarith only[ii,cz,we,pn,au,uv,fixed67,bad,cm,isrc,zp,ma,csplit0,csplit5]
    ·rcases lt_or_ge (k) (76) with csplit10|csplit10
     ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit10]
     ·linarith only[un,ut,hiv,cz,we,pn,au,bad,gh,isrc,zp,ma,csplit3,csplit10]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (w) (167) with csplit13|csplit13
    ·linarith only[un,ut,ii,en,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit13]
    ·rcases lt_or_ge (u) (1) with csplit0|csplit0
     ·linarith only[ut,nb,so,nv,en,pn,lf,bad,cm,isrc,zp,ma,csplit13,csplit0]
     ·linarith only[ut,nb,so,ii,en,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit0]
   ·linarith only[ut,nb,so,ii,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (u) (1) with csplit0|csplit0
      ·linarith only[nv,en,we,w2,w5,floor,fixed67,bad,cm,isrc,zp,ma,csplit0]
      ·linarith only[en,hv,we,w5,au,floor,fixed67,bad,cm,isrc,zp,ma,csplit0]
     ·rcases lt_or_ge (u) (1) with csplit0|csplit0
      ·linarith only[nv,en,we,w2,w5,floor,fixed67,bad,cm,isrc,zp,ma,csplit0]
      ·linarith only[nv,hv,au,csplit0]
   ·rcases fixed with fixed|fixed
    ·rcases lit2 with lit2|lit2|lit2|lit2
     ·linarith only[fixed,lit2]
     ·rcases lt_or_ge (w) (171) with csplit14|csplit14
      ·linarith only[un,ut,ii,an,cz,we,au,lit0,bad,gh,isrc,zp,ma,csplit14]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (e) (1) with csplit7|csplit7
        ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit14,csplit7]
        ·linarith only[ut,hv,we,w2,fixed,lit0,lit2,bad,cm,isrc,zp,ma,csplit7]
       ·rcases lt_or_ge (v) (1) with csplit15|csplit15
        ·linarith only[ut,ii,en,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit15]
        ·linarith only[ut,hv,we,w2,fixed,lit0,bad,cm,isrc,zp,ma,csplit14,csplit15]
     ·rcases hv with hv|hv
      ·linarith only[ut,ii,hv,we,w2,w5,fixed,lit0,lit2,bad,cm,zp,ma]
      ·linarith only[ut,ii,hv,we,w2,w5,fixed,lit0,lit2,bad,cm,zp,ma]
     ·linarith only[ut,nv,en,we,w2,w5,au,lit2,bad,cm,isrc,zp,ma]
    ·linarith only[ii,en,we,w2,w5,au,fixed,lit0,bad,cm,isrc,zp,ma]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (w) (171) with csplit14|csplit14
       ·linarith only[ut,ii,an,en,cz,we,w2,au,lit0,bad,gh,zp,ma,csplit14]
       ·rcases lt_or_ge (e) (1) with csplit7|csplit7
        ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit14,csplit7]
        ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lit2,bad,cm,zp,ma,csplit7]
      ·linarith only[ut,ii,hv,we,w2,w5,fixed,lit0,lit2,bad,cm,zp,ma]
      ·linarith only[ut,nv,en,we,w2,w5,au,lit2,bad,cm,isrc,zp,ma]
     ·linarith only[en,hv,we,w2,w5,au,fixed,lit0,bad,cm,isrc,zp,ma]
    ·rcases fixed with fixed|fixed
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (v) (1) with csplit15|csplit15
       ·linarith only[ut,ii,cz,hv,we,w5,fixed,lit0,lit2,bad,zp,ma,csplit15]
       ·linarith only[ut,ii,cz,hv,we,w2,fixed,lit0,bad,isrc,zp,ma,csplit15]
      ·rcases lt_or_ge (e) (1) with csplit7|csplit7
       ·linarith only[ii,lit2,isrc,csplit7]
       ·linarith only[ut,cz,hv,we,w2,w5,fixed,lit0,lit2,bad,zp,ma,csplit7]
      ·linarith only[ut,nv,en,hv,w2,w5,au,lit2,bad,cm,isrc,zp,ma]
     ·linarith only[nv,en,hv,w2,w5,au,fixed,lit0,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[en,we,w2,w5,au,uv,floor,fixed67,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,ii,en,we,w2,w5,au,lit0,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,ii,we,w2,w5,au,uv,lit0,lf,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·linarith only[nv,en,we,w2,w5,au,floor,fixed,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,en,we,w2,w5,au,uv,lit0,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,ii,en,we,w2,w5,uv,lit0,lf,bad,cm,isrc,zp,ma]
set_option maxHeartbeats 85000000 in
theorem payG128z72 : TriEligible72 .z .psi 128 ⟨1005001000,1005001000,-2997499500,534496310,1500100120,-1421157339,-10000000,0,610302833,3020000120,55489063,86254823,-1247450760,10,144832409,103982048,7401163⟩ 0 0:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yV h lev div zero cost wu wv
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
  have hpos:(0:ℤ)<128:=by omega
  obtain ⟨ez,ezr,erz,kz,kwz,tight,_⟩:=h.noG zero
  obtain ⟨s0,hz,g0,n0,v0⟩:=zero
  have z0:=h.pay.zero rfl
  have za0:=h.pay.litZ rfl
  unfold Light54.SZ at za0
  have zeroC:=triZero72 hpos cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,firstTrial72,minusTrial72,jetSpec72,skipSpec] at zeroC
  simp only[Zero,TSpec62,psiSpec,auxSpec] at wu
  have zero67:=h.zero67
  have zero67plus:=h.zero67plus
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have vc:v≤0∨e=0∧2≤r∧w≤0:=by clear * - v0 hiv nv ii;omega
  have vc2:v≤0∨0≤w∨1≤k+w:=by clear * - v0 hiv nv ii;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have large:8*k-4*w-34-31*i≤0∨5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u):=by clear * - f2;omega
  have fZ:T≤0∨2≤T:=by clear * - pl;omega
  have zpay:1≤T∨8*k-4*w-34-31*i+a+e≤ -1∨5*(8*k-4*w+a+e)-40*r+10*a-2≤3*(p+34+31*i):=by clear * - pl z0;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  have negx:4*(k-r+w)≤ -128-1∨1-128≤4*(k-r+w)∨ -128≤xT∨128≤z:=by clear * - wu hpos;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(534496310)*k+(1500100120)*(r-u)+(-1421157339)*e+(-10000000)*(w-u)+(610302833)*c+(55489063)*p+(86254823)*T+(10)*z+(144832409)*L+(103982048)*xT+(7401163)*yT):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·linarith only[un,ut,nb,so,ii,rn,hs,cz,pn,bad,zp,ezr,kwz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fixed,zpay]
    ·linarith only[ut,nv,hiv,cz,hz,tight,pn,fixed,lf,xf,bad,zpay,zp,ez,zeroC]
    ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
     ·linarith only[fixed,zero67plus]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[ut,nv,hiv,rn,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,ii,hiv,en,lim,cz,uv,lf,xf,bad,zero67plus,zero67,zp,ezr,zeroC]
      ·linarith only[ut,hiv,rn,lim,cz,lf,xf,bad,zpay,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,ut,hiv,rn,en,lim,cz,lf,xf,bad,za,zero67,zp,ezr,zeroC]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
      ·linarith only[un,ut,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,zeroC]
      ·linarith only[un,ut,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[ut,nv,hiv,rn,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[un,ut,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,ut,hiv,rn,en,lim,cz,lf,xf,bad,za,zero67,zp,ezr,zeroC]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,hiv,en,lim,cz,hz,fixed,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
     ·linarith only[ut,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[ut,nv,hiv,rn,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,ut,hiv,rn,en,lim,cz,lf,xf,bad,za,zero67,zp,ezr,zeroC]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,hiv,rn,en,lim,cz,hz,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
     ·linarith only[ut,hiv,rn,en,lim,cz,hz,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
    ·linarith only[nv,hiv,rn,en,cz,tight,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·linarith only[nv,hiv,rn,cz,hz,tight,floor,lf,xf,bad,rb,zp,ez,ezr,zeroC]
  ·linarith only[nv,hiv,rn,en,cz,tight,floor,lf,xf,bad,rb,zp,ezr,erz,zeroC]
  ·rcases lt_or_ge (((r-e)/2)) (16) with csplit0|csplit0
   ·linarith only[nv,stepR,ez,kwz,zeroC,csplit0]
   ·rcases negx with negx|negx|negx|negx
    ·linarith only[zeroC,negx]
    ·linarith only[zeroC,negx]
    ·linarith only[ut,nb,so,ii,cz,pn,uk,uv,lf,bad,zp,ez,kwz,zeroC,negx]
    ·rcases fZ with fZ|fZ
     ·rcases hv with hv|hv
      ·linarith only[ut,ii,cz,stepR,hv,pn,lf,xf,bad,fZ,kz,kwz,zeroC,negx,csplit0]
      ·rcases vc with vc|vc
       ·linarith only[ut,ii,cz,stepR,hv,vc,pn,lf,xf,bad,fZ,kwz,zeroC,negx,csplit0]
       ·rcases vc2 with vc2|vc2|vc2
        ·linarith only[ut,cz,stepR,hv,vc,vc2,pn,lf,xf,bad,fZ,kwz,zeroC,negx,csplit0]
        ·linarith only[ut,nb,so,ii,cz,hv,vc2,pn,au,lf,xf,bad,ez,zeroC,negx]
        ·rcases lt_or_ge (((r-e)/2)) (17) with csplit1|csplit1
         ·linarith only[stepR,vc,vc2,zeroC,csplit1]
         ·linarith only[ut,ii,en,cz,stepR,pn,uv,lf,xf,bad,ez,kz,zeroC,negx,csplit1]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[fixed67,fZ]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (u) (1) with csplit2|csplit2
        ·rcases lt_or_ge ((T/4)) (1) with csplit3|csplit3
         ·linarith only[tu,fZ,csplit2,csplit3]
         ·rcases lt_or_ge (w) (0) with csplit4|csplit4
          ·rcases lt_or_ge ((T/4)) (3) with csplit5|csplit5
           ·linarith only[ii,cz,hv,au,tu,fixed67,lf,xf,bad,ez,kwz,zeroC,negx,csplit2,csplit4,csplit5]
           ·linarith only[ii,cz,hv,pn,tu,lf,xf,bad,ez,kwz,zeroC,negx,csplit2,csplit4,csplit5]
          ·rcases lt_or_ge (k) (1) with csplit6|csplit6
           ·linarith only[nb,so,cz,stepR,hv,pn,tu,lf,xf,bad,zeroC,negx,csplit2,csplit3,csplit4,csplit6,csplit0]
           ·linarith only[ii,cz,hv,pn,au,fixed67,lf,xf,bad,ez,zeroC,negx,csplit2,csplit4,csplit6]
        ·linarith only[ii,cz,stepR,hv,pn,au,uk,fixed67,lf,xf,bad,ez,zeroC,negx,csplit2,csplit0]
       ·rcases tv with tv|tv
        ·linarith only[tv,fZ]
        ·linarith only[ii,cz,hv,pn,au,tv,fixed67,lf,xf,bad,zp,ez,kwz,zeroC]
  ·linarith only[ut,nb,so,ii,cz,pn,uk,uv,lf,xf,bad,zp,ez,kwz,zeroC]
 ·intro k r e w a H g c b v i p T u z L xT yT yW yV h lev div gh isrc we ff fx cost wu wv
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
  have hpos:(0:ℤ)<128:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have f0x:2*128≤g∨4*(k-r+w)≤128-1∨128+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(534496310)*k+(1500100120)*(r-u)+(-1421157339)*e+(-10000000)*(w-u)+(610302833)*c+(3020000120)*e+(55489063)*p+(86254823)*T+(-1247450760)*g+(10)*z+(144832409)*L+(103982048)*xT+(7401163)*yT):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fy with fy|fy|fy|fy|fy
   ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,zp,fy]
   ·linarith only[ut,nb,so,nv,en,cz,isrc,pn,uv,lf,xf,bad,gh,ff,zp,fy]
   ·linarith only[ut,nb,so,en,cz,we,isrc,pn,uv,lf,xf,bad,gh,ff,zp,fy]
   ·linarith only[ut,nb,so,en,cz,we,isrc,pn,uv,lf,xf,bad,gh,ff,zp,fy]
   ·linarith only[ut,hiv,cz,we,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy]
  ·rcases fy with fy|fy|fy|fy|fy
   ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,lf,xf,bad,gh,ff,zp,fy]
   ·rcases fx with fx|fx|fx
    ·rcases f0x with f0x|f0x|f0x|f0x
     ·linarith only[ut,nb,so,nv,an,en,isrc,pn,au,lf,xf,bad,cm,ff,fx,zp,f0x,fy]
     ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,lf,xf,bad,gh,ff,zp,f0x,fy]
     ·linarith only[fx,f0x]
     ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,lf,bad,gh,ff,fx,zp,f0x,fy]
    ·linarith only[fx,fy]
    ·linarith only[fx,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[fx,fy]
    ·linarith only[ut,nb,so,an,en,cz,we,isrc,pn,au,xf,bad,gh,ff,fx,zp,fy]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,fx,zp,fy]
   ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,zp,fy]
   ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,zp,fy]
 ·intro k r e w a H g c b v i p T u z L xT yT yW yV h lev gh isrc nk nw nr nl nx cost wu wv shift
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
  have hpos:(0:ℤ)<128:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have shift0:=shift rfl
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have gdiv:g=128*(g/128):=by clear * - hg;omega
  have lowZ:2*128≤g∨L≤ -1∨2*128≤L:=by clear * - shift0 step;omega
  have hghZ:2*128≤g∨L≤4*128-1∨6*128≤L:=by clear * - shift0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(534496310)*k+(1500100120)*(r-u)+(-1421157339)*e+(-10000000)*(w-u)+(610302833)*c+(3020000120)*e+(55489063)*p+(86254823)*T+(-1247450760)*g+(10)*z+(144832409)*L+(103982048)*xT+(7401163)*yT):=by clear * - contra;omega
  rcases lowZ with lowZ|lowZ|lowZ
  ·rcases nm with nm|nm
   ·rcases my with my|my
    ·linarith only[lowZ,my]
    ·linarith only[ut,nb,so,nv,an,en,isrc,pn,au,bad,cm,nw,nl,zp,lowZ,nm,ml,mx,my]
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[lowZ,my]
     ·linarith only[ut,nb,so,nv,en,isrc,pn,uv,bad,cm,nk,zp,lowZ,nm,ml,mx,mg,my]
    ·rcases my with my|my
     ·linarith only[lowZ,my]
     ·linarith only[ut,nb,so,ii,rn,lim,isrc,pn,au,uv,bad,cm,nk,zp,lowZ,nm,mx,mg,my]
  ·linarith only[nl,lowZ]
  ·rcases nm with nm|nm
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,nv,an,en,isrc,pn,au,bad,cm,nw,zp,lowZ,nm,ml,mx,my,mz]
    ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,bad,gh,nw,zp,lowZ,nm,mx,mz]
    ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,bad,gh,nw,zp,lowZ,nm,mx,mz]
    ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,bad,gh,nw,zp,nm,ml,mx,mz]
    ·linarith only[ut,nb,so,rn,hs,an,en,cz,isrc,pn,au,bad,gh,nw,zp,nm,ml,mx,mz]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases mg with mg|mg
     ·rcases my with my|my
      ·linarith only[my,mz]
      ·linarith only[ut,nb,so,nv,en,isrc,pn,uv,bad,cm,nk,zp,nm,ml,mx,mg,my,mz]
     ·rcases my with my|my
      ·linarith only[my,mz]
      ·linarith only[ut,nb,so,ii,rn,lim,isrc,pn,au,uv,bad,cm,nk,zp,nm,mx,mg,my,mz]
    ·linarith only[ut,nb,so,nv,en,cz,isrc,pn,uv,bad,gh,nk,zp,lowZ,nm,mx,mz]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,ul,uv,bad,gh,nk,zp,lowZ,nm,mx,mz]
    ·linarith only[ut,nb,so,nv,en,cz,isrc,pn,uv,bad,gh,nk,zp,nm,ml,mx,mz]
    ·rcases mg with mg|mg
     ·linarith only[ut,nb,so,nv,en,isrc,pn,uv,bad,cm,nk,zp,nm,ml,mx,mg,mz]
     ·rcases hghZ with hghZ|hghZ|hghZ
      ·rcases my with my|my
       ·linarith only[hghZ,my]
       ·linarith only[ut,nb,so,ii,rn,lim,isrc,pn,au,uv,bad,cm,nk,zp,hghZ,mx,mg,my]
      ·linarith only[hghZ,mz]
      ·rcases my with my|my
       ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,cm,nk,zp,hghZ,my,mz]
       ·rcases lt_or_ge ((g/128)) (2) with csplit0|csplit0
        ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,gdiv,cm,nk,zp,hghZ,nm,my,mz,csplit0]
        ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,gdiv,cm,nk,zp,mx,mg,my,csplit0]
 ·intro k r e w a H g c b v i p T u z L xT yT yW yV h lev div high cost ru wu rv wv shift three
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
  have hpos:(0:ℤ)<128:=by omega
  obtain ⟨gh,isrc,hw,we,w2,w5⟩:=high
  have lit:=h.pay.litH (by have := h.q.hH;omega) hw we
  unfold Light54.SH Light54.HighLimit at lit
  have mp:=h.pay.mid (by have := h.q.hH;omega)
  have dp:=h.pay.direct (by have := h.q.hH;omega)
  have step:=h.step gh
  have bucket:=h.bucket gh
  have ma:=triMain72 hpos step cost ru wu rv wv three
  simp only[jetSpec72,skipSpec,TSpec62,psiSpec,auxSpec,threeTrial72] at ma
  obtain ⟨_,hb2,hb3,_,_⟩:=cost
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(534496310)*k+(1500100120)*(r-u)+(-1421157339)*e+(-10000000)*(w-u)+(610302833)*c+(3020000120)*e+(55489063)*p+(86254823)*T+(-1247450760)*g+(10)*z+(144832409)*L+(103982048)*xT+(7401163)*yT):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·linarith only[ut,nb,so,nv,an,en,we,w2,pn,au,lf,xf,bad,cm,isrc,zp,ma]
  ·linarith only[ut,nb,so,nv,an,en,cz,we,pn,au,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,nv,an,en,cz,we,pn,au,lf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,nv,an,en,cz,we,pn,au,xf,bad,gh,isrc,zp,ma]
  ·rcases lt_or_ge (k) (71) with csplit0|csplit0
   ·rcases lt_or_ge (i) (1) with csplit1|csplit1
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit0,csplit1]
    ·rcases lt_or_ge (w) (142) with csplit2|csplit2
     ·linarith only[un,ut,an,cz,we,pn,au,lf,xf,bad,gh,isrc,zp,ma,csplit1,csplit2]
     ·linarith only[ut,nb,so,nv,cz,we,pn,au,lf,xf,bad,cm,isrc,zp,ma,csplit1,csplit2]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (w) (141) with csplit3|csplit3
     ·linarith only[ut,ii,an,cz,hv,we,pn,au,lf,xf,bad,gh,isrc,zp,ma,csplit3]
     ·rcases fixed with fixed|fixed
      ·linarith only[ut,ii,hv,pn,fixed,lf,xf,bad,cm,isrc,zp,ma,csplit0,csplit3]
      ·rcases lt_or_ge (u) (1) with csplit4|csplit4
       ·linarith only[ii,hv,we,pn,fixed,lf,xf,bad,cm,isrc,zp,ma,csplit0,csplit3,csplit4]
       ·linarith only[ut,nb,so,en,cz,we,pn,au,lf,xf,bad,gh,isrc,zp,ma,csplit0,csplit4]
    ·linarith only[ut,nb,so,ii,cz,hv,we,pn,au,lf,xf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,nv,an,en,cz,we,pn,au,bad,gh,isrc,zp,ma]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (k) (84) with csplit5|csplit5
    ·rcases lt_or_ge (e) (1) with csplit6|csplit6
     ·linarith only[nb,so,nv,an,we,gh,isrc,ma,csplit5,csplit6]
     ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit6]
    ·linarith only[un,ut,ii,en,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit5]
   ·linarith only[ut,nb,so,ii,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nv,hiv,we,w2,w5,au,floor,xf,bad,cm,isrc,zp,ma]
  ·linarith only[ut,nv,hiv,we,w2,w5,au,floor,lf,xf,bad,cm,isrc,zp,ma]
  ·linarith only[ut,nv,hiv,we,w2,w5,au,floor,lf,xf,bad,cm,isrc,zp,ma]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

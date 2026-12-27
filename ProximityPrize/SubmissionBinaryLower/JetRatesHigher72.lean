import ProximityPrize.SubmissionBinaryLower.JetRatesMulti72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace
set_option maxRecDepth 8200
set_option maxHeartbeats 85000000 in
theorem payG512d72 : TriEligible72 .d .psi 512 ⟨1005001000,1005001000,-2997499500,409356351,1090893809,-1499849880,-225078196,0,291395338,3020000120,37287328,61731012,-674445765,10,66583909,28119180,1614348⟩ 51553957 0:=by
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
  have hpos:(0:ℤ)<512:=by omega
  obtain ⟨ez,ezr,erz,kz,kwz,tight,_⟩:=h.noG zero
  obtain ⟨s0,hz,g0,n0,v0⟩:=zero
  have z0:=h.pay.zero rfl
  have za0:=h.pay.litZ rfl
  unfold Light54.SZ at za0
  have zeroC:=triZero72 hpos cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,firstTrial72,minusTrial72,jetSpec72,skipSpec] at zeroC
  have zero67:=h.zero67
  have zero67plus:=h.zero67plus
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have stepD:k-r+w=128*((k-r+w)/128):=by clear * - div;omega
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
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(409356351)*k+(1090893809)*(r-u)+(-1499849880)*e+(-225078196)*(w-u)+(291395338)*c+(37287328)*p+(61731012)*T+(10)*z+(66583909)*L+(28119180)*xT+(1614348)*yT+51553957*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,nb,so,ii,hs,cz,gap,pn,bad,zp,ezr,erz,zeroC]
   ·linarith only[un,ut,ii,nv,cz,gap,pn,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fixed,zpay]
    ·linarith only[ut,nv,hiv,cz,hz,tight,pn,fixed,lf,xf,bad,zpay,zp,ez,zeroC]
    ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
     ·linarith only[fixed,zero67plus]
     ·linarith only[un,ut,ii,en,lim,cz,lf,xf,bad,zpay,zero67plus,zp,ez,ezr,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,ii,hiv,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[un,ut,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,ut,ii,hiv,lim,cz,lf,xf,bad,za,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
     ·linarith only[ut,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,ii,hiv,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,ut,ii,hiv,lim,cz,lf,xf,bad,za,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
    ·linarith only[nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases large with large|large
    ·linarith only[ut,nv,hiv,en,cz,tight,floor,fixed,lf,xf,bad,large,zp,erz,zeroC]
    ·linarith only[ut,nv,hiv,en,cz,fixed,lf,xf,bad,large,zp,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
    ·linarith only[nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·linarith only[nv,hiv,rn,en,cz,tight,floor,lf,xf,bad,rb,zp,ezr,erz,zeroC]
  ·linarith only[ut,nb,so,ii,cz,pn,uk,uv,lf,xf,bad,zp,ez,kwz,zeroC]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (((r-e)/2)) (128) with csplit1|csplit1
    ·linarith only[nv,stepR,ez,kwz,zeroC,csplit1]
    ·rcases fZ with fZ|fZ
     ·rcases lt_or_ge (w) (1) with csplit9|csplit9
      ·rcases lt_or_ge (((k-r+w)/128)) (-2) with csplit10|csplit10
       ·linarith only[ut,ii,cz,stepD,hv,pn,lf,xf,bad,fZ,zp,ez,kz,kwz,zeroC,csplit10]
       ·linarith only[ut,nb,so,ii,cz,stepR,stepD,hv,pn,lf,xf,bad,fZ,zp,zeroC,csplit1,csplit9,csplit10]
      ·linarith only[ut,nb,so,ii,nv,cz,pn,lf,xf,bad,fZ,zp,ez,zeroC,csplit9]
     ·rcases fixed with fixed|fixed
      ·linarith only[fixed,fZ]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[fixed67,fZ]
       ·rcases lt_or_ge (w) (0) with csplit11|csplit11
        ·rcases lt_or_ge ((T/4)) (4) with csplit16|csplit16
         ·linarith only[ii,cz,stepR,hv,au,uk,tu,fixed67,lf,xf,bad,zp,ez,kwz,zeroC,csplit11,csplit16,csplit1]
         ·linarith only[ii,cz,stepR,hv,pn,uk,uv,tu,lf,xf,bad,zp,ez,kwz,zeroC,csplit16,csplit1]
        ·rcases lt_or_ge (u) (1) with csplit3|csplit3
         ·rcases lt_or_ge ((T/4)) (1) with csplit4|csplit4
          ·linarith only[tu,fZ,csplit3,csplit4]
          ·rcases lt_or_ge (k) (1) with csplit13|csplit13
           ·rcases source with source|source
            ·rcases lt_or_ge (e) (1) with csplit14|csplit14
             ·linarith only[nb,so,cz,source,pn,uk,tu,lf,xf,bad,zp,zeroC,csplit3,csplit4,csplit11,csplit14]
             ·rcases lt_or_ge (((k-r+w)/128)) (-2) with csplit10|csplit10
              ·linarith only[nb,so,ii,cz,stepD,pn,au,uk,fixed,lf,xf,bad,fZ,zp,ez,zeroC,csplit11,csplit10]
              ·linarith only[nb,so,nv,stepR,stepD,source,csplit13,csplit1,csplit14,csplit10]
            ·linarith only[cz,stepR,hv,source,pn,tu,lf,xf,bad,zp,kz,zeroC,csplit3,csplit4,csplit11,csplit1]
           ·linarith only[ii,cz,hv,pn,au,fixed67,lf,xf,bad,zp,ez,zeroC,csplit3,csplit11,csplit13]
         ·rcases lt_or_ge ((T/4)) (3) with csplit12|csplit12
          ·linarith only[ii,cz,hv,au,uk,tu,fixed67,lf,xf,bad,zp,ez,zeroC,csplit3,csplit12,csplit11]
          ·linarith only[ii,cz,hv,pn,uk,tu,lf,xf,bad,zp,ez,zeroC,csplit3,csplit12,csplit11]
   ·rcases vc2 with vc2|vc2|vc2
    ·rcases fZ with fZ|fZ
     ·rcases lt_or_ge (w) (-1) with csplit5|csplit5
      ·linarith only[ut,ii,cz,vc2,pn,lf,xf,bad,fZ,zp,ez,kwz,zeroC,csplit5]
      ·linarith only[ut,ii,cz,hv,vc2,pn,lf,xf,bad,fZ,zp,ez,zeroC,csplit5]
     ·rcases fixed with fixed|fixed
      ·linarith only[fixed,fZ]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[fixed67,fZ]
       ·linarith only[ii,cz,hv,vc2,pn,au,fixed67,lf,xf,bad,zp,ez,kwz,zeroC]
    ·linarith only[ut,nb,so,ii,cz,hv,vc2,pn,au,lf,xf,bad,zp,ez,zeroC]
    ·rcases lt_or_ge (w) (-1) with csplit5|csplit5
     ·linarith only[ut,ii,hiv,cz,vc2,pn,uv,lf,xf,bad,zp,ez,zeroC,csplit5]
     ·rcases lt_or_ge (k) (3) with csplit6|csplit6
      ·rcases lt_or_ge (((r-e)/2)) (129) with csplit7|csplit7
       ·linarith only[ut,ii,cz,stepR,hv,vc2,pn,au,lf,xf,bad,zp,ez,zeroC,csplit7]
       ·linarith only[ut,ii,en,cz,stepR,pn,uv,lf,xf,bad,zp,ez,kz,zeroC,csplit5,csplit7]
      ·linarith only[ut,ii,en,cz,pn,uv,lf,xf,bad,zp,ez,zeroC,csplit5,csplit6]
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
  have hpos:(0:ℤ)<512:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fyU:-6*512≤yW∨ -6*512+4*(k-r+w)≤yW:=by clear * - wu;omega
  have f0x:2*512≤g∨4*(k-r+w)≤512-1∨512+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(409356351)*k+(1090893809)*(r-u)+(-1499849880)*e+(-225078196)*(w-u)+(291395338)*c+(3020000120)*e+(37287328)*p+(61731012)*T+(-674445765)*g+(10)*z+(66583909)*L+(28119180)*xT+(1614348)*yT+51553957*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,cz,we,isrc,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,ii,hiv,cz,we,isrc,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,au,uk,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,ii,hiv,cz,we,isrc,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
  ·rcases fy with fy|fy|fy|fy|fy
   ·rcases fyU with fyU|fyU
    ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·rcases fx with fx|fx|fx
    ·rcases fyU with fyU|fyU
     ·rcases f0x with f0x|f0x|f0x|f0x
      ·linarith only[ut,nb,so,an,en,isrc,pn,au,floor,lf,xf,bad,cm,ff,fx,zp,f0x,fy,fyU]
      ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,xf,bad,gh,ff,zp,f0x,fy,fyU]
      ·linarith only[fx,f0x]
      ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,bad,gh,ff,fx,zp,f0x,fy,fyU]
     ·rcases f0x with f0x|f0x|f0x|f0x
      ·linarith only[ut,nb,so,an,en,isrc,pn,au,floor,lf,xf,bad,cm,ff,fx,zp,f0x,fy,fyU]
      ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,xf,bad,gh,ff,zp,f0x,fy,fyU]
      ·linarith only[fx,f0x]
      ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,bad,gh,ff,fx,zp,f0x,fy,fyU]
    ·linarith only[fx,fy]
    ·linarith only[fx,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[fx,fy]
    ·rcases fyU with fyU|fyU
     ·linarith only[ut,nb,so,ii,an,en,cz,isrc,pn,au,xf,bad,gh,ff,fx,zp,fy,fyU]
     ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,xf,bad,gh,ff,fx,zp,fy,fyU]
    ·rcases fyU with fyU|fyU
     ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,fx,zp,fy,fyU]
     ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,fx,zp,fy,fyU]
   ·rcases fyU with fyU|fyU
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·rcases fyU with fyU|fyU
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,rb,ff,zp,fy,fyU]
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
  have hpos:(0:ℤ)<512:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(409356351)*k+(1090893809)*(r-u)+(-1499849880)*e+(-225078196)*(w-u)+(291395338)*c+(3020000120)*e+(37287328)*p+(61731012)*T+(-674445765)*g+(10)*z+(66583909)*L+(28119180)*xT+(1614348)*yT+51553957*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,an,en,isrc,pn,au,floor,bad,cm,nw,nl,zp,nm,ml,mx,my,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,mx,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[nb,so,rn,an,en,cz,isrc,pn,au,floor,bad,rb,gh,nw,zp,nm,ml,mx,mz]
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nw,zp,nm,ml,mx,mg,my,mz]
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[nb,so,rn,en,isrc,pn,au,uv,floor,bad,rb,cm,nw,zp,mx,mg,my,mz]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,mx,mz]
   ·rcases mg with mg|mg
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,nw,zp,nm,ml,mx,mg,mz]
    ·linarith only[gh,mg,mz]
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nw,zp,nm,mg,my,mz]
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nw,zp,nm,mg,my,mz]
    ·rcases my with my|my
     ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,cm,nw,zp,mg,my,mz]
     ·linarith only[ut,nb,so,ii,rn,cz,isrc,pn,ur,ue,bad,nw,zp,nm,mg,my,mz]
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
  have hpos:(0:ℤ)<512:=by omega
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
  have cdiv:c=1024*(c/1024)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(409356351)*k+(1090893809)*(r-u)+(-1499849880)*e+(-225078196)*(w-u)+(291395338)*c+(3020000120)*e+(37287328)*p+(61731012)*T+(-674445765)*g+(10)*z+(66583909)*L+(28119180)*xT+(1614348)*yT+51553957*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·linarith only[ut,nb,so,an,en,we,w2,pn,au,floor,lf,xf,bad,cm,isrc,zp,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,xf,bad,gh,isrc,zp,ma]
  ·rcases lt_or_ge (k) (282) with csplit2|csplit2
   ·rcases lt_or_ge (i) (1) with csplit3|csplit3
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit2,csplit3]
    ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,lf,xf,bad,gh,isrc,zp,ma,csplit3]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (u) (1) with csplit0|csplit0
     ·rcases lt_or_ge (((r-e)/2)) (231) with csplit4|csplit4
      ·linarith only[ut,ii,an,cz,stepR,hv,we,pn,au,lf,xf,bad,gh,zp,ma,csplit2,csplit4]
      ·linarith only[ut,nb,so,ii,en,stepR,pn,lf,xf,bad,cm,isrc,zp,ma,csplit0,csplit4]
     ·linarith only[ut,nb,so,ii,en,cz,we,pn,au,lf,xf,bad,gh,isrc,zp,ma,csplit0]
    ·rcases lt_or_ge (k) (284) with csplit15|csplit15
     ·linarith only[hv,we,gh,ma,csplit15]
     ·linarith only[un,ut,ii,hiv,cz,we,pn,au,lf,xf,bad,gh,isrc,zp,ma,csplit15]
  ·linarith only[ut,nb,so,an,en,cz,we,pn,au,floor,bad,gh,isrc,zp,ma]
  ·rcases lt_or_ge (((r-e)/2)) (180) with csplit8|csplit8
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (u) (1) with csplit0|csplit0
     ·rcases lt_or_ge (i) (1) with csplit3|csplit3
      ·rcases lt_or_ge (e) (1) with csplit7|csplit7
       ·linarith only[nb,so,nv,an,stepR,we,gh,ma,csplit8,csplit3,csplit7]
       ·rcases lt_or_ge (w) (666) with csplit6|csplit6
        ·linarith only[un,ut,ii,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit7,csplit6]
        ·rcases fixed with fixed|fixed
         ·linarith only[ut,nb,so,nv,pn,fixed,lf,bad,cm,zp,ma,csplit3,csplit7,csplit6]
         ·linarith only[nb,so,nv,we,pn,fixed,lf,bad,cm,zp,ma,csplit3,csplit7,csplit6,csplit0]
      ·rcases lt_or_ge (k) (332) with csplit17|csplit17
       ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit17]
       ·rcases lt_or_ge (((r-e)/2)) (179) with csplit14|csplit14
        ·linarith only[an,eu,stepR,we,gh,ma,csplit17,csplit14]
        ·linarith only[ut,nb,so,nv,stepR,pn,lf,bad,cm,isrc,zp,ma,csplit3,csplit0,csplit14]
     ·linarith only[ut,nb,so,nv,cz,stepR,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit8,csplit0]
    ·linarith only[eu,stepR,hv,we,gh,ma,csplit8]
   ·rcases fixed with fixed|fixed
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (w) (667) with csplit12|csplit12
      ·linarith only[ut,ii,en,stepR,pn,fixed,lf,bad,cm,isrc,zp,ma,csplit8,csplit12]
      ·linarith only[ut,nb,so,nv,en,pn,fixed,lf,bad,cm,isrc,zp,ma,csplit12]
     ·linarith only[ut,ii,stepR,hv,we,pn,fixed,lf,bad,cm,isrc,zp,ma,csplit8]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[ut,nb,so,nv,en,stepR,we,fixed,fixed67,lf,bad,cm,isrc,zp,ma,csplit8]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·rcases lt_or_ge ((T/4)) (1) with csplit1|csplit1
        ·linarith only[nb,so,nv,en,stepR,we,tu,fixed,lf,bad,cm,isrc,zp,ma,csplit8,csplit0,csplit1]
        ·rcases lt_or_ge (w) (667) with csplit12|csplit12
         ·linarith only[ii,en,stepR,hv,pn,tu,lf,bad,cm,zp,ma,csplit8,csplit0,csplit1,csplit12]
         ·linarith only[nb,so,nv,en,pn,tu,lf,bad,cm,isrc,zp,ma,csplit0,csplit1,csplit12]
       ·rcases lt_or_ge (k) (334) with csplit5|csplit5
        ·linarith only[ut,nb,so,nv,stepR,pn,ul,lf,bad,cm,isrc,zp,ma,csplit8,csplit5]
        ·linarith only[ii,en,cz,hv,we,pn,au,fixed67,lf,bad,cm,zp,ma,csplit0,csplit5]
      ·linarith only[ii,stepR,hv,we,pn,au,fixed67,lf,bad,cm,isrc,zp,ma,csplit8]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[nv,en,we,w2,w5,au,floor,fixed67,xf,bad,cm,isrc,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases lit2 with lit2|lit2|lit2|lit2
     ·linarith only[fixed,lit2]
     ·rcases lt_or_ge (w) (683) with csplit18|csplit18
      ·linarith only[un,ut,ii,an,cz,we,au,lit0,xf,bad,gh,isrc,zp,ma,csplit18]
      ·rcases hv with hv|hv
       ·linarith only[ut,ii,hv,we,w2,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit18]
       ·rcases lt_or_ge (v) (1) with csplit19|csplit19
        ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,xf,bad,cm,isrc,zp,ma,csplit19]
        ·linarith only[ut,ii,hv,we,w2,fixed,lit0,xf,bad,cm,isrc,zp,ma,csplit19]
     ·rcases hv with hv|hv
      ·linarith only[ut,ii,hv,we,w2,w5,fixed,lit0,lit2,xf,bad,cm,zp,ma]
      ·linarith only[ut,ii,hv,we,w2,w5,fixed,lit0,lit2,xf,bad,cm,zp,ma]
     ·linarith only[ut,nv,en,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
    ·linarith only[en,we,w2,w5,au,uv,fixed,lit0,xf,bad,cm,isrc,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases hv with hv|hv
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (w) (683) with csplit18|csplit18
       ·linarith only[ut,ii,an,en,cz,we,w2,au,lit0,xf,bad,gh,zp,ma,csplit18]
       ·rcases lt_or_ge (e) (1) with csplit7|csplit7
        ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit18,csplit7]
        ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit7]
      ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit0,lit2,xf,bad,cm,zp,ma]
      ·linarith only[ut,nv,en,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (v) (1) with csplit19|csplit19
       ·linarith only[ut,ii,hv,we,w5,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit19]
       ·linarith only[ut,ii,hv,we,w2,fixed,lit0,xf,bad,cm,isrc,zp,ma,csplit19]
      ·rcases lt_or_ge (e) (1) with csplit7|csplit7
       ·linarith only[ii,lit2,isrc,csplit7]
       ·rcases lt_or_ge (i) (1) with csplit3|csplit3
        ·linarith only[ut,hv,we,w2,w5,fixed,lit0,xf,bad,cm,zp,ma,csplit7,csplit3]
        ·linarith only[hiv,eu,lit2,csplit3]
      ·linarith only[ut,nv,en,hv,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
    ·linarith only[en,we,w2,w5,au,uv,fixed,lit0,xf,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[nv,en,we,w2,w5,au,floor,fixed67,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,en,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,en,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·linarith only[nv,en,we,w2,w5,au,floor,fixed,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,en,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,en,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]
set_option maxHeartbeats 85000000 in
theorem payG512e72 : TriEligible72 .e .psi 512 ⟨1005001000,1005001000,-2997499500,286515833,1213734327,-1499849880,-225681093,0,306055013,3020000120,40974970,67152358,-678843727,10,67639705,0,913847⟩ 52091184 21903368:=by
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
  have hpos:(0:ℤ)<512:=by omega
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
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(286515833)*k+(1213734327)*(r-u)+(-1499849880)*e+(-225681093)*(w-u)+(306055013)*c+(40974970)*p+(67152358)*T+(10)*z+(67639705)*L+(913847)*yT+21903368*yV+52091184*yW):=by clear * - contra;omega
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
      ·rcases hv with hv|hv
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,en,lim,cz,hv,lf,bad,za,zero67,zp,ez,ezr,zeroC]
        ·linarith only[ut,nv,hiv,en,cz,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·rcases vc with vc|vc
        ·linarith only[ut,en,cz,hv,tight,vc,fixed,lf,bad,zero67,zp,ez,zeroC]
        ·linarith only[ut,hiv,en,cz,hv,vc,au,lf,bad,zero67,zp,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,bad,zero67plus,zp,ezr,erz,zeroC]
     ·linarith only[ut,hiv,rn,en,lim,cz,lf,bad,zero67plus,zp,ezr,erz,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,ii,hiv,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,hiv,en,cz,hz,fixed,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·rcases hv with hv|hv
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,en,lim,cz,hv,lf,bad,za,zero67,zp,ez,ezr,zeroC]
        ·linarith only[ut,nv,hiv,en,cz,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·rcases vc with vc|vc
        ·linarith only[ut,en,cz,hv,tight,vc,fixed,lf,bad,zero67,zp,ez,zeroC]
        ·linarith only[ut,hiv,en,cz,hv,vc,au,lf,bad,zero67,zp,erz,zeroC]
      ·linarith only[ut,hiv,rn,en,cz,hz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67plus,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67plus,zp,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
    ·linarith only[nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fixed,zpay]
    ·linarith only[ut,nv,hiv,cz,hz,tight,pn,fixed,lf,bad,zpay,zp,ez,zeroC]
    ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
     ·linarith only[fixed,zero67]
     ·linarith only[un,ut,ii,hiv,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
     ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,cz,tight,lf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
    ·linarith only[nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
  ·linarith only[nv,hiv,rn,en,cz,tight,floor,lf,bad,rb,zp,ezr,erz,zeroC]
  ·linarith only[ut,nb,so,ii,cz,pn,uk,uv,lf,bad,zp,ez,kwz,zeroC]
  ·linarith only[ut,nb,so,ii,cz,pn,uk,uv,lf,bad,zp,ez,kwz,zeroC]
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
  have hpos:(0:ℤ)<512:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  simp only[jetSpec72,skipSpec] at wv
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fyU:-6*512≤yW∨ -6*512+4*(k-r+w)≤yW:=by clear * - wu;omega
  have fyV:-4*512≤yV:=by clear * - wv;omega
  have f0x:2*512≤g∨4*(k-r+w)≤512-1∨512+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(286515833)*k+(1213734327)*(r-u)+(-1499849880)*e+(-225681093)*(w-u)+(306055013)*c+(3020000120)*e+(40974970)*p+(67152358)*T+(-678843727)*g+(10)*z+(67639705)*L+(913847)*yT+21903368*yV+52091184*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,cz,we,isrc,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,ii,hiv,cz,we,isrc,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uk,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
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
     ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
     ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
    ·linarith only[fx,fy]
    ·linarith only[fx,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[fx,fy]
    ·rcases fyU with fyU|fyU
     ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,ff,fx,zp,fy,fyU,fyV]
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
  have hpos:(0:ℤ)<512:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(286515833)*k+(1213734327)*(r-u)+(-1499849880)*e+(-225681093)*(w-u)+(306055013)*c+(3020000120)*e+(40974970)*p+(67152358)*T+(-678843727)*g+(10)*z+(67639705)*L+(913847)*yT+21903368*yV+52091184*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,an,en,isrc,pn,au,floor,bad,cm,nw,nl,zp,nm,ml,my,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,ml,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,ml,mz]
   ·linarith only[nb,so,rn,en,cz,isrc,pn,au,uv,floor,bad,rb,cm,nw,zp,nm,ml,mz]
  ·rcases mg with mg|mg
   ·rcases my with my|my
    ·rcases mz with mz|mz|mz|mz|mz
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mz]
     ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,mz]
     ·rcases hv with hv|hv
      ·rcases fixed with fixed|fixed
       ·linarith only[ut,nb,so,ii,cz,hv,isrc,pn,fixed,bad,nw,zp,nm,ml,mg,mz]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[ut,nb,so,en,cz,isrc,pn,au,fixed,fixed67,bad,nw,zp,nm,ml,mg,mz]
        ·rcases lt_or_ge (w) (171) with csplit0|csplit0
         ·linarith only[en,cz,hv,isrc,pn,au,uv,fixed67,bad,nk,zp,nm,ml,mg,mz,csplit0]
         ·rcases lt_or_ge (k) (86) with csplit1|csplit1
          ·rcases lt_or_ge (i) (1) with csplit2|csplit2
           ·linarith only[nb,so,nv,csplit0,csplit1,csplit2]
           ·linarith only[ut,nb,so,nv,cz,isrc,pn,uv,bad,nw,zp,nm,ml,mg,mz,csplit2]
          ·linarith only[ii,en,hv,pn,au,uv,fixed67,bad,cm,nk,zp,my,mz,csplit0,csplit1]
      ·rcases lt_or_ge (w) (169) with csplit3|csplit3
       ·linarith only[un,ut,ii,cz,isrc,pn,uv,bad,nk,zp,nm,ml,mg,mz,csplit3]
       ·rcases lt_or_ge (w) (170) with csplit4|csplit4
        ·rcases lt_or_ge (((r-e)/2)) (128) with csplit5|csplit5
         ·linarith only[ut,hiv,eu,cz,stepR,hv,pn,au,bad,nk,zp,nm,ml,mg,mz,csplit5]
         ·linarith only[ut,ii,cz,stepR,hv,isrc,pn,au,bad,cm,nk,zp,nm,ml,mz,csplit4,csplit5]
        ·linarith only[ut,ii,hv,isrc,pn,au,bad,cm,nk,nw,zp,my,mz,csplit4]
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nw,zp,nm,mg,my,mz]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mg,my]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[nb,so,rn,en,isrc,pn,au,uv,floor,bad,rb,cm,nw,zp,mg,my,mz]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·rcases my with my|my
     ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,cm,nw,zp,mg,my,mz]
     ·linarith only[ut,nb,so,ii,rn,cz,isrc,pn,ur,ue,bad,nw,zp,nm,mg,my,mz]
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
  have hpos:(0:ℤ)<512:=by omega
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
  have cdiv:c=1024*(c/1024)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(286515833)*k+(1213734327)*(r-u)+(-1499849880)*e+(-225681093)*(w-u)+(306055013)*c+(3020000120)*e+(40974970)*p+(67152358)*T+(-678843727)*g+(10)*z+(67639705)*L+(913847)*yT+21903368*yV+52091184*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·linarith only[ut,nb,so,an,en,we,w2,pn,au,floor,lf,bad,cm,isrc,zp,ma]
  ·linarith only[ut,nb,so,nv,an,cz,wh,we,pn,au,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,lf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,an,en,cz,we,pn,au,floor,bad,gh,isrc,zp,ma]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (k) (282) with csplit3|csplit3
    ·rcases lt_or_ge (i) (1) with csplit4|csplit4
     ·linarith only[nb,so,nv,an,we,gh,ma,csplit3,csplit4]
     ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit4]
    ·rcases lt_or_ge (((r-e)/2)) (231) with csplit5|csplit5
     ·linarith only[un,ut,ii,cz,stepR,hv,we,pn,au,lf,bad,gh,zp,ma,csplit3,csplit5]
     ·rcases lt_or_ge (u) (1) with csplit1|csplit1
      ·linarith only[ut,nb,so,ii,en,stepR,pn,lf,bad,cm,isrc,zp,ma,csplit5,csplit1]
      ·rcases lt_or_ge (w) (565) with csplit2|csplit2
       ·linarith only[ut,ii,en,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit1,csplit2]
       ·linarith only[ut,nb,so,nv,en,pn,ul,lf,bad,cm,isrc,zp,ma,csplit2]
   ·rcases lt_or_ge (k) (284) with csplit17|csplit17
    ·linarith only[hv,we,gh,ma,csplit17]
    ·linarith only[un,ut,ii,hiv,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit17]
  ·rcases lt_or_ge (w) (615) with csplit18|csplit18
   ·linarith only[un,ut,ii,an,cz,we,pn,au,bad,gh,isrc,zp,ma,csplit18]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (u) (1) with csplit1|csplit1
     ·linarith only[ut,nb,so,nv,en,pn,bad,cm,isrc,zp,ma,csplit18,csplit1]
     ·linarith only[ut,nb,so,ii,en,cz,we,pn,au,bad,gh,isrc,zp,ma,csplit1]
    ·linarith only[hv,we,ma,csplit18]
  ·rcases lt_or_ge (w) (665) with csplit19|csplit19
   ·linarith only[un,ut,ii,an,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit19]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (i) (1) with csplit4|csplit4
     ·rcases fixed with fixed|fixed
      ·rcases lt_or_ge (e) (1) with csplit7|csplit7
       ·rcases lt_or_ge (k) (335) with csplit20|csplit20
        ·rcases lt_or_ge (((r-e)/2)) (180) with csplit10|csplit10
         ·linarith only[nb,so,nv,an,stepR,we,gh,ma,csplit4,csplit7,csplit10]
         ·rcases lt_or_ge (w) (667) with csplit14|csplit14
          ·linarith only[ut,ii,en,stepR,hv,pn,fixed,lf,bad,cm,zp,ma,csplit10,csplit14]
          ·linarith only[ut,nb,so,nv,en,pn,fixed,lf,bad,cm,isrc,zp,ma,csplit14]
        ·linarith only[ut,ii,en,hv,pn,fixed,lf,bad,cm,zp,ma,csplit19,csplit20]
       ·rcases lt_or_ge (k) (334) with csplit8|csplit8
        ·rcases lt_or_ge (w) (666) with csplit9|csplit9
         ·linarith only[an,we,gh,ma,csplit8,csplit9]
         ·linarith only[ut,nb,so,nv,pn,fixed,lf,bad,cm,zp,ma,csplit4,csplit7,csplit9]
        ·linarith only[ut,ii,an,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit7,csplit8]
      ·rcases fixed67 with fixed67|fixed67
       ·rcases lt_or_ge (w) (666) with csplit9|csplit9
        ·linarith only[ii,an,cz,hv,we,au,fixed,fixed67,lf,bad,gh,isrc,zp,ma,csplit9]
        ·rcases lt_or_ge (((r-e)/2)) (180) with csplit10|csplit10
         ·linarith only[ut,nb,so,nv,stepR,we,fixed,fixed67,lf,bad,cm,zp,ma,csplit9,csplit4,csplit10]
         ·linarith only[ut,nb,so,nv,en,stepR,we,fixed,fixed67,lf,bad,cm,isrc,zp,ma,csplit10]
       ·rcases lt_or_ge (k) (334) with csplit8|csplit8
        ·rcases lt_or_ge (((r-e)/2)) (180) with csplit10|csplit10
         ·rcases lt_or_ge (w) (666) with csplit9|csplit9
          ·linarith only[an,we,gh,ma,csplit8,csplit9]
          ·rcases lt_or_ge (u) (1) with csplit1|csplit1
           ·rcases lt_or_ge ((T/4)) (1) with csplit0|csplit0
            ·linarith only[nb,so,nv,stepR,we,tu,fixed,lf,bad,cm,zp,ma,csplit4,csplit0,csplit1,csplit9,csplit10]
            ·rcases lt_or_ge (e) (1) with csplit7|csplit7
             ·linarith only[nb,so,nv,stepR,ma,csplit4,csplit9,csplit7,csplit10]
             ·linarith only[nb,so,nv,pn,tu,lf,bad,cm,zp,ma,csplit4,csplit0,csplit9,csplit1,csplit7]
           ·linarith only[nb,so,nv,we,au,gh,ma,csplit8,csplit4,csplit1]
         ·linarith only[nb,so,nv,en,stepR,ma,csplit8,csplit4,csplit10]
        ·rcases lt_or_ge ((T/4)) (2) with csplit15|csplit15
         ·linarith only[ii,an,en,hv,we,au,tu,fixed67,lf,bad,cm,zp,ma,csplit8,csplit15]
         ·rcases lt_or_ge (((r-e)/2)) (180) with csplit10|csplit10
          ·linarith only[ii,an,cz,stepR,hv,we,pn,au,fixed67,lf,bad,gh,zp,ma,csplit8,csplit10]
          ·linarith only[ii,en,cz,stepR,hv,we,pn,au,tu,lf,bad,cm,zp,ma,csplit8,csplit15,csplit10]
     ·rcases lt_or_ge (((r-e)/2)) (179) with csplit16|csplit16
      ·linarith only[nb,so,nv,hiv,an,eu,stepR,we,gh,ma,csplit16]
      ·linarith only[ut,nb,so,nv,cz,stepR,we,pn,au,lf,bad,cm,isrc,zp,ma,csplit4,csplit16]
    ·rcases lt_or_ge (v) (1) with csplit22|csplit22
     ·rcases fixed with fixed|fixed
      ·linarith only[ut,ii,cz,hv,we,pn,fixed,lf,bad,gh,isrc,zp,ma,csplit22]
      ·linarith only[ii,cz,hv,we,pn,au,fixed,lf,bad,gh,isrc,zp,ma,csplit22]
     ·rcases lt_or_ge ((c/1024)) (1) with csplit12|csplit12
      ·rcases lt_or_ge (((r-e)/2)) (180) with csplit10|csplit10
       ·linarith only[eu,stepR,hv,we,gh,ma,csplit10]
       ·linarith only[ii,stepR,hv,we,isrc,ma,csplit19,csplit22,csplit10]
      ·linarith only[un,ut,nb,so,ii,hv,we,pn,au,lf,bad,cdiv,isrc,zp,ma,csplit19,csplit12]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[nv,en,we,w2,w5,au,floor,fixed67,bad,cm,isrc,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases lit2 with lit2|lit2|lit2|lit2
     ·linarith only[fixed,lit2]
     ·rcases lt_or_ge (w) (683) with csplit23|csplit23
      ·linarith only[un,ut,ii,an,cz,we,au,lit0,bad,gh,isrc,zp,ma,csplit23]
      ·rcases hv with hv|hv
       ·linarith only[ut,ii,hv,we,w2,fixed,lit0,lit2,bad,cm,zp,ma,csplit23]
       ·rcases lt_or_ge (v) (1) with csplit22|csplit22
        ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,bad,cm,isrc,zp,ma,csplit22]
        ·linarith only[ut,ii,hv,we,w2,fixed,lit0,bad,cm,isrc,zp,ma,csplit22]
     ·rcases hv with hv|hv
      ·linarith only[ut,ii,hv,we,w2,w5,fixed,lit0,lit2,bad,cm,zp,ma]
      ·linarith only[ut,ii,hv,we,w2,w5,fixed,lit0,lit2,bad,cm,zp,ma]
     ·linarith only[ut,nv,en,we,w2,w5,au,lit2,bad,cm,isrc,zp,ma]
    ·linarith only[en,we,w2,w5,au,uv,fixed,lit0,bad,cm,isrc,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases hv with hv|hv
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (w) (683) with csplit23|csplit23
       ·linarith only[ut,ii,an,en,cz,we,w2,au,lit0,bad,gh,zp,ma,csplit23]
       ·rcases lt_or_ge (e) (1) with csplit7|csplit7
        ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit23,csplit7]
        ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lit2,bad,cm,zp,ma,csplit7]
      ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit0,lit2,bad,cm,zp,ma]
      ·linarith only[ut,nv,en,we,w2,w5,au,lit2,bad,cm,isrc,zp,ma]
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (v) (1) with csplit22|csplit22
       ·linarith only[ut,ii,hv,we,w5,fixed,lit0,lit2,bad,cm,zp,ma,csplit22]
       ·linarith only[ut,ii,hv,we,w2,fixed,lit0,bad,cm,isrc,zp,ma,csplit22]
      ·rcases lt_or_ge (i) (1) with csplit4|csplit4
       ·rcases lt_or_ge (e) (1) with csplit7|csplit7
        ·linarith only[ii,lit2,isrc,csplit7]
        ·linarith only[ut,hv,we,w2,w5,fixed,lit0,bad,cm,zp,ma,csplit4,csplit7]
       ·linarith only[hiv,eu,lit2,csplit4]
      ·linarith only[ut,nv,en,hv,w2,w5,au,lit2,bad,cm,isrc,zp,ma]
    ·linarith only[en,we,w2,w5,au,uv,fixed,lit0,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[nv,en,we,w2,w5,au,floor,fixed67,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,en,we,w2,w5,au,uv,lit0,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,ii,we,w2,w5,au,uv,lit0,lf,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·linarith only[nv,en,we,w2,w5,au,floor,fixed,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,en,we,w2,w5,au,uv,lit0,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,en,we,w2,w5,au,uv,lit0,lf,bad,cm,isrc,zp,ma]
set_option maxHeartbeats 85000000 in
theorem payG512aux72 {mode:FifthJet.Branch} : TriEligible72 mode .aux 512 ⟨1005001000,570495804,-2740930475,700150040,963802879,-1663552639,-148242205,0,814580003,2876726717,32345931,55648626,-832450962,131037313,66992849,94860962,0⟩ 18666464 0:=by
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
  have hpos:(0:ℤ)<512:=by omega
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
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have source:i≤0∨e=0:=by clear * - s0 hiv nv ii;omega
  have gap:e≤0∨w+1≤r:=by clear * - g0 en eu;omega
  have neg:0≤w∨0≤k+w:=by clear * - n0;omega
  have vc:v≤0∨e=0∧2≤r∧w≤0:=by clear * - v0 hiv nv ii;omega
  have vc2:v≤0∨0≤w∨1≤k+w:=by clear * - v0 hiv nv ii;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have large:8*k-4*w-34-31*i≤0∨5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u):=by clear * - f2;omega
  have fZ:T≤0∨2≤T:=by clear * - pl;omega
  have zpay:1≤T∨8*k-4*w-34-31*i+a+e≤ -1∨5*(8*k-4*w+a+e)-40*r+10*a-2≤3*(p+34+31*i):=by clear * - pl z0;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  have negx:4*(k-r+w)≤ -512-1∨1-512≤4*(k-r+w)∨ -512≤xT∨512≤z:=by clear * - wu hpos;omega
  have auxz:512≤z∨4*(k-r+w)= -512∧ -4*512≤yW∨4*(k-r+w)=512∧ -4*512≤yW∨4*(k-r+w)=0∧0≤yW∨4*(k-r+w)≤ -2*512∨2*512≤4*(k-r+w):=by clear * - wu hpos;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(570495804)*b+(-2740930475)*v+(700150040)*k+(963802879)*(r-u)+(-1663552639)*e+(-148242205)*(w-u)+(814580003)*c+(32345931)*p+(55648626)*T+(131037313)*z+(66992849)*L+(94860962)*xT+18666464*yW):=by clear * - contra;omega
  rcases auxz with auxz|auxz|auxz|auxz|auxz|auxz
  ·rcases gap with gap|gap
   ·rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
    ·linarith only[un,ut,bi,so,ii,nv,cz,gap,pn,bad,ezr,zeroC,auxz]
    ·linarith only[bi,nv,rn,en,cz,tight,floor,lf,xf,bad,rb,ez,ezr,erz,zeroC,auxz]
    ·linarith only[bi,nv,rn,en,cz,tight,floor,lf,xf,bad,rb,ez,ezr,erz,zeroC,auxz]
    ·linarith only[ut,bi,nv,rn,cz,tight,pn,floor,lf,xf,bad,ez,ezr,erz,zeroC,auxz]
    ·linarith only[ut,bi,cz,gap,pn,uk,uv,lf,xf,bad,ez,kz,kwz,zeroC,auxz]
    ·linarith only[ut,bi,so,cz,pn,au,uk,uv,floor,lf,xf,bad,ez,kwz,zeroC,auxz]
   ·rcases hv with hv|hv
    ·rcases zpay with zpay|zpay|zpay
     ·rcases fZ with fZ|fZ
      ·linarith only[fZ,zpay]
      ·rcases fixed with fixed|fixed
       ·linarith only[fixed,fZ]
       ·rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
        ·linarith only[un,bi,so,ii,nv,an,cz,pn,fixed,bad,ez,ezr,zeroC,auxz]
        ·linarith only[un,bi,an,en,cz,gap,floor,fixed,lf,xf,bad,ez,ezr,erz,zeroC,auxz]
        ·linarith only[bi,rn,an,en,cz,gap,floor,fixed,lf,xf,bad,ez,ezr,erz,zeroC,auxz]
        ·linarith only[bi,rn,an,en,cz,gap,floor,fixed,lf,xf,bad,ez,ezr,erz,zeroC,auxz]
        ·linarith only[bi,so,ii,cz,hv,pn,uk,lf,xf,bad,fZ,ez,kwz,zeroC,auxz]
        ·linarith only[bi,so,cz,pn,au,uk,uv,floor,fixed,lf,xf,bad,ez,kwz,zeroC,auxz]
     ·rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
      ·linarith only[un,ut,bi,so,ii,nv,cz,pn,bad,ez,ezr,zeroC,auxz]
      ·linarith only[ut,bi,nv,en,cz,tight,gap,pn,ul,lf,xf,bad,zpay,ez,zeroC,auxz]
      ·linarith only[ut,bi,nv,en,cz,gap,pn,au,lf,xf,bad,zpay,ez,ezr,zeroC,auxz]
      ·linarith only[bi,rn,en,cz,gap,pn,au,lf,xf,bad,rb,zpay,ez,ezr,zeroC,auxz]
      ·linarith only[ut,bi,so,ii,cz,hv,pn,uk,lf,xf,bad,ez,kwz,zeroC,auxz]
      ·linarith only[ut,bi,so,cz,pn,au,uk,uv,lf,xf,bad,zpay,ez,kwz,zeroC,auxz]
     ·rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
      ·linarith only[un,ut,bi,so,ii,nv,cz,pn,bad,ez,ezr,zeroC,auxz]
      ·linarith only[ut,bi,an,en,cz,gap,au,lf,xf,bad,zpay,ez,ezr,erz,zeroC,auxz]
      ·linarith only[ut,bi,an,en,cz,gap,au,lf,xf,bad,zpay,ez,ezr,erz,zeroC,auxz]
      ·linarith only[ut,bi,an,en,cz,gap,au,lf,xf,bad,zpay,ez,ezr,erz,zeroC,auxz]
      ·linarith only[ut,bi,so,ii,cz,hv,pn,uk,lf,xf,bad,ez,kwz,zeroC,auxz]
      ·linarith only[ut,bi,so,cz,pn,au,uk,uv,floor,lf,xf,bad,ez,kwz,zeroC,auxz]
    ·rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
     ·linarith only[un,ut,bi,ii,nv,cz,hv,pn,bad,ez,ezr,zeroC,auxz]
     ·rcases large with large|large
      ·linarith only[nv,en,hv,tight,gap,large,ez,zeroC]
      ·rcases fZ with fZ|fZ
       ·linarith only[bi,en,cz,hv,tight,gap,lf,xf,bad,large,fZ,ez,ezr,erz,zeroC,auxz]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[fixed67,fZ]
        ·linarith only[bi,nv,rn,an,cz,gap,floor,fixed67,lf,xf,bad,ez,ezr,erz,zeroC,auxz]
     ·rcases large with large|large
      ·rcases fZ with fZ|fZ
       ·rcases zpay with zpay|zpay|zpay
        ·linarith only[fZ,zpay]
        ·linarith only[ut,bi,nv,en,cz,hv,gap,pn,au,lf,xf,bad,zpay,ez,zeroC,auxz]
        ·linarith only[ut,bi,en,cz,hv,tight,gap,au,lf,xf,bad,large,zpay,ez,zeroC,auxz]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[fixed67,fZ]
        ·linarith only[bi,rn,an,cz,gap,floor,fixed67,lf,xf,bad,large,ez,ezr,erz,zeroC,auxz]
      ·rcases fZ with fZ|fZ
       ·linarith only[bi,en,cz,gap,au,floor,lf,xf,bad,large,fZ,ez,ezr,erz,zeroC,auxz]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[fixed67,fZ]
        ·linarith only[bi,nv,rn,an,cz,gap,floor,fixed67,lf,xf,bad,ez,ezr,erz,zeroC,auxz]
     ·rcases large with large|large
      ·linarith only[bi,rn,en,cz,gap,au,floor,lf,xf,bad,rb,large,ez,ezr,zeroC,auxz]
      ·linarith only[bi,rn,an,en,cz,gap,floor,lf,xf,bad,large,ez,ezr,erz,zeroC,auxz]
     ·rcases vc with vc|vc
      ·rcases fZ with fZ|fZ
       ·linarith only[ut,bi,ii,cz,hv,vc,pn,lf,xf,bad,fZ,ez,kwz,zeroC,auxz]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[fixed67,fZ]
        ·linarith only[bi,ii,cz,hv,vc,pn,au,fixed67,lf,xf,bad,ez,kwz,zeroC,auxz]
      ·rcases vc2 with vc2|vc2|vc2
       ·linarith only[ut,bi,cz,hv,vc,vc2,pn,au,lf,xf,bad,ez,kwz,zeroC,auxz]
       ·linarith only[ut,so,ii,cz,hv,vc,vc2,pn,au,lf,xf,bad,ez,zeroC,auxz]
       ·linarith only[ut,bi,ii,cz,hv,vc,vc2,pn,au,lf,xf,bad,ez,kz,zeroC,auxz]
     ·linarith only[ut,bi,so,ii,cz,hv,pn,au,uk,lf,xf,bad,ez,kwz,zeroC,auxz]
  ·rcases hv with hv|hv
   ·rcases negx with negx|negx|negx|negx
    ·linarith only[negx,auxz]
    ·linarith only[negx,auxz]
    ·rcases fixed with fixed|fixed
     ·linarith only[ut,bi,so,ii,cz,pn,uk,fixed,lf,bad,zp,ez,kwz,negx,auxz]
     ·linarith only[bi,so,ii,cz,hv,pn,au,uk,fixed,lf,bad,zp,ez,kwz,negx,auxz]
    ·linarith only[ut,bi,so,ii,cz,pn,uk,uv,lf,xf,bad,ez,kwz,negx,auxz]
   ·rcases negx with negx|negx|negx|negx
    ·linarith only[negx,auxz]
    ·linarith only[negx,auxz]
    ·rcases fZ with fZ|fZ
     ·rcases vc with vc|vc
      ·linarith only[ut,bi,ii,cz,hv,vc,pn,lf,bad,fZ,zp,ez,kwz,negx,auxz]
      ·rcases vc2 with vc2|vc2|vc2
       ·rcases neg with neg|neg
        ·rcases za with za|za|za
         ·linarith only[fZ,za]
         ·linarith only[hv,neg,za]
         ·linarith only[hv,neg,za,auxz]
        ·linarith only[ut,bi,ii,cz,hv,neg,vc,vc2,pn,lf,bad,fZ,zp,negx,auxz]
       ·rcases za with za|za|za
        ·linarith only[fZ,za]
        ·linarith only[hv,vc2,za]
        ·linarith only[hv,vc2,za,auxz]
       ·linarith only[ut,bi,ii,cz,hv,vc,vc2,pn,au,lf,bad,zp,ez,kz,negx,auxz]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[fixed67,fZ]
      ·rcases tv with tv|tv
       ·linarith only[tv,fZ]
       ·linarith only[bi,ii,cz,hv,pn,au,tv,fixed67,lf,bad,zp,ez,kwz,negx,auxz]
    ·linarith only[ut,bi,so,ii,cz,hv,pn,au,uk,lf,xf,bad,ez,kwz,negx,auxz]
  ·rcases fixed with fixed|fixed
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fixed,zpay]
    ·linarith only[ut,bi,nv,en,cz,hz,tight,pn,fixed,lf,xf,bad,zpay,zp,ez,auxz]
    ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
     ·linarith only[fixed,zero67plus]
     ·linarith only[un,ut,bi,hiv,rn,lim,cz,lf,xf,bad,zpay,zero67plus,zp,ez,ezr,auxz]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,bi,rn,en,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,auxz]
      ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,auxz]
      ·linarith only[un,ut,bi,hiv,rn,cz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,erz,auxz]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,ut,bi,ii,hiv,lim,cz,lf,xf,bad,za,zero67,zp,ez,ezr,auxz]
       ·linarith only[ut,bi,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ez,ezr,erz,auxz]
      ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,auxz]
      ·linarith only[ut,bi,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67,zp,ezr,erz,auxz]
     ·linarith only[ut,bi,nv,hiv,en,lim,cz,fixed,lf,xf,bad,zero67plus,zp,ezr,erz,auxz]
     ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,auxz]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,bi,rn,en,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,auxz]
      ·linarith only[ut,bi,en,cz,hz,fixed,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,erz,auxz]
      ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,auxz]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,ut,bi,ii,hiv,lim,cz,lf,xf,bad,za,zero67,zp,ez,ezr,auxz]
       ·linarith only[ut,bi,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ez,ezr,erz,auxz]
      ·linarith only[ut,bi,hiv,rn,cz,hz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,erz,auxz]
      ·linarith only[ut,bi,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67,zp,ezr,erz,auxz]
     ·linarith only[ut,bi,hiv,rn,lim,cz,hz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,auxz]
     ·linarith only[ut,bi,rn,en,lim,cz,hz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,auxz]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[bi,nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ezr,erz,auxz]
    ·linarith only[bi,nv,hiv,rn,en,cz,tight,floor,fixed67,lf,xf,bad,zp,ezr,erz,auxz]
  ·rcases gap with gap|gap
   ·rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
    ·linarith only[un,ut,bi,so,ii,nv,cz,gap,pn,bad,zp,ezr,zeroC,auxz]
    ·linarith only[zeroC,auxz]
    ·linarith only[zeroC,auxz]
    ·linarith only[zeroC,auxz]
    ·linarith only[zeroC,auxz]
    ·linarith only[zeroC,auxz]
   ·rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
    ·linarith only[un,ut,bi,nv,cz,gap,pn,bad,zp,ez,ezr,erz,zeroC,auxz]
    ·linarith only[zeroC,auxz]
    ·linarith only[zeroC,auxz]
    ·linarith only[zeroC,auxz]
    ·linarith only[zeroC,auxz]
    ·linarith only[zeroC,auxz]
  ·rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[ut,bi,so,cz,pn,au,uk,uv,floor,lf,xf,bad,zp,ez,kwz,zeroC]
  ·rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·rcases fixed with fixed|fixed
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[nb,so,nv,en,tight,zpay,ez,erz,auxz]
     ·rcases za with za|za|za
      ·linarith only[fixed,za]
      ·linarith only[un,ut,bi,rn,en,lim,cz,lf,xf,bad,zpay,za,zp,ez,ezr,zeroC]
      ·linarith only[ut,bi,nv,rn,en,cz,lf,xf,bad,zpay,za,zp,ez,ezr,erz,zeroC]
    ·rcases fixed67 with fixed67|fixed67
     ·rcases za with za|za|za
      ·linarith only[fixed67,za]
      ·linarith only[un,bi,hiv,rn,lim,cz,fixed,fixed67,lf,xf,bad,za,zp,ez,ezr,zeroC]
      ·linarith only[bi,nv,hiv,rn,en,cz,fixed,fixed67,lf,xf,bad,za,zp,ezr,erz,zeroC]
     ·linarith only[bi,nv,hiv,rn,en,cz,tight,pn,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
   ·rcases fixed with fixed|fixed
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[nb,so,nv,en,tight,zpay,ez,erz,auxz]
     ·rcases za with za|za|za
      ·linarith only[fixed,za]
      ·linarith only[un,ut,bi,rn,en,lim,cz,lf,xf,bad,zpay,za,zp,ez,ezr,zeroC]
      ·linarith only[ut,bi,nv,rn,en,cz,lf,xf,bad,zpay,za,zp,ez,ezr,erz,zeroC]
    ·rcases fixed67 with fixed67|fixed67
     ·rcases za with za|za|za
      ·linarith only[fixed67,za]
      ·linarith only[un,bi,hiv,rn,lim,cz,fixed,fixed67,lf,xf,bad,za,zp,ez,ezr,zeroC]
      ·linarith only[bi,nv,hiv,rn,en,cz,fixed,fixed67,lf,xf,bad,za,zp,ezr,erz,zeroC]
     ·linarith only[bi,nv,hiv,rn,en,cz,tight,pn,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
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
  have hpos:(0:ℤ)<512:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fyU:-6*512≤yW:=by clear * - wu;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(570495804)*b+(-2740930475)*v+(700150040)*k+(963802879)*(r-u)+(-1663552639)*e+(-148242205)*(w-u)+(814580003)*c+(2876726717)*e+(32345931)*p+(55648626)*T+(-832450962)*g+(131037313)*z+(66992849)*L+(94860962)*xT+18666464*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·linarith only[ut,bi,so,hiv,cz,isrc,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,zp,fyU]
  ·rcases fx with fx|fx|fx
   ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,lf,xf,bad,gh,ff,fx,zp,fyU]
   ·linarith only[ut,nb,so,an,en,cz,we,isrc,pn,au,xf,bad,gh,ff,fx,zp,fyU]
   ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,cm,ff,fx,zp,fyU]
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
  have hpos:(0:ℤ)<512:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(570495804)*b+(-2740930475)*v+(700150040)*k+(963802879)*(r-u)+(-1663552639)*e+(-148242205)*(w-u)+(814580003)*c+(2876726717)*e+(32345931)*p+(55648626)*T+(-832450962)*g+(131037313)*z+(66992849)*L+(94860962)*xT+18666464*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,bi,so,nv,an,en,isrc,pn,au,bad,cm,nw,nl,zp,nm,ml,mx,my,mz]
   ·linarith only[ut,bi,so,nv,an,en,cz,isrc,pn,au,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[ut,bi,so,nv,an,en,cz,isrc,pn,au,bad,gh,nw,zp,nm,mx,mz]
   ·linarith only[ut,bi,so,nv,an,en,cz,isrc,pn,au,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[ut,bi,so,rn,an,en,cz,isrc,pn,au,bad,gh,nw,zp,nm,ml,mx,mz]
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[ut,bi,so,nv,en,isrc,pn,uv,bad,cm,nk,zp,nm,ml,mx,mg,my,mz]
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[bi,so,rn,en,isrc,pn,au,uv,floor,bad,rb,cm,nk,zp,mx,mg,my,mz]
   ·linarith only[ut,bi,so,nv,en,cz,isrc,pn,uv,bad,gh,nk,zp,nm,ml,mx,mz]
   ·linarith only[ut,bi,so,nv,en,cz,isrc,pn,uv,bad,gh,nk,zp,nm,mx,mz]
   ·linarith only[ut,bi,so,nv,en,cz,isrc,pn,uv,bad,gh,nk,zp,nm,ml,mx,mz]
   ·rcases mg with mg|mg
    ·linarith only[ut,bi,so,nv,en,isrc,pn,uv,bad,cm,nk,zp,nm,ml,mg,mz]
    ·linarith only[ut,bi,so,ii,rn,cz,isrc,pn,ur,ue,bad,cm,nk,zp,mg,mz]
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
  have hpos:(0:ℤ)<512:=by omega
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
  have wh:r+1≤w:=by clear * - hw;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(570495804)*b+(-2740930475)*v+(700150040)*k+(963802879)*(r-u)+(-1663552639)*e+(-148242205)*(w-u)+(814580003)*c+(2876726717)*e+(32345931)*p+(55648626)*T+(-832450962)*g+(131037313)*z+(66992849)*L+(94860962)*xT+18666464*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·linarith only[ut,bi,so,nv,an,en,we,w2,pn,au,lf,xf,bad,cm,isrc,zp,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[ut,nb,so,nv,an,en,cz,we,pn,au,lf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,nv,an,en,cz,we,pn,au,xf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,nv,an,en,cz,we,pn,au,lf,xf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,nv,an,en,cz,we,pn,au,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,nv,an,en,cz,we,pn,au,lf,bad,gh,isrc,zp,ma]
  ·rcases fixed with fixed|fixed
   ·rcases lit2 with lit2|lit2|lit2|lit2
    ·linarith only[fixed,lit2]
    ·rcases lit0 with lit0|lit0|lit0
     ·linarith only[fixed,lit0]
     ·linarith only[ut,bi,an,en,we,w2,au,lit0,lit2,xf,bad,cm,isrc,zp,ma]
     ·linarith only[ut,bi,hiv,eu,cz,we,w2,au,fixed,lit0,lit2,xf,bad,zp,ma]
    ·rcases lit0 with lit0|lit0|lit0
     ·linarith only[fixed,lit0]
     ·linarith only[ut,bi,hiv,we,w2,w5,fixed,lit0,lit2,xf,bad,cm,isrc,zp,ma]
     ·rcases hv with hv|hv
      ·linarith only[ut,bi,eu,cz,hv,we,w2,w5,fixed,lit0,lit2,xf,bad,zp,ma]
      ·linarith only[ut,bi,eu,cz,hv,we,w2,w5,fixed,lit0,lit2,xf,bad,zp,ma]
    ·linarith only[ut,bi,nv,en,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[bi,nv,en,we,w2,w5,au,fixed,fixed67,xf,bad,cm,isrc,zp,ma]
    ·linarith only[bi,nv,en,we,w2,w5,au,floor,fixed67,xf,bad,cm,isrc,zp,ma]
  ·linarith only[ut,bi,nv,hiv,we,w2,w5,au,floor,lf,xf,bad,cm,isrc,zp,ma]
  ·linarith only[ut,bi,nv,hiv,we,w2,w5,au,floor,lf,xf,bad,cm,isrc,zp,ma]
set_option maxHeartbeats 85000000 in
theorem payG512z72 : TriEligible72 .z .psi 512 ⟨1005001000,1005001000,-2997499500,571045172,1500100120,-2070745012,-10000000,0,627791344,3020000120,49907461,80298678,-1259307787,10,148673728,108450558,1674364⟩ 4490793 0:=by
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
  have hpos:(0:ℤ)<512:=by omega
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
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have source:i≤0∨e=0:=by clear * - s0 hiv nv ii;omega
  have gap:e≤0∨w+1≤r:=by clear * - g0 en eu;omega
  have neg:0≤w∨0≤k+w:=by clear * - n0;omega
  have vc:v≤0∨e=0∧2≤r∧w≤0:=by clear * - v0 hiv nv ii;omega
  have vc2:v≤0∨0≤w∨1≤k+w:=by clear * - v0 hiv nv ii;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have large:8*k-4*w-34-31*i≤0∨5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u):=by clear * - f2;omega
  have fZ:T≤0∨2≤T:=by clear * - pl;omega
  have zpay:1≤T∨8*k-4*w-34-31*i+a+e≤ -1∨5*(8*k-4*w+a+e)-40*r+10*a-2≤3*(p+34+31*i):=by clear * - pl z0;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  have negx:4*(k-r+w)≤ -512-1∨1-512≤4*(k-r+w)∨ -512≤xT∨0≤yW:=by clear * - wu hpos;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(571045172)*k+(1500100120)*(r-u)+(-2070745012)*e+(-10000000)*(w-u)+(627791344)*c+(49907461)*p+(80298678)*T+(10)*z+(148673728)*L+(108450558)*xT+(1674364)*yT+4490793*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,ii,rn,hs,cz,gap,pn,bad,zp,ezr,zeroC]
   ·linarith only[un,ut,ii,nv,cz,gap,pn,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fixed,zpay]
    ·linarith only[ut,nv,en,cz,hz,tight,pn,fixed,lf,xf,bad,zpay,zp,ez,zeroC]
    ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
     ·linarith only[fixed,zero67]
     ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
     ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
      ·linarith only[fixed,zero67plus]
      ·linarith only[ut,ii,hiv,lim,cz,uv,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[ut,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,hiv,rn,lim,cz,hz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,rn,en,lim,cz,hz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
     ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
      ·linarith only[fixed,zero67plus]
      ·linarith only[ut,hiv,rn,lim,cz,lf,xf,bad,zpay,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·linarith only[un,ut,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[ut,hiv,rn,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
     ·rcases za with za|za|za
      ·linarith only[fixed,za]
      ·linarith only[un,ut,hiv,rn,lim,cz,lf,xf,bad,za,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ez,ezr,erz,zeroC]
     ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
      ·linarith only[fixed,zero67plus]
      ·linarith only[un,ut,hiv,rn,lim,cz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,nv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,hiv,en,lim,cz,hz,fixed,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[ut,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,rn,en,cz,hz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,rn,en,lim,cz,hz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
     ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zero67,zp,ez,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ez,ezr,erz,zeroC]
    ·linarith only[nv,hiv,rn,en,cz,tight,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·linarith only[nv,rn,en,cz,hz,tight,floor,lf,xf,bad,rb,zp,ez,ezr,zeroC]
  ·linarith only[nv,rn,en,cz,tight,floor,lf,xf,bad,rb,zp,ez,ezr,erz,zeroC]
  ·rcases hv with hv|hv
   ·rcases negx with negx|negx|negx|negx
    ·linarith only[zeroC,negx]
    ·linarith only[zeroC,negx]
    ·linarith only[ut,nb,so,ii,cz,pn,uk,uv,lf,bad,zp,ez,kwz,zeroC,negx]
    ·rcases fixed with fixed|fixed
     ·linarith only[ut,nb,so,ii,cz,pn,fixed,lf,xf,bad,zp,ez,kz,kwz,zeroC,negx]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[nb,so,an,cz,pn,uk,fixed,fixed67,lf,xf,bad,zp,ez,kz,kwz,zeroC,negx]
      ·linarith only[ii,cz,hv,pn,au,uk,fixed,fixed67,lf,xf,bad,zp,ez,kwz,zeroC,negx]
   ·rcases negx with negx|negx|negx|negx
    ·linarith only[zeroC,negx]
    ·linarith only[zeroC,negx]
    ·linarith only[ut,nb,so,ii,cz,hv,pn,au,uk,lf,bad,zp,ez,kwz,zeroC,negx]
    ·rcases fZ with fZ|fZ
     ·rcases vc with vc|vc
      ·linarith only[ut,ii,cz,hv,vc,pn,lf,xf,bad,fZ,zp,ez,kwz,zeroC,negx]
      ·rcases neg with neg|neg
       ·rcases za with za|za|za
        ·linarith only[fZ,za]
        ·linarith only[hv,neg,za]
        ·linarith only[hv,neg,za,zeroC]
       ·rcases vc2 with vc2|vc2|vc2
        ·linarith only[ut,ii,cz,hv,neg,vc,vc2,pn,lf,xf,bad,fZ,zp,zeroC,negx]
        ·rcases za with za|za|za
         ·linarith only[fZ,za]
         ·linarith only[hv,vc2,za]
         ·linarith only[hv,vc2,za,zeroC]
        ·linarith only[ut,ii,cz,hv,vc,vc2,pn,au,lf,xf,bad,zp,ez,kz,zeroC,negx]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[fixed67,fZ]
      ·rcases tv with tv|tv
       ·linarith only[tv,fZ]
       ·linarith only[ii,cz,hv,pn,au,tv,fixed67,lf,xf,bad,zp,ez,kwz,zeroC,negx]
  ·linarith only[ut,nb,so,cz,pn,au,uk,uv,floor,lf,xf,bad,zp,ez,kwz,zeroC]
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
  have hpos:(0:ℤ)<512:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fyU:-6*512≤yW∨ -6*512+4*(k-r+w)≤yW:=by clear * - wu;omega
  have f0x:2*512≤g∨4*(k-r+w)≤512-1∨512+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(571045172)*k+(1500100120)*(r-u)+(-2070745012)*e+(-10000000)*(w-u)+(627791344)*c+(3020000120)*e+(49907461)*p+(80298678)*T+(-1259307787)*g+(10)*z+(148673728)*L+(108450558)*xT+(1674364)*yT+4490793*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,nv,hiv,cz,isrc,pn,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,cz,we,isrc,pn,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,cz,we,isrc,pn,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,hiv,cz,we,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,nv,hiv,cz,isrc,pn,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,cz,we,isrc,pn,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,cz,we,isrc,pn,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,hiv,cz,we,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·rcases fx with fx|fx|fx
     ·rcases f0x with f0x|f0x|f0x|f0x
      ·linarith only[ut,nb,so,nv,an,en,isrc,pn,au,lf,xf,bad,cm,ff,fx,zp,f0x,fy,fyU]
      ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,lf,xf,bad,gh,ff,zp,f0x,fy,fyU]
      ·linarith only[fx,f0x]
      ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,lf,bad,gh,ff,fx,zp,f0x,fy,fyU]
     ·linarith only[fx,fy]
     ·linarith only[fx,fy]
    ·rcases fx with fx|fx|fx
     ·linarith only[fx,fy]
     ·linarith only[ut,nb,so,an,en,cz,we,isrc,pn,au,xf,bad,gh,ff,fx,zp,fy,fyU]
     ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,fx,zp,fy,fyU]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·rcases fx with fx|fx|fx
     ·rcases f0x with f0x|f0x|f0x|f0x
      ·linarith only[ut,nb,so,nv,an,en,isrc,pn,au,lf,xf,bad,cm,ff,fx,zp,f0x,fy,fyU]
      ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,lf,xf,bad,gh,ff,zp,f0x,fy,fyU]
      ·linarith only[fx,f0x]
      ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,lf,bad,gh,ff,fx,zp,f0x,fy,fyU]
     ·linarith only[fx,fy]
     ·linarith only[fx,fy]
    ·rcases fx with fx|fx|fx
     ·linarith only[fx,fy]
     ·linarith only[ut,nb,so,an,en,cz,we,isrc,pn,au,xf,bad,gh,ff,fx,zp,fy,fyU]
     ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,fx,zp,fy,fyU]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,rb,ff,zp,fy,fyU]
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
  have hpos:(0:ℤ)<512:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have shift0:=shift rfl
  have gdiv:g=512*(g/512):=by clear * - hg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have lowZ:2*512≤g∨L≤ -1∨2*512≤L:=by clear * - shift0 step;omega
  have hghZ:2*512≤g∨L≤4*512-1∨6*512≤L:=by clear * - shift0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(571045172)*k+(1500100120)*(r-u)+(-2070745012)*e+(-10000000)*(w-u)+(627791344)*c+(3020000120)*e+(49907461)*p+(80298678)*T+(-1259307787)*g+(10)*z+(148673728)*L+(108450558)*xT+(1674364)*yT+4490793*yW):=by clear * - contra;omega
  rcases lowZ with lowZ|lowZ|lowZ
  ·rcases nm with nm|nm
   ·rcases my with my|my
    ·linarith only[lowZ,my]
    ·linarith only[ut,nb,so,nv,an,en,isrc,pn,au,bad,cm,nw,nl,zp,lowZ,nm,ml,mx,my]
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[lowZ,my]
     ·linarith only[ut,nb,so,nv,hiv,isrc,pn,uv,bad,cm,nk,zp,lowZ,nm,ml,mx,mg,my]
    ·rcases my with my|my
     ·linarith only[lowZ,my]
     ·linarith only[nb,so,rn,en,isrc,pn,au,uv,floor,bad,rb,cm,nk,zp,lowZ,mx,mg,my]
  ·linarith only[nl,lowZ]
  ·rcases nm with nm|nm
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,nv,an,en,isrc,pn,au,bad,cm,nw,zp,lowZ,nm,ml,mx,my,mz]
    ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,bad,gh,nw,zp,lowZ,nm,mx,mz]
    ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,bad,gh,nw,zp,lowZ,nm,mx,mz]
    ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,bad,gh,nw,zp,nm,ml,mx,mz]
    ·linarith only[ut,nb,so,hs,an,en,cz,isrc,pn,au,bad,gh,nw,zp,nm,ml,mx,mz]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases mg with mg|mg
     ·rcases my with my|my
      ·linarith only[my,mz]
      ·linarith only[ut,nb,so,nv,hiv,isrc,pn,uv,bad,cm,nk,zp,nm,ml,mx,mg,my,mz]
     ·rcases my with my|my
      ·linarith only[my,mz]
      ·linarith only[nb,so,rn,en,isrc,pn,au,uv,floor,bad,rb,cm,nk,zp,mx,mg,my,mz]
    ·linarith only[ut,nb,so,nv,hiv,cz,isrc,pn,uv,bad,gh,nk,zp,lowZ,nm,mx,mz]
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,ul,uv,bad,gh,nk,zp,lowZ,nm,mx,mz]
    ·linarith only[ut,nb,so,nv,hiv,cz,isrc,pn,uv,bad,gh,nk,zp,nm,ml,mx,mz]
    ·rcases mg with mg|mg
     ·linarith only[ut,nb,so,nv,hiv,isrc,pn,uv,bad,cm,nk,zp,nm,ml,mx,mg,mz]
     ·rcases hghZ with hghZ|hghZ|hghZ
      ·rcases my with my|my
       ·linarith only[hghZ,my]
       ·linarith only[nb,so,rn,en,isrc,pn,au,uv,floor,bad,rb,cm,nk,zp,hghZ,mx,mg,my]
      ·linarith only[hghZ,mz]
      ·rcases my with my|my
       ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,cm,nk,zp,hghZ,my,mz]
       ·rcases lt_or_ge ((g/512)) (2) with csplit0|csplit0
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
  have hpos:(0:ℤ)<512:=by omega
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
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(571045172)*k+(1500100120)*(r-u)+(-2070745012)*e+(-10000000)*(w-u)+(627791344)*c+(3020000120)*e+(49907461)*p+(80298678)*T+(-1259307787)*g+(10)*z+(148673728)*L+(108450558)*xT+(1674364)*yT+4490793*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·linarith only[ut,nb,so,nv,an,en,we,w2,pn,au,lf,xf,bad,cm,isrc,zp,ma]
  ·linarith only[ut,nb,so,nv,an,en,cz,we,pn,au,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,nv,an,en,cz,we,pn,au,lf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,nv,an,en,cz,we,pn,au,xf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,nv,an,en,cz,we,pn,au,lf,xf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,nv,an,en,cz,we,pn,au,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,nv,an,en,cz,we,pn,au,lf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nv,hiv,we,w2,w5,au,floor,xf,bad,cm,isrc,zp,ma]
  ·linarith only[ut,nv,hiv,we,w2,w5,au,floor,lf,xf,bad,cm,isrc,zp,ma]
  ·linarith only[ut,nv,hiv,we,w2,w5,au,floor,lf,xf,bad,cm,isrc,zp,ma]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

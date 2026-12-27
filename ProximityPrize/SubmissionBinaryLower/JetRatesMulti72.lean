import ProximityPrize.SubmissionBinaryLower.JetRatesUnit72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace
set_option maxRecDepth 8200
set_option maxHeartbeats 85000000 in
theorem payG256d72 : TriEligible72 .d .psi 256 ⟨1005001000,1005001000,-2885131997,405320294,1038746114,-1443666128,-225816694,0,292638753,3020000120,35907903,80106485,-640046434,10,60723372,27522551,2671047⟩ 48441027 0:=by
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
  have hpos:(0:ℤ)<256:=by omega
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
  have stepD:k-r+w=64*((k-r+w)/64):=by clear * - div;omega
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
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2885131997)*v+(405320294)*k+(1038746114)*(r-u)+(-1443666128)*e+(-225816694)*(w-u)+(292638753)*c+(35907903)*p+(80106485)*T+(10)*z+(60723372)*L+(27522551)*xT+(2671047)*yT+48441027*yW):=by clear * - contra;omega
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
    ·linarith only[rn,en,cz,hz,tight,pn,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·linarith only[nv,hiv,rn,en,cz,tight,floor,lf,xf,bad,rb,zp,ezr,erz,zeroC]
  ·linarith only[ut,nb,so,ii,cz,pn,uk,uv,lf,xf,bad,zp,ez,kwz,zeroC]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (((r-e)/2)) (64) with csplit1|csplit1
    ·linarith only[nv,stepR,ez,kwz,zeroC,csplit1]
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (w) (1) with csplit6|csplit6
      ·rcases lt_or_ge (((k-r+w)/64)) (-2) with csplit12|csplit12
       ·linarith only[ut,ii,cz,stepD,hv,pn,fixed,lf,xf,bad,zp,ez,kz,kwz,zeroC,csplit12]
       ·linarith only[ut,nb,so,ii,cz,stepR,stepD,hv,pn,fixed,lf,xf,bad,zp,zeroC,csplit1,csplit6,csplit12]
      ·linarith only[ut,nb,so,ii,nv,cz,pn,fixed,lf,xf,bad,zp,ez,zeroC,csplit6]
     ·rcases fZ with fZ|fZ
      ·rcases source with source|source
       ·rcases lt_or_ge (((k-r+w)/64)) (-2) with csplit12|csplit12
        ·linarith only[nb,so,cz,stepD,pn,au,uk,fixed,lf,xf,bad,fZ,zp,ez,kz,kwz,zeroC,csplit12]
        ·linarith only[ut,nb,so,nv,cz,stepR,stepD,tight,source,fixed,lf,xf,bad,fZ,zp,ez,zeroC,csplit1,csplit12]
       ·rcases lt_or_ge (i) (1) with csplit0|csplit0
        ·linarith only[ut,cz,source,pn,au,fixed,lf,xf,bad,fZ,zp,kz,kwz,zeroC,csplit0]
        ·rcases neg with neg|neg
         ·rcases lt_or_ge (k) (0) with csplit2|csplit2
          ·linarith only[ut,cz,stepR,source,pn,lf,xf,bad,fZ,zp,ez,kz,zeroC,csplit2,csplit1]
          ·linarith only[cz,hv,source,neg,pn,au,fixed,lf,xf,bad,fZ,zp,zeroC,csplit0,csplit2]
         ·linarith only[ut,cz,hv,source,neg,pn,lf,xf,bad,fZ,zp,kz,zeroC,csplit0]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[fixed67,fZ]
       ·rcases lt_or_ge (u) (1) with csplit3|csplit3
        ·rcases lt_or_ge ((T/4)) (1) with csplit4|csplit4
         ·linarith only[tu,fZ,csplit3,csplit4]
         ·rcases lt_or_ge (w) (0) with csplit14|csplit14
          ·rcases lt_or_ge ((T/4)) (3) with csplit15|csplit15
           ·linarith only[ii,cz,hv,au,tu,fixed67,lf,xf,bad,zp,ez,kwz,zeroC,csplit3,csplit14,csplit15]
           ·linarith only[ii,cz,hv,pn,tu,lf,xf,bad,zp,ez,kwz,zeroC,csplit3,csplit14,csplit15]
          ·rcases lt_or_ge (k) (1) with csplit16|csplit16
           ·rcases source with source|source
            ·rcases lt_or_ge (e) (1) with csplit13|csplit13
             ·linarith only[nb,so,cz,source,pn,uk,tu,lf,xf,bad,zp,zeroC,csplit3,csplit4,csplit14,csplit13]
             ·rcases lt_or_ge (((k-r+w)/64)) (-2) with csplit12|csplit12
              ·linarith only[nb,so,ii,cz,stepD,pn,au,uk,fixed,lf,xf,bad,fZ,zp,ez,zeroC,csplit14,csplit12]
              ·linarith only[nb,so,nv,stepR,stepD,source,csplit16,csplit1,csplit13,csplit12]
            ·linarith only[cz,stepR,hv,source,pn,tu,lf,xf,bad,zp,kz,zeroC,csplit3,csplit4,csplit14,csplit1]
           ·linarith only[ii,cz,hv,pn,au,fixed67,lf,xf,bad,zp,ez,zeroC,csplit3,csplit14,csplit16]
        ·rcases lt_or_ge (w) (0) with csplit14|csplit14
         ·linarith only[ii,cz,stepR,hv,pn,au,uk,fixed67,lf,xf,bad,zp,ez,kwz,zeroC,csplit14,csplit1]
         ·rcases lt_or_ge ((T/4)) (3) with csplit15|csplit15
          ·linarith only[ii,cz,hv,au,uk,tu,fixed67,lf,xf,bad,zp,ez,zeroC,csplit3,csplit15,csplit14]
          ·linarith only[ii,cz,hv,pn,uk,tu,lf,xf,bad,zp,ez,zeroC,csplit3,csplit15,csplit14]
   ·rcases vc2 with vc2|vc2|vc2
    ·rcases fZ with fZ|fZ
     ·rcases lt_or_ge (w) (-2) with csplit8|csplit8
      ·linarith only[ut,cz,hv,vc2,pn,floor,lf,xf,bad,fZ,zp,ez,kwz,zeroC,csplit8]
      ·rcases lt_or_ge (k) (3) with csplit11|csplit11
       ·rcases lt_or_ge (((r-e)/2)) (64) with csplit1|csplit1
        ·linarith only[nv,stepR,ez,kwz,zeroC,csplit1]
        ·linarith only[ut,ii,cz,stepR,hv,vc2,pn,lf,xf,bad,fZ,zp,ez,kwz,zeroC,csplit1]
       ·linarith only[ut,ii,cz,vc2,pn,lf,xf,bad,fZ,zp,ez,zeroC,csplit8,csplit11]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[fixed67,fZ]
      ·linarith only[ii,cz,hv,vc2,pn,au,fixed67,lf,xf,bad,zp,ez,kwz,zeroC]
    ·linarith only[ut,nb,so,ii,cz,hv,vc2,pn,au,lf,xf,bad,zp,ez,zeroC]
    ·rcases fZ with fZ|fZ
     ·rcases vc with vc|vc
      ·linarith only[ut,ii,cz,hv,vc,vc2,pn,lf,xf,bad,fZ,zp,ez,zeroC]
      ·rcases lt_or_ge (((r-e)/2)) (65) with csplit10|csplit10
       ·linarith only[stepR,vc,vc2,zeroC,csplit10]
       ·linarith only[ut,ii,en,cz,stepR,pn,uv,lf,xf,bad,zp,ez,kz,zeroC,csplit10]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[fixed67,fZ]
      ·linarith only[ii,cz,hv,vc2,pn,au,fixed67,lf,xf,bad,zp,ez,kz,zeroC]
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
  have hpos:(0:ℤ)<256:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fyU:-6*256≤yW∨ -6*256+4*(k-r+w)≤yW:=by clear * - wu;omega
  have f0x:2*256≤g∨4*(k-r+w)≤256-1∨256+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2885131997)*v+(405320294)*k+(1038746114)*(r-u)+(-1443666128)*e+(-225816694)*(w-u)+(292638753)*c+(3020000120)*e+(35907903)*p+(80106485)*T+(-640046434)*g+(10)*z+(60723372)*L+(27522551)*xT+(2671047)*yT+48441027*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,en,cz,we,isrc,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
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
  have hpos:(0:ℤ)<256:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2885131997)*v+(405320294)*k+(1038746114)*(r-u)+(-1443666128)*e+(-225816694)*(w-u)+(292638753)*c+(3020000120)*e+(35907903)*p+(80106485)*T+(-640046434)*g+(10)*z+(60723372)*L+(27522551)*xT+(2671047)*yT+48441027*yW):=by clear * - contra;omega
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
    ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nw,zp,nm,ml,mx,mg,mz]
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
  have hpos:(0:ℤ)<256:=by omega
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
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2885131997)*v+(405320294)*k+(1038746114)*(r-u)+(-1443666128)*e+(-225816694)*(w-u)+(292638753)*c+(3020000120)*e+(35907903)*p+(80106485)*T+(-640046434)*g+(10)*z+(60723372)*L+(27522551)*xT+(2671047)*yT+48441027*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·linarith only[ut,nb,so,an,en,we,w2,pn,au,floor,lf,xf,bad,cm,isrc,zp,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,xf,bad,gh,isrc,zp,ma]
  ·rcases lt_or_ge (w) (282) with csplit4|csplit4
   ·rcases lt_or_ge (((r-e)/2)) (116) with csplit5|csplit5
    ·linarith only[un,ut,ii,an,cz,stepR,we,pn,au,lf,xf,bad,gh,zp,ma,csplit4,csplit5]
    ·linarith only[ut,ii,en,cz,stepR,we,pn,au,lf,xf,bad,cm,isrc,zp,ma,csplit4,csplit5]
   ·rcases lt_or_ge (u) (1) with csplit1|csplit1
    ·rcases lt_or_ge (i) (1) with csplit6|csplit6
     ·rcases lt_or_ge (((r-e)/2)) (116) with csplit5|csplit5
      ·linarith only[ut,nb,so,nv,stepR,pn,lf,xf,bad,cm,zp,ma,csplit4,csplit1,csplit6,csplit5]
      ·rcases lt_or_ge (w) (283) with csplit7|csplit7
       ·linarith only[ut,ii,en,stepR,pn,lf,xf,bad,cm,isrc,zp,ma,csplit1,csplit5,csplit7]
       ·linarith only[ut,nb,so,nv,en,pn,lf,xf,bad,cm,isrc,zp,ma,csplit1,csplit7]
     ·rcases lt_or_ge (k) (140) with csplit8|csplit8
      ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit8]
      ·rcases lt_or_ge (((r-e)/2)) (115) with csplit11|csplit11
       ·linarith only[an,eu,stepR,we,gh,ma,csplit8,csplit11]
       ·linarith only[ut,nb,so,nv,stepR,pn,lf,xf,bad,cm,isrc,zp,ma,csplit1,csplit6,csplit11]
    ·rcases lt_or_ge (k) (142) with csplit2|csplit2
     ·rcases lt_or_ge (i) (1) with csplit6|csplit6
      ·linarith only[nb,so,nv,we,au,gh,ma,csplit1,csplit2,csplit6]
      ·linarith only[ut,nb,so,nv,cz,we,pn,au,lf,xf,bad,gh,isrc,zp,ma,csplit1,csplit6]
     ·rcases fixed with fixed|fixed
      ·linarith only[ut,fixed,csplit1]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[ut,fixed67,csplit1]
       ·linarith only[ii,cz,we,pn,au,uv,fixed67,lf,xf,bad,cm,isrc,zp,ma,csplit1,csplit2]
  ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,bad,gh,isrc,zp,ma]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (w) (333) with csplit9|csplit9
    ·linarith only[un,ut,ii,an,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit9]
    ·rcases lt_or_ge (k) (167) with csplit10|csplit10
     ·rcases lt_or_ge (i) (1) with csplit6|csplit6
      ·linarith only[nb,so,nv,csplit9,csplit6,csplit10]
      ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit6]
     ·rcases fixed with fixed|fixed
      ·linarith only[ut,ii,en,hv,pn,fixed,lf,bad,cm,zp,ma,csplit9,csplit10]
      ·rcases lt_or_ge (u) (1) with csplit1|csplit1
       ·rcases lt_or_ge ((T/4)) (1) with csplit0|csplit0
        ·linarith only[ii,hv,we,tu,fixed,lf,bad,cm,isrc,zp,ma,csplit9,csplit1,csplit0,csplit10]
        ·linarith only[ii,en,hv,pn,tu,lf,bad,cm,zp,ma,csplit9,csplit1,csplit0,csplit10]
       ·linarith only[ut,nb,so,ii,en,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit1]
   ·linarith only[ut,nb,so,ii,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[en,we,w2,w5,au,uv,floor,fixed67,xf,bad,cm,isrc,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases lit2 with lit2|lit2|lit2|lit2
     ·linarith only[fixed,lit2]
     ·rcases lt_or_ge (w) (342) with csplit12|csplit12
      ·rcases lt_or_ge (p) (835) with csplit13|csplit13
       ·rcases lt_or_ge (i) (1) with csplit6|csplit6
        ·linarith only[an,lit0,ma,csplit12,csplit13,csplit6]
        ·linarith only[un,ut,an,cz,we,au,lit0,xf,bad,gh,isrc,zp,ma,csplit12,csplit6]
       ·rcases lt_or_ge (((r-e)/2)) (86) with csplit14|csplit14
        ·linarith only[un,ut,ii,an,cz,stepR,we,au,xf,bad,gh,zp,ma,csplit12,csplit13,csplit14]
        ·linarith only[ut,ii,en,stepR,fixed,xf,bad,cm,isrc,zp,ma,csplit12,csplit13,csplit14]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (e) (1) with csplit3|csplit3
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·linarith only[fixed,lit10]
         ·linarith only[we,lit10,lit2,ma,csplit12,csplit3]
         ·linarith only[ut,ii,hv,we,fixed,lit10,lit2,xf,bad,cm,zp,ma,csplit12,csplit3]
         ·linarith only[ut,ii,hv,we,fixed,lit10,lit2,xf,bad,cm,zp,ma,csplit12,csplit3]
        ·rcases lt_or_ge (i) (1) with csplit6|csplit6
         ·linarith only[ut,hv,we,w5,fixed,lit0,xf,bad,cm,zp,ma,csplit12,csplit3,csplit6]
         ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit12,csplit6]
       ·rcases lt_or_ge (v) (1) with csplit15|csplit15
        ·rcases lt_or_ge (i) (1) with csplit6|csplit6
         ·linarith only[hv,we,w5,lit2,ma,csplit12,csplit6]
         ·linarith only[ut,hv,we,fixed,lit0,lit2,xf,bad,cm,isrc,zp,ma,csplit15,csplit6]
        ·linarith only[hiv,hv,we,w2,ma,csplit12,csplit15]
     ·rcases lt_or_ge (i) (1) with csplit6|csplit6
      ·rcases lt_or_ge (e) (1) with csplit3|csplit3
       ·linarith only[ii,lit2,isrc,csplit3]
       ·rcases hv with hv|hv
        ·linarith only[ut,hv,we,w2,w5,fixed,lit0,xf,bad,cm,zp,ma,csplit3,csplit6]
        ·rcases lt_or_ge (v) (1) with csplit15|csplit15
         ·linarith only[ut,hv,we,w5,fixed,lit0,xf,bad,cm,zp,ma,csplit3,csplit6,csplit15]
         ·linarith only[ut,hv,we,w2,fixed,lit0,xf,bad,cm,isrc,zp,ma,csplit3,csplit15]
      ·linarith only[hiv,eu,lit2,csplit6]
     ·linarith only[ut,nv,en,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
    ·linarith only[en,we,w2,w5,au,uv,fixed,lit0,xf,bad,cm,isrc,zp,ma]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (w) (342) with csplit12|csplit12
      ·linarith only[un,ut,ii,en,cz,hv,we,au,lit0,xf,bad,gh,zp,ma,csplit12]
      ·rcases lt_or_ge (i) (1) with csplit6|csplit6
       ·rcases lt_or_ge (e) (1) with csplit3|csplit3
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit3,csplit12]
         ·linarith only[ii,hv,lit2,csplit3]
         ·linarith only[ut,en,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma,csplit6]
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·linarith only[fixed,lit10]
         ·linarith only[we,w5,lit10,ma,csplit3,csplit6,csplit12]
         ·linarith only[ut,hv,we,w2,w5,fixed,lit10,xf,bad,cm,zp,ma,csplit6,csplit3]
         ·linarith only[ut,hv,we,w5,fixed,lit10,xf,bad,cm,zp,ma,csplit3,csplit6,csplit12]
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit6,csplit12]
        ·linarith only[eu,hv,lit2,csplit6]
        ·linarith only[ut,nv,en,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
     ·linarith only[ii,hv,we,w2,w5,au,fixed,lit0,xf,bad,cm,isrc,zp,ma]
    ·rcases fixed with fixed|fixed
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (e) (1) with csplit3|csplit3
       ·rcases lt_or_ge (w) (342) with csplit12|csplit12
        ·linarith only[ut,ii,cz,hv,we,fixed,lit0,xf,bad,gh,isrc,zp,ma,csplit3,csplit12]
        ·linarith only[hv,we,lit2,ma,csplit3,csplit12]
       ·rcases lt_or_ge (i) (1) with csplit6|csplit6
        ·rcases lt_or_ge (v) (1) with csplit15|csplit15
         ·rcases lt_or_ge (k) (214) with csplit17|csplit17
          ·linarith only[hv,we,w5,ma,csplit3,csplit6,csplit17]
          ·linarith only[ut,ii,cz,hv,we,fixed,lit0,xf,bad,cm,zp,ma,csplit3,csplit15,csplit17]
         ·linarith only[ut,hv,we,w2,fixed,lit0,xf,bad,cm,isrc,zp,ma,csplit3,csplit15]
        ·linarith only[ut,hiv,eu,hv,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit6]
      ·rcases lt_or_ge (e) (1) with csplit3|csplit3
       ·linarith only[ii,lit2,isrc,csplit3]
       ·rcases lt_or_ge (i) (1) with csplit6|csplit6
        ·rcases lt_or_ge (v) (1) with csplit15|csplit15
         ·rcases lt_or_ge (k) (214) with csplit17|csplit17
          ·linarith only[hv,we,w5,ma,csplit3,csplit6,csplit17]
          ·linarith only[ut,ii,cz,hv,we,fixed,lit0,xf,bad,cm,zp,ma,csplit3,csplit15,csplit17]
         ·linarith only[ut,hv,we,w2,fixed,lit0,xf,bad,cm,isrc,zp,ma,csplit3,csplit15]
        ·linarith only[hiv,eu,lit2,csplit6]
      ·linarith only[ut,nv,en,hv,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
     ·linarith only[nv,en,hv,w2,w5,au,fixed,lit0,xf,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[en,we,w2,w5,au,uv,floor,fixed67,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,en,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,ii,en,we,w2,w5,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·linarith only[nv,en,we,w2,w5,au,floor,fixed,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,en,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,ii,en,we,w2,w5,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]
set_option maxHeartbeats 85000000 in
theorem payG256e72 : TriEligible72 .e .psi 256 ⟨1005001000,1005001000,-2887756058,320423401,1124955038,-1444978159,-241630675,0,298117197,3020000120,35823256,59285910,-625830679,10,59602289,0,5881177⟩ 42764133 19501605:=by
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
  have hpos:(0:ℤ)<256:=by omega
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
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2887756058)*v+(320423401)*k+(1124955038)*(r-u)+(-1444978159)*e+(-241630675)*(w-u)+(298117197)*c+(35823256)*p+(59285910)*T+(10)*z+(59602289)*L+(5881177)*yT+19501605*yV+42764133*yW):=by clear * - contra;omega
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
     ·linarith only[ut,hiv,rn,en,lim,cz,lf,bad,zero67plus,zp,ezr,erz,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,ii,hiv,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,hiv,en,cz,hz,fixed,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,ut,ii,hiv,lim,cz,lf,bad,za,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67plus,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,rn,en,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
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
  have hpos:(0:ℤ)<256:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  simp only[jetSpec72,skipSpec] at wv
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fyU:-6*256≤yW∨ -6*256+4*(k-r+w)≤yW:=by clear * - wu;omega
  have fyV:-4*256≤yV:=by clear * - wv;omega
  have f0x:2*256≤g∨4*(k-r+w)≤256-1∨256+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2887756058)*v+(320423401)*k+(1124955038)*(r-u)+(-1444978159)*e+(-241630675)*(w-u)+(298117197)*c+(3020000120)*e+(35823256)*p+(59285910)*T+(-625830679)*g+(10)*z+(59602289)*L+(5881177)*yT+19501605*yV+42764133*yW):=by clear * - contra;omega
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
     ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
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
  have hpos:(0:ℤ)<256:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2887756058)*v+(320423401)*k+(1124955038)*(r-u)+(-1444978159)*e+(-241630675)*(w-u)+(298117197)*c+(3020000120)*e+(35823256)*p+(59285910)*T+(-625830679)*g+(10)*z+(59602289)*L+(5881177)*yT+19501605*yV+42764133*yW):=by clear * - contra;omega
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
     ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,nw,zp,nm,ml,mg,mz]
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
  have hpos:(0:ℤ)<256:=by omega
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
  have cdiv:c=512*(c/512)∧c≤g:=by clear * - hg cg;omega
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
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2887756058)*v+(320423401)*k+(1124955038)*(r-u)+(-1444978159)*e+(-241630675)*(w-u)+(298117197)*c+(3020000120)*e+(35823256)*p+(59285910)*T+(-625830679)*g+(10)*z+(59602289)*L+(5881177)*yT+19501605*yV+42764133*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·linarith only[ut,nb,so,an,en,we,w2,pn,au,floor,lf,bad,cm,isrc,zp,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,lf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,an,en,cz,we,pn,au,floor,bad,gh,isrc,zp,ma]
  ·rcases lt_or_ge (w) (282) with csplit2|csplit2
   ·rcases lt_or_ge (((r-e)/2)) (116) with csplit3|csplit3
    ·linarith only[un,ut,ii,an,cz,stepR,we,pn,au,lf,bad,gh,zp,ma,csplit2,csplit3]
    ·linarith only[ut,ii,en,cz,stepR,we,pn,au,lf,bad,cm,isrc,zp,ma,csplit2,csplit3]
   ·rcases lt_or_ge (i) (1) with csplit6|csplit6
    ·rcases lt_or_ge (u) (1) with csplit0|csplit0
     ·rcases lt_or_ge (((r-e)/2)) (116) with csplit3|csplit3
      ·linarith only[ut,nb,so,nv,stepR,pn,lf,bad,cm,zp,ma,csplit2,csplit6,csplit0,csplit3]
      ·rcases lt_or_ge (w) (283) with csplit21|csplit21
       ·linarith only[ut,ii,en,stepR,pn,lf,bad,cm,isrc,zp,ma,csplit0,csplit3,csplit21]
       ·linarith only[ut,nb,so,nv,en,pn,lf,bad,cm,isrc,zp,ma,csplit0,csplit21]
     ·rcases lt_or_ge (k) (142) with csplit4|csplit4
      ·linarith only[nb,so,nv,we,au,gh,ma,csplit6,csplit0,csplit4]
      ·rcases fixed with fixed|fixed
       ·linarith only[ut,fixed,csplit0]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[ut,fixed67,csplit0]
        ·linarith only[ii,cz,we,pn,au,uv,fixed67,lf,bad,cm,isrc,zp,ma,csplit0,csplit4]
    ·rcases lt_or_ge (k) (140) with csplit8|csplit8
     ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit8]
     ·rcases lt_or_ge (u) (1) with csplit0|csplit0
      ·rcases lt_or_ge (((r-e)/2)) (115) with csplit9|csplit9
       ·linarith only[an,eu,stepR,we,gh,ma,csplit8,csplit9]
       ·linarith only[ut,nb,so,nv,stepR,pn,lf,bad,cm,isrc,zp,ma,csplit6,csplit0,csplit9]
      ·linarith only[ut,nb,so,nv,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit6,csplit0]
  ·rcases lt_or_ge (k) (154) with csplit22|csplit22
   ·rcases lt_or_ge (i) (1) with csplit6|csplit6
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit22,csplit6]
    ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,bad,gh,isrc,zp,ma,csplit6]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (u) (1) with csplit0|csplit0
     ·rcases lt_or_ge (((r-e)/2)) (103) with csplit11|csplit11
      ·linarith only[ut,ii,an,cz,stepR,hv,we,pn,au,bad,gh,zp,ma,csplit22,csplit11]
      ·linarith only[ut,nb,so,ii,en,stepR,pn,bad,cm,isrc,zp,ma,csplit0,csplit11]
     ·rcases lt_or_ge (w) (309) with csplit12|csplit12
      ·linarith only[ut,ii,en,cz,we,pn,au,bad,gh,isrc,zp,ma,csplit0,csplit12]
      ·linarith only[ut,nb,so,nv,en,pn,ul,bad,cm,isrc,zp,ma,csplit12]
    ·rcases lt_or_ge (k) (156) with csplit23|csplit23
     ·linarith only[hv,we,gh,ma,csplit23]
     ·linarith only[un,ut,ii,hiv,cz,we,pn,au,bad,gh,isrc,zp,ma,csplit23]
  ·rcases lt_or_ge (w) (333) with csplit13|csplit13
   ·linarith only[un,ut,ii,an,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit13]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (k) (167) with csplit14|csplit14
     ·rcases lt_or_ge (i) (1) with csplit6|csplit6
      ·linarith only[nb,so,nv,csplit13,csplit6,csplit14]
      ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit6]
     ·rcases fixed with fixed|fixed
      ·linarith only[ut,ii,en,hv,pn,fixed,lf,bad,cm,zp,ma,csplit13,csplit14]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·rcases lt_or_ge ((T/4)) (1) with csplit1|csplit1
        ·linarith only[ii,hv,we,tu,fixed,lf,bad,cm,isrc,zp,ma,csplit13,csplit0,csplit1,csplit14]
        ·linarith only[ii,en,hv,pn,tu,lf,bad,cm,zp,ma,csplit13,csplit0,csplit1,csplit14]
       ·linarith only[ut,nb,so,en,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit0]
    ·linarith only[hv,we,ma,csplit13]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·rcases lt_or_ge (u) (1) with csplit0|csplit0
     ·rcases lt_or_ge ((T/4)) (85) with csplit15|csplit15
      ·linarith only[ii,nv,en,we,w2,w5,tu,fixed67,bad,cm,zp,ma,csplit0,csplit15]
      ·rcases lt_or_ge (i) (1) with csplit6|csplit6
       ·rcases lt_or_ge ((T/4)) (86) with csplit19|csplit19
        ·rcases lt_or_ge (((r-e)/2)) (86) with csplit20|csplit20
         ·linarith only[nv,stepR,w2,au,tu,floor,fixed67,bad,cm,zp,ma,csplit0,csplit6,csplit19,csplit20]
         ·linarith only[ii,en,stepR,we,w5,tu,floor,bad,cm,isrc,zp,ma,csplit0,csplit15,csplit20]
        ·linarith only[nv,en,we,w2,w5,tu,floor,bad,cm,zp,ma,csplit0,csplit6,csplit19]
       ·linarith only[nv,we,w2,w5,floor,fixed67,bad,cm,isrc,zp,ma,csplit0,csplit6]
     ·linarith only[ii,en,we,w5,au,floor,fixed67,bad,cm,isrc,zp,ma,csplit0]
   ·rcases fixed with fixed|fixed
    ·rcases lit2 with lit2|lit2|lit2|lit2
     ·linarith only[fixed,lit2]
     ·rcases lt_or_ge (i) (1) with csplit6|csplit6
      ·rcases lt_or_ge (w) (342) with csplit16|csplit16
       ·rcases lt_or_ge (p) (835) with csplit24|csplit24
        ·linarith only[an,lit0,ma,csplit16,csplit24,csplit6]
        ·rcases lt_or_ge (((r-e)/2)) (86) with csplit20|csplit20
         ·linarith only[un,ut,ii,an,cz,stepR,we,au,bad,gh,zp,ma,csplit16,csplit24,csplit20]
         ·linarith only[ut,ii,en,stepR,we,fixed,lit0,bad,cm,isrc,zp,ma,csplit16,csplit20]
       ·rcases hv with hv|hv
        ·rcases lt_or_ge (e) (1) with csplit5|csplit5
         ·rcases lit10 with lit10|lit10|lit10|lit10
          ·linarith only[fixed,lit10]
          ·linarith only[we,lit10,lit2,ma,csplit16,csplit5]
          ·linarith only[ut,ii,hv,we,fixed,lit10,lit2,bad,cm,zp,ma,csplit16,csplit5]
          ·linarith only[ut,ii,hv,we,fixed,lit10,lit2,bad,cm,zp,ma,csplit16,csplit5]
         ·linarith only[ut,hv,we,w5,fixed,lit0,bad,cm,zp,ma,csplit16,csplit5,csplit6]
        ·linarith only[hv,we,w5,lit2,ma,csplit16,csplit6]
      ·rcases lt_or_ge (w) (342) with csplit16|csplit16
       ·linarith only[un,ut,an,cz,we,au,lit0,bad,gh,isrc,zp,ma,csplit16,csplit6]
       ·rcases hv with hv|hv
        ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit16,csplit6]
        ·rcases lt_or_ge (v) (1) with csplit25|csplit25
         ·linarith only[ut,hv,we,fixed,lit0,lit2,bad,cm,isrc,zp,ma,csplit25,csplit6]
         ·linarith only[hiv,hv,we,w2,ma,csplit16,csplit25]
     ·rcases lt_or_ge (i) (1) with csplit6|csplit6
      ·rcases lt_or_ge (e) (1) with csplit5|csplit5
       ·linarith only[ii,lit2,isrc,csplit5]
       ·rcases hv with hv|hv
        ·linarith only[ut,hv,we,w2,w5,fixed,lit0,bad,cm,zp,ma,csplit5,csplit6]
        ·rcases lt_or_ge (v) (1) with csplit25|csplit25
         ·linarith only[ut,hv,we,w5,fixed,lit0,bad,cm,zp,ma,csplit5,csplit6,csplit25]
         ·linarith only[ut,hv,we,w2,fixed,lit0,bad,cm,isrc,zp,ma,csplit5,csplit25]
      ·linarith only[hiv,eu,lit2,csplit6]
     ·linarith only[ut,nv,en,we,w2,w5,au,lit2,bad,cm,isrc,zp,ma]
    ·linarith only[ii,en,we,w2,w5,au,fixed,lit0,bad,cm,isrc,zp,ma]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (w) (342) with csplit16|csplit16
      ·linarith only[un,ut,ii,en,cz,hv,we,au,lit0,bad,gh,zp,ma,csplit16]
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lit10 with lit10|lit10|lit10|lit10
        ·linarith only[fixed,lit10]
        ·rcases lt_or_ge (i) (1) with csplit6|csplit6
         ·linarith only[we,w5,lit10,lit2,ma,csplit16,csplit6]
         ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit16,csplit6]
        ·rcases lt_or_ge (e) (1) with csplit5|csplit5
         ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit5,csplit16]
         ·linarith only[ut,hv,we,w5,fixed,lit10,lit2,bad,cm,zp,ma,csplit5,csplit16]
        ·rcases lt_or_ge (e) (1) with csplit5|csplit5
         ·linarith only[ut,ii,hv,we,fixed,lit10,lit2,bad,cm,zp,ma,csplit16,csplit5]
         ·rcases lt_or_ge (i) (1) with csplit6|csplit6
          ·linarith only[ut,hv,we,w5,fixed,lit10,bad,cm,zp,ma,csplit16,csplit5,csplit6]
          ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,bad,cm,zp,ma,csplit16,csplit6]
       ·rcases lt_or_ge (e) (1) with csplit5|csplit5
        ·linarith only[ii,hv,lit2,csplit5]
        ·rcases lt_or_ge (i) (1) with csplit6|csplit6
         ·rcases lt_or_ge (k) (214) with csplit17|csplit17
          ·linarith only[nv,w2,w5,ma,csplit5,csplit6,csplit17]
          ·linarith only[ut,ii,cz,hv,we,au,fixed,lit0,bad,cm,zp,ma,csplit5,csplit17]
         ·linarith only[eu,hv,lit2,csplit6]
       ·linarith only[ut,nv,en,we,w2,w5,au,lit2,bad,cm,isrc,zp,ma]
     ·linarith only[ii,hv,we,w2,w5,au,fixed,lit0,bad,cm,isrc,zp,ma]
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (v) (1) with csplit25|csplit25
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (e) (1) with csplit5|csplit5
        ·rcases lt_or_ge (w) (342) with csplit16|csplit16
         ·linarith only[ut,ii,cz,hv,we,fixed,lit0,bad,gh,isrc,zp,ma,csplit25,csplit16]
         ·linarith only[hv,we,lit2,ma,csplit5,csplit16]
        ·rcases lt_or_ge (i) (1) with csplit6|csplit6
         ·rcases lt_or_ge (k) (214) with csplit17|csplit17
          ·linarith only[hv,we,w5,ma,csplit5,csplit6,csplit17]
          ·linarith only[ut,ii,cz,hv,we,fixed,lit0,bad,cm,zp,ma,csplit25,csplit5,csplit17]
         ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit25,csplit6]
       ·rcases lt_or_ge (e) (1) with csplit5|csplit5
        ·linarith only[ii,lit2,isrc,csplit5]
        ·rcases lt_or_ge (i) (1) with csplit6|csplit6
         ·rcases lt_or_ge (k) (214) with csplit17|csplit17
          ·linarith only[hv,we,w5,ma,csplit5,csplit6,csplit17]
          ·linarith only[ut,ii,cz,hv,we,fixed,lit0,bad,cm,zp,ma,csplit5,csplit25,csplit17]
         ·linarith only[hiv,eu,lit2,csplit6]
       ·linarith only[ut,nv,en,hv,w2,w5,au,lit2,bad,cm,isrc,zp,ma]
      ·linarith only[ut,ii,hv,we,w2,fixed,lit0,bad,cm,isrc,zp,ma,csplit25]
     ·linarith only[nv,en,hv,w2,w5,au,fixed,lit0,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[nv,en,we,w2,w5,au,floor,fixed67,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,ii,en,we,w2,w5,au,lit0,lf,bad,cm,isrc,zp,ma]
   ·rcases fixed with fixed|fixed
    ·linarith only[ut,ii,we,w2,w5,uv,fixed,lit0,lf,bad,cm,isrc,zp,ma]
    ·linarith only[en,we,w2,w5,au,uv,fixed,lit0,lf,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·linarith only[nv,en,we,w2,w5,au,floor,fixed,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,en,we,w2,w5,au,uv,lit0,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,en,we,w2,w5,au,uv,lit0,lf,bad,cm,isrc,zp,ma]
set_option maxHeartbeats 85000000 in
theorem payG256d472 : TriEligible72 .d .psi 256 ⟨1000041000,1000041000,-1421366783,257484712,753434981,-1010916413,-142085946,0,31471147,1021857185,27980719,41221459,-466668990,10,46234274,22860028,0⟩ 35525419 0:=by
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
  have hpos:(0:ℤ)<256:=by omega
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
  have stepD:k-r+w=64*((k-r+w)/64):=by clear * - div;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have source:i≤0∨e=0:=by clear * - s0 hiv nv ii;omega
  have gap:e≤0∨w+1≤r:=by clear * - g0 en eu;omega
  have neg:0≤w∨0≤k+w:=by clear * - n0;omega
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
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000041000)*(i-b)+(1000041000)*b+(-1421366783)*v+(257484712)*k+(753434981)*(r-u)+(-1010916413)*e+(-142085946)*(w-u)+(31471147)*c+(27980719)*p+(41221459)*T+(10)*z+(46234274)*L+(22860028)*xT+35525419*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,nb,so,ii,hs,cz,gap,pn,bad,zp,ezr,erz,zeroC]
   ·linarith only[un,ut,ii,nv,cz,gap,pn,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fixed,zpay]
    ·linarith only[ut,nv,en,cz,hz,tight,pn,fixed,lf,xf,bad,zpay,zp,ez,zeroC]
    ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
     ·linarith only[fixed,zero67plus]
     ·linarith only[un,ut,ii,en,lim,cz,lf,xf,bad,zpay,zero67plus,zp,ez,ezr,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,ii,en,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[un,ut,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,ut,hiv,en,lim,cz,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
     ·linarith only[ut,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,ii,en,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,ut,hiv,en,lim,cz,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,rn,en,cz,hz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
     ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
    ·rcases lt_or_ge (i) (1) with csplit0|csplit0
     ·linarith only[nv,rn,cz,hz,tight,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC,csplit0]
     ·rcases lt_or_ge ((T/4)) (131) with csplit1|csplit1
      ·linarith only[nv,rn,cz,hz,tight,tu,fixed67,lf,xf,bad,zp,ezr,erz,zeroC,csplit0,csplit1]
      ·linarith only[rn,en,cz,hz,tight,tu,floor,lf,xf,bad,zp,ez,ezr,erz,zeroC,csplit1]
  ·rcases fixed with fixed|fixed
   ·rcases large with large|large
    ·linarith only[ut,nv,en,cz,tight,floor,fixed,lf,xf,bad,large,zp,ez,erz,zeroC]
    ·linarith only[ut,nv,en,cz,fixed,lf,xf,bad,large,zp,ez,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
    ·linarith only[nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·linarith only[nv,rn,en,cz,tight,floor,lf,xf,bad,rb,zp,ez,ezr,erz,zeroC]
  ·linarith only[ut,nb,so,ii,cz,pn,uk,uv,lf,xf,bad,zp,ez,kwz,zeroC]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (((r-e)/2)) (64) with csplit4|csplit4
    ·linarith only[nv,stepR,ez,kwz,zeroC,csplit4]
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (w) (1) with csplit5|csplit5
      ·rcases lt_or_ge (((k-r+w)/64)) (-2) with csplit6|csplit6
       ·linarith only[ut,nb,so,ii,cz,stepD,pn,uk,fixed,lf,xf,bad,zp,ez,kwz,zeroC,csplit6]
       ·linarith only[ut,nb,so,ii,cz,stepR,stepD,hv,pn,fixed,lf,xf,bad,zp,zeroC,csplit4,csplit5,csplit6]
      ·linarith only[ut,nb,so,ii,nv,cz,pn,fixed,lf,xf,bad,zp,ez,zeroC,csplit5]
     ·rcases fixed67 with fixed67|fixed67
      ·rcases source with source|source
       ·rcases lt_or_ge (e) (1) with csplit7|csplit7
        ·linarith only[ut,cz,source,pn,au,fixed,fixed67,lf,xf,bad,zp,kz,kwz,zeroC,csplit7]
        ·rcases lt_or_ge (((k-r+w)/64)) (-2) with csplit6|csplit6
         ·linarith only[nb,so,ii,cz,stepD,pn,au,uk,fixed,fixed67,lf,xf,bad,zp,ez,kwz,zeroC,csplit6]
         ·linarith only[ut,nb,so,nv,cz,stepR,stepD,tight,source,fixed,fixed67,lf,xf,bad,zp,zeroC,csplit7,csplit4,csplit6]
       ·linarith only[ut,cz,hv,source,pn,fixed67,lf,xf,bad,zp,ez,kz,kwz,zeroC]
      ·rcases lt_or_ge (u) (1) with csplit8|csplit8
       ·rcases source with source|source
        ·rcases lt_or_ge (((k-r+w)/64)) (-2) with csplit6|csplit6
         ·rcases neg with neg|neg
          ·linarith only[ut,nb,so,ii,nv,cz,stepD,neg,pn,uk,lf,xf,bad,zp,ez,zeroC,csplit6]
          ·linarith only[nb,so,ii,cz,stepD,neg,pn,au,uk,fixed,fixed67,lf,xf,bad,zp,ez,zeroC,csplit6]
         ·rcases lt_or_ge ((T/4)) (1) with csplit9|csplit9
          ·rcases neg with neg|neg
           ·rcases lt_or_ge (e) (1) with csplit7|csplit7
            ·linarith only[ut,nb,so,cz,source,neg,pn,uk,lf,xf,bad,zp,zeroC,csplit8,csplit7]
            ·linarith only[nb,so,nv,cz,stepR,stepD,tight,source,tu,fixed,lf,xf,bad,zp,zeroC,csplit8,csplit9,csplit7,csplit4,csplit6]
           ·rcases lt_or_ge (e) (1) with csplit7|csplit7
            ·linarith only[ii,cz,hv,neg,pn,au,fixed,lf,xf,bad,zp,kz,zeroC,csplit8,csplit7]
            ·linarith only[nb,so,nv,cz,stepR,stepD,tight,source,tu,fixed,lf,xf,bad,zp,zeroC,csplit8,csplit9,csplit7,csplit4,csplit6]
          ·linarith only[nb,so,ii,cz,stepR,stepD,hv,pn,tu,lf,xf,bad,zp,ez,zeroC,csplit8,csplit9,csplit4,csplit6]
        ·rcases neg with neg|neg
         ·linarith only[ut,cz,source,neg,pn,uk,lf,xf,bad,zp,ez,kz,zeroC,csplit8]
         ·linarith only[ii,cz,hv,source,neg,pn,au,fixed,lf,xf,bad,zp,kz,zeroC,csplit8]
       ·rcases lt_or_ge (w) (0) with csplit10|csplit10
        ·rcases lt_or_ge ((T/4)) (4) with csplit13|csplit13
         ·linarith only[ii,cz,stepR,hv,au,uk,tu,fixed67,lf,xf,bad,zp,ez,zeroC,csplit8,csplit10,csplit13,csplit4]
         ·linarith only[ii,cz,stepR,hv,pn,uk,uv,tu,lf,xf,bad,zp,ez,kwz,zeroC,csplit13,csplit4]
        ·rcases lt_or_ge ((T/4)) (3) with csplit11|csplit11
         ·linarith only[ii,cz,hv,au,uk,tu,fixed67,lf,xf,bad,zp,ez,zeroC,csplit8,csplit11,csplit10]
         ·linarith only[ii,cz,hv,pn,uk,tu,lf,xf,bad,zp,ez,zeroC,csplit8,csplit11,csplit10]
   ·rcases fZ with fZ|fZ
    ·rcases neg with neg|neg
     ·linarith only[ut,nb,so,ii,cz,hv,neg,pn,au,lf,xf,bad,zp,ez,zeroC]
     ·rcases vc with vc|vc
      ·rcases lt_or_ge (w) (-1) with csplit14|csplit14
       ·rcases lt_or_ge (((r-e)/2)) (64) with csplit4|csplit4
        ·linarith only[ii,nv,stepR,neg,ez,zeroC,csplit4]
        ·linarith only[ut,ii,cz,stepR,neg,vc,pn,lf,xf,bad,fZ,zp,ez,zeroC,csplit14,csplit4]
       ·linarith only[ut,ii,cz,hv,vc,pn,lf,xf,bad,fZ,zp,ez,zeroC,csplit14]
      ·rcases vc2 with vc2|vc2|vc2
       ·linarith only[ut,ii,cz,hv,neg,vc,vc2,pn,lf,xf,bad,fZ,zp,zeroC]
       ·linarith only[ut,nb,so,ii,cz,hv,vc2,pn,au,lf,xf,bad,zp,ez,zeroC]
       ·linarith only[ut,ii,cz,hv,vc,vc2,pn,au,lf,xf,bad,zp,ez,kz,zeroC]
    ·rcases fixed with fixed|fixed
     ·linarith only[fixed,fZ]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[fixed67,fZ]
      ·rcases tv with tv|tv
       ·linarith only[tv,fZ]
       ·linarith only[ii,cz,hv,pn,au,tv,fixed67,lf,xf,bad,zp,ez,kwz,zeroC]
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
  have hpos:(0:ℤ)<256:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fyU:-6*256≤yW∨ -6*256+4*(k-r+w)≤yW:=by clear * - wu;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000041000)*(i-b)+(1000041000)*b+(-1421366783)*v+(257484712)*k+(753434981)*(r-u)+(-1010916413)*e+(-142085946)*(w-u)+(31471147)*c+(1021857185)*e+(27980719)*p+(41221459)*T+(-466668990)*g+(10)*z+(46234274)*L+(22860028)*xT+35525419*yW):=by clear * - contra;omega
  rcases fyU with fyU|fyU
  ·rcases ff with ff|ff
   ·linarith only[ut,nb,so,hiv,cz,we,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fyU]
   ·rcases fx with fx|fx|fx
    ·linarith only[ut,nb,so,hiv,an,cz,isrc,pn,au,floor,lf,xf,bad,gh,ff,fx,zp,fyU]
    ·linarith only[un,ut,nb,so,ii,an,cz,isrc,pn,au,xf,bad,gh,ff,fx,zp,fyU]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,fx,zp,fyU]
  ·rcases ff with ff|ff
   ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,zp,fyU]
   ·rcases fx with fx|fx|fx
    ·linarith only[ut,nb,so,hiv,an,cz,isrc,pn,au,floor,lf,xf,bad,gh,ff,fx,zp,fyU]
    ·linarith only[ut,nb,so,hiv,an,cz,isrc,pn,au,floor,xf,bad,gh,ff,fx,zp,fyU]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,fx,zp,fyU]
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
  have hpos:(0:ℤ)<256:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have nv2:v≤0∨2≤r:=by clear * - nr nv hiv ii;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000041000)*(i-b)+(1000041000)*b+(-1421366783)*v+(257484712)*k+(753434981)*(r-u)+(-1010916413)*e+(-142085946)*(w-u)+(31471147)*c+(1021857185)*e+(27980719)*p+(41221459)*T+(-466668990)*g+(10)*z+(46234274)*L+(22860028)*xT+35525419*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,hiv,an,cz,isrc,pn,au,floor,bad,nw,nl,zp,nm,ml,mx,my,mz]
   ·linarith only[ut,nb,so,hiv,an,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,hiv,an,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,mx,mz]
   ·linarith only[ut,nb,so,hiv,an,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[nb,so,hiv,rn,an,cz,isrc,pn,au,floor,bad,rb,gh,nw,zp,nm,ml,mx,mz]
  ·rcases mg with mg|mg
   ·rcases my with my|my
    ·rcases mz with mz|mz|mz|mz|mz
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mx,mz]
     ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,mx,mz]
     ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,bad,nw,zp,nm,ml,mx,mg,mz]
     ·linarith only[ut,nb,so,hiv,isrc,pn,au,uv,floor,bad,cm,nw,zp,nm,mg,my,mz]
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mx,mg,my]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[nb,so,hiv,rn,isrc,pn,au,uv,floor,bad,rb,cm,nw,zp,mx,mg,my,mz]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·rcases my with my|my
     ·rcases hv with hv|hv
      ·linarith only[ut,nb,so,ii,rn,en,hv,pn,ur,bad,cm,nw,zp,mg,my,mz]
      ·rcases nv2 with nv2|nv2
       ·linarith only[ut,ii,hv,isrc,pn,au,bad,cm,nk,nv2,zp,mg,my,mz]
       ·linarith only[un,ut,nb,so,ii,isrc,pn,uv,bad,cm,nw,nv2,zp,mg,my,mz]
     ·rcases hv with hv|hv
      ·linarith only[ut,nb,so,ii,rn,en,cz,hv,pn,ur,bad,nw,zp,nm,mg,my,mz]
      ·rcases nv2 with nv2|nv2
       ·linarith only[ut,ii,cz,hv,isrc,pn,au,bad,nk,nv2,zp,mg,my,mz]
       ·linarith only[un,ut,nb,so,ii,cz,isrc,pn,uv,bad,nw,nv2,zp,mg,my,mz]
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
  have hpos:(0:ℤ)<256:=by omega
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
  have stepD:k-r+w=64*((k-r+w)/64):=by clear * - div;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have gdiv:g=256*(g/256):=by clear * - hg;omega
  have cdiv:c=512*(c/512)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  have dbl:g≤256∨3*256≤g∨4*(k-r+w)≤9*256∨4*(k-r+w)=10*256∧0≤L∨11*256≤4*(k-r+w):=by clear * - hb2 hg bucket;omega
  have trp:g≤2*256∨4*256≤g∨4*(k-r+w)≤15*256∨4*(k-r+w)=16*256∧0≤L∧ -256≤xT∨17*256≤4*(k-r+w):=by clear * - hb3 hg bucket;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000041000)*(i-b)+(1000041000)*b+(-1421366783)*v+(257484712)*k+(753434981)*(r-u)+(-1010916413)*e+(-142085946)*(w-u)+(31471147)*c+(1021857185)*e+(27980719)*p+(41221459)*T+(-466668990)*g+(10)*z+(46234274)*L+(22860028)*xT+35525419*yW):=by clear * - contra;omega
  rcases lit0 with lit0|lit0|lit0
  ·rcases fixed with fixed|fixed
   ·linarith only[fixed,lit0]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·rcases hv with hv|hv
     ·rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
      ·rcases lt_or_ge ((g/256)) (4) with csplit0|csplit0
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[dbl,ma]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[dbl,trp]
         ·linarith only[nb,so,ii,nv,an,en,we,w2,pn,au,lit0,lf,xf,bad,cm,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,an,en,we,pn,au,fixed,lf,xf,bad,cm,dbl,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
         ·linarith only[nv,hiv,we,w2,w5,au,floor,fixed,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
        ·linarith only[ut,nb,so,ii,an,en,we,pn,au,fixed,lf,xf,bad,cm,dbl,zp,ma]
        ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,lit0,xf,bad,cm,dbl,zp,ma]
        ·rcases lt_or_ge ((g/256)) (3) with csplit1|csplit1
         ·rcases lt_or_ge ((c/512)) (1) with csplit3|csplit3
          ·linarith only[cm,cdiv,ma,csplit3]
          ·rcases lt_or_ge (u) (1) with csplit2|csplit2
           ·rcases lt_or_ge (e) (1) with csplit7|csplit7
            ·rcases lt_or_ge (k) (363) with csplit8|csplit8
             ·linarith only[nv,w2,w5,gdiv,isrc,dbl,csplit1,csplit7,csplit8]
             ·linarith only[ii,nv,en,we,w2,au,floor,fixed67,lf,xf,bad,gdiv,cdiv,zp,ma,csplit1,csplit2,csplit3,csplit8]
            ·rcases lt_or_ge (i) (1) with csplit9|csplit9
             ·linarith only[nv,we,w2,w5,au,floor,fixed67,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit3,csplit7,csplit9]
             ·rcases lt_or_ge ((T/4)) (46) with csplit10|csplit10
              ·rcases lt_or_ge (w) (684) with csplit6|csplit6
               ·linarith only[nv,an,we,w2,au,tu,fixed67,lf,xf,bad,cdiv,dbl,zp,ma,csplit3,csplit7,csplit9,csplit10,csplit6]
               ·linarith only[hv,we,w5,tu,fixed67,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit1,csplit2,csplit3,csplit7,csplit10,csplit6]
              ·rcases lt_or_ge (w) (684) with csplit6|csplit6
               ·linarith only[nv,an,we,w2,au,floor,fixed67,lf,xf,bad,cdiv,dbl,zp,ma,csplit3,csplit7,csplit9,csplit6]
               ·linarith only[nv,hiv,we,w5,tu,floor,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit1,csplit2,csplit3,csplit10,csplit6]
           ·rcases lt_or_ge ((T/4)) (43) with csplit11|csplit11
            ·linarith only[ii,en,we,w5,au,tu,fixed67,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit1,csplit2,csplit3,csplit11]
            ·rcases lt_or_ge (e) (1) with csplit7|csplit7
             ·linarith only[hv,we,w5,au,tu,floor,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit1,csplit2,csplit3,csplit11,csplit7]
             ·linarith only[hv,we,w5,au,floor,fixed67,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit1,csplit2,csplit3,csplit7]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit1]
          ·linarith only[nb,so,ii,nv,an,en,we,w2,pn,au,lit0,lf,xf,bad,cm,trp,zp,ma]
          ·linarith only[nb,so,ii,an,en,hv,we,pn,au,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit1]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
          ·linarith only[nv,hiv,we,w2,w5,au,floor,fixed,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
       ·linarith only[nb,so,ii,nv,an,en,we,w2,pn,au,lit0,lf,xf,bad,gdiv,cm,zp,ma,csplit0]
      ·linarith only[ut,nb,so,nv,an,en,cz,wh,we,pn,au,bad,gh,zp,ma]
      ·linarith only[ut,nb,so,nv,an,en,cz,wh,we,pn,au,lf,bad,gh,zp,ma]
      ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,fixed,xf,bad,gh,zp,ma]
      ·rcases lt_or_ge (u) (1) with csplit2|csplit2
       ·rcases lt_or_ge ((T/4)) (1) with csplit12|csplit12
        ·linarith only[tu,lit0,csplit2,csplit12]
        ·rcases lt_or_ge (w) (282) with csplit13|csplit13
         ·linarith only[un,ii,en,cz,hv,we,pn,au,tu,lf,xf,bad,gh,zp,ma,csplit12,csplit13]
         ·rcases lt_or_ge (i) (1) with csplit9|csplit9
          ·linarith only[nb,so,nv,en,pn,tu,lf,xf,bad,cm,zp,ma,csplit2,csplit12,csplit13,csplit9]
          ·rcases lt_or_ge (b) (1) with csplit14|csplit14
           ·rcases lt_or_ge (k) (140) with csplit15|csplit15
            ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit15]
            ·linarith only[an,cz,hv,we,pn,au,tu,lf,xf,bad,gh,isrc,zp,ma,csplit12,csplit9,csplit15]
           ·linarith only[so,nv,an,cz,we,pn,au,tu,lf,xf,bad,gh,isrc,zp,ma,csplit12,csplit13,csplit14]
       ·linarith only[ut,nb,so,ii,nv,en,cz,we,pn,au,lf,xf,bad,gh,zp,ma,csplit2]
      ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,fixed,bad,gh,zp,ma]
      ·rcases lt_or_ge (u) (1) with csplit2|csplit2
       ·rcases lt_or_ge ((T/4)) (1) with csplit12|csplit12
        ·linarith only[tu,lit0,csplit2,csplit12]
        ·rcases lt_or_ge (w) (333) with csplit16|csplit16
         ·linarith only[ii,an,en,cz,hv,we,pn,au,fixed67,lf,bad,gh,zp,ma,csplit16]
         ·rcases lt_or_ge (i) (1) with csplit9|csplit9
          ·rcases lt_or_ge (k) (167) with csplit17|csplit17
           ·linarith only[nb,so,nv,csplit16,csplit9,csplit17]
           ·linarith only[ii,en,hv,pn,tu,lf,bad,cm,zp,ma,csplit2,csplit12,csplit16,csplit17]
          ·rcases lt_or_ge (k) (166) with csplit18|csplit18
           ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit18]
           ·linarith only[an,cz,hv,we,pn,au,tu,lf,bad,gh,isrc,zp,ma,csplit12,csplit9,csplit18]
       ·linarith only[ut,nb,so,ii,nv,en,cz,we,pn,au,lf,bad,gh,zp,ma,csplit2]
      ·rcases lt_or_ge (k) (213) with csplit28|csplit28
       ·linarith only[nv,hiv,w2,w5,isrc,ma,csplit28]
       ·rcases lt_or_ge (w) (342) with csplit23|csplit23
        ·linarith only[un,ii,an,en,cz,we,au,floor,fixed67,xf,bad,gh,zp,ma,csplit23]
        ·rcases lt_or_ge (k) (214) with csplit25|csplit25
         ·rcases lt_or_ge (u) (1) with csplit2|csplit2
          ·rcases lt_or_ge (i) (1) with csplit9|csplit9
           ·rcases lt_or_ge (e) (1) with csplit7|csplit7
            ·rcases lt_or_ge (((r-e)/2)) (86) with csplit21|csplit21
             ·linarith only[nv,stepR,w2,csplit9,csplit7,csplit23,csplit21]
             ·linarith only[en,stepR,w5,ma,csplit9,csplit25,csplit21]
            ·linarith only[nv,w2,w5,ma,csplit9,csplit7,csplit25]
           ·linarith only[hv,we,floor,fixed67,xf,bad,cm,isrc,zp,ma,csplit2,csplit9,csplit28,csplit23]
          ·rcases lt_or_ge (i) (1) with csplit9|csplit9
           ·linarith only[nv,en,we,w5,au,ma,csplit2,csplit9,csplit25]
           ·linarith only[hv,we,au,floor,fixed67,xf,bad,cm,isrc,zp,ma,csplit2,csplit9,csplit28]
         ·rcases lt_or_ge (u) (1) with csplit2|csplit2
          ·linarith only[ii,en,hv,we,floor,fixed67,xf,bad,cm,zp,ma,csplit2,csplit23,csplit25]
          ·linarith only[ii,en,hv,we,au,floor,fixed67,xf,bad,cm,zp,ma,csplit2,csplit25]
      ·linarith only[nv,en,we,w2,w5,au,floor,fixed67,lf,xf,bad,cm,isrc,zp,ma]
      ·linarith only[nv,hiv,we,w2,w5,au,floor,fixed,lf,xf,bad,cm,isrc,zp,ma]
     ·rcases tv with tv|tv
      ·linarith only[tv,lit0]
      ·rcases lt_or_ge (u) (1) with csplit2|csplit2
       ·rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
        ·rcases lt_or_ge ((g/256)) (4) with csplit0|csplit0
         ·rcases dbl with dbl|dbl|dbl|dbl|dbl
          ·linarith only[dbl,ma]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[dbl,trp]
           ·linarith only[nb,so,ii,an,en,hv,we,w2,pn,au,fixed67,lf,xf,bad,cm,trp,zp,ma]
           ·linarith only[nb,so,ii,an,en,hv,we,pn,au,fixed,lf,xf,bad,cm,dbl,trp,zp,ma]
           ·linarith only[nb,so,ii,an,en,hv,we,w2,pn,au,fixed,bad,cm,trp,zp,ma]
           ·linarith only[nv,en,hv,w2,w5,au,floor,fixed67,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
          ·linarith only[nb,so,ii,an,en,hv,we,pn,au,fixed,lf,xf,bad,cm,dbl,zp,ma]
          ·linarith only[ii,en,hv,we,pn,au,tv,fixed67,xf,bad,cm,dbl,zp,ma]
          ·rcases lt_or_ge ((g/256)) (3) with csplit1|csplit1
           ·rcases lt_or_ge ((c/512)) (1) with csplit3|csplit3
            ·linarith only[cm,cdiv,ma,csplit3]
            ·rcases lt_or_ge (w) (684) with csplit6|csplit6
             ·rcases lt_or_ge (e) (1) with csplit7|csplit7
              ·rcases lt_or_ge (k) (363) with csplit8|csplit8
               ·linarith only[nv,w2,w5,gdiv,isrc,dbl,csplit1,csplit7,csplit8]
               ·linarith only[ii,en,hv,we,w2,w5,floor,fixed67,lf,xf,bad,gdiv,cdiv,zp,ma,csplit1,csplit2,csplit3,csplit8]
              ·rcases lt_or_ge (i) (1) with csplit9|csplit9
               ·linarith only[hv,we,w5,tv,floor,fixed67,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2,csplit3,csplit7,csplit9]
               ·linarith only[hv,we,tv,floor,fixed67,lf,xf,bad,cdiv,isrc,dbl,zp,ma,csplit2,csplit3,csplit9,csplit6]
             ·linarith only[nv,hiv,hv,we,w5,gdiv,isrc,csplit1,csplit6]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit1]
            ·linarith only[nb,so,ii,an,en,hv,we,w2,pn,au,fixed67,lf,xf,bad,cm,trp,zp,ma]
            ·linarith only[ii,en,hv,we,pn,au,tv,fixed67,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit1]
            ·linarith only[nb,so,ii,an,en,hv,we,w2,pn,au,fixed,bad,cm,trp,zp,ma]
            ·linarith only[nv,en,hv,w2,w5,au,floor,fixed67,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
         ·linarith only[ii,en,hv,we,w2,pn,au,tv,fixed67,lf,xf,bad,gdiv,cm,zp,ma,csplit0]
        ·linarith only[an,hv,wh,we,gh,ma]
        ·linarith only[an,hv,wh,we,gh,ma]
        ·linarith only[nb,so,ii,an,en,cz,hv,we,pn,au,fixed,xf,bad,gh,zp,ma]
        ·linarith only[ii,en,cz,hv,we,pn,au,tv,fixed67,lf,xf,bad,gh,zp,ma]
        ·linarith only[nb,so,ii,an,en,cz,hv,we,pn,au,fixed,bad,gh,zp,ma]
        ·linarith only[ii,en,cz,hv,we,pn,au,tv,fixed67,lf,bad,gh,zp,ma]
        ·rcases lt_or_ge (k) (214) with csplit25|csplit25
         ·rcases lt_or_ge (i) (1) with csplit9|csplit9
          ·rcases lt_or_ge (e) (1) with csplit7|csplit7
           ·rcases lt_or_ge (((r-e)/2)) (86) with csplit21|csplit21
            ·linarith only[nv,stepR,hv,we,w2,gh,csplit9,csplit7,csplit21]
            ·linarith only[en,stepR,hv,we,ma,csplit25,csplit21]
           ·linarith only[hv,we,w5,ma,csplit9,csplit7,csplit25]
          ·rcases lt_or_ge ((T/4)) (89) with csplit27|csplit27
           ·rcases lt_or_ge (w) (343) with csplit24|csplit24
            ·linarith only[cz,hv,we,tu,tv,fixed67,xf,bad,gh,isrc,zp,ma,csplit2,csplit9,csplit27,csplit24]
            ·linarith only[nv,hiv,hv,we,w5,isrc,ma,csplit24]
           ·rcases lt_or_ge (k) (213) with csplit28|csplit28
            ·linarith only[nv,hiv,w2,w5,isrc,ma,csplit28]
            ·linarith only[hv,we,tv,floor,fixed67,xf,bad,cm,isrc,zp,ma,csplit2,csplit9,csplit28]
         ·linarith only[ii,en,hv,we,tv,floor,fixed67,xf,bad,cm,zp,ma,csplit2,csplit25]
        ·linarith only[nv,en,hv,w2,w5,au,floor,fixed67,lf,xf,bad,cm,isrc,zp,ma]
        ·linarith only[nv,en,we,w2,w5,pn,au,floor,fixed67,lf,xf,bad,cm,zp,ma]
       ·linarith only[nv,hv,au,csplit2]
  ·rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
   ·rcases lt_or_ge ((g/256)) (4) with csplit0|csplit0
    ·rcases dbl with dbl|dbl|dbl|dbl|dbl
     ·linarith only[dbl,ma]
     ·rcases trp with trp|trp|trp|trp|trp
      ·linarith only[dbl,trp]
      ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,cm,trp,zp,ma]
      ·linarith only[un,ut,nb,so,an,we,pn,au,floor,lf,xf,bad,cm,isrc,dbl,trp,zp,ma]
      ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
      ·rcases fixed with fixed|fixed
       ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[ut,nv,hiv,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
        ·linarith only[ii,en,we,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
     ·linarith only[un,ut,nb,so,an,we,pn,au,floor,lf,xf,bad,cm,isrc,dbl,zp,ma]
     ·linarith only[un,ut,nb,so,ii,an,we,pn,au,xf,bad,cm,isrc,dbl,zp,ma]
     ·rcases lt_or_ge ((c/512)) (1) with csplit3|csplit3
      ·linarith only[cm,cdiv,ma,csplit3]
      ·rcases fixed with fixed|fixed
       ·rcases lt_or_ge ((g/256)) (3) with csplit1|csplit1
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases lt_or_ge (p) (374) with csplit32|csplit32
          ·linarith only[ut,nv,hiv,eu,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit3,csplit32]
          ·rcases lt_or_ge (i) (1) with csplit9|csplit9
           ·linarith only[ut,nv,we,w2,w5,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit3,csplit9]
           ·linarith only[ut,nv,eu,we,w2,au,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit3,csplit32,csplit9]
         ·rcases lt_or_ge (e) (1) with csplit7|csplit7
          ·linarith only[ii,lit2,isrc,csplit7]
          ·rcases lt_or_ge (i) (1) with csplit9|csplit9
           ·linarith only[ut,we,w2,w5,au,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit9,csplit7,csplit3]
           ·linarith only[hiv,eu,lit2,csplit9]
         ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit1]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,cm,trp,zp,ma]
         ·linarith only[un,ut,nb,so,ii,an,we,pn,au,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
         ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
       ·rcases fixed67 with fixed67|fixed67
        ·rcases lt_or_ge ((g/256)) (3) with csplit1|csplit1
         ·linarith only[ut,nv,hiv,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit1]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,cm,trp,zp,ma]
          ·linarith only[ut,nb,so,ii,an,en,we,pn,au,fixed,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit1]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
          ·linarith only[ut,nv,hiv,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
        ·rcases lt_or_ge ((g/256)) (3) with csplit1|csplit1
         ·rcases lt_or_ge (u) (1) with csplit2|csplit2
          ·linarith only[nv,en,we,w2,w5,fixed67,lit0,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit1,csplit2,csplit3]
          ·linarith only[ii,we,w5,au,uv,fixed67,lit0,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit1,csplit2,csplit3]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit1]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,cm,trp,zp,ma]
          ·linarith only[ut,nb,so,ii,an,en,we,pn,au,fixed,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit1]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
          ·rcases hv with hv|hv
           ·linarith only[en,hv,we,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
           ·linarith only[nv,en,hv,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
    ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,gdiv,cm,zp,ma,csplit0]
   ·linarith only[ut,nb,so,nv,an,en,cz,wh,we,pn,au,bad,gh,zp,ma]
   ·linarith only[ut,nb,so,nv,an,en,cz,wh,we,pn,au,lf,bad,gh,zp,ma]
   ·linarith only[un,ut,nb,so,ii,an,cz,we,pn,au,xf,bad,gh,isrc,zp,ma]
   ·rcases lt_or_ge (((r-e)/2)) (116) with csplit35|csplit35
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (u) (1) with csplit2|csplit2
      ·rcases lt_or_ge (i) (1) with csplit9|csplit9
       ·rcases lt_or_ge (e) (1) with csplit7|csplit7
        ·linarith only[nb,so,nv,an,stepR,we,gh,ma,csplit35,csplit9,csplit7]
        ·rcases lt_or_ge (k) (142) with csplit36|csplit36
         ·rcases lt_or_ge (w) (282) with csplit13|csplit13
          ·linarith only[an,we,gh,ma,csplit36,csplit13]
          ·rcases fixed with fixed|fixed
           ·linarith only[ut,nb,so,nv,pn,fixed,lf,xf,bad,cm,zp,ma,csplit9,csplit7,csplit13]
           ·linarith only[nb,so,nv,we,pn,fixed,lf,xf,bad,cm,zp,ma,csplit9,csplit7,csplit13,csplit2]
         ·linarith only[un,ut,ii,cz,hv,we,pn,au,lf,xf,bad,gh,zp,ma,csplit7,csplit36]
       ·rcases lt_or_ge (((r-e)/2)) (115) with csplit38|csplit38
        ·rcases lt_or_ge (k) (140) with csplit15|csplit15
         ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit15]
         ·linarith only[an,eu,stepR,we,gh,ma,csplit15,csplit38]
        ·linarith only[ut,nb,so,stepR,hv,pn,lf,xf,bad,cm,isrc,zp,ma,csplit9,csplit2,csplit38]
      ·linarith only[ut,nb,so,nv,eu,cz,stepR,we,pn,au,lf,xf,bad,gh,zp,ma,csplit35,csplit2]
     ·linarith only[eu,stepR,hv,we,gh,ma,csplit35]
    ·linarith only[ut,nb,so,ii,stepR,we,pn,au,uv,lf,xf,bad,cm,isrc,zp,ma,csplit35]
   ·linarith only[un,ut,nb,so,an,cz,we,pn,au,floor,bad,gh,isrc,zp,ma]
   ·rcases lt_or_ge (k) (169) with csplit39|csplit39
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (k) (168) with csplit40|csplit40
      ·rcases lt_or_ge (w) (333) with csplit16|csplit16
       ·linarith only[an,we,gh,ma,csplit40,csplit16]
       ·rcases lt_or_ge (k) (167) with csplit17|csplit17
        ·rcases lt_or_ge (i) (1) with csplit9|csplit9
         ·linarith only[nb,so,nv,csplit16,csplit9,csplit17]
         ·rcases lt_or_ge (k) (166) with csplit18|csplit18
          ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit18]
          ·linarith only[ut,an,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit9,csplit18]
        ·rcases fixed with fixed|fixed
         ·linarith only[ut,ii,en,hv,pn,fixed,lf,bad,cm,zp,ma,csplit16,csplit17]
         ·rcases lt_or_ge (u) (1) with csplit2|csplit2
          ·rcases lt_or_ge ((T/4)) (1) with csplit12|csplit12
           ·linarith only[ii,en,hv,we,tu,fixed,lf,bad,cm,zp,ma,csplit16,csplit2,csplit12,csplit17]
           ·linarith only[ii,en,hv,pn,tu,lf,bad,cm,zp,ma,csplit16,csplit2,csplit12,csplit17]
          ·linarith only[ut,nb,so,ii,nv,en,cz,we,pn,au,lf,bad,gh,zp,ma,csplit2]
      ·linarith only[un,ut,ii,en,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit40]
     ·linarith only[hv,we,gh,ma,csplit39]
    ·linarith only[un,ut,ii,hiv,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit39]
   ·rcases fixed with fixed|fixed
    ·rcases lt_or_ge (w) (342) with csplit23|csplit23
     ·rcases lt_or_ge (e) (1) with csplit7|csplit7
      ·linarith only[un,ut,ii,cz,we,au,lit0,xf,bad,gh,isrc,zp,ma,csplit7,csplit23]
      ·linarith only[un,ut,ii,cz,we,w2,au,lit0,xf,bad,gh,zp,ma,csplit7,csplit23]
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (i) (1) with csplit9|csplit9
       ·rcases lt_or_ge (e) (1) with csplit7|csplit7
        ·linarith only[ut,ii,we,fixed,lit0,lit2,xf,bad,cm,isrc,zp,ma,csplit7,csplit23]
        ·rcases hv with hv|hv
         ·linarith only[ut,hv,we,w5,fixed,lit0,xf,bad,cm,zp,ma,csplit9,csplit7,csplit23]
         ·linarith only[hv,we,w5,ma,csplit9,csplit7,csplit23]
       ·rcases lt_or_ge (p) (799) with csplit41|csplit41
        ·linarith only[ut,nv,hiv,eu,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit41]
        ·linarith only[ut,hiv,eu,we,fixed,lit2,xf,bad,cm,zp,ma,csplit9,csplit23,csplit41]
      ·rcases lt_or_ge (i) (1) with csplit9|csplit9
       ·rcases lt_or_ge (e) (1) with csplit7|csplit7
        ·linarith only[ii,lit2,isrc,csplit7]
        ·rcases hv with hv|hv
         ·linarith only[ut,hv,we,w5,fixed,lit0,xf,bad,cm,zp,ma,csplit9,csplit7,csplit23]
         ·linarith only[hv,we,w5,ma,csplit9,csplit7,csplit23]
       ·linarith only[hiv,eu,lit2,csplit9]
      ·linarith only[ut,nv,en,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
    ·linarith only[hiv,we,w2,w5,au,uv,fixed,lit0,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,hiv,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,hiv,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]
  ·rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lit10 with lit10|lit10|lit10|lit10
      ·linarith only[fixed,lit10]
      ·rcases lt_or_ge ((g/256)) (4) with csplit0|csplit0
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[dbl,ma]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[dbl,trp]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,cm,trp,zp,ma]
         ·linarith only[un,ut,nb,so,an,we,pn,au,floor,lit0,lf,xf,bad,cm,dbl,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
         ·linarith only[ut,hiv,eu,we,w2,w5,fixed,lit0,lit10,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
        ·linarith only[un,ut,nb,so,an,we,pn,au,floor,lit0,lf,xf,bad,cm,dbl,zp,ma]
        ·linarith only[ut,nb,so,ii,an,en,hv,we,pn,au,xf,bad,cm,dbl,zp,ma]
        ·rcases lt_or_ge ((g/256)) (3) with csplit1|csplit1
         ·rcases lt_or_ge ((c/512)) (1) with csplit3|csplit3
          ·linarith only[cm,cdiv,ma,csplit3]
          ·rcases lt_or_ge (i) (1) with csplit9|csplit9
           ·rcases lt_or_ge (w) (683) with csplit42|csplit42
            ·linarith only[un,ut,ii,eu,hv,we,au,lit0,lf,xf,bad,cdiv,dbl,zp,ma,csplit3,csplit42]
            ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit9,csplit3,csplit42]
           ·rcases lit2 with lit2|lit2|lit2|lit2
            ·linarith only[fixed,lit2]
            ·rcases lt_or_ge (p) (374) with csplit32|csplit32
             ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit9,csplit3,csplit32]
             ·linarith only[ut,nv,eu,we,w2,au,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit9,csplit3,csplit32]
            ·linarith only[eu,hv,lit2,csplit9]
            ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit1]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,cm,trp,zp,ma]
          ·linarith only[un,ut,nb,so,ii,an,en,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit1]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
          ·linarith only[ut,hiv,eu,we,w2,w5,fixed,lit0,lit10,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
       ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,gdiv,cm,zp,ma,csplit0]
      ·rcases lt_or_ge ((g/256)) (4) with csplit0|csplit0
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[dbl,ma]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[dbl,trp]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,cm,trp,zp,ma]
         ·linarith only[un,ut,nb,so,an,we,pn,au,floor,lit0,lf,xf,bad,cm,dbl,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
         ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit10,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
        ·linarith only[un,ut,nb,so,an,we,pn,au,floor,lit0,lf,xf,bad,cm,dbl,zp,ma]
        ·linarith only[ut,nb,so,ii,an,en,hv,we,pn,au,xf,bad,cm,dbl,zp,ma]
        ·rcases lt_or_ge ((g/256)) (3) with csplit1|csplit1
         ·rcases lt_or_ge ((c/512)) (1) with csplit3|csplit3
          ·linarith only[cm,cdiv,ma,csplit3]
          ·rcases lt_or_ge (i) (1) with csplit9|csplit9
           ·rcases lit2 with lit2|lit2|lit2|lit2
            ·linarith only[fixed,lit2]
            ·rcases lt_or_ge (e) (1) with csplit7|csplit7
             ·linarith only[ut,ii,we,w2,au,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit7,csplit3]
             ·linarith only[ut,we,w2,w5,au,fixed,lit10,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit9,csplit7,csplit3]
            ·rcases lt_or_ge (e) (1) with csplit7|csplit7
             ·linarith only[ii,hv,lit2,csplit7]
             ·linarith only[ut,we,w2,w5,au,fixed,lit10,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit9,csplit7,csplit3]
            ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
           ·rcases lit2 with lit2|lit2|lit2|lit2
            ·linarith only[fixed,lit2]
            ·linarith only[ut,nv,eu,we,w2,au,lit10,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit9,csplit3]
            ·linarith only[eu,hv,lit2,csplit9]
            ·linarith only[ut,nv,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit1,csplit9,csplit3]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit1]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,cm,trp,zp,ma]
          ·linarith only[un,ut,nb,so,ii,an,en,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit1]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
          ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit10,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
       ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,gdiv,cm,zp,ma,csplit0]
      ·rcases lt_or_ge ((g/256)) (4) with csplit0|csplit0
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[dbl,ma]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[dbl,trp]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,cm,trp,zp,ma]
         ·linarith only[un,ut,nb,so,an,we,pn,au,floor,lit10,lf,xf,bad,cm,dbl,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
         ·linarith only[ut,hiv,eu,hv,we,w2,w5,fixed,lit10,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
        ·linarith only[un,ut,nb,so,an,we,pn,au,floor,lit10,lf,xf,bad,cm,dbl,zp,ma]
        ·linarith only[ut,nb,so,ii,an,en,hv,we,pn,au,xf,bad,cm,dbl,zp,ma]
        ·rcases lt_or_ge ((g/256)) (3) with csplit1|csplit1
         ·rcases lt_or_ge ((c/512)) (1) with csplit3|csplit3
          ·linarith only[cm,cdiv,ma,csplit3]
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases lt_or_ge (i) (1) with csplit9|csplit9
            ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit10,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit9,csplit3]
            ·linarith only[ut,nv,eu,we,w2,fixed,lit10,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit9,csplit3]
           ·rcases lt_or_ge (i) (1) with csplit9|csplit9
            ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit10,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit9,csplit3]
            ·linarith only[eu,hv,lit2,csplit9]
           ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit1]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,cm,trp,zp,ma]
          ·linarith only[ut,nb,so,ii,an,en,hv,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit1]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
          ·linarith only[ut,hiv,eu,hv,we,w2,w5,fixed,lit10,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
       ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,gdiv,cm,zp,ma,csplit0]
     ·rcases lt_or_ge ((g/256)) (4) with csplit0|csplit0
      ·rcases dbl with dbl|dbl|dbl|dbl|dbl
       ·linarith only[dbl,ma]
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[dbl,trp]
        ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,cm,trp,zp,ma]
        ·linarith only[ut,nb,so,ii,an,en,we,pn,au,fixed,lf,xf,bad,cm,dbl,trp,zp,ma]
        ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
        ·rcases lt_or_ge (i) (1) with csplit9|csplit9
         ·linarith only[hv,we,w2,w5,au,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit9,csplit0]
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[ut,nv,hiv,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
          ·linarith only[hv,we,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit9,csplit0]
       ·linarith only[ut,nb,so,ii,an,en,we,pn,au,fixed,lf,xf,bad,cm,dbl,zp,ma]
       ·linarith only[ut,nb,so,ii,an,en,we,pn,au,fixed,xf,bad,cm,dbl,zp,ma]
       ·rcases lt_or_ge ((c/512)) (1) with csplit3|csplit3
        ·linarith only[cm,cdiv,ma,csplit3]
        ·rcases lt_or_ge (i) (1) with csplit9|csplit9
         ·rcases lt_or_ge ((g/256)) (3) with csplit1|csplit1
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[ut,nv,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit9,csplit1]
           ·rcases lt_or_ge (u) (1) with csplit2|csplit2
            ·linarith only[nv,en,we,w2,w5,fixed67,lit0,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit1,csplit2,csplit3]
            ·linarith only[ii,hv,we,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit1,csplit2,csplit3]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit1]
           ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,cm,trp,zp,ma]
           ·linarith only[ut,nb,so,ii,an,en,we,pn,au,fixed,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit1]
           ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
           ·linarith only[hv,we,w2,w5,au,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit9,csplit0]
         ·rcases fixed67 with fixed67|fixed67
          ·rcases lt_or_ge ((g/256)) (3) with csplit1|csplit1
           ·linarith only[ut,nv,hiv,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit1]
            ·linarith only[ut,nb,so,nv,an,en,we,w2,pn,au,lf,xf,bad,cm,trp,zp,ma,csplit9]
            ·linarith only[un,ut,nb,so,an,we,pn,au,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit9,csplit1]
            ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
            ·linarith only[ut,nv,hiv,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
          ·rcases lt_or_ge ((g/256)) (3) with csplit1|csplit1
           ·linarith only[hv,we,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit9,csplit1,csplit3]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit1]
            ·linarith only[ut,nb,so,nv,an,en,we,w2,pn,au,lf,xf,bad,cm,trp,zp,ma,csplit9]
            ·linarith only[ut,nb,so,an,hv,we,pn,au,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit9,csplit1]
            ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
            ·linarith only[hv,we,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit9,csplit0]
      ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,gdiv,cm,zp,ma,csplit0]
    ·rcases lt_or_ge ((g/256)) (4) with csplit0|csplit0
     ·rcases dbl with dbl|dbl|dbl|dbl|dbl
      ·linarith only[dbl,ma]
      ·rcases trp with trp|trp|trp|trp|trp
       ·linarith only[dbl,trp]
       ·linarith only[ut,nb,so,ii,hv,we,w2,pn,au,lit0,lf,xf,bad,cm,trp,zp,ma]
       ·linarith only[un,ut,nb,so,an,we,pn,au,floor,lit0,lf,xf,bad,cm,dbl,trp,zp,ma]
       ·linarith only[ut,nb,so,ii,an,en,hv,we,w2,pn,au,bad,cm,trp,zp,ma]
       ·linarith only[ut,hiv,eu,hv,we,w2,w5,au,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
      ·linarith only[un,ut,nb,so,an,we,pn,au,floor,lit0,lf,xf,bad,cm,dbl,zp,ma]
      ·linarith only[un,ut,nb,so,ii,hv,we,pn,au,xf,bad,cm,isrc,dbl,zp,ma]
      ·rcases lt_or_ge ((c/512)) (1) with csplit3|csplit3
       ·linarith only[cm,cdiv,ma,csplit3]
       ·rcases lt_or_ge (v) (1) with csplit33|csplit33
        ·rcases lt_or_ge ((g/256)) (3) with csplit1|csplit1
         ·rcases fixed with fixed|fixed
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases lt_or_ge (i) (1) with csplit9|csplit9
            ·rcases lt_or_ge (e) (1) with csplit7|csplit7
             ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit33,csplit1,csplit7,csplit3]
             ·linarith only[ut,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit33,csplit1,csplit9,csplit7,csplit3]
            ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit33,csplit1,csplit9,csplit3]
           ·rcases lt_or_ge (i) (1) with csplit9|csplit9
            ·rcases lt_or_ge (e) (1) with csplit7|csplit7
             ·linarith only[ii,lit2,csplit33,csplit7]
             ·linarith only[ut,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit33,csplit1,csplit9,csplit7,csplit3]
            ·linarith only[eu,lit2,csplit33,csplit9]
           ·linarith only[ut,nv,en,hv,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[ut,nv,hiv,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
           ·rcases lt_or_ge (u) (1) with csplit2|csplit2
            ·linarith only[nv,en,hv,w2,w5,fixed67,lit0,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit1,csplit2,csplit3]
            ·linarith only[nv,hv,au,csplit2]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit1]
          ·linarith only[ut,ii,hv,we,w2,pn,au,lit0,lf,xf,bad,cm,trp,zp,ma,csplit33]
          ·rcases fixed with fixed|fixed
           ·linarith only[ut,ii,hv,we,pn,fixed,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit33,csplit1]
           ·rcases fixed67 with fixed67|fixed67
            ·linarith only[ut,ii,en,hv,we,fixed,fixed67,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit33,csplit1]
            ·linarith only[ii,hv,we,pn,au,fixed67,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit33,csplit1]
          ·linarith only[ut,nb,so,ii,an,en,hv,we,w2,pn,au,bad,cm,trp,zp,ma]
          ·rcases fixed with fixed|fixed
           ·linarith only[ut,hiv,eu,hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
           ·rcases fixed67 with fixed67|fixed67
            ·linarith only[ut,nv,hiv,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
            ·linarith only[nv,en,hv,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
        ·rcases lt_or_ge ((g/256)) (3) with csplit1|csplit1
         ·linarith only[ut,ii,eu,hv,we,w2,au,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit33,csplit1,csplit3]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit1]
          ·linarith only[un,ut,nb,so,ii,hv,we,w2,pn,au,lit0,lf,xf,bad,cm,trp,zp,ma]
          ·linarith only[un,ut,nb,so,ii,hv,we,pn,au,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
          ·linarith only[ut,nb,so,ii,an,en,hv,we,w2,pn,au,bad,cm,trp,zp,ma]
          ·linarith only[ut,ii,eu,hv,we,w2,au,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit33,csplit0]
     ·linarith only[ut,nb,so,ii,hv,we,w2,pn,au,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit0]
   ·linarith only[ut,nb,so,nv,an,en,cz,wh,we,pn,au,bad,gh,zp,ma]
   ·linarith only[ut,nb,so,nv,an,en,cz,wh,we,pn,au,lf,bad,gh,zp,ma]
   ·linarith only[un,ut,nb,so,ii,an,cz,we,pn,au,lit0,xf,bad,gh,zp,ma]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (k) (142) with csplit36|csplit36
      ·rcases lt_or_ge (w) (282) with csplit13|csplit13
       ·linarith only[an,we,gh,ma,csplit36,csplit13]
       ·rcases lt_or_ge (((r-e)/2)) (116) with csplit35|csplit35
        ·rcases lt_or_ge (e) (1) with csplit7|csplit7
         ·linarith only[nb,so,nv,stepR,isrc,ma,csplit13,csplit35,csplit7]
         ·rcases lt_or_ge (i) (1) with csplit9|csplit9
          ·linarith only[ut,nb,so,nv,pn,fixed,lf,xf,bad,cm,zp,ma,csplit13,csplit7,csplit9]
          ·rcases lt_or_ge (((r-e)/2)) (115) with csplit38|csplit38
           ·linarith only[nb,so,nv,hiv,an,eu,stepR,we,gh,ma,csplit38]
           ·linarith only[ut,nb,so,stepR,hv,pn,fixed,lf,xf,bad,cm,zp,ma,csplit7,csplit9,csplit38]
        ·linarith only[ut,nb,so,en,stepR,pn,fixed,lf,xf,bad,cm,isrc,zp,ma,csplit36,csplit35]
      ·linarith only[ut,ii,an,cz,hv,we,pn,au,lit0,lf,xf,bad,gh,zp,ma,csplit36]
     ·rcases lt_or_ge (u) (1) with csplit2|csplit2
      ·rcases lt_or_ge (i) (1) with csplit9|csplit9
       ·rcases lt_or_ge ((T/4)) (1) with csplit12|csplit12
        ·rcases lt_or_ge (w) (282) with csplit13|csplit13
         ·linarith only[un,ii,an,en,cz,we,au,tu,fixed,lf,xf,bad,gh,zp,ma,csplit12,csplit13]
         ·linarith only[nb,so,nv,en,we,tu,fixed,lf,xf,bad,cm,zp,ma,csplit9,csplit12,csplit13,csplit2]
        ·rcases lt_or_ge (w) (282) with csplit13|csplit13
         ·linarith only[un,ii,cz,hv,we,pn,au,tu,lit0,lf,xf,bad,gh,zp,ma,csplit12,csplit13]
         ·linarith only[nb,so,nv,en,pn,tu,lf,xf,bad,cm,zp,ma,csplit9,csplit12,csplit13,csplit2]
       ·rcases lt_or_ge (((r-e)/2)) (115) with csplit38|csplit38
        ·linarith only[nb,so,nv,hiv,an,eu,stepR,we,gh,ma,csplit38]
        ·linarith only[ut,nb,so,stepR,hv,we,pn,au,lf,xf,bad,cm,isrc,zp,ma,csplit9,csplit38]
      ·linarith only[ut,nb,so,ii,nv,en,cz,we,pn,au,lf,xf,bad,gh,zp,ma,csplit2]
    ·rcases lt_or_ge (k) (144) with csplit34|csplit34
     ·rcases fixed with fixed|fixed
      ·rcases lt_or_ge (v) (1) with csplit33|csplit33
       ·linarith only[ut,ii,cz,hv,we,pn,au,lit0,lf,xf,bad,gh,zp,ma,csplit33]
       ·rcases lt_or_ge (((r-e)/2)) (116) with csplit35|csplit35
        ·linarith only[eu,stepR,hv,we,gh,ma,csplit35]
        ·linarith only[ut,ii,stepR,hv,we,pn,au,lf,xf,bad,cm,isrc,zp,ma,csplit35]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[nb,so,ii,cz,hv,we,au,fixed,fixed67,lf,xf,bad,gh,isrc,zp,ma]
       ·linarith only[nb,so,ii,cz,hv,we,pn,au,fixed67,lf,xf,bad,gh,isrc,zp,ma]
     ·linarith only[ut,ii,hiv,eu,we,au,uv,lit0,lf,xf,bad,cm,zp,ma,csplit34]
   ·linarith only[un,ut,nb,so,an,cz,we,pn,au,floor,lit0,bad,gh,zp,ma]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (w) (333) with csplit16|csplit16
      ·linarith only[ut,ii,an,cz,hv,we,pn,au,lit0,lf,bad,gh,zp,ma,csplit16]
      ·rcases lt_or_ge (k) (167) with csplit17|csplit17
       ·rcases lt_or_ge (i) (1) with csplit9|csplit9
        ·linarith only[nb,so,nv,csplit16,csplit17,csplit9]
        ·rcases lt_or_ge (k) (166) with csplit18|csplit18
         ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit18]
         ·linarith only[un,ut,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit9,csplit18]
       ·linarith only[ut,ii,en,hv,pn,fixed,lf,bad,cm,zp,ma,csplit16,csplit17]
     ·rcases lt_or_ge (i) (1) with csplit9|csplit9
      ·rcases lt_or_ge (k) (167) with csplit17|csplit17
       ·linarith only[nb,so,nv,an,we,gh,ma,csplit9,csplit17]
       ·rcases lt_or_ge (u) (1) with csplit2|csplit2
        ·rcases lt_or_ge ((T/4)) (1) with csplit12|csplit12
         ·linarith only[ii,en,hv,we,au,tu,fixed,lf,bad,cm,zp,ma,csplit12,csplit17,csplit2]
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[un,tu,fixed67,csplit12]
          ·rcases lt_or_ge (w) (333) with csplit16|csplit16
           ·linarith only[ii,an,cz,hv,we,pn,au,fixed67,lit0,lf,bad,gh,zp,ma,csplit16]
           ·linarith only[ii,en,hv,pn,tu,lf,bad,cm,zp,ma,csplit12,csplit16,csplit2,csplit17]
        ·linarith only[ut,nb,so,ii,en,cz,we,pn,au,lf,bad,gh,zp,ma,csplit17,csplit2]
      ·rcases lt_or_ge (k) (166) with csplit18|csplit18
       ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit18]
       ·linarith only[un,ut,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit9,csplit18]
    ·rcases lt_or_ge (k) (169) with csplit39|csplit39
     ·linarith only[hv,we,gh,ma,csplit39]
     ·linarith only[ut,ii,hiv,eu,we,au,uv,lit0,lf,bad,cm,zp,ma,csplit39]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lit10 with lit10|lit10|lit10|lit10
      ·linarith only[fixed,lit10]
      ·rcases lt_or_ge (k) (214) with csplit25|csplit25
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·rcases lt_or_ge (i) (1) with csplit9|csplit9
         ·rcases lt_or_ge (e) (1) with csplit7|csplit7
          ·linarith only[ut,ii,we,w2,au,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit7]
          ·linarith only[nv,w2,w5,ma,csplit9,csplit7,csplit25]
         ·rcases lt_or_ge (p) (799) with csplit41|csplit41
          ·linarith only[hiv,eu,hv,we,lit0,lit10,lit2,ma,csplit41]
          ·rcases lt_or_ge (w) (342) with csplit23|csplit23
           ·linarith only[un,ut,eu,cz,hv,we,au,lit0,xf,bad,gh,zp,ma,csplit9,csplit23]
           ·linarith only[ut,eu,hv,we,fixed,lit2,xf,bad,cm,zp,ma,csplit9,csplit41,csplit23]
        ·rcases lt_or_ge (i) (1) with csplit9|csplit9
         ·linarith only[nv,w2,w5,lit2,ma,csplit9,csplit25]
         ·linarith only[eu,hv,lit2,csplit9]
        ·linarith only[ut,nv,en,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
       ·linarith only[ut,ii,eu,hv,we,au,fixed,lit0,xf,bad,cm,zp,ma,csplit25]
      ·rcases lt_or_ge (i) (1) with csplit9|csplit9
       ·rcases lt_or_ge (e) (1) with csplit7|csplit7
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·linarith only[ut,ii,we,w2,au,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit7]
         ·linarith only[ii,hv,lit2,csplit7]
         ·linarith only[ut,nv,en,we,w2,w5,au,lit2,xf,bad,cm,zp,ma,csplit9]
        ·rcases lt_or_ge (k) (214) with csplit25|csplit25
         ·linarith only[nv,w2,w5,ma,csplit9,csplit7,csplit25]
         ·linarith only[ut,ii,hv,we,au,fixed,lit10,xf,bad,cm,zp,ma,csplit7,csplit25]
       ·rcases lt_or_ge (w) (342) with csplit23|csplit23
        ·linarith only[un,ut,cz,hv,we,au,lit0,lit10,xf,bad,gh,zp,ma,csplit9,csplit23]
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,cm,zp,ma,csplit9,csplit23]
         ·linarith only[eu,hv,lit2,csplit9]
         ·linarith only[ut,nv,en,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
      ·rcases lt_or_ge (w) (342) with csplit23|csplit23
       ·linarith only[un,ut,ii,eu,cz,hv,we,au,lit10,xf,bad,gh,zp,ma,csplit23]
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·rcases lt_or_ge (i) (1) with csplit9|csplit9
         ·rcases lt_or_ge (e) (1) with csplit7|csplit7
          ·linarith only[ut,ii,we,w2,au,fixed,lit10,lit2,xf,bad,cm,zp,ma,csplit7]
          ·rcases lt_or_ge (k) (214) with csplit25|csplit25
           ·linarith only[w5,ma,csplit9,csplit7,csplit23,csplit25]
           ·linarith only[ut,ii,eu,hv,we,fixed,lit10,xf,bad,cm,zp,ma,csplit23,csplit25]
         ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,cm,zp,ma,csplit9,csplit23]
        ·rcases lt_or_ge (i) (1) with csplit9|csplit9
         ·rcases lt_or_ge (k) (214) with csplit25|csplit25
          ·linarith only[nv,w2,w5,lit2,ma,csplit9,csplit25]
          ·linarith only[ut,ii,eu,hv,we,au,fixed,lit10,xf,bad,cm,zp,ma,csplit25]
         ·linarith only[eu,hv,lit2,csplit9]
        ·linarith only[ut,nv,en,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
     ·linarith only[hiv,hv,we,w2,w5,au,fixed,lit0,xf,bad,cm,isrc,zp,ma]
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (k) (214) with csplit25|csplit25
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit9|csplit9
        ·rcases lt_or_ge (e) (1) with csplit7|csplit7
         ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,xf,bad,cm,isrc,zp,ma,csplit7]
         ·linarith only[hv,we,w5,ma,csplit9,csplit7,csplit25]
        ·rcases lt_or_ge (p) (799) with csplit41|csplit41
         ·linarith only[hiv,eu,hv,we,lit0,lit2,ma,csplit9,csplit41]
         ·linarith only[ut,hiv,eu,hv,we,fixed,lit2,xf,bad,cm,zp,ma,csplit9,csplit41]
       ·rcases lt_or_ge (i) (1) with csplit9|csplit9
        ·linarith only[hv,we,w2,w5,lit2,ma,csplit9,csplit25]
        ·linarith only[hiv,eu,lit2,csplit9]
       ·linarith only[ut,nv,en,hv,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
      ·rcases lt_or_ge (v) (1) with csplit33|csplit33
       ·linarith only[ut,ii,eu,hv,we,fixed,lit0,xf,bad,cm,zp,ma,csplit33,csplit25]
       ·linarith only[ut,ii,eu,hv,we,w2,fixed,lit0,xf,bad,cm,zp,ma,csplit33]
     ·linarith only[hiv,eu,hv,we,w2,w5,au,fixed,lit0,xf,bad,cm,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases lit10 with lit10|lit10|lit10|lit10
     ·linarith only[fixed,lit10]
     ·linarith only[ut,hiv,eu,we,w2,w5,au,lit0,lit10,lf,xf,bad,cm,zp,ma]
     ·linarith only[ut,hiv,we,w2,w5,au,fixed,lit10,lf,xf,bad,cm,isrc,zp,ma]
     ·linarith only[ut,hiv,eu,we,w2,w5,au,uv,lit10,lf,xf,bad,cm,zp,ma]
    ·linarith only[hiv,we,w2,w5,au,uv,fixed,lit0,lf,xf,bad,cm,isrc,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases lit10 with lit10|lit10|lit10|lit10
     ·linarith only[fixed,lit10]
     ·linarith only[ut,hiv,eu,we,w2,w5,au,lit0,lit10,lf,xf,bad,cm,zp,ma]
     ·linarith only[ut,hiv,we,w2,w5,au,uv,lit10,lf,xf,bad,cm,isrc,zp,ma]
     ·linarith only[ut,hiv,eu,we,w2,w5,au,uv,lit10,lf,xf,bad,cm,zp,ma]
    ·linarith only[hiv,we,w2,w5,au,uv,fixed,lit0,lf,xf,bad,cm,isrc,zp,ma]
set_option maxHeartbeats 85000000 in
theorem payG256e472 : TriEligible72 .e .psi 256 ⟨1000041000,1000041000,-2999959500,350858374,1500000720,-1850855814,-277771639,0,69375667,2701735989,52520971,77371137,-839801657,10,82444962,0,1738770⟩ 64235678 27239875:=by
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
  have hpos:(0:ℤ)<256:=by omega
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
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have large:8*k-4*w-34-31*i≤0∨5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u):=by clear * - f2;omega
  have zpay:1≤T∨8*k-4*w-34-31*i+a+e≤ -1∨5*(8*k-4*w+a+e)-40*r+10*a-2≤3*(p+34+31*i):=by clear * - pl z0;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000041000)*(i-b)+(1000041000)*b+(-2999959500)*v+(350858374)*k+(1500000720)*(r-u)+(-1850855814)*e+(-277771639)*(w-u)+(69375667)*c+(52520971)*p+(77371137)*T+(10)*z+(82444962)*L+(1738770)*yT+27239875*yV+64235678*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,nb,so,ii,hs,cz,gap,pn,bad,zp,ezr,erz,zeroC]
   ·linarith only[un,ut,ii,nv,cz,gap,pn,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fixed,zpay]
    ·linarith only[ut,nv,en,cz,tight,pn,fixed,lf,bad,zpay,zp,ez,erz,zeroC]
    ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
     ·linarith only[fixed,zero67plus]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,ii,hiv,lim,cz,uv,lf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,hiv,rn,lim,cz,lf,bad,zpay,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,ut,hiv,en,lim,cz,lf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
      ·linarith only[un,ut,hiv,lim,cz,lf,bad,zpay,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·linarith only[un,ut,ii,hiv,lim,cz,lf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[un,ut,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,ut,hiv,en,lim,cz,lf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,bad,zero67plus,zp,ezr,erz,zeroC]
     ·linarith only[ut,rn,en,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,hiv,en,cz,hz,fixed,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,ut,hiv,en,lim,cz,lf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,hiv,rn,cz,hz,lf,bad,zero67plus,zero67,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,hiv,rn,lim,cz,hz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
     ·linarith only[ut,hiv,rn,lim,cz,hz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ez,ezr,erz,zeroC]
    ·rcases lt_or_ge ((T/4)) (131) with csplit0|csplit0
     ·linarith only[nv,hiv,rn,cz,hz,tight,tu,fixed67,lf,bad,zp,ezr,erz,zeroC,csplit0]
     ·linarith only[rn,en,cz,hz,tight,tu,floor,lf,bad,zp,ez,ezr,erz,zeroC,csplit0]
  ·rcases fixed with fixed|fixed
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fixed,zpay]
    ·linarith only[ut,nv,en,cz,tight,pn,fixed,lf,bad,zpay,zp,ez,erz,zeroC]
    ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
     ·linarith only[fixed,zero67]
     ·linarith only[ut,nv,rn,en,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
     ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,hiv,rn,lim,cz,lf,bad,zero67,zp,ez,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,cz,hz,tight,lf,bad,zero67,zp,ez,ezr,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ez,ezr,erz,zeroC]
    ·linarith only[nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
  ·linarith only[nv,rn,en,cz,tight,floor,lf,bad,rb,zp,ez,ezr,erz,zeroC]
  ·linarith only[ut,nb,so,ii,cz,pn,uk,uv,lf,bad,zp,ez,kwz,zeroC]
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
  have hpos:(0:ℤ)<256:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  simp only[jetSpec72,skipSpec] at wv
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fyU:-6*256≤yW∨ -6*256+4*(k-r+w)≤yW:=by clear * - wu;omega
  have fyV:-4*256≤yV:=by clear * - wv;omega
  have f0x:2*256≤g∨4*(k-r+w)≤256-1∨256+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000041000)*(i-b)+(1000041000)*b+(-2999959500)*v+(350858374)*k+(1500000720)*(r-u)+(-1850855814)*e+(-277771639)*(w-u)+(69375667)*c+(2701735989)*e+(52520971)*p+(77371137)*T+(-839801657)*g+(10)*z+(82444962)*L+(1738770)*yT+27239875*yV+64235678*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,cz,we,isrc,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,ii,hiv,cz,we,isrc,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uk,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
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
    ·linarith only[un,ii,hiv,cz,we,isrc,au,floor,lf,bad,rb,gh,ff,zp,fy,fyU,fyV]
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
  have hpos:(0:ℤ)<256:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have cdiv:c=512*(c/512)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000041000)*(i-b)+(1000041000)*b+(-2999959500)*v+(350858374)*k+(1500000720)*(r-u)+(-1850855814)*e+(-277771639)*(w-u)+(69375667)*c+(2701735989)*e+(52520971)*p+(77371137)*T+(-839801657)*g+(10)*z+(82444962)*L+(1738770)*yT+27239875*yV+64235678*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,nw,nl,zp,nm,ml,my,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,ml,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,ml,mz]
   ·rcases my with my|my
    ·linarith only[nb,so,rn,en,isrc,pn,au,uv,floor,bad,rb,cm,nw,zp,nm,ml,my,mz]
    ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,ml,my,mz]
  ·rcases mg with mg|mg
   ·rcases my with my|my
    ·rcases mz with mz|mz|mz|mz|mz
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mz]
     ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,mz]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (w) (86) with csplit0|csplit0
       ·rcases fixed with fixed|fixed
        ·linarith only[ut,nb,so,cz,hv,isrc,pn,fixed,bad,nk,zp,nm,ml,mg,mz,csplit0]
        ·rcases fixed67 with fixed67|fixed67
         ·linarith only[ut,cz,hv,isrc,pn,au,fixed,fixed67,bad,nk,zp,nm,ml,mg,mz,csplit0]
         ·rcases lt_or_ge (u) (1) with csplit1|csplit1
          ·linarith only[ut,cz,hv,isrc,pn,au,fixed,bad,nk,zp,nm,ml,mg,mz,csplit0,csplit1]
          ·rcases lt_or_ge ((T/4)) (1) with csplit2|csplit2
           ·linarith only[en,cz,hv,isrc,au,uv,tu,fixed67,bad,nk,zp,nm,ml,mg,mz,csplit0,csplit2]
           ·linarith only[en,cz,hv,isrc,pn,uv,tu,bad,nk,zp,nm,ml,mg,mz,csplit0,csplit2]
       ·rcases lt_or_ge (k) (42) with csplit3|csplit3
        ·linarith only[nb,so,nv,hiv,csplit0,csplit3]
        ·linarith only[ut,nv,isrc,pn,uv,bad,cm,nk,nw,zp,my,mz,csplit0,csplit3]
      ·rcases lt_or_ge (w) (83) with csplit4|csplit4
       ·linarith only[ut,hiv,cz,hv,isrc,pn,au,floor,bad,nk,zp,nm,ml,mg,mz,csplit4]
       ·rcases lt_or_ge (k) (46) with csplit5|csplit5
        ·rcases lt_or_ge (((r-e)/2)) (64) with csplit6|csplit6
         ·linarith only[ut,hiv,eu,cz,stepR,hv,pn,au,bad,nk,zp,nm,ml,mg,mz,csplit6]
         ·linarith only[ut,nb,so,ii,stepR,hv,isrc,pn,au,bad,cm,nw,zp,my,mz,csplit6]
        ·linarith only[ut,ii,hiv,isrc,au,uv,floor,bad,cm,nk,zp,my,mz,csplit4,csplit5]
     ·linarith only[ut,nb,so,hiv,isrc,pn,au,uv,floor,bad,cm,nw,zp,nm,mg,my,mz]
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mg,my]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·rcases lt_or_ge ((c/512)) (1) with csplit7|csplit7
      ·linarith only[cm,cdiv,mz,csplit7]
      ·linarith only[un,ut,nb,so,ii,isrc,pn,ue,bad,cdiv,nw,zp,nm,mg,my,mz,csplit7]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·rcases my with my|my
     ·linarith only[un,ut,nb,so,ii,rn,isrc,pn,ue,bad,cm,nw,zp,mg,my,mz]
     ·linarith only[un,ut,nb,so,ii,cz,isrc,pn,ue,bad,nw,zp,nm,mg,my,mz]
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
  have hpos:(0:ℤ)<256:=by omega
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
  have gdiv:g=256*(g/256):=by clear * - hg;omega
  have cdiv:c=512*(c/512)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  have dbl:g≤256∨3*256≤g∨4*(k-r+w)≤9*256∨4*(k-r+w)=10*256∧0≤L∨11*256≤4*(k-r+w):=by clear * - hb2 hg bucket;omega
  have trp:g≤2*256∨4*256≤g∨4*(k-r+w)≤15*256∨4*(k-r+w)=16*256∧0≤L∧ -256≤xT∨17*256≤4*(k-r+w):=by clear * - hb3 hg bucket;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000041000)*(i-b)+(1000041000)*b+(-2999959500)*v+(350858374)*k+(1500000720)*(r-u)+(-1850855814)*e+(-277771639)*(w-u)+(69375667)*c+(2701735989)*e+(52520971)*p+(77371137)*T+(-839801657)*g+(10)*z+(82444962)*L+(1738770)*yT+27239875*yV+64235678*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[fixed67,lit0]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge ((g/256)) (4) with csplit1|csplit1
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[dbl,ma]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[dbl,trp]
         ·linarith only[ut,nb,so,nv,an,en,we,w2,pn,au,lf,bad,cm,isrc,trp,zp,ma]
         ·linarith only[ut,nb,so,an,en,we,pn,au,fixed,lf,bad,cm,isrc,dbl,trp,zp,ma]
         ·linarith only[ut,nb,so,nv,an,en,we,w2,pn,au,bad,cm,isrc,trp,zp,ma]
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·linarith only[nv,hiv,we,w2,w5,floor,fixed,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit1]
          ·linarith only[nv,hiv,we,w5,au,floor,fixed,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit1]
        ·linarith only[ut,nb,so,an,en,we,pn,au,fixed,lf,bad,cm,isrc,dbl,zp,ma]
        ·linarith only[nb,so,an,en,we,pn,au,fixed,lit0,bad,cm,isrc,dbl,zp,ma]
        ·rcases lt_or_ge ((c/512)) (1) with csplit3|csplit3
         ·linarith only[cm,cdiv,ma,csplit3]
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·rcases lt_or_ge ((g/256)) (3) with csplit2|csplit2
           ·linarith only[nv,en,we,w2,w5,floor,fixed67,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit0,csplit2,csplit3]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit2]
            ·linarith only[ut,nb,so,nv,an,en,we,w2,pn,au,lf,bad,cm,isrc,trp,zp,ma]
            ·linarith only[nb,so,ii,an,en,we,pn,au,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
            ·linarith only[ut,nb,so,nv,an,en,we,w2,pn,au,bad,cm,isrc,trp,zp,ma]
            ·linarith only[nv,hiv,we,w2,w5,floor,fixed,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit1]
          ·rcases lt_or_ge ((g/256)) (3) with csplit2|csplit2
           ·linarith only[en,hv,we,w5,au,floor,fixed67,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit0,csplit2,csplit3]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit2]
            ·linarith only[ut,nb,so,nv,an,en,we,w2,pn,au,lf,bad,cm,isrc,trp,zp,ma]
            ·linarith only[ut,nb,so,nv,en,we,pn,au,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit2]
            ·linarith only[ut,nb,so,nv,an,en,we,w2,pn,au,bad,cm,isrc,trp,zp,ma]
            ·linarith only[nv,hiv,we,w5,au,floor,fixed,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit1]
       ·linarith only[nb,so,nv,an,en,we,w2,pn,au,lit0,lf,bad,gdiv,cm,isrc,zp,ma,csplit1]
      ·rcases tv with tv|tv
       ·linarith only[tv,lit0]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases lt_or_ge ((g/256)) (4) with csplit1|csplit1
         ·rcases dbl with dbl|dbl|dbl|dbl|dbl
          ·linarith only[dbl,ma]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[dbl,trp]
           ·linarith only[nb,so,ii,an,en,hv,we,w2,pn,au,fixed,lf,bad,cm,trp,zp,ma]
           ·linarith only[nb,so,an,en,hv,we,pn,au,fixed67,lf,bad,cm,isrc,dbl,trp,zp,ma]
           ·linarith only[nb,so,ii,an,en,hv,we,w2,pn,au,fixed,bad,cm,trp,zp,ma]
           ·linarith only[nv,en,hv,w2,w5,au,floor,fixed67,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
          ·linarith only[nb,so,an,en,hv,we,pn,au,fixed67,lf,bad,cm,isrc,dbl,zp,ma]
          ·linarith only[nb,so,an,en,hv,we,pn,au,fixed67,bad,cm,isrc,dbl,zp,ma]
          ·rcases lt_or_ge ((g/256)) (3) with csplit2|csplit2
           ·rcases lt_or_ge ((c/512)) (1) with csplit3|csplit3
            ·linarith only[cm,cdiv,ma,csplit3]
            ·linarith only[nv,en,we,w2,w5,floor,fixed67,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit0,csplit3]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit2]
            ·linarith only[nb,so,ii,an,en,hv,we,w2,pn,au,fixed,lf,bad,cm,trp,zp,ma]
            ·linarith only[ii,en,hv,we,pn,au,tv,fixed67,lf,bad,gdiv,cm,trp,zp,ma,csplit2]
            ·linarith only[nb,so,ii,an,en,hv,we,w2,pn,au,fixed,bad,cm,trp,zp,ma]
            ·linarith only[nv,en,hv,w2,w5,au,floor,fixed67,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
         ·linarith only[ii,en,hv,we,w2,pn,au,tv,fixed67,lf,bad,gdiv,cm,zp,ma,csplit1]
        ·linarith only[nv,hv,au,csplit0]
   ·rcases lt_or_ge ((g/256)) (4) with csplit1|csplit1
    ·rcases dbl with dbl|dbl|dbl|dbl|dbl
     ·linarith only[dbl,ma]
     ·rcases trp with trp|trp|trp|trp|trp
      ·linarith only[dbl,trp]
      ·linarith only[ut,nb,so,nv,an,en,we,w2,pn,au,lf,bad,cm,isrc,trp,zp,ma]
      ·linarith only[ut,nb,so,an,en,we,pn,au,floor,lf,bad,cm,isrc,dbl,trp,zp,ma]
      ·linarith only[ut,nb,so,nv,an,en,we,w2,pn,au,bad,cm,isrc,trp,zp,ma]
      ·rcases fixed with fixed|fixed
       ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[ut,nv,hiv,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
        ·linarith only[nv,en,we,w2,w5,au,fixed67,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
     ·linarith only[ut,nb,so,an,en,we,pn,au,floor,lf,bad,cm,isrc,dbl,zp,ma]
     ·linarith only[ut,nb,so,ii,an,en,we,pn,au,bad,cm,isrc,dbl,zp,ma]
     ·rcases lt_or_ge ((g/256)) (3) with csplit2|csplit2
      ·rcases lt_or_ge ((c/512)) (1) with csplit3|csplit3
       ·linarith only[cm,cdiv,ma,csplit3]
       ·rcases fixed with fixed|fixed
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·linarith only[ut,hiv,an,we,w2,au,lit0,lit2,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit3]
         ·rcases lt_or_ge (e) (1) with csplit16|csplit16
          ·linarith only[ii,lit2,isrc,csplit16]
          ·rcases lt_or_ge (i) (1) with csplit6|csplit6
           ·linarith only[ut,we,w2,w5,au,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit6,csplit16,csplit3]
           ·linarith only[hiv,eu,lit2,csplit6]
         ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit2]
        ·rcases fixed67 with fixed67|fixed67
         ·linarith only[ut,nv,hiv,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit2]
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·linarith only[nv,en,we,w2,w5,fixed67,lit0,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit0,csplit3]
          ·linarith only[ii,we,w5,au,uv,fixed67,lit0,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit0,csplit3]
      ·rcases trp with trp|trp|trp|trp|trp
       ·linarith only[gdiv,trp,csplit2]
       ·linarith only[ut,nb,so,nv,an,en,we,w2,pn,au,lf,bad,cm,isrc,trp,zp,ma]
       ·linarith only[ut,nb,so,ii,an,en,we,pn,au,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
       ·linarith only[ut,nb,so,nv,an,en,we,w2,pn,au,bad,cm,isrc,trp,zp,ma]
       ·linarith only[ut,nv,hiv,we,w2,w5,au,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
    ·linarith only[ut,nb,so,nv,an,en,we,w2,pn,au,lf,bad,gdiv,cm,isrc,zp,ma,csplit1]
   ·rcases lt_or_ge ((c/512)) (1) with csplit3|csplit3
    ·linarith only[cm,cdiv,ma,csplit3]
    ·rcases trp with trp|trp|trp|trp|trp
     ·rcases dbl with dbl|dbl|dbl|dbl|dbl
      ·linarith only[dbl,ma]
      ·linarith only[dbl,trp]
      ·linarith only[ut,nb,so,an,en,we,pn,au,lit0,lf,bad,cm,isrc,dbl,zp,ma]
      ·linarith only[ut,nb,so,an,en,we,pn,au,lit0,bad,cm,isrc,dbl,zp,ma]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge ((g/256)) (3) with csplit2|csplit2
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[fixed67,lit10]
          ·rcases lt_or_ge (u) (1) with csplit0|csplit0
           ·linarith only[nv,en,we,w2,w5,fixed67,lit0,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit0,csplit2,csplit3]
           ·linarith only[en,hv,we,w5,au,fixed67,lit0,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit0,csplit2,csplit3]
         ·linarith only[ut,nv,hiv,w2,w5,au,lit0,lit10,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit3]
         ·rcases fixed with fixed|fixed
          ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit10,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit3]
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[ut,nv,hiv,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit2]
           ·rcases lt_or_ge (u) (1) with csplit0|csplit0
            ·linarith only[nv,en,we,w2,w5,fixed67,lit10,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit0,csplit3]
            ·linarith only[en,hv,we,w5,au,fixed67,lit10,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit0,csplit3]
         ·rcases fixed with fixed|fixed
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·linarith only[ut,nv,eu,we,w2,w5,fixed,lit10,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit3]
           ·rcases lt_or_ge (i) (1) with csplit6|csplit6
            ·rcases lt_or_ge (e) (1) with csplit16|csplit16
             ·linarith only[ii,hv,lit2,csplit16]
             ·linarith only[ut,hv,we,w2,w5,fixed,lit10,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit6,csplit16,csplit3]
            ·linarith only[eu,hv,lit2,csplit6]
           ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit2]
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[ut,nv,hiv,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit2]
           ·rcases lt_or_ge (u) (1) with csplit0|csplit0
            ·linarith only[nv,en,we,w2,w5,fixed67,lit10,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit0,csplit3]
            ·linarith only[en,hv,we,w5,au,fixed67,lit10,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit0,csplit3]
        ·linarith only[gdiv,trp,csplit2]
       ·rcases lt_or_ge ((g/256)) (3) with csplit2|csplit2
        ·linarith only[ut,nv,hiv,hv,w2,w5,au,lit0,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit3]
        ·linarith only[gdiv,trp,csplit2]
     ·linarith only[ut,nb,so,nv,an,en,we,w2,pn,au,lf,bad,cm,isrc,trp,zp,ma]
     ·rcases dbl with dbl|dbl|dbl|dbl|dbl
      ·linarith only[dbl,ma]
      ·linarith only[ut,nb,so,an,en,we,pn,au,lit0,lf,bad,cm,isrc,dbl,trp,zp,ma]
      ·linarith only[ut,nb,so,an,en,we,pn,au,lit0,lf,bad,cm,isrc,dbl,zp,ma]
      ·linarith only[ut,nb,so,an,en,we,pn,au,lit0,bad,cm,isrc,dbl,zp,ma]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge ((g/256)) (3) with csplit2|csplit2
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[fixed67,lit10]
          ·rcases lt_or_ge (u) (1) with csplit0|csplit0
           ·linarith only[nv,en,we,w2,w5,fixed67,lit0,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit0,csplit2,csplit3]
           ·linarith only[en,hv,we,w5,au,fixed67,lit0,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit0,csplit2,csplit3]
         ·linarith only[ut,nv,hiv,w2,w5,au,lit0,lit10,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit3]
         ·rcases fixed with fixed|fixed
          ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit10,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit3]
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[ut,nv,hiv,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit2]
           ·rcases lt_or_ge (u) (1) with csplit0|csplit0
            ·linarith only[nv,en,we,w2,w5,fixed67,lit10,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit0,csplit3]
            ·linarith only[en,hv,we,w5,au,fixed67,lit10,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit0,csplit3]
         ·rcases fixed with fixed|fixed
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·linarith only[ut,nv,eu,we,w2,w5,fixed,lit10,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit3]
           ·rcases lt_or_ge (i) (1) with csplit6|csplit6
            ·rcases lt_or_ge (e) (1) with csplit16|csplit16
             ·linarith only[ii,hv,lit2,csplit16]
             ·linarith only[ut,hv,we,w2,w5,fixed,lit10,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit6,csplit16,csplit3]
            ·linarith only[eu,hv,lit2,csplit6]
           ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit2]
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[ut,nv,hiv,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit2]
           ·rcases lt_or_ge (u) (1) with csplit0|csplit0
            ·linarith only[nv,en,we,w2,w5,fixed67,lit10,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit0,csplit3]
            ·linarith only[en,hv,we,w5,au,fixed67,lit10,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit0,csplit3]
        ·linarith only[ut,nb,so,an,en,hv,we,pn,au,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
       ·rcases lt_or_ge ((g/256)) (3) with csplit2|csplit2
        ·linarith only[ut,nv,hiv,hv,w2,w5,au,lit0,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit3]
        ·linarith only[ut,nb,so,ii,hv,we,pn,au,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
     ·linarith only[ut,nb,so,nv,an,en,we,w2,pn,au,bad,cm,isrc,trp,zp,ma]
     ·rcases lt_or_ge ((g/256)) (4) with csplit1|csplit1
      ·rcases hv with hv|hv
       ·rcases fixed with fixed|fixed
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·linarith only[fixed,lit10]
         ·linarith only[ut,nv,hiv,w2,w5,au,lit0,lit10,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
         ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit10,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
         ·linarith only[ut,hiv,hv,we,w2,w5,au,lit10,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
        ·rcases lt_or_ge (u) (1) with csplit0|csplit0
         ·linarith only[nv,hiv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit1]
         ·linarith only[hiv,hv,we,w5,au,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit1]
       ·linarith only[ut,nv,hiv,hv,w2,w5,au,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
      ·linarith only[ut,nb,so,nv,an,en,we,w2,pn,au,lf,bad,gdiv,cm,isrc,zp,ma,csplit1]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,lf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,an,en,cz,we,pn,au,floor,bad,gh,isrc,zp,ma]
  ·rcases lt_or_ge (k) (143) with csplit34|csplit34
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (k) (142) with csplit11|csplit11
     ·rcases lt_or_ge (w) (282) with csplit5|csplit5
      ·linarith only[an,we,gh,ma,csplit11,csplit5]
      ·rcases lt_or_ge (e) (1) with csplit16|csplit16
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases lt_or_ge (((r-e)/2)) (116) with csplit7|csplit7
         ·linarith only[nb,so,nv,stepR,isrc,ma,csplit5,csplit16,csplit7]
         ·linarith only[ut,nb,so,nv,stepR,pn,lf,bad,cm,isrc,zp,ma,csplit11,csplit0,csplit7]
        ·linarith only[nb,so,nv,we,au,gh,isrc,ma,csplit11,csplit16,csplit0]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases lt_or_ge (i) (1) with csplit6|csplit6
         ·rcases fixed with fixed|fixed
          ·linarith only[ut,nb,so,nv,pn,fixed,lf,bad,cm,zp,ma,csplit5,csplit16,csplit6]
          ·linarith only[nb,so,nv,we,pn,fixed,lf,bad,cm,zp,ma,csplit5,csplit16,csplit6,csplit0]
         ·rcases lt_or_ge (k) (140) with csplit9|csplit9
          ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit9]
          ·rcases lt_or_ge (((r-e)/2)) (115) with csplit10|csplit10
           ·linarith only[an,eu,stepR,we,gh,ma,csplit9,csplit10]
           ·linarith only[ut,nb,so,stepR,pn,lf,bad,cm,isrc,zp,ma,csplit16,csplit6,csplit10,csplit0]
        ·linarith only[ut,nb,so,nv,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit16,csplit0]
     ·rcases lt_or_ge (((r-e)/2)) (116) with csplit7|csplit7
      ·linarith only[un,ut,ii,cz,stepR,hv,we,pn,au,lf,bad,gh,zp,ma,csplit11,csplit7]
      ·linarith only[ut,ii,stepR,hv,we,pn,au,lf,bad,cm,isrc,zp,ma,csplit11,csplit7]
    ·linarith only[hv,we,gh,ma,csplit34]
   ·rcases lt_or_ge (((r-e)/2)) (116) with csplit7|csplit7
    ·linarith only[un,ut,ii,eu,cz,stepR,we,pn,au,lf,bad,gh,zp,ma,csplit34,csplit7]
    ·linarith only[ut,ii,stepR,we,pn,au,uv,lf,bad,cm,isrc,zp,ma,csplit34,csplit7]
  ·rcases lt_or_ge (u) (1) with csplit0|csplit0
   ·rcases lt_or_ge (k) (154) with csplit13|csplit13
    ·rcases lt_or_ge (i) (1) with csplit6|csplit6
     ·linarith only[nb,so,nv,an,we,gh,ma,csplit13,csplit6]
     ·rcases lt_or_ge (k) (153) with csplit15|csplit15
      ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit15]
      ·rcases lt_or_ge (w) (308) with csplit14|csplit14
       ·linarith only[an,we,gh,ma,csplit13,csplit14]
       ·linarith only[ut,hiv,pn,bad,cm,isrc,zp,ma,csplit6,csplit15,csplit0,csplit14]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (((r-e)/2)) (103) with csplit17|csplit17
      ·linarith only[ut,ii,an,cz,stepR,hv,we,pn,au,bad,gh,zp,ma,csplit13,csplit17]
      ·linarith only[ut,nb,so,ii,en,stepR,pn,bad,cm,isrc,zp,ma,csplit0,csplit17]
     ·rcases lt_or_ge (k) (156) with csplit35|csplit35
      ·linarith only[hv,we,gh,ma,csplit35]
      ·linarith only[un,ut,ii,hiv,cz,we,pn,au,bad,gh,isrc,zp,ma,csplit35]
   ·linarith only[ut,nb,so,nv,en,cz,we,pn,au,bad,gh,isrc,zp,ma,csplit0]
  ·rcases lt_or_ge (k) (169) with csplit36|csplit36
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (k) (168) with csplit37|csplit37
     ·rcases lt_or_ge (w) (333) with csplit18|csplit18
      ·linarith only[an,we,gh,ma,csplit37,csplit18]
      ·rcases lt_or_ge (k) (167) with csplit19|csplit19
       ·rcases lt_or_ge (i) (1) with csplit6|csplit6
        ·linarith only[nb,so,nv,csplit18,csplit6,csplit19]
        ·rcases lt_or_ge (k) (166) with csplit20|csplit20
         ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit20]
         ·linarith only[ut,an,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit6,csplit20]
       ·rcases fixed with fixed|fixed
        ·linarith only[ut,ii,en,hv,pn,fixed,lf,bad,cm,zp,ma,csplit18,csplit19]
        ·rcases lt_or_ge (u) (1) with csplit0|csplit0
         ·rcases lt_or_ge ((T/4)) (1) with csplit4|csplit4
          ·linarith only[ii,hv,we,tu,fixed,lf,bad,cm,isrc,zp,ma,csplit18,csplit0,csplit4,csplit19]
          ·linarith only[ii,en,hv,pn,tu,lf,bad,cm,zp,ma,csplit18,csplit0,csplit4,csplit19]
         ·linarith only[ut,nb,so,nv,en,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit0]
     ·linarith only[un,ut,ii,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit37]
    ·linarith only[hv,we,gh,ma,csplit36]
   ·linarith only[un,ut,ii,hiv,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit36]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (k) (213) with csplit30|csplit30
      ·linarith only[nv,hiv,w2,w5,isrc,ma,csplit30]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·rcases lt_or_ge (w) (342) with csplit24|csplit24
        ·linarith only[un,ii,an,cz,we,au,floor,fixed67,bad,gh,isrc,zp,ma,csplit24]
        ·rcases lt_or_ge (e) (1) with csplit16|csplit16
         ·rcases lt_or_ge (((r-e)/2)) (86) with csplit22|csplit22
          ·linarith only[nv,an,stepR,we,w2,gh,isrc,csplit16,csplit22]
          ·rcases lt_or_ge (k) (214) with csplit25|csplit25
           ·linarith only[nv,stepR,w5,isrc,ma,csplit16,csplit25,csplit22]
           ·linarith only[ii,en,hv,we,floor,fixed67,bad,cm,zp,ma,csplit0,csplit24,csplit25]
         ·rcases lt_or_ge (i) (1) with csplit6|csplit6
          ·rcases lt_or_ge ((T/4)) (86) with csplit26|csplit26
           ·linarith only[nv,we,w2,w5,au,tu,fixed67,bad,cm,zp,ma,csplit16,csplit6,csplit26]
           ·linarith only[hv,we,w5,tu,floor,bad,cm,zp,ma,csplit0,csplit16,csplit6,csplit26,csplit24]
          ·linarith only[hv,we,floor,fixed67,bad,cm,zp,ma,csplit0,csplit16,csplit6,csplit30,csplit24]
       ·rcases lt_or_ge (i) (1) with csplit6|csplit6
        ·rcases lt_or_ge (e) (1) with csplit16|csplit16
         ·rcases lt_or_ge (k) (214) with csplit25|csplit25
          ·linarith only[nv,en,we,w5,au,ma,csplit0,csplit6,csplit25]
          ·linarith only[ii,en,hv,we,au,floor,fixed67,bad,cm,zp,ma,csplit0,csplit25]
         ·linarith only[hv,we,w5,au,floor,fixed67,bad,cm,zp,ma,csplit0,csplit6,csplit16]
        ·linarith only[hv,we,au,floor,fixed67,bad,cm,isrc,zp,ma,csplit0,csplit6,csplit30]
     ·rcases tv with tv|tv
      ·linarith only[tv,lit0]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·rcases lt_or_ge (i) (1) with csplit6|csplit6
        ·rcases lt_or_ge (k) (214) with csplit25|csplit25
         ·rcases lt_or_ge (((r-e)/2)) (86) with csplit22|csplit22
          ·linarith only[stepR,hv,we,w5,ma,csplit6,csplit25,csplit22]
          ·linarith only[en,stepR,hv,we,ma,csplit25,csplit22]
         ·linarith only[ii,en,hv,we,tv,floor,fixed67,bad,cm,zp,ma,csplit0,csplit25]
        ·rcases lt_or_ge ((T/4)) (89) with csplit29|csplit29
         ·rcases lt_or_ge (w) (343) with csplit28|csplit28
          ·linarith only[cz,hv,we,tu,tv,fixed67,bad,gh,isrc,zp,ma,csplit0,csplit6,csplit29,csplit28]
          ·linarith only[nv,hiv,hv,we,w5,isrc,ma,csplit28]
         ·rcases lt_or_ge (k) (213) with csplit30|csplit30
          ·linarith only[nv,hiv,w2,w5,isrc,ma,csplit30]
          ·linarith only[hv,we,tv,floor,fixed67,bad,cm,isrc,zp,ma,csplit0,csplit6,csplit30]
       ·linarith only[nv,hv,au,csplit0]
   ·rcases fixed with fixed|fixed
    ·rcases lit2 with lit2|lit2|lit2|lit2
     ·linarith only[fixed,lit2]
     ·rcases lt_or_ge (i) (1) with csplit6|csplit6
      ·rcases lt_or_ge (e) (1) with csplit16|csplit16
       ·rcases lt_or_ge (w) (342) with csplit24|csplit24
        ·linarith only[un,ut,ii,cz,we,au,lit0,bad,gh,isrc,zp,ma,csplit16,csplit24]
        ·linarith only[ut,ii,we,fixed,lit0,lit2,bad,cm,isrc,zp,ma,csplit16,csplit24]
       ·linarith only[ut,we,w2,w5,au,fixed,lit0,bad,cm,zp,ma,csplit6,csplit16]
      ·rcases lt_or_ge (w) (342) with csplit24|csplit24
       ·linarith only[un,ut,hiv,cz,we,au,lit0,bad,gh,isrc,zp,ma,csplit6,csplit24]
       ·rcases lt_or_ge (p) (799) with csplit38|csplit38
        ·linarith only[ut,nv,hiv,eu,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit38]
        ·linarith only[ut,hiv,eu,we,fixed,lit2,bad,cm,zp,ma,csplit6,csplit24,csplit38]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (i) (1) with csplit6|csplit6
       ·rcases lt_or_ge (e) (1) with csplit16|csplit16
        ·linarith only[ii,hv,lit2,csplit16]
        ·linarith only[ut,we,w2,w5,au,fixed,lit0,bad,cm,zp,ma,csplit6,csplit16]
       ·linarith only[eu,hv,lit2,csplit6]
      ·rcases lt_or_ge (i) (1) with csplit6|csplit6
       ·rcases lt_or_ge (e) (1) with csplit16|csplit16
        ·linarith only[ii,lit2,isrc,csplit16]
        ·linarith only[ut,hv,we,w2,w5,fixed,lit0,bad,cm,zp,ma,csplit6,csplit16]
       ·linarith only[hiv,eu,lit2,csplit6]
     ·linarith only[ut,nv,en,we,w2,w5,au,lit2,bad,cm,isrc,zp,ma]
    ·linarith only[nv,hiv,we,w2,w5,au,fixed,lit0,bad,cm,isrc,zp,ma]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (w) (342) with csplit24|csplit24
      ·linarith only[ut,ii,an,eu,cz,we,w2,au,lit0,bad,gh,zp,ma,csplit24]
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lit10 with lit10|lit10|lit10|lit10
        ·linarith only[fixed,lit10]
        ·rcases lt_or_ge (i) (1) with csplit6|csplit6
         ·rcases lt_or_ge (e) (1) with csplit16|csplit16
          ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit16,csplit24]
          ·linarith only[we,w5,lit10,ma,csplit6,csplit16,csplit24]
         ·rcases lt_or_ge (p) (799) with csplit38|csplit38
          ·linarith only[hiv,eu,hv,we,lit0,lit10,lit2,ma,csplit38]
          ·linarith only[ut,eu,hv,we,fixed,lit2,bad,cm,zp,ma,csplit6,csplit24,csplit38]
        ·linarith only[ut,hiv,eu,hv,we,fixed,lit10,lit2,bad,cm,zp,ma,csplit24]
        ·rcases lt_or_ge (i) (1) with csplit6|csplit6
         ·rcases lt_or_ge (e) (1) with csplit16|csplit16
          ·linarith only[ut,ii,we,w2,au,fixed,lit10,lit2,bad,cm,zp,ma,csplit16]
          ·linarith only[ut,hv,we,w2,w5,fixed,lit10,bad,cm,zp,ma,csplit6,csplit16]
         ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,bad,cm,zp,ma,csplit6,csplit24]
       ·rcases lit10 with lit10|lit10|lit10|lit10
        ·linarith only[fixed,lit10]
        ·rcases lt_or_ge (i) (1) with csplit6|csplit6
         ·rcases lt_or_ge (e) (1) with csplit16|csplit16
          ·linarith only[ii,hv,lit2,csplit16]
          ·linarith only[we,w5,lit10,ma,csplit6,csplit16,csplit24]
         ·linarith only[eu,hv,lit2,csplit6]
        ·rcases lt_or_ge (i) (1) with csplit6|csplit6
         ·linarith only[ut,hv,we,w2,w5,fixed,lit10,lit2,bad,cm,zp,ma,csplit6]
         ·linarith only[eu,hv,lit2,csplit6]
        ·rcases lt_or_ge (i) (1) with csplit6|csplit6
         ·rcases lt_or_ge (e) (1) with csplit16|csplit16
          ·linarith only[ii,hv,lit2,csplit16]
          ·linarith only[ut,hv,we,w2,w5,fixed,lit10,bad,cm,zp,ma,csplit6,csplit16]
         ·linarith only[eu,hv,lit2,csplit6]
       ·linarith only[ut,nv,en,we,w2,w5,au,lit2,bad,cm,isrc,zp,ma]
     ·linarith only[hiv,hv,we,w2,w5,au,fixed,lit0,bad,cm,isrc,zp,ma]
    ·rcases fixed with fixed|fixed
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (i) (1) with csplit6|csplit6
       ·rcases lt_or_ge (e) (1) with csplit16|csplit16
        ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,bad,cm,isrc,zp,ma,csplit16]
        ·rcases lt_or_ge (v) (1) with csplit33|csplit33
         ·linarith only[ut,hv,we,w5,fixed,lit0,bad,cm,zp,ma,csplit6,csplit16,csplit33]
         ·linarith only[ut,eu,hv,we,w2,fixed,lit0,bad,cm,zp,ma,csplit6,csplit33]
       ·rcases lt_or_ge (p) (799) with csplit38|csplit38
        ·linarith only[hiv,eu,hv,we,lit0,lit2,ma,csplit6,csplit38]
        ·linarith only[ut,hiv,hv,we,fixed,lit2,bad,cm,isrc,zp,ma,csplit6,csplit38]
      ·rcases lt_or_ge (i) (1) with csplit6|csplit6
       ·rcases lt_or_ge (e) (1) with csplit16|csplit16
        ·linarith only[ii,lit2,isrc,csplit16]
        ·rcases lt_or_ge (v) (1) with csplit33|csplit33
         ·linarith only[ut,hv,we,w5,fixed,lit0,bad,cm,zp,ma,csplit6,csplit16,csplit33]
         ·linarith only[ut,eu,hv,we,w2,fixed,lit0,bad,cm,zp,ma,csplit6,csplit33]
       ·linarith only[hiv,eu,lit2,csplit6]
      ·linarith only[ut,nv,en,hv,w2,w5,au,lit2,bad,cm,isrc,zp,ma]
     ·linarith only[nv,hiv,hv,w2,w5,au,fixed,lit0,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[nv,en,we,w2,w5,au,floor,fixed67,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,nv,hiv,we,w2,w5,au,lit0,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,hiv,we,w2,w5,au,uv,lit0,lf,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·linarith only[nv,hiv,we,w2,w5,au,floor,fixed,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,nv,hiv,we,w2,w5,au,lit0,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,hiv,we,w2,w5,au,uv,lit0,lf,bad,cm,isrc,zp,ma]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

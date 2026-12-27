import ProximityPrize.SubmissionBinaryLower.JetRatesHigher72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace
set_option maxRecDepth 8200
set_option maxHeartbeats 85000000 in
theorem payG1024d72 : TriEligible72 .d .psi 1024 ⟨1005001000,818403750,-2997499500,524846417,1500100120,-2024546257,-288706373,0,307029111,3020000120,53245735,85468705,-926184446,10,90956354,43268606,777971⟩ 70941961 0:=by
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
  have hpos:(0:ℤ)<1024:=by omega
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
  have stepD:k-r+w=256*((k-r+w)/256):=by clear * - div;omega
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
  have bad:0≤ -1-((1005001000)*(i-b)+(818403750)*b+(-2997499500)*v+(524846417)*k+(1500100120)*(r-u)+(-2024546257)*e+(-288706373)*(w-u)+(307029111)*c+(53245735)*p+(85468705)*T+(10)*z+(90956354)*L+(43268606)*xT+(777971)*yT+70941961*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,so,ii,rn,hs,cz,gap,pn,bad,zp,ezr,erz,zeroC]
   ·linarith only[un,ut,bi,ii,nv,cz,gap,pn,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fixed,zpay]
    ·linarith only[ut,bi,nv,en,cz,hz,tight,pn,fixed,lf,xf,bad,zpay,zp,ez,zeroC]
    ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
     ·linarith only[fixed,zero67]
     ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
     ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
      ·linarith only[fixed,zero67plus]
      ·linarith only[ut,bi,ii,en,lim,cz,uv,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,en,lim,cz,fixed,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,bi,hiv,en,cz,hz,fixed,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,hiv,rn,lim,cz,hz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,bi,rn,en,lim,cz,hz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
     ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
      ·linarith only[fixed,zero67plus]
      ·linarith only[ut,bi,hiv,rn,lim,cz,lf,xf,bad,zpay,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·linarith only[un,ut,bi,hiv,rn,cz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,en,lim,cz,fixed,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,hiv,rn,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
     ·rcases za with za|za|za
      ·linarith only[fixed,za]
      ·linarith only[un,ut,bi,hiv,rn,lim,cz,lf,xf,bad,za,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,bi,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ez,ezr,erz,zeroC]
     ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
      ·linarith only[fixed,zero67plus]
      ·linarith only[un,ut,bi,hiv,rn,lim,cz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,bi,nv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,bi,hiv,en,lim,cz,hz,fixed,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,bi,rn,en,cz,hz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,bi,hiv,rn,lim,cz,hz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
     ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,xf,bad,zero67,zp,ez,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[bi,nv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ez,ezr,erz,zeroC]
    ·linarith only[bi,nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·linarith only[ut,bi,nv,en,cz,hz,fixed,lf,xf,bad,rb,zp,ez,ezr,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[bi,nv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ez,ezr,erz,zeroC]
    ·linarith only[bi,nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·linarith only[bi,nv,rn,en,cz,tight,floor,lf,xf,bad,rb,zp,ez,ezr,erz,zeroC]
  ·linarith only[ut,bi,so,cz,pn,au,uk,uv,floor,lf,xf,bad,zp,ez,kwz,zeroC]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (((r-e)/2)) (256) with csplit1|csplit1
    ·linarith only[nv,stepR,ez,kwz,zeroC,csplit1]
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (w) (1) with csplit7|csplit7
      ·rcases lt_or_ge (((k-r+w)/256)) (-2) with csplit8|csplit8
       ·linarith only[ut,nb,so,ii,cz,stepD,pn,uk,fixed,lf,xf,bad,zp,ez,kwz,zeroC,csplit8]
       ·linarith only[ut,bi,so,ii,cz,stepR,stepD,hv,pn,fixed,lf,xf,bad,zp,zeroC,csplit1,csplit7,csplit8]
      ·linarith only[ut,nb,so,nv,cz,pn,uk,fixed,lf,xf,bad,zp,ez,zeroC,csplit7]
     ·rcases fixed67 with fixed67|fixed67
      ·rcases source with source|source
       ·rcases lt_or_ge (e) (1) with csplit9|csplit9
        ·linarith only[ut,so,cz,source,pn,au,fixed,fixed67,lf,xf,bad,zp,kz,kwz,zeroC,csplit9]
        ·rcases lt_or_ge (((k-r+w)/256)) (-2) with csplit8|csplit8
         ·linarith only[nb,so,ii,cz,stepD,pn,au,uk,fixed,fixed67,lf,xf,bad,zp,ez,kwz,zeroC,csplit8]
         ·linarith only[ut,nb,so,nv,cz,stepR,stepD,tight,source,fixed,fixed67,lf,xf,bad,zp,zeroC,csplit9,csplit1,csplit8]
       ·rcases neg with neg|neg
        ·linarith only[ut,so,cz,stepR,hv,source,neg,pn,fixed67,lf,xf,bad,zp,kz,zeroC,csplit1]
        ·linarith only[ut,so,cz,hv,source,neg,pn,au,fixed,fixed67,lf,xf,bad,zp,kz,zeroC]
      ·rcases lt_or_ge (u) (1) with csplit2|csplit2
       ·rcases lt_or_ge (((k-r+w)/256)) (-2) with csplit8|csplit8
        ·rcases neg with neg|neg
         ·linarith only[ut,nb,so,ii,nv,cz,stepD,neg,pn,uk,lf,xf,bad,zp,ez,zeroC,csplit8]
         ·linarith only[nb,so,ii,cz,stepD,neg,pn,au,uk,fixed,fixed67,lf,xf,bad,zp,ez,zeroC,csplit8]
        ·rcases lt_or_ge ((T/4)) (1) with csplit3|csplit3
         ·rcases neg with neg|neg
          ·rcases source with source|source
           ·rcases lt_or_ge (e) (1) with csplit9|csplit9
            ·linarith only[ut,nb,so,cz,source,neg,pn,uk,lf,xf,bad,zp,zeroC,csplit2,csplit9]
            ·linarith only[nb,so,nv,cz,stepR,stepD,tight,source,tu,fixed,lf,xf,bad,zp,zeroC,csplit2,csplit3,csplit9,csplit1,csplit8]
           ·rcases lt_or_ge (i) (1) with csplit0|csplit0
            ·linarith only[ut,nb,so,cz,source,neg,pn,uk,lf,xf,bad,zp,zeroC,csplit2,csplit0]
            ·linarith only[ut,so,cz,stepR,hv,source,neg,pn,lf,xf,bad,zp,kz,zeroC,csplit2,csplit0,csplit1]
          ·rcases source with source|source
           ·rcases lt_or_ge (e) (1) with csplit9|csplit9
            ·linarith only[so,cz,hv,source,neg,pn,au,fixed,lf,xf,bad,zp,kz,zeroC,csplit2,csplit9]
            ·linarith only[nb,so,nv,cz,stepR,stepD,tight,source,tu,fixed,lf,xf,bad,zp,zeroC,csplit2,csplit3,csplit9,csplit1,csplit8]
           ·linarith only[ut,so,cz,hv,source,neg,pn,au,fixed,lf,xf,bad,zp,kz,zeroC,csplit2]
         ·linarith only[nb,so,ii,cz,stepR,stepD,hv,pn,tu,lf,xf,bad,zp,ez,zeroC,csplit2,csplit3,csplit1,csplit8]
       ·rcases lt_or_ge (w) (0) with csplit10|csplit10
        ·linarith only[bi,ii,cz,stepR,hv,pn,au,uk,fixed67,lf,xf,bad,zp,ez,kwz,zeroC,csplit10,csplit1]
        ·rcases lt_or_ge ((T/4)) (3) with csplit11|csplit11
         ·linarith only[bi,ii,cz,hv,au,uk,tu,fixed67,lf,xf,bad,zp,ez,zeroC,csplit2,csplit11,csplit10]
         ·linarith only[bi,ii,cz,hv,pn,uk,tu,lf,xf,bad,zp,ez,zeroC,csplit2,csplit11,csplit10]
   ·rcases vc2 with vc2|vc2|vc2
    ·rcases fZ with fZ|fZ
     ·rcases lt_or_ge (w) (-2) with csplit5|csplit5
      ·linarith only[ut,bi,cz,hv,vc2,pn,floor,lf,xf,bad,fZ,zp,ez,kwz,zeroC,csplit5]
      ·rcases lt_or_ge (k) (3) with csplit6|csplit6
       ·rcases lt_or_ge (((r-e)/2)) (256) with csplit1|csplit1
        ·linarith only[nv,stepR,ez,kwz,zeroC,csplit1]
        ·linarith only[ut,bi,ii,cz,stepR,hv,vc2,pn,lf,xf,bad,fZ,zp,ez,kwz,zeroC,csplit1]
       ·linarith only[ut,bi,ii,cz,vc2,pn,lf,xf,bad,fZ,zp,ez,zeroC,csplit5,csplit6]
     ·rcases fixed with fixed|fixed
      ·linarith only[fixed,fZ]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[fixed67,fZ]
       ·linarith only[bi,ii,cz,hv,vc2,pn,au,fixed67,lf,xf,bad,zp,ez,kwz,zeroC]
    ·linarith only[ut,bi,so,ii,cz,hv,vc2,pn,au,lf,xf,bad,zp,ez,zeroC]
    ·linarith only[ut,bi,ii,cz,hv,vc2,pn,au,lf,xf,bad,zp,ez,kz,zeroC]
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
  have hpos:(0:ℤ)<1024:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have fyU:-6*1024≤yW∨ -6*1024+4*(k-r+w)≤yW:=by clear * - wu;omega
  have f0x:2*1024≤g∨4*(k-r+w)≤1024-1∨1024+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(818403750)*b+(-2997499500)*v+(524846417)*k+(1500100120)*(r-u)+(-2024546257)*e+(-288706373)*(w-u)+(307029111)*c+(3020000120)*e+(53245735)*p+(85468705)*T+(-926184446)*g+(10)*z+(90956354)*L+(43268606)*xT+(777971)*yT+70941961*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,nv,hiv,cz,isrc,pn,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,nv,hiv,cz,isrc,pn,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,nv,hiv,cz,we,isrc,pn,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,so,hiv,cz,we,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,bi,ii,hiv,cz,we,isrc,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,bi,so,hiv,cz,isrc,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,nv,hiv,cz,isrc,pn,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,cz,we,isrc,pn,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,cz,we,isrc,pn,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,bi,so,hiv,cz,we,isrc,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
  ·rcases fy with fy|fy|fy|fy|fy
   ·rcases fyU with fyU|fyU
    ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·rcases fx with fx|fx|fx
    ·rcases fyU with fyU|fyU
     ·rcases f0x with f0x|f0x|f0x|f0x
      ·linarith only[ut,nb,so,nv,an,en,isrc,pn,au,lf,xf,bad,cm,ff,fx,zp,f0x,fy,fyU]
      ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,lf,xf,bad,gh,ff,zp,f0x,fy,fyU]
      ·linarith only[fx,f0x]
      ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,lf,bad,gh,ff,fx,zp,f0x,fy,fyU]
     ·rcases f0x with f0x|f0x|f0x|f0x
      ·linarith only[ut,nb,so,nv,an,en,isrc,pn,au,lf,xf,bad,cm,ff,fx,zp,f0x,fy,fyU]
      ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,lf,xf,bad,gh,ff,zp,f0x,fy,fyU]
      ·linarith only[fx,f0x]
      ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,lf,bad,gh,ff,fx,zp,f0x,fy,fyU]
    ·linarith only[fx,fy]
    ·linarith only[fx,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[fx,fy]
    ·rcases fyU with fyU|fyU
     ·linarith only[ut,nb,so,an,en,cz,we,isrc,pn,au,xf,bad,gh,ff,fx,zp,fy,fyU]
     ·linarith only[ut,nb,so,an,en,cz,we,isrc,pn,au,xf,bad,gh,ff,fx,zp,fy,fyU]
    ·rcases fyU with fyU|fyU
     ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,fx,zp,fy,fyU]
     ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,fx,zp,fy,fyU]
   ·rcases fyU with fyU|fyU
    ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·rcases fyU with fyU|fyU
    ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,rb,ff,zp,fy,fyU]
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
  have hpos:(0:ℤ)<1024:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(818403750)*b+(-2997499500)*v+(524846417)*k+(1500100120)*(r-u)+(-2024546257)*e+(-288706373)*(w-u)+(307029111)*c+(3020000120)*e+(53245735)*p+(85468705)*T+(-926184446)*g+(10)*z+(90956354)*L+(43268606)*xT+(777971)*yT+70941961*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,nv,an,en,isrc,pn,au,bad,cm,nw,nl,zp,nm,ml,mx,my,mz]
   ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,bad,gh,nw,zp,nm,mx,mz]
   ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,rn,an,en,cz,isrc,pn,au,bad,rb,gh,nw,zp,nm,ml,mx,mz]
  ·rcases mg with mg|mg
   ·rcases my with my|my
    ·rcases mz with mz|mz|mz|mz|mz
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,nv,hiv,cz,isrc,pn,uv,bad,gh,nw,zp,nm,ml,mx,mz]
     ·linarith only[ut,nb,so,nv,hiv,cz,isrc,pn,uv,bad,gh,nw,zp,nm,mx,mz]
     ·linarith only[ut,nb,so,nv,hiv,cz,isrc,pn,uv,bad,nw,zp,nm,ml,mx,mg,mz]
     ·linarith only[ut,nb,so,nv,hiv,isrc,pn,uv,bad,cm,nw,zp,nm,mg,my,mz]
    ·linarith only[ut,nb,so,nv,hiv,cz,isrc,pn,uv,bad,gh,nw,zp,nm,ml,mx,mg,my]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,rn,en,isrc,pn,uv,bad,rb,cm,nw,zp,mx,mg,my,mz]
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
  have hpos:(0:ℤ)<1024:=by omega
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
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(818403750)*b+(-2997499500)*v+(524846417)*k+(1500100120)*(r-u)+(-2024546257)*e+(-288706373)*(w-u)+(307029111)*c+(3020000120)*e+(53245735)*p+(85468705)*T+(-926184446)*g+(10)*z+(90956354)*L+(43268606)*xT+(777971)*yT+70941961*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·linarith only[ut,nb,so,nv,an,en,we,w2,pn,au,lf,xf,bad,cm,isrc,zp,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[ut,nb,so,nv,an,en,cz,we,pn,au,xf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,nv,an,en,cz,we,pn,au,lf,xf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,nv,an,en,cz,we,pn,au,bad,gh,isrc,zp,ma]
  ·rcases lt_or_ge (k) (668) with csplit0|csplit0
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (u) (1) with csplit7|csplit7
     ·rcases lt_or_ge (((r-e)/2)) (359) with csplit2|csplit2
      ·rcases lt_or_ge (i) (1) with csplit3|csplit3
       ·rcases lt_or_ge (e) (1) with csplit4|csplit4
        ·linarith only[nb,so,nv,an,stepR,we,gh,ma,csplit2,csplit3,csplit4]
        ·rcases lt_or_ge (k) (666) with csplit5|csplit5
         ·linarith only[nb,so,nv,an,we,gh,ma,csplit3,csplit5]
         ·linarith only[un,ut,bi,ii,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit4,csplit5]
       ·rcases lt_or_ge (w) (1332) with csplit6|csplit6
        ·linarith only[un,ut,bi,an,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit3,csplit6]
        ·rcases lt_or_ge (b) (1) with csplit8|csplit8
         ·rcases lt_or_ge (k) (665) with csplit9|csplit9
          ·linarith only[nb,so,nv,hiv,csplit6,csplit9]
          ·linarith only[ut,hv,pn,lf,bad,cm,isrc,zp,ma,csplit3,csplit6,csplit7,csplit8,csplit9]
         ·linarith only[ut,so,nv,hiv,pn,lf,bad,cm,isrc,zp,ma,csplit6,csplit7,csplit8]
      ·linarith only[ut,nb,so,ii,en,stepR,pn,lf,bad,cm,isrc,zp,ma,csplit2,csplit7]
     ·linarith only[ut,nb,so,nv,en,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit7]
    ·linarith only[hv,we,gh,ma,csplit0]
   ·linarith only[un,ut,bi,ii,hiv,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit0]
  ·rcases fixed with fixed|fixed
   ·rcases lit0 with lit0|lit0|lit0
    ·linarith only[fixed,lit0]
    ·rcases lit2 with lit2|lit2|lit2|lit2
     ·linarith only[fixed,lit2]
     ·rcases lt_or_ge (w) (1366) with csplit10|csplit10
      ·linarith only[ut,bi,an,en,cz,we,w2,au,lit0,xf,bad,gh,isrc,zp,ma,csplit10]
      ·rcases lt_or_ge (v) (1) with csplit11|csplit11
       ·linarith only[ut,bi,hiv,eu,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit10,csplit11]
       ·linarith only[ut,bi,hiv,we,w2,fixed,lit0,lit2,xf,bad,cm,isrc,zp,ma,csplit11]
     ·rcases hv with hv|hv
      ·linarith only[ut,bi,eu,hv,we,w2,w5,fixed,lit0,lit2,xf,bad,cm,zp,ma]
      ·rcases lt_or_ge (i) (1) with csplit3|csplit3
       ·linarith only[ut,bi,hv,we,w2,w5,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit3]
       ·linarith only[hiv,eu,lit2,csplit3]
     ·linarith only[ut,bi,nv,en,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
    ·rcases hv with hv|hv
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (w) (1366) with csplit10|csplit10
       ·linarith only[ut,bi,hiv,an,eu,cz,we,w2,au,lit0,xf,bad,gh,zp,ma,csplit10]
       ·rcases lt_or_ge (i) (1) with csplit3|csplit3
        ·linarith only[ut,bi,hv,we,w5,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit10,csplit3]
        ·linarith only[ut,bi,eu,hv,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit10,csplit3]
      ·rcases lt_or_ge (i) (1) with csplit3|csplit3
       ·linarith only[ut,bi,cz,hv,we,w2,w5,fixed,lit0,lit2,xf,bad,zp,ma,csplit3]
       ·linarith only[eu,hv,lit2,csplit3]
      ·linarith only[ut,bi,nv,en,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (v) (1) with csplit11|csplit11
       ·rcases lt_or_ge (i) (1) with csplit3|csplit3
        ·linarith only[ut,bi,cz,hv,we,w5,fixed,lit0,lit2,xf,bad,zp,ma,csplit11,csplit3]
        ·linarith only[ut,bi,eu,cz,hv,we,fixed,lit0,lit2,xf,bad,zp,ma,csplit11,csplit3]
       ·linarith only[ut,bi,hiv,eu,cz,hv,we,w2,au,lit0,xf,bad,zp,ma,csplit11]
      ·rcases lt_or_ge (i) (1) with csplit3|csplit3
       ·linarith only[ut,bi,cz,hv,we,w2,w5,fixed,lit0,lit2,xf,bad,zp,ma,csplit3]
       ·linarith only[hiv,eu,lit2,csplit3]
      ·linarith only[ut,bi,nv,en,hv,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[bi,nv,hiv,an,w2,w5,au,fixed,fixed67,xf,bad,cm,isrc,zp,ma]
    ·linarith only[bi,nv,en,we,w2,w5,au,floor,fixed67,xf,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[bi,nv,hiv,an,w2,w5,au,fixed,fixed67,lf,xf,bad,cm,isrc,zp,ma]
     ·linarith only[bi,nv,en,we,w2,w5,au,floor,fixed67,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,bi,nv,hiv,we,w2,w5,au,lit0,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,bi,hiv,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]
  ·linarith only[ut,bi,nv,hiv,we,w2,w5,au,floor,lf,xf,bad,cm,isrc,zp,ma]
set_option maxHeartbeats 85000000 in
theorem payG1024dHigh72 : TriEligible72 .d .psi 1024 ⟨1005001000,1005001000,-2549682875,570175126,1500100120,-2069874966,-311064088,0,469197217,20000120,50368312,81797245,-922914228,10,90344327,39596746,2427083⟩ 70484769 0:=by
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
  have hpos:(0:ℤ)<1024:=by omega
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
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2549682875)*v+(570175126)*k+(1500100120)*(r-u)+(-2069874966)*e+(-311064088)*(w-u)+(469197217)*c+(50368312)*p+(81797245)*T+(10)*z+(90344327)*L+(39596746)*xT+(2427083)*yT+70484769*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,ii,rn,hs,cz,gap,pn,bad,zp,ezr,erz,zeroC]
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
      ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,hiv,cz,hz,fixed,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,nv,rn,en,lim,cz,hz,lf,xf,bad,zero67plus,zp,ez,ezr,zeroC]
      ·linarith only[ut,nv,rn,en,lim,cz,hz,lf,xf,bad,zero67plus,zp,ez,ezr,zeroC]
     ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
      ·linarith only[fixed,zero67plus]
      ·linarith only[ut,nv,hiv,rn,lim,cz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·linarith only[un,ut,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,nv,en,lim,cz,fixed,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
     ·rcases za with za|za|za
      ·linarith only[fixed,za]
      ·linarith only[ut,nv,hiv,rn,lim,cz,lf,xf,bad,za,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ez,ezr,erz,zeroC]
     ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zero67,zp,ez,ezr,erz,zeroC]
     ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zero67,zp,ez,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ez,ezr,erz,zeroC]
    ·linarith only[nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·linarith only[ut,nv,en,cz,hz,fixed,lf,xf,bad,rb,zp,ez,ezr,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ez,ezr,erz,zeroC]
    ·linarith only[nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·linarith only[nv,rn,en,cz,tight,floor,lf,xf,bad,rb,zp,ez,ezr,erz,zeroC]
  ·linarith only[ut,nb,so,ii,cz,pn,uk,uv,lf,xf,bad,zp,ez,kwz,zeroC]
  ·rcases fixed with fixed|fixed
   ·linarith only[ut,nb,so,ii,cz,pn,uk,fixed,lf,xf,bad,zp,ez,kwz,zeroC]
   ·rcases hv with hv|hv
    ·linarith only[ii,cz,hv,pn,au,uk,fixed,lf,xf,bad,zp,ez,kz,kwz,zeroC]
    ·linarith only[ut,ii,cz,hv,pn,au,lf,xf,bad,zp,ez,kz,kwz,zeroC]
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
  have hpos:(0:ℤ)<1024:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fyU:-6*1024≤yW∨ -6*1024+4*(k-r+w)≤yW:=by clear * - wu;omega
  have f0x:2*1024≤g∨4*(k-r+w)≤1024-1∨1024+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2549682875)*v+(570175126)*k+(1500100120)*(r-u)+(-2069874966)*e+(-311064088)*(w-u)+(469197217)*c+(20000120)*e+(50368312)*p+(81797245)*T+(-922914228)*g+(10)*z+(90344327)*L+(39596746)*xT+(2427083)*yT+70484769*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,nv,hiv,eu,cz,pn,uk,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,nv,hiv,eu,cz,pn,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,nv,hiv,eu,cz,pn,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,eu,cz,we,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,ii,hiv,eu,cz,we,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,nv,hiv,eu,cz,pn,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,nv,hiv,eu,cz,pn,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,eu,cz,we,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,ii,hiv,eu,cz,we,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
  ·rcases fy with fy|fy|fy|fy|fy
   ·rcases fyU with fyU|fyU
    ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·rcases fx with fx|fx|fx
    ·rcases fyU with fyU|fyU
     ·rcases f0x with f0x|f0x|f0x|f0x
      ·linarith only[ut,nb,so,nv,hiv,an,eu,pn,au,lf,xf,bad,cm,ff,fx,zp,f0x,fy,fyU]
      ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,lf,xf,bad,gh,ff,zp,f0x,fy,fyU]
      ·linarith only[fx,f0x]
      ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,lf,bad,gh,ff,fx,zp,f0x,fy,fyU]
     ·rcases f0x with f0x|f0x|f0x|f0x
      ·linarith only[ut,nb,so,nv,hiv,an,eu,pn,au,lf,xf,bad,cm,ff,fx,zp,f0x,fy,fyU]
      ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,lf,xf,bad,gh,ff,zp,f0x,fy,fyU]
      ·linarith only[fx,f0x]
      ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,lf,bad,gh,ff,fx,zp,f0x,fy,fyU]
    ·linarith only[fx,fy]
    ·linarith only[fx,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[fx,fy]
    ·rcases fyU with fyU|fyU
     ·linarith only[ut,nb,so,hiv,an,eu,cz,we,pn,au,xf,bad,gh,ff,fx,zp,fy,fyU]
     ·linarith only[ut,nb,so,hiv,an,eu,cz,we,pn,au,xf,bad,gh,ff,fx,zp,fy,fyU]
    ·rcases fyU with fyU|fyU
     ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,xf,bad,gh,ff,fx,zp,fy,fyU]
     ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,xf,bad,gh,ff,fx,zp,fy,fyU]
   ·rcases fyU with fyU|fyU
    ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·rcases fyU with fyU|fyU
    ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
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
  have hpos:(0:ℤ)<1024:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2549682875)*v+(570175126)*k+(1500100120)*(r-u)+(-2069874966)*e+(-311064088)*(w-u)+(469197217)*c+(20000120)*e+(50368312)*p+(81797245)*T+(-922914228)*g+(10)*z+(90344327)*L+(39596746)*xT+(2427083)*yT+70484769*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,nv,hiv,an,eu,pn,au,bad,cm,nw,nl,zp,nm,ml,mx,my,mz]
   ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,bad,gh,nw,zp,nm,mx,mz]
   ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,hiv,rn,hs,an,eu,cz,pn,au,bad,gh,nw,zp,nm,ml,mx,mz]
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,nv,hiv,eu,pn,uv,bad,cm,nw,zp,nm,ml,mx,mg,my,mz]
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,hiv,rn,eu,pn,ue,bad,rb,cm,nw,zp,mx,mg,my,mz]
   ·linarith only[ut,nb,so,hiv,eu,cz,pn,ul,uv,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,hiv,eu,cz,pn,ul,uv,bad,gh,nw,zp,nm,mx,mz]
   ·rcases mg with mg|mg
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,ul,uv,bad,nw,zp,nm,ml,mx,mg,mz]
    ·linarith only[gh,mg,mz]
   ·rcases mg with mg|mg
    ·linarith only[ut,nb,so,nv,hiv,eu,pn,uv,bad,cm,nw,zp,nm,ml,mx,mg,mz]
    ·rcases my with my|my
     ·linarith only[un,ut,nb,so,ii,hiv,eu,pn,ue,bad,cm,nw,zp,mg,my,mz]
     ·linarith only[un,ut,nb,so,ii,hiv,eu,cz,pn,ue,bad,nw,zp,mg,my,mz]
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
  have hpos:(0:ℤ)<1024:=by omega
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
  have wh:r+1≤w:=by clear * - hw;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2549682875)*v+(570175126)*k+(1500100120)*(r-u)+(-2069874966)*e+(-311064088)*(w-u)+(469197217)*c+(20000120)*e+(50368312)*p+(81797245)*T+(-922914228)*g+(10)*z+(90344327)*L+(39596746)*xT+(2427083)*yT+70484769*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·linarith only[ut,nb,so,nv,hiv,an,eu,we,w2,pn,au,lf,xf,bad,cm,zp,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,we,pn,au,xf,bad,gh,zp,ma]
  ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,we,pn,au,lf,xf,bad,gh,zp,ma]
  ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,we,pn,au,bad,gh,zp,ma]
  ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,we,pn,au,lf,bad,gh,zp,ma]
  ·rcases fixed with fixed|fixed
   ·rcases lit0 with lit0|lit0|lit0
    ·linarith only[fixed,lit0]
    ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,lit0,xf,bad,cm,zp,ma]
    ·rcases lit2 with lit2|lit2|lit2|lit2
     ·linarith only[fixed,lit2]
     ·linarith only[ut,nv,eu,cz,we,w2,au,fixed,lit0,lit2,xf,bad,zp,ma]
     ·linarith only[ut,hiv,eu,cz,we,w2,w5,fixed,lit0,lit2,xf,bad,zp,ma]
     ·linarith only[ut,nv,hiv,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,an,eu,w2,w5,au,fixed,fixed67,xf,bad,cm,zp,ma]
    ·linarith only[nv,hiv,eu,we,w2,w5,au,floor,fixed67,xf,bad,cm,zp,ma]
  ·rcases fixed with fixed|fixed
   ·rcases lit0 with lit0|lit0|lit0
    ·linarith only[fixed,lit0]
    ·linarith only[ut,nv,hiv,eu,we,w2,w5,au,lit0,lf,xf,bad,cm,zp,ma]
    ·linarith only[ut,hiv,eu,cz,we,w2,w5,au,uv,lit0,lf,xf,bad,zp,ma]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,an,eu,w2,w5,au,fixed,fixed67,lf,xf,bad,cm,zp,ma]
    ·linarith only[nv,hiv,eu,we,w2,w5,au,floor,fixed67,lf,xf,bad,cm,zp,ma]
  ·linarith only[ut,nv,hiv,eu,we,w2,w5,au,floor,lf,xf,bad,cm,zp,ma]
set_option maxHeartbeats 85000000 in
theorem payG1024e72 : TriEligible72 .e .psi 1024 ⟨1005001000,654012492,-2997499500,364943476,1500100120,-1864643316,-284218056,0,321713221,3020000120,49542523,79939103,-836609402,10,82522115,0,1251163⟩ 64189543 27555876:=by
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
  have hpos:(0:ℤ)<1024:=by omega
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
  have bad:0≤ -1-((1005001000)*(i-b)+(654012492)*b+(-2997499500)*v+(364943476)*k+(1500100120)*(r-u)+(-1864643316)*e+(-284218056)*(w-u)+(321713221)*c+(49542523)*p+(79939103)*T+(10)*z+(82522115)*L+(1251163)*yT+27555876*yV+64189543*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,bi,so,ii,nv,cz,gap,pn,bad,zp,ezr,erz,zeroC]
   ·linarith only[un,ut,bi,ii,nv,cz,gap,pn,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fixed,zpay]
    ·linarith only[ut,bi,nv,en,cz,tight,pn,fixed,lf,bad,zpay,zp,ez,erz,zeroC]
    ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
     ·linarith only[fixed,zero67]
     ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
     ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
      ·linarith only[fixed,zero67plus]
      ·linarith only[ut,bi,ii,hiv,lim,cz,uv,lf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,en,lim,cz,fixed,lf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,hiv,rn,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,bi,hiv,en,cz,hz,fixed,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,hiv,rn,lim,cz,hz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,bi,hiv,rn,lim,cz,hz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
     ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
      ·linarith only[fixed,zero67plus]
      ·linarith only[ut,bi,hiv,rn,lim,cz,lf,bad,zpay,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·linarith only[un,ut,bi,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,en,lim,cz,fixed,lf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,hiv,rn,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,en,lim,cz,lf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,en,lim,cz,lf,bad,zero67plus,zp,ezr,erz,zeroC]
     ·rcases za with za|za|za
      ·linarith only[fixed,za]
      ·linarith only[un,ut,bi,hiv,rn,lim,cz,lf,bad,za,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,bi,nv,hiv,cz,hz,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,bi,hiv,rn,lim,cz,hz,lf,bad,zero67,zp,ez,ezr,erz,zeroC]
     ·linarith only[ut,bi,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[bi,nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
    ·linarith only[bi,nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fixed,zpay]
    ·linarith only[ut,bi,nv,en,cz,tight,pn,fixed,lf,bad,zpay,zp,ez,erz,zeroC]
    ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
     ·linarith only[fixed,zero67]
     ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
     ·linarith only[ut,bi,nv,hiv,en,lim,cz,fixed,lf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,bi,hiv,rn,lim,cz,lf,bad,zero67,zp,ez,ezr,erz,zeroC]
     ·linarith only[ut,bi,nv,hiv,rn,cz,hz,tight,lf,bad,zero67,zp,ez,ezr,zeroC]
     ·linarith only[ut,bi,hiv,rn,lim,cz,hz,lf,bad,zero67,zp,ez,ezr,erz,zeroC]
     ·linarith only[ut,bi,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[bi,nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
    ·linarith only[bi,nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
  ·linarith only[bi,nv,rn,en,cz,tight,floor,lf,bad,rb,zp,ez,ezr,erz,zeroC]
  ·linarith only[ut,bi,so,cz,pn,au,uk,uv,floor,lf,bad,zp,ez,kwz,zeroC]
  ·linarith only[ut,bi,so,cz,pn,au,uk,uv,floor,lf,bad,zp,ez,kwz,zeroC]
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
  have hpos:(0:ℤ)<1024:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  simp only[jetSpec72,skipSpec] at wv
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fyU:-6*1024≤yW∨ -6*1024+4*(k-r+w)≤yW:=by clear * - wu;omega
  have fyV:-4*1024≤yV:=by clear * - wv;omega
  have f0x:2*1024≤g∨4*(k-r+w)≤1024-1∨1024+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(654012492)*b+(-2997499500)*v+(364943476)*k+(1500100120)*(r-u)+(-1864643316)*e+(-284218056)*(w-u)+(321713221)*c+(3020000120)*e+(49542523)*p+(79939103)*T+(-836609402)*g+(10)*z+(82522115)*L+(1251163)*yT+27555876*yV+64189543*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,bi,so,nv,hiv,cz,isrc,pn,uv,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,bi,so,nv,hiv,cz,isrc,pn,uv,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,bi,so,en,cz,we,isrc,pn,uv,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,bi,so,hiv,cz,we,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,bi,ii,hiv,cz,we,isrc,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,bi,so,hiv,cz,isrc,pn,au,uk,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,bi,so,nv,hiv,cz,isrc,pn,uv,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,bi,so,nv,hiv,cz,isrc,pn,uv,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,bi,so,en,cz,we,isrc,pn,uv,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,bi,ii,hiv,cz,we,isrc,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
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
     ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
     ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
   ·rcases fyU with fyU|fyU
    ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
   ·rcases fyU with fyU|fyU
    ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[un,bi,ii,hiv,cz,we,isrc,au,floor,lf,bad,rb,gh,ff,zp,fy,fyU,fyV]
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
  have hpos:(0:ℤ)<1024:=by omega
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
  have bad:0≤ -1-((1005001000)*(i-b)+(654012492)*b+(-2997499500)*v+(364943476)*k+(1500100120)*(r-u)+(-1864643316)*e+(-284218056)*(w-u)+(321713221)*c+(3020000120)*e+(49542523)*p+(79939103)*T+(-836609402)*g+(10)*z+(82522115)*L+(1251163)*yT+27555876*yV+64189543*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,bi,so,nv,rn,an,en,isrc,pn,au,bad,cm,nw,zp,nm,ml,my,mz]
   ·linarith only[ut,bi,so,nv,an,en,cz,isrc,pn,au,bad,gh,nw,zp,nm,ml,mz]
   ·linarith only[ut,bi,so,nv,an,en,cz,isrc,pn,au,bad,gh,nw,zp,nm,mz]
   ·linarith only[ut,bi,so,nv,an,en,cz,isrc,pn,au,bad,gh,nw,zp,nm,ml,mz]
   ·linarith only[bi,so,rn,en,cz,isrc,pn,au,uv,floor,bad,rb,cm,nw,zp,nm,ml,mz]
  ·rcases mg with mg|mg
   ·rcases my with my|my
    ·rcases mz with mz|mz|mz|mz|mz
     ·linarith only[my,mz]
     ·linarith only[ut,bi,so,nv,hiv,cz,isrc,pn,uv,bad,gh,nk,zp,nm,ml,mz]
     ·linarith only[ut,bi,so,nv,hiv,cz,isrc,pn,uv,bad,gh,nk,zp,nm,mz]
     ·rcases hv with hv|hv
      ·rcases fixed with fixed|fixed
       ·linarith only[ut,bi,so,hiv,cz,hv,isrc,pn,fixed,bad,nk,zp,nm,ml,mg,mz]
       ·rcases lt_or_ge (w) (342) with csplit0|csplit0
        ·rcases fixed67 with fixed67|fixed67
         ·linarith only[ut,bi,so,hiv,cz,hv,isrc,pn,fixed67,bad,zp,nm,ml,mg,mz,csplit0]
         ·linarith only[bi,en,cz,hv,isrc,pn,au,uv,fixed67,bad,nk,zp,nm,ml,mg,mz,csplit0]
        ·linarith only[ut,so,nv,hiv,isrc,pn,uv,bad,cm,nk,nw,zp,my,mz,csplit0]
      ·rcases lt_or_ge (((r-e)/2)) (256) with csplit1|csplit1
       ·linarith only[ut,bi,hiv,eu,cz,stepR,hv,pn,au,bad,nk,zp,nm,ml,mg,mz,csplit1]
       ·linarith only[ut,bi,ii,stepR,hv,isrc,pn,au,bad,cm,nk,nw,zp,my,mz,csplit1]
     ·linarith only[ut,bi,so,nv,hiv,isrc,pn,uv,bad,cm,nk,zp,nm,mg,my,mz]
    ·linarith only[ut,bi,so,nv,hiv,cz,isrc,pn,uv,bad,gh,nk,zp,nm,ml,mg,my]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[bi,so,rn,en,isrc,pn,au,uv,floor,bad,rb,cm,nw,zp,mg,my,mz]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·rcases my with my|my
     ·linarith only[ut,bi,so,ii,rn,isrc,pn,ur,ue,bad,cm,nw,zp,mg,my,mz]
     ·linarith only[ut,bi,so,ii,rn,cz,isrc,pn,ur,ue,bad,nw,zp,nm,mg,my,mz]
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
  have hpos:(0:ℤ)<1024:=by omega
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
  have bad:0≤ -1-((1005001000)*(i-b)+(654012492)*b+(-2997499500)*v+(364943476)*k+(1500100120)*(r-u)+(-1864643316)*e+(-284218056)*(w-u)+(321713221)*c+(3020000120)*e+(49542523)*p+(79939103)*T+(-836609402)*g+(10)*z+(82522115)*L+(1251163)*yT+27555876*yV+64189543*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·linarith only[ut,bi,so,nv,an,en,we,w2,pn,au,lf,bad,cm,isrc,zp,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,lf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,an,en,cz,we,pn,au,floor,bad,gh,isrc,zp,ma]
  ·rcases lt_or_ge (w) (1127) with csplit1|csplit1
   ·linarith only[un,ut,bi,ii,an,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit1]
   ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit1]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (w) (1229) with csplit3|csplit3
    ·linarith only[un,ut,bi,ii,an,cz,we,pn,au,bad,gh,isrc,zp,ma,csplit3]
    ·rcases lt_or_ge (k) (615) with csplit4|csplit4
     ·rcases lt_or_ge (i) (1) with csplit5|csplit5
      ·linarith only[nb,so,nv,csplit3,csplit5,csplit4]
      ·rcases lt_or_ge (k) (614) with csplit12|csplit12
       ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit12]
       ·linarith only[un,ut,bi,cz,hv,we,pn,au,bad,gh,isrc,zp,ma,csplit5,csplit12]
     ·rcases fixed with fixed|fixed
      ·linarith only[ut,bi,ii,hv,pn,fixed,bad,cm,isrc,zp,ma,csplit3,csplit4]
      ·rcases lt_or_ge (u) (1) with csplit2|csplit2
       ·rcases lt_or_ge ((T/4)) (1) with csplit0|csplit0
        ·linarith only[bi,ii,hv,we,tu,fixed,bad,cm,isrc,zp,ma,csplit3,csplit2,csplit0,csplit4]
        ·linarith only[bi,ii,hv,pn,tu,bad,cm,isrc,zp,ma,csplit3,csplit2,csplit0,csplit4]
       ·linarith only[ut,nb,so,nv,en,cz,we,pn,au,bad,gh,isrc,zp,ma,csplit2]
   ·linarith only[ut,nb,so,ii,cz,hv,we,pn,au,bad,gh,isrc,zp,ma]
  ·rcases lt_or_ge (k) (668) with csplit13|csplit13
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (u) (1) with csplit2|csplit2
     ·rcases lt_or_ge (k) (666) with csplit15|csplit15
      ·rcases lt_or_ge (i) (1) with csplit5|csplit5
       ·linarith only[nb,so,nv,an,we,gh,ma,csplit15,csplit5]
       ·rcases lt_or_ge (k) (665) with csplit16|csplit16
        ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit16]
        ·rcases lt_or_ge (w) (1332) with csplit11|csplit11
         ·linarith only[an,we,gh,ma,csplit15,csplit11]
         ·linarith only[ut,so,hv,pn,lf,bad,cm,isrc,zp,ma,csplit5,csplit16,csplit11,csplit2]
      ·rcases lt_or_ge (e) (1) with csplit9|csplit9
       ·rcases lt_or_ge (((r-e)/2)) (359) with csplit10|csplit10
        ·linarith only[an,stepR,we,gh,ma,csplit15,csplit9,csplit10]
        ·rcases fixed with fixed|fixed
         ·linarith only[ut,bi,so,ii,en,stepR,hv,pn,fixed,lf,bad,cm,zp,ma,csplit10]
         ·rcases lt_or_ge ((T/4)) (1) with csplit0|csplit0
          ·linarith only[bi,ii,hv,we,au,tu,fixed,lf,bad,cm,isrc,zp,ma,csplit15,csplit2,csplit0]
          ·linarith only[bi,so,ii,en,stepR,hv,pn,tu,lf,bad,cm,zp,ma,csplit2,csplit0,csplit10]
       ·linarith only[ut,bi,ii,an,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit15,csplit9]
     ·linarith only[ut,nb,so,nv,en,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit2]
    ·linarith only[hv,we,gh,ma,csplit13]
   ·linarith only[un,ut,bi,ii,hiv,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit13]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[bi,nv,en,we,w2,w5,au,floor,fixed67,bad,cm,isrc,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases lit2 with lit2|lit2|lit2|lit2
     ·linarith only[fixed,lit2]
     ·rcases lt_or_ge (w) (1366) with csplit17|csplit17
      ·linarith only[un,ut,bi,ii,an,cz,we,au,lit0,bad,gh,isrc,zp,ma,csplit17]
      ·rcases lt_or_ge (v) (1) with csplit18|csplit18
       ·linarith only[ut,bi,hiv,eu,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit17,csplit18]
       ·linarith only[ut,bi,hiv,we,w2,fixed,lit0,lit2,bad,cm,isrc,zp,ma,csplit18]
     ·rcases hv with hv|hv
      ·linarith only[ut,bi,eu,hv,we,w2,w5,fixed,lit0,lit2,bad,cm,zp,ma]
      ·linarith only[ut,bi,eu,hv,we,w2,w5,fixed,lit0,lit2,bad,cm,zp,ma]
     ·linarith only[ut,bi,nv,en,we,w2,w5,au,lit2,bad,cm,isrc,zp,ma]
    ·linarith only[bi,nv,hiv,we,w2,w5,au,fixed,lit0,bad,cm,isrc,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases lit2 with lit2|lit2|lit2|lit2
     ·linarith only[fixed,lit2]
     ·rcases lt_or_ge (w) (1366) with csplit17|csplit17
      ·linarith only[ut,bi,an,cz,we,w2,au,lit0,lit2,bad,gh,isrc,zp,ma,csplit17]
      ·rcases lt_or_ge (v) (1) with csplit18|csplit18
       ·linarith only[ut,bi,eu,we,w5,fixed,lit0,lit2,bad,cm,zp,ma,csplit17,csplit18]
       ·linarith only[ut,bi,hiv,eu,we,w2,fixed,lit0,lit2,bad,cm,zp,ma,csplit18]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (i) (1) with csplit5|csplit5
       ·linarith only[ut,bi,hv,we,w2,w5,fixed,lit0,lit2,bad,cm,zp,ma,csplit5]
       ·linarith only[eu,hv,lit2,csplit5]
      ·rcases lt_or_ge (i) (1) with csplit5|csplit5
       ·linarith only[ut,bi,cz,hv,we,w2,w5,fixed,lit0,lit2,bad,zp,ma,csplit5]
       ·linarith only[hiv,eu,lit2,csplit5]
     ·linarith only[ut,bi,nv,en,we,w2,w5,au,lit2,bad,cm,isrc,zp,ma]
    ·linarith only[bi,hiv,we,w2,w5,au,uv,fixed,lit0,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[bi,nv,en,we,w2,w5,au,floor,fixed67,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,bi,nv,hiv,we,w2,w5,au,lit0,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,bi,hiv,we,w2,w5,au,uv,lit0,lf,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·linarith only[bi,nv,hiv,we,w2,w5,au,floor,fixed,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,bi,nv,hiv,we,w2,w5,au,lit0,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,bi,hiv,we,w2,w5,au,uv,lit0,lf,bad,cm,isrc,zp,ma]
set_option maxHeartbeats 85000000 in
theorem payG1024z72 : TriEligible72 .z .psi 1024 ⟨931322960,362848216,-2997499500,524785342,1500100120,-2024485182,-12135521,0,611187452,3020000120,52148922,83910347,-1232237676,10,142898772,114945601,15422⟩ 4994956 0:=by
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
  have hpos:(0:ℤ)<1024:=by omega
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
  have negx:4*(k-r+w)≤ -1024-1∨1-1024≤4*(k-r+w)∨ -1024≤xT∨0≤yW:=by clear * - wu hpos;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((931322960)*(i-b)+(362848216)*b+(-2997499500)*v+(524785342)*k+(1500100120)*(r-u)+(-2024485182)*e+(-12135521)*(w-u)+(611187452)*c+(52148922)*p+(83910347)*T+(10)*z+(142898772)*L+(114945601)*xT+(15422)*yT+4994956*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,bi,so,ii,nv,cz,gap,pn,bad,zp,ezr,zeroC]
   ·linarith only[un,ut,bi,nv,cz,gap,pn,bad,zp,ez,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fixed,zpay]
    ·linarith only[ut,bi,nv,en,cz,tight,pn,fixed,lf,xf,bad,zpay,zp,ez,erz,zeroC]
    ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
     ·linarith only[fixed,zero67plus]
     ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,xf,bad,zpay,zero67plus,zp,ez,ezr,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[un,ut,bi,hiv,rn,cz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,erz,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[ut,bi,nv,hiv,rn,lim,cz,lf,xf,bad,za,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,bi,nv,hiv,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,lim,cz,hz,lf,xf,bad,zero67,zp,ez,ezr,zeroC]
     ·linarith only[ut,bi,nv,hiv,en,lim,cz,fixed,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
     ·linarith only[ut,bi,hiv,rn,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,bi,nv,hiv,cz,hz,fixed,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[ut,bi,nv,hiv,rn,lim,cz,lf,xf,bad,za,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,bi,nv,hiv,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,cz,hz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,lim,cz,hz,lf,xf,bad,zero67,zp,ez,ezr,zeroC]
     ·linarith only[ut,bi,nv,hiv,rn,lim,cz,hz,lf,xf,bad,zero67plus,zp,ez,ezr,zeroC]
     ·linarith only[ut,bi,nv,hiv,rn,lim,cz,hz,lf,xf,bad,zero67plus,zp,ez,ezr,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[bi,nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
    ·linarith only[bi,nv,hiv,rn,en,cz,tight,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·linarith only[bi,nv,rn,en,cz,tight,floor,lf,xf,bad,rb,zp,ez,ezr,erz,zeroC]
  ·linarith only[bi,nv,rn,en,cz,tight,floor,lf,xf,bad,rb,zp,ez,ezr,erz,zeroC]
  ·rcases hv with hv|hv
   ·rcases negx with negx|negx|negx|negx
    ·linarith only[zeroC,negx]
    ·linarith only[zeroC,negx]
    ·rcases neg with neg|neg
     ·linarith only[ut,bi,so,nv,cz,neg,pn,au,uk,floor,lf,bad,zp,ez,zeroC,negx]
     ·linarith only[ut,bi,so,cz,neg,pn,au,uk,uv,floor,lf,bad,zp,ez,zeroC,negx]
    ·rcases neg with neg|neg
     ·rcases fixed with fixed|fixed
      ·linarith only[ut,so,ii,nv,cz,neg,pn,uk,fixed,lf,xf,bad,zp,ez,zeroC,negx]
      ·rcases source with source|source
       ·rcases fZ with fZ|fZ
        ·linarith only[so,nv,an,cz,source,neg,pn,uk,fixed,lf,xf,bad,fZ,zp,ez,zeroC,negx]
        ·linarith only[bi,so,ii,nv,cz,neg,pn,uk,lf,xf,bad,fZ,zp,ez,zeroC,negx]
       ·linarith only[ut,bi,so,nv,cz,source,neg,pn,uk,lf,xf,bad,zp,ez,zeroC,negx]
     ·rcases fixed with fixed|fixed
      ·linarith only[ut,bi,so,ii,cz,hv,neg,pn,fixed,lf,xf,bad,zp,ez,zeroC,negx]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[so,nv,an,cz,neg,pn,au,uk,fixed,fixed67,lf,xf,bad,zp,ez,zeroC,negx]
       ·linarith only[bi,ii,cz,hv,neg,pn,au,uk,fixed,fixed67,lf,xf,bad,zp,ez,zeroC,negx]
   ·rcases negx with negx|negx|negx|negx
    ·linarith only[zeroC,negx]
    ·linarith only[zeroC,negx]
    ·rcases neg with neg|neg
     ·rcases fZ with fZ|fZ
      ·rcases za with za|za|za
       ·linarith only[fZ,za]
       ·linarith only[hv,neg,za]
       ·linarith only[hv,neg,za,zeroC]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[fixed67,fZ]
       ·linarith only[ut,so,ii,nv,cz,neg,pn,au,uk,fixed67,lf,bad,zp,ez,zeroC,negx]
     ·linarith only[ut,bi,so,ii,cz,hv,neg,pn,au,uk,lf,bad,zp,ez,zeroC,negx]
    ·rcases vc2 with vc2|vc2|vc2
     ·rcases neg with neg|neg
      ·rcases fZ with fZ|fZ
       ·rcases za with za|za|za
        ·linarith only[fZ,za]
        ·linarith only[hv,neg,za]
        ·linarith only[hv,neg,za,zeroC]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[fixed67,fZ]
        ·linarith only[bi,so,ii,cz,hv,neg,pn,au,fixed67,lf,xf,bad,zp,ez,zeroC,negx]
      ·linarith only[ut,bi,ii,cz,hv,neg,vc2,pn,au,lf,xf,bad,zp,ez,zeroC,negx]
     ·rcases za with za|za|za
      ·rcases fZ with fZ|fZ
       ·linarith only[fZ,za]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[fixed67,fZ]
        ·linarith only[bi,so,ii,cz,hv,vc2,pn,au,fixed67,lf,xf,bad,zp,ez,zeroC,negx]
      ·linarith only[hv,vc2,za]
      ·linarith only[hv,vc2,za,zeroC]
     ·linarith only[ut,bi,ii,cz,hv,vc2,pn,au,lf,xf,bad,zp,ez,kz,zeroC,negx]
  ·linarith only[ut,bi,so,cz,pn,au,uk,uv,floor,lf,xf,bad,zp,ez,kwz,zeroC]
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
  have hpos:(0:ℤ)<1024:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fyU:-6*1024≤yW∨ -6*1024+4*(k-r+w)≤yW:=by clear * - wu;omega
  have f0x:2*1024≤g∨4*(k-r+w)≤1024-1∨1024+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((931322960)*(i-b)+(362848216)*b+(-2997499500)*v+(524785342)*k+(1500100120)*(r-u)+(-2024485182)*e+(-12135521)*(w-u)+(611187452)*c+(3020000120)*e+(52148922)*p+(83910347)*T+(-1232237676)*g+(10)*z+(142898772)*L+(114945601)*xT+(15422)*yT+4994956*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,bi,so,hiv,cz,isrc,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,bi,so,nv,hiv,cz,isrc,pn,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,bi,so,nv,hiv,cz,isrc,pn,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,bi,so,hiv,cz,we,isrc,pn,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,bi,hiv,cz,we,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,bi,so,hiv,cz,isrc,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,bi,so,nv,hiv,cz,isrc,pn,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,bi,so,nv,hiv,cz,isrc,pn,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,bi,so,hiv,cz,we,isrc,pn,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,bi,hiv,cz,we,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,bi,so,nv,an,en,cz,isrc,pn,au,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·rcases fx with fx|fx|fx
     ·rcases f0x with f0x|f0x|f0x|f0x
      ·linarith only[ut,bi,so,nv,an,en,isrc,pn,au,lf,xf,bad,cm,ff,fx,zp,f0x,fy,fyU]
      ·linarith only[ut,bi,so,nv,an,en,cz,isrc,pn,au,lf,xf,bad,gh,ff,zp,f0x,fy,fyU]
      ·linarith only[fx,f0x]
      ·linarith only[ut,bi,so,nv,an,en,cz,isrc,pn,au,lf,bad,gh,ff,fx,zp,f0x,fy,fyU]
     ·linarith only[fx,fy]
     ·linarith only[fx,fy]
    ·rcases fx with fx|fx|fx
     ·linarith only[fx,fy]
     ·linarith only[ut,bi,so,an,en,cz,we,isrc,pn,au,xf,bad,gh,ff,fx,zp,fy,fyU]
     ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,fx,zp,fy,fyU]
    ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,bi,so,nv,an,en,cz,isrc,pn,au,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·rcases fx with fx|fx|fx
     ·rcases f0x with f0x|f0x|f0x|f0x
      ·linarith only[ut,bi,so,nv,an,en,isrc,pn,au,lf,xf,bad,cm,ff,fx,zp,f0x,fy,fyU]
      ·linarith only[ut,bi,so,nv,an,en,cz,isrc,pn,au,lf,xf,bad,gh,ff,zp,f0x,fy,fyU]
      ·linarith only[fx,f0x]
      ·linarith only[ut,bi,so,nv,an,en,cz,isrc,pn,au,lf,bad,gh,ff,fx,zp,f0x,fy,fyU]
     ·linarith only[fx,fy]
     ·linarith only[fx,fy]
    ·rcases fx with fx|fx|fx
     ·linarith only[fx,fy]
     ·linarith only[ut,bi,so,an,en,cz,we,isrc,pn,au,xf,bad,gh,ff,fx,zp,fy,fyU]
     ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,fx,zp,fy,fyU]
    ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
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
  have hpos:(0:ℤ)<1024:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have shift0:=shift rfl
  have gdiv:g=1024*(g/1024):=by clear * - hg;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lowZ:2*1024≤g∨L≤ -1∨2*1024≤L:=by clear * - shift0 step;omega
  have hghZ:2*1024≤g∨L≤4*1024-1∨6*1024≤L:=by clear * - shift0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((931322960)*(i-b)+(362848216)*b+(-2997499500)*v+(524785342)*k+(1500100120)*(r-u)+(-2024485182)*e+(-12135521)*(w-u)+(611187452)*c+(3020000120)*e+(52148922)*p+(83910347)*T+(-1232237676)*g+(10)*z+(142898772)*L+(114945601)*xT+(15422)*yT+4994956*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases lowZ with lowZ|lowZ|lowZ
   ·rcases my with my|my
    ·linarith only[lowZ,my]
    ·linarith only[ut,bi,so,nv,an,en,isrc,pn,au,bad,cm,nw,nl,zp,lowZ,nm,ml,mx,my]
   ·linarith only[nl,lowZ]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[ut,bi,so,nv,an,en,isrc,pn,au,bad,cm,nw,zp,lowZ,nm,ml,mx,my,mz]
    ·linarith only[ut,bi,so,nv,an,en,cz,isrc,pn,au,bad,gh,nw,zp,lowZ,nm,mx,mz]
    ·linarith only[ut,bi,so,nv,an,en,cz,isrc,pn,au,bad,gh,nw,zp,lowZ,nm,mx,mz]
    ·linarith only[ut,bi,so,nv,an,en,cz,isrc,pn,au,bad,gh,nw,zp,nm,ml,mx,mz]
    ·linarith only[ut,bi,so,nv,an,en,cz,isrc,pn,au,bad,gh,nw,zp,nm,ml,mx,mz]
  ·rcases mg with mg|mg
   ·rcases fixed67 with fixed67|fixed67
    ·rcases mz with mz|mz|mz|mz|mz
     ·rcases my with my|my
      ·linarith only[my,mz]
      ·linarith only[ut,bi,so,hiv,isrc,pn,uv,fixed67,bad,cm,nk,zp,nm,ml,mx,mg,my,mz]
     ·linarith only[ut,bi,so,hiv,cz,isrc,pn,uv,fixed67,bad,gh,nk,zp,nm,ml,mx,mz]
     ·linarith only[ut,bi,so,hiv,cz,isrc,pn,uv,fixed67,bad,gh,nk,zp,nm,mx,mz]
     ·linarith only[ut,bi,so,hiv,cz,isrc,pn,uv,fixed67,bad,nk,zp,nm,ml,mx,mg,mz]
     ·linarith only[ut,bi,so,hiv,isrc,pn,uv,fixed67,bad,cm,nk,zp,nm,ml,mx,mg,mz]
    ·rcases mz with mz|mz|mz|mz|mz
     ·rcases my with my|my
      ·linarith only[my,mz]
      ·linarith only[ut,so,nv,hiv,isrc,pn,au,uv,fixed67,bad,cm,nk,zp,nm,ml,mx,mg,my,mz]
     ·linarith only[ut,so,nv,hiv,cz,isrc,pn,au,uv,fixed67,bad,gh,nk,zp,nm,ml,mx,mz]
     ·linarith only[ut,so,nv,hiv,cz,isrc,pn,au,uv,fixed67,bad,gh,nk,zp,nm,mx,mz]
     ·linarith only[ut,so,nv,hiv,cz,isrc,pn,au,uv,fixed67,bad,nk,zp,nm,ml,mx,mg,mz]
     ·linarith only[ut,so,nv,hiv,isrc,pn,au,uv,fixed67,bad,cm,nk,zp,nm,ml,mx,mg,mz]
   ·rcases hghZ with hghZ|hghZ|hghZ
    ·rcases my with my|my
     ·linarith only[hghZ,my]
     ·linarith only[ut,bi,so,rn,en,isrc,pn,uv,bad,rb,cm,nk,zp,hghZ,mx,mg,my]
    ·linarith only[gh,hghZ,mg]
    ·rcases mz with mz|mz|mz|mz|mz
     ·rcases my with my|my
      ·linarith only[my,mz]
      ·linarith only[ut,bi,so,rn,en,isrc,pn,uv,bad,rb,cm,nk,zp,mx,mg,my,mz]
     ·linarith only[gh,mg,mz]
     ·linarith only[gh,mg,mz]
     ·linarith only[gh,mg,mz]
     ·rcases my with my|my
      ·linarith only[ut,bi,so,ii,rn,isrc,pn,ur,ue,bad,cm,nk,zp,hghZ,my,mz]
      ·rcases lt_or_ge ((g/1024)) (2) with csplit0|csplit0
       ·linarith only[ut,bi,so,ii,rn,isrc,pn,ur,ue,bad,gdiv,cm,nk,zp,hghZ,nm,my,mz,csplit0]
       ·linarith only[ut,bi,so,ii,rn,isrc,pn,ur,ue,bad,gdiv,cm,nk,zp,mx,mg,my,csplit0]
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
  have hpos:(0:ℤ)<1024:=by omega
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
  have bad:0≤ -1-((931322960)*(i-b)+(362848216)*b+(-2997499500)*v+(524785342)*k+(1500100120)*(r-u)+(-2024485182)*e+(-12135521)*(w-u)+(611187452)*c+(3020000120)*e+(52148922)*p+(83910347)*T+(-1232237676)*g+(10)*z+(142898772)*L+(114945601)*xT+(15422)*yT+4994956*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·linarith only[ut,bi,so,nv,an,en,we,w2,pn,au,lf,xf,bad,cm,isrc,zp,ma]
  ·linarith only[ut,bi,so,nv,an,en,cz,we,pn,au,bad,gh,isrc,zp,ma]
  ·linarith only[ut,bi,so,nv,an,en,cz,we,pn,au,lf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,bi,so,nv,an,en,cz,we,pn,au,xf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,bi,so,nv,an,en,cz,we,pn,au,lf,xf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,bi,so,nv,an,en,cz,we,pn,au,bad,gh,isrc,zp,ma]
  ·linarith only[ut,bi,so,nv,an,en,cz,we,pn,au,lf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,bi,nv,hiv,we,w2,w5,au,floor,xf,bad,cm,isrc,zp,ma]
  ·linarith only[ut,bi,nv,hiv,we,w2,w5,au,floor,lf,xf,bad,cm,isrc,zp,ma]
  ·linarith only[ut,bi,nv,hiv,we,w2,w5,au,floor,lf,xf,bad,cm,isrc,zp,ma]
set_option maxHeartbeats 85000000 in
theorem payG2048d72 : TriEligible72 .d .psi 2048 ⟨1005001000,1005001000,-2498263455,501237493,1500100120,-2000937333,-217221695,0,317647512,20000120,64163995,102330814,-993560321,10,98372489,72458258,0⟩ 61045997 8679728:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yV h lev div zero cost wu wv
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
  have hpos:(0:ℤ)<H:=by omega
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
  have gap:e≤0∨w+1≤r:=by clear * - g0 en eu;omega
  have neg:0≤w∨0≤k+w:=by clear * - n0;omega
  have vc:v≤0∨e=0∧2≤r∧w≤0:=by clear * - v0 hiv nv ii;omega
  have vc2:v≤0∨0≤w∨1≤k+w:=by clear * - v0 hiv nv ii;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have large:8*k-4*w-34-31*i≤0∨5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u):=by clear * - f2;omega
  have zpay:1≤T∨8*k-4*w-34-31*i+a+e≤ -1∨5*(8*k-4*w+a+e)-40*r+10*a-2≤3*(p+34+31*i):=by clear * - pl z0;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  have negx:4*(k-r+w)≤ -H-1∨1-H≤4*(k-r+w)∨ -H≤xT∨0≤yW:=by clear * - wu hpos;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2498263455)*v+(501237493)*k+(1500100120)*(r-u)+(-2000937333)*e+(-217221695)*(w-u)+(317647512)*c+(64163995)*p+(102330814)*T+(10)*z+(98372489)*L+(72458258)*xT+8679728*yV+61045997*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,ii,rn,hs,cz,gap,pn,bad,zp,ezr,zeroC]
   ·linarith only[un,ut,ii,nv,cz,gap,pn,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fixed,zpay]
    ·linarith only[ut,nv,en,cz,hz,tight,pn,fixed,lf,xf,bad,zpay,zp,lev,ez,zeroC]
    ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
     ·linarith only[fixed,zero67]
     ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zpay,zero67,zp,lev,ez,ezr,zeroC]
     ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
      ·linarith only[fixed,zero67plus]
      ·linarith only[ut,ii,hiv,lim,cz,uv,lf,xf,bad,zpay,zero67plus,zero67,zp,lev,ez,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,lev,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,en,lim,cz,floor,fixed,lf,xf,bad,zero67plus,zp,lev,erz,zeroC]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,lev,ez,ezr,erz,zeroC]
      ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,zero67plus,zero67,zp,lev,ezr,erz,zeroC]
      ·linarith only[ut,nv,rn,en,lim,cz,hz,lf,xf,bad,zero67plus,zp,lev,ez,ezr,zeroC]
      ·linarith only[ut,nv,rn,en,lim,cz,hz,lf,xf,bad,zero67plus,zp,lev,ez,ezr,zeroC]
     ·linarith only[ut,nv,hiv,rn,lim,cz,lf,xf,bad,zero67,zp,lev,ez,ezr,erz,zeroC]
     ·rcases za with za|za|za
      ·linarith only[fixed,za]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,za,zero67,zp,lev,ezr,zeroC]
      ·linarith only[ut,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,lev,ez,ezr,erz,zeroC]
     ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zero67,zp,lev,ez,ezr,erz,zeroC]
     ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zero67,zp,lev,ez,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,lev,ez,ezr,erz,zeroC]
    ·linarith only[nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,xf,bad,zp,lev,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·linarith only[ut,nv,en,cz,hz,tight,floor,fixed,lf,xf,bad,rb,zp,lev,ez,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,lev,ez,ezr,erz,zeroC]
    ·linarith only[nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,xf,bad,zp,lev,ezr,erz,zeroC]
  ·linarith only[nv,rn,en,cz,hz,tight,floor,lf,xf,bad,rb,zp,lev,ez,ezr,zeroC]
  ·rcases negx with negx|negx|negx|negx
   ·linarith only[zeroC,negx]
   ·linarith only[zeroC,negx]
   ·linarith only[ut,nb,so,cz,pn,au,uk,uv,floor,lf,bad,zp,lev,ez,kwz,zeroC,negx]
   ·linarith only[ut,nb,so,cz,pn,au,uk,uv,floor,lf,xf,bad,zp,lev,ez,kwz,zeroC,negx]
  ·rcases fixed with fixed|fixed
   ·linarith only[ut,nb,so,ii,cz,pn,uk,fixed,lf,xf,bad,zp,lev,ez,kwz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[un,an,cz,pn,uk,fixed,fixed67,lf,xf,bad,zp,lev,ez,kz,kwz,zeroC]
    ·linarith only[ii,cz,pn,au,uk,fixed,fixed67,lf,xf,bad,zp,lev,ez,kz,kwz,zeroC]
 ·intro k r e w a H g c b v i p T u z L xT yT yW yV h lev div gh isrc we ff fx cost wu wv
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
  have hpos:(0:ℤ)<H:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  simp only[jetSpec72,skipSpec] at wv
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fyU:-6*H≤yW∨ -6*H+4*(k-r+w)≤yW:=by clear * - wu;omega
  have fyV:-2*H≤yV:=by clear * - wv;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2498263455)*v+(501237493)*k+(1500100120)*(r-u)+(-2000937333)*e+(-217221695)*(w-u)+(317647512)*c+(20000120)*e+(64163995)*p+(102330814)*T+(-993560321)*g+(10)*z+(98372489)*L+(72458258)*xT+8679728*yV+61045997*yW):=by clear * - contra;omega
  rcases fyU with fyU|fyU
  ·rcases ff with ff|ff
   ·linarith only[ut,nb,so,nv,hiv,eu,cz,pn,uk,uv,lf,xf,bad,gh,ff,zp,lev,fyU,fyV]
   ·rcases fx with fx|fx|fx
    ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,lf,xf,bad,gh,ff,fx,zp,lev,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,an,eu,cz,we,pn,au,xf,bad,gh,ff,fx,zp,lev,fyU,fyV]
    ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,xf,bad,gh,ff,fx,zp,lev,fyU,fyV]
  ·rcases ff with ff|ff
   ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,zp,lev,fyU,fyV]
   ·rcases fx with fx|fx|fx
    ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,lf,xf,bad,gh,ff,fx,zp,lev,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,an,eu,cz,we,pn,au,xf,bad,gh,ff,fx,zp,lev,fyU,fyV]
    ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,xf,bad,gh,ff,fx,zp,lev,fyU,fyV]
 ·intro k r e w a H g c b v i p T u z L xT yT yW yV h lev gh isrc nk nw nr nl nx cost wu wv shift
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
  have hpos:(0:ℤ)<H:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have nv2:v≤0∨2≤r:=by clear * - nr nv hiv ii;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2498263455)*v+(501237493)*k+(1500100120)*(r-u)+(-2000937333)*e+(-217221695)*(w-u)+(317647512)*c+(20000120)*e+(64163995)*p+(102330814)*T+(-993560321)*g+(10)*z+(98372489)*L+(72458258)*xT+8679728*yV+61045997*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[lev,my,mz]
    ·linarith only[ut,nb,so,nv,hiv,an,eu,pn,au,bad,cm,nw,nl,zp,lev,nm,ml,mx,my,mz]
   ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,bad,gh,nw,zp,lev,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,bad,gh,nw,zp,lev,nm,mx,mz]
   ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,bad,gh,nw,zp,lev,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,hiv,rn,hs,an,eu,cz,pn,au,bad,gh,nw,zp,lev,nm,ml,mx,mz]
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[lev,my,mz]
     ·linarith only[ut,nb,so,nv,hiv,eu,pn,uv,bad,cm,nk,zp,lev,nm,ml,mx,mg,my,mz]
    ·rcases my with my|my
     ·linarith only[lev,my,mz]
     ·linarith only[ut,nb,so,hiv,rn,eu,pn,ue,bad,rb,cm,nk,zp,lev,mx,mg,my,mz]
   ·linarith only[ut,nb,so,hiv,eu,cz,pn,ul,uv,bad,gh,nk,zp,lev,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,hiv,eu,cz,pn,ul,uv,bad,gh,nk,zp,lev,nm,mx,mz]
   ·rcases mg with mg|mg
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,ul,uv,bad,nk,zp,lev,nm,ml,mx,mg,mz]
    ·linarith only[gh,lev,mg,mz]
   ·rcases mg with mg|mg
    ·linarith only[ut,nb,so,hiv,eu,pn,ul,uv,bad,cm,nk,zp,lev,nm,ml,mx,mg,mz]
    ·rcases hv with hv|hv
     ·rcases my with my|my
      ·linarith only[un,ut,nb,so,hiv,eu,hv,pn,ue,bad,cm,nk,zp,lev,mg,my,mz]
      ·linarith only[un,ut,nb,so,hiv,eu,cz,hv,pn,ue,bad,cm,nk,zp,lev,mg,my,mz]
     ·rcases nv2 with nv2|nv2
      ·rcases my with my|my
       ·linarith only[ut,eu,hv,pn,au,ue,bad,cm,nk,nv2,zp,lev,mg,my,mz]
       ·linarith only[ut,eu,cz,hv,pn,au,ue,bad,cm,nk,nv2,zp,lev,mg,my,mz]
      ·rcases my with my|my
       ·linarith only[ut,nb,so,ii,hiv,eu,pn,uv,bad,cm,nk,nv2,zp,lev,mg,my,mz]
       ·linarith only[ut,nb,so,ii,hiv,eu,cz,pn,uv,bad,cm,nk,nv2,zp,lev,mg,my,mz]
 ·intro k r e w a H g c b v i p T u z L xT yT yW yV h lev div high cost ru wu rv wv shift three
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
  have hpos:(0:ℤ)<H:=by omega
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
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2498263455)*v+(501237493)*k+(1500100120)*(r-u)+(-2000937333)*e+(-217221695)*(w-u)+(317647512)*c+(20000120)*e+(64163995)*p+(102330814)*T+(-993560321)*g+(10)*z+(98372489)*L+(72458258)*xT+8679728*yV+61045997*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·linarith only[ut,nb,so,nv,hiv,an,eu,we,w2,pn,au,lf,xf,bad,cm,zp,lev,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,lev,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,lev,ma]
  ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,we,pn,au,xf,bad,gh,zp,lev,ma]
  ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,we,pn,au,lf,xf,bad,gh,zp,lev,ma]
  ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,we,pn,au,bad,gh,zp,lev,ma]
  ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,we,pn,au,lf,bad,gh,zp,lev,ma]
  ·rcases fixed with fixed|fixed
   ·rcases lit0 with lit0|lit0|lit0
    ·linarith only[fixed,lit0]
    ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,lit0,xf,bad,cm,zp,lev,ma]
    ·rcases lit2 with lit2|lit2|lit2|lit2
     ·linarith only[fixed,lit2]
     ·linarith only[ut,nv,eu,cz,we,w2,au,fixed,lit0,lit2,xf,bad,zp,lev,ma]
     ·rcases hv with hv|hv
      ·linarith only[ut,eu,cz,hv,we,w2,w5,fixed,lit0,lit2,xf,bad,zp,lev,ma]
      ·linarith only[ut,eu,cz,hv,we,w2,w5,fixed,lit0,lit2,xf,bad,zp,lev,ma]
     ·linarith only[ut,nv,hiv,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,lev,ma]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,an,eu,w2,w5,au,fixed,fixed67,xf,bad,cm,zp,lev,ma]
    ·linarith only[nv,hiv,eu,we,w2,w5,au,floor,fixed67,xf,bad,cm,zp,lev,ma]
  ·rcases fixed with fixed|fixed
   ·rcases lit0 with lit0|lit0|lit0
    ·linarith only[fixed,lit0]
    ·linarith only[ut,nv,hiv,eu,we,w2,w5,au,lit0,lf,xf,bad,cm,zp,lev,ma]
    ·linarith only[ut,hiv,eu,cz,we,w2,w5,au,uv,lit0,lf,xf,bad,zp,lev,ma]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,an,eu,w2,w5,au,fixed,fixed67,lf,xf,bad,cm,zp,lev,ma]
    ·linarith only[nv,hiv,eu,we,w2,w5,au,floor,fixed67,lf,xf,bad,cm,zp,lev,ma]
  ·linarith only[ut,nv,hiv,eu,we,w2,w5,au,floor,lf,xf,bad,cm,zp,lev,ma]
set_option maxHeartbeats 85000000 in
theorem payG2048e72 : TriEligible72 .e .psi 2048 ⟨1005001000,1005001000,-2245760864,283564557,1500100120,-1783264397,-236859269,0,330259491,20000120,54942584,88471631,-841269147,10,83875483,13127068,0⟩ 59214817 27958493:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yV h lev div zero cost wu wv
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
  have hpos:(0:ℤ)<H:=by omega
  obtain ⟨ez,ezr,erz,kz,kwz,tight,_⟩:=h.noG zero
  obtain ⟨s0,hz,g0,n0,v0⟩:=zero
  have z0:=h.pay.zero rfl
  have za0:=h.pay.litZ rfl
  unfold Light54.SZ at za0
  have zeroC:=triZero72 hpos cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,firstTrial72,minusTrial72,jetSpec72,skipSpec] at zeroC
  have zero67:=h.zero67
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
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2245760864)*v+(283564557)*k+(1500100120)*(r-u)+(-1783264397)*e+(-236859269)*(w-u)+(330259491)*c+(54942584)*p+(88471631)*T+(10)*z+(83875483)*L+(13127068)*xT+27958493*yV+59214817*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,ii,rn,hs,cz,gap,pn,bad,zp,ezr,erz,zeroC]
   ·linarith only[un,ut,ii,nv,cz,gap,pn,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fixed,zpay]
    ·linarith only[ut,nv,en,cz,tight,pn,fixed,lf,xf,bad,zpay,zp,lev,ez,erz,zeroC]
    ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
     ·linarith only[fixed,zero67]
     ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zpay,zero67,zp,lev,ez,ezr,zeroC]
     ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,xf,bad,zero67,zp,lev,ezr,erz,zeroC]
     ·linarith only[ut,hiv,rn,lim,cz,lf,xf,bad,zero67,zp,lev,ez,ezr,erz,zeroC]
     ·rcases hv with hv|hv
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,za,zero67,zp,lev,ezr,zeroC]
       ·linarith only[ut,nv,hiv,cz,hz,fixed,lf,xf,bad,za,zero67,zp,lev,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,cz,hv,tight,fixed,lf,xf,bad,zero67,zp,lev,ez,zeroC]
     ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zero67,zp,lev,ez,ezr,erz,zeroC]
     ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zero67,zp,lev,ez,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,lev,ez,ezr,erz,zeroC]
    ·linarith only[nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,xf,bad,zp,lev,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fixed,zpay]
    ·linarith only[ut,nv,en,cz,tight,pn,fixed,lf,xf,bad,zpay,zp,lev,ez,erz,zeroC]
    ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
     ·linarith only[fixed,zero67]
     ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zpay,zero67,zp,lev,ez,ezr,zeroC]
     ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,xf,bad,zero67,zp,lev,ezr,erz,zeroC]
     ·linarith only[ut,hiv,rn,lim,cz,lf,xf,bad,zero67,zp,lev,ez,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,cz,hz,tight,lf,xf,bad,zero67,zp,lev,ezr,zeroC]
     ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zero67,zp,lev,ez,ezr,erz,zeroC]
     ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zero67,zp,lev,ez,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,lev,ez,ezr,erz,zeroC]
    ·linarith only[nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,xf,bad,zp,lev,ezr,erz,zeroC]
  ·linarith only[nv,rn,en,cz,tight,floor,lf,xf,bad,rb,zp,lev,ez,ezr,erz,zeroC]
  ·linarith only[ut,nb,so,cz,pn,au,uk,uv,floor,lf,xf,bad,zp,lev,ez,kwz,zeroC]
  ·linarith only[ut,nb,so,cz,pn,au,uk,uv,floor,lf,xf,bad,zp,lev,ez,kwz,zeroC]
 ·intro k r e w a H g c b v i p T u z L xT yT yW yV h lev div gh isrc we ff fx cost wu wv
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
  have hpos:(0:ℤ)<H:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  simp only[jetSpec72,skipSpec] at wv
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fyU:-6*H≤yW∨ -6*H+4*(k-r+w)≤yW:=by clear * - wu;omega
  have fyV:-4*H≤yV:=by clear * - wv;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2245760864)*v+(283564557)*k+(1500100120)*(r-u)+(-1783264397)*e+(-236859269)*(w-u)+(330259491)*c+(20000120)*e+(54942584)*p+(88471631)*T+(-841269147)*g+(10)*z+(83875483)*L+(13127068)*xT+27958493*yV+59214817*yW):=by clear * - contra;omega
  rcases fyU with fyU|fyU
  ·rcases ff with ff|ff
   ·linarith only[ut,nb,so,nv,hiv,eu,cz,we,pn,uv,lf,xf,bad,gh,ff,zp,lev,fyU,fyV]
   ·rcases fx with fx|fx|fx
    ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,lf,xf,bad,gh,ff,fx,zp,lev,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,an,eu,cz,we,pn,au,xf,bad,gh,ff,fx,zp,lev,fyU,fyV]
    ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,xf,bad,gh,ff,fx,zp,lev,fyU,fyV]
  ·rcases ff with ff|ff
   ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,zp,lev,fyU,fyV]
   ·rcases fx with fx|fx|fx
    ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,lf,xf,bad,gh,ff,fx,zp,lev,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,an,eu,cz,we,pn,au,xf,bad,gh,ff,fx,zp,lev,fyU,fyV]
    ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,xf,bad,gh,ff,fx,zp,lev,fyU,fyV]
 ·intro k r e w a H g c b v i p T u z L xT yT yW yV h lev gh isrc nk nw nr nl nx cost wu wv shift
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
  have hpos:(0:ℤ)<H:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have nv2:v≤0∨2≤r:=by clear * - nr nv hiv ii;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2245760864)*v+(283564557)*k+(1500100120)*(r-u)+(-1783264397)*e+(-236859269)*(w-u)+(330259491)*c+(20000120)*e+(54942584)*p+(88471631)*T+(-841269147)*g+(10)*z+(83875483)*L+(13127068)*xT+27958493*yV+59214817*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[lev,my,mz]
    ·linarith only[ut,nb,so,nv,hiv,hs,an,eu,pn,au,bad,cm,nw,zp,lev,nm,ml,mx,my,mz]
   ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,bad,gh,nw,zp,lev,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,bad,gh,nw,zp,lev,nm,mx,mz]
   ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,bad,gh,nw,zp,lev,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,hiv,rn,eu,cz,pn,au,ue,bad,rb,cm,nw,zp,lev,nm,ml,mx,mz]
  ·rcases mg with mg|mg
   ·rcases my with my|my
    ·rcases mz with mz|mz|mz|mz|mz
     ·linarith only[lev,my,mz]
     ·linarith only[ut,nb,so,nv,hiv,eu,cz,pn,uv,bad,gh,nw,zp,lev,nm,ml,mx,mz]
     ·linarith only[ut,nb,so,nv,hiv,eu,cz,pn,uv,bad,gh,nw,zp,lev,nm,mx,mz]
     ·linarith only[ut,nb,so,nv,hiv,eu,cz,pn,uv,bad,nw,zp,lev,nm,ml,mx,mg,mz]
     ·linarith only[ut,nb,so,nv,hiv,eu,pn,uv,bad,cm,nw,zp,lev,nm,mg,my,mz]
    ·linarith only[ut,nb,so,nv,hiv,eu,cz,pn,uv,bad,gh,nw,zp,lev,nm,ml,mx,mg,my]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[lev,my,mz]
     ·linarith only[ut,nb,so,hiv,rn,eu,pn,ue,bad,rb,cm,nw,zp,lev,mx,mg,my,mz]
    ·linarith only[gh,lev,mg,mz]
    ·linarith only[gh,lev,mg,mz]
    ·linarith only[gh,lev,mg,mz]
    ·rcases hv with hv|hv
     ·rcases my with my|my
      ·linarith only[un,ut,nb,so,hiv,eu,hv,pn,ue,bad,cm,nw,zp,lev,mg,my,mz]
      ·linarith only[un,ut,nb,so,hiv,eu,cz,hv,pn,ue,bad,cm,nw,zp,lev,mg,my,mz]
     ·rcases nv2 with nv2|nv2
      ·rcases my with my|my
       ·linarith only[ut,eu,hv,pn,au,ue,bad,cm,nk,nv2,zp,lev,mg,my,mz]
       ·linarith only[ut,eu,cz,hv,pn,au,ue,bad,cm,nk,nv2,zp,lev,mg,my,mz]
      ·rcases my with my|my
       ·linarith only[un,ut,nb,so,ii,eu,pn,uv,bad,cm,nw,nv2,zp,lev,mg,my,mz]
       ·linarith only[un,ut,nb,so,ii,eu,cz,pn,uv,bad,cm,nw,nv2,zp,lev,mg,my,mz]
 ·intro k r e w a H g c b v i p T u z L xT yT yW yV h lev div high cost ru wu rv wv shift three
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
  have hpos:(0:ℤ)<H:=by omega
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
  have wh:r+1≤w:=by clear * - hw;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2245760864)*v+(283564557)*k+(1500100120)*(r-u)+(-1783264397)*e+(-236859269)*(w-u)+(330259491)*c+(20000120)*e+(54942584)*p+(88471631)*T+(-841269147)*g+(10)*z+(83875483)*L+(13127068)*xT+27958493*yV+59214817*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·linarith only[ut,nb,so,nv,an,eu,we,w2,w5,pn,au,lf,xf,bad,cm,zp,lev,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,lev,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,lev,ma]
  ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,we,pn,au,xf,bad,gh,zp,lev,ma]
  ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,we,pn,au,lf,xf,bad,gh,zp,lev,ma]
  ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,we,pn,au,bad,gh,zp,lev,ma]
  ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,we,pn,au,lf,bad,gh,zp,lev,ma]
  ·rcases fixed with fixed|fixed
   ·rcases lit0 with lit0|lit0|lit0
    ·linarith only[fixed,lit0]
    ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,lit0,xf,bad,cm,zp,lev,ma]
    ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,lit0,xf,bad,cm,zp,lev,ma]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,an,eu,w2,w5,au,fixed,fixed67,xf,bad,cm,zp,lev,ma]
    ·linarith only[nv,hiv,eu,we,w2,w5,au,floor,fixed67,xf,bad,cm,zp,lev,ma]
  ·rcases fixed with fixed|fixed
   ·rcases lit0 with lit0|lit0|lit0
    ·linarith only[fixed,lit0]
    ·linarith only[ut,nv,hiv,eu,we,w2,w5,au,lit0,lf,xf,bad,cm,zp,lev,ma]
    ·linarith only[ut,hiv,eu,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,zp,lev,ma]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,an,eu,w2,w5,au,fixed,fixed67,lf,xf,bad,cm,zp,lev,ma]
    ·linarith only[nv,hiv,eu,we,w2,w5,au,floor,fixed67,lf,xf,bad,cm,zp,lev,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·linarith only[nv,hiv,eu,we,w2,w5,au,floor,fixed,lf,xf,bad,cm,zp,lev,ma]
   ·linarith only[ut,nv,hiv,eu,we,w2,w5,au,lit0,lf,xf,bad,cm,zp,lev,ma]
   ·linarith only[ut,hiv,eu,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,zp,lev,ma]
set_option maxHeartbeats 85000000 in
theorem payG2048z72 : TriEligible72 .z .psi 2048 ⟨1005001000,1005001000,-2997499500,700150040,1500100120,-2199849880,-10000000,0,672323980,20000120,42151900,69078755,-1327104898,10,163356305,98375118,4580644⟩ 1941470 24526288:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yV h lev div zero cost wu wv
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
  have hpos:(0:ℤ)<H:=by omega
  obtain ⟨ez,ezr,erz,kz,kwz,tight,_⟩:=h.noG zero
  obtain ⟨s0,hz,g0,n0,v0⟩:=zero
  have z0:=h.pay.zero rfl
  have za0:=h.pay.litZ rfl
  unfold Light54.SZ at za0
  have zeroC:=triZero72 hpos cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,firstTrial72,minusTrial72,jetSpec72,skipSpec] at zeroC
  simp only[Zero,TSpec62,psiSpec,auxSpec] at wu
  have zero67:=h.zero67
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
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
  have negx:4*(k-r+w)≤ -H-1∨1-H≤4*(k-r+w)∨ -H≤xT∨0≤yW:=by clear * - wu hpos;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(700150040)*k+(1500100120)*(r-u)+(-2199849880)*e+(-10000000)*(w-u)+(672323980)*c+(42151900)*p+(69078755)*T+(10)*z+(163356305)*L+(98375118)*xT+(4580644)*yT+24526288*yV+1941470*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,ii,rn,hs,cz,gap,pn,bad,zp,ezr,zeroC]
   ·linarith only[un,ut,ii,nv,cz,gap,pn,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fixed,zpay]
    ·linarith only[ut,nv,en,cz,hz,tight,pn,fixed,lf,xf,bad,zpay,zp,lev,ez,zeroC]
    ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
     ·linarith only[fixed,zero67]
     ·linarith only[un,ut,rn,en,lim,cz,lf,xf,bad,zpay,zero67,zp,lev,ez,ezr,zeroC]
     ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,xf,bad,zero67,zp,lev,ezr,erz,zeroC]
     ·linarith only[ut,hiv,rn,lim,cz,lf,xf,bad,zero67,zp,lev,ez,ezr,erz,zeroC]
     ·rcases za with za|za|za
      ·linarith only[fixed,za]
      ·linarith only[un,ut,hiv,rn,lim,cz,lf,xf,bad,za,zero67,zp,lev,ez,ezr,zeroC]
      ·linarith only[ut,rn,en,cz,hz,lf,xf,bad,za,zero67,zp,lev,ez,ezr,erz,zeroC]
     ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zero67,zp,lev,ez,ezr,erz,zeroC]
     ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zero67,zp,lev,ez,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,lev,ez,ezr,erz,zeroC]
    ·linarith only[nv,hiv,rn,en,cz,tight,floor,fixed67,lf,xf,bad,zp,lev,ezr,erz,zeroC]
  ·linarith only[nv,rn,en,cz,hz,tight,floor,lf,xf,bad,rb,zp,lev,ez,ezr,zeroC]
  ·linarith only[nv,rn,en,cz,tight,floor,lf,xf,bad,rb,zp,lev,ez,ezr,erz,zeroC]
  ·rcases negx with negx|negx|negx|negx
   ·linarith only[zeroC,negx]
   ·linarith only[zeroC,negx]
   ·linarith only[ut,nb,so,cz,pn,au,uk,uv,floor,lf,bad,zp,lev,ez,kwz,zeroC,negx]
   ·rcases fZ with fZ|fZ
    ·linarith only[ut,nb,so,ii,cz,pn,uk,lf,xf,bad,fZ,zp,lev,ez,kwz,zeroC,negx]
    ·rcases fixed with fixed|fixed
     ·linarith only[fixed,fZ]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[fixed67,fZ]
      ·rcases hv with hv|hv
       ·linarith only[ii,cz,hv,pn,au,uk,fixed,fixed67,lf,xf,bad,zp,lev,ez,kwz,zeroC,negx]
       ·rcases tv with tv|tv
        ·linarith only[tv,fZ]
        ·linarith only[ii,cz,hv,pn,au,tv,fixed67,lf,xf,bad,zp,lev,ez,kwz,zeroC,negx]
  ·linarith only[ut,nb,so,cz,pn,au,uk,uv,floor,lf,xf,bad,zp,lev,ez,kwz,zeroC]
 ·intro k r e w a H g c b v i p T u z L xT yT yW yV h lev div gh isrc we ff fx cost wu wv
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
  have hpos:(0:ℤ)<H:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  simp only[jetSpec72,skipSpec] at wv
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fyU:-6*H≤yW∨ -6*H+4*(k-r+w)≤yW:=by clear * - wu;omega
  have fyV:0*H≤yV:=by clear * - wv;omega
  have f0x:2*H≤g∨4*(k-r+w)≤H-1∨H+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(700150040)*k+(1500100120)*(r-u)+(-2199849880)*e+(-10000000)*(w-u)+(672323980)*c+(20000120)*e+(42151900)*p+(69078755)*T+(-1327104898)*g+(10)*z+(163356305)*L+(98375118)*xT+(4580644)*yT+24526288*yV+1941470*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,zp,lev,fy,fyU,fyV]
    ·linarith only[ut,nb,so,nv,hiv,eu,cz,pn,uv,lf,xf,bad,gh,ff,zp,lev,fy,fyU,fyV]
    ·linarith only[ut,nb,so,nv,hiv,eu,cz,pn,uv,lf,xf,bad,gh,ff,zp,lev,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,we,au,uv,floor,lf,xf,bad,gh,ff,zp,lev,fy,fyU,fyV]
    ·linarith only[ut,ii,hiv,eu,cz,we,au,uv,floor,lf,xf,bad,gh,ff,zp,lev,fy,fyU,fyV]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,zp,lev,fy,fyU,fyV]
    ·linarith only[ut,nb,so,nv,hiv,eu,cz,pn,uv,lf,xf,bad,gh,ff,zp,lev,fy,fyU,fyV]
    ·linarith only[ut,nb,so,nv,hiv,eu,cz,pn,uv,lf,xf,bad,gh,ff,zp,lev,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,we,au,uv,floor,lf,xf,bad,gh,ff,zp,lev,fy,fyU,fyV]
    ·linarith only[ut,ii,hiv,eu,cz,we,au,uv,floor,lf,xf,bad,gh,ff,zp,lev,fy,fyU,fyV]
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,lf,xf,bad,gh,ff,zp,lev,fy,fyU,fyV]
    ·rcases fx with fx|fx|fx
     ·rcases f0x with f0x|f0x|f0x|f0x
      ·rcases bucket with bucket|bucket|bucket|bucket
       ·linarith only[lev,bucket,f0x]
       ·linarith only[ut,nb,so,nv,hiv,an,eu,pn,au,lf,xf,bad,ff,fx,zp,lev,bucket,fy,fyU,fyV]
       ·linarith only[ut,nb,so,nv,hiv,an,eu,pn,au,lf,xf,bad,ff,fx,zp,lev,bucket,fy,fyU,fyV]
       ·linarith only[ut,nb,so,nv,hiv,an,eu,pn,au,lf,xf,bad,ff,fx,zp,lev,bucket,fy,fyU,fyV]
      ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,lf,xf,bad,gh,ff,zp,lev,f0x,fy,fyU,fyV]
      ·linarith only[fx,f0x]
      ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,lf,bad,gh,ff,fx,zp,lev,f0x,fy,fyU,fyV]
     ·linarith only[fx,lev,fy]
     ·linarith only[fx,lev,fy]
    ·rcases fx with fx|fx|fx
     ·linarith only[fx,lev,fy]
     ·linarith only[ut,nb,so,hiv,an,eu,cz,we,pn,au,xf,bad,gh,ff,fx,zp,lev,fy,fyU,fyV]
     ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,xf,bad,cm,ff,fx,zp,lev,fy,fyU,fyV]
    ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,xf,bad,cm,ff,zp,lev,fy,fyU,fyV]
    ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,xf,bad,cm,ff,zp,lev,fy,fyU,fyV]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,lf,xf,bad,gh,ff,zp,lev,fy,fyU,fyV]
    ·rcases fx with fx|fx|fx
     ·rcases f0x with f0x|f0x|f0x|f0x
      ·rcases bucket with bucket|bucket|bucket|bucket
       ·linarith only[lev,bucket,f0x]
       ·linarith only[ut,nb,so,nv,hiv,an,eu,pn,au,lf,xf,bad,ff,fx,zp,lev,bucket,fy,fyU,fyV]
       ·linarith only[ut,nb,so,nv,hiv,an,eu,pn,au,lf,xf,bad,ff,fx,zp,lev,bucket,fy,fyU,fyV]
       ·linarith only[ut,nb,so,nv,hiv,an,eu,pn,au,lf,xf,bad,ff,fx,zp,lev,bucket,fy,fyU,fyV]
      ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,lf,xf,bad,gh,ff,zp,lev,f0x,fy,fyU,fyV]
      ·linarith only[fx,f0x]
      ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,lf,bad,gh,ff,fx,zp,lev,f0x,fy,fyU,fyV]
     ·linarith only[fx,lev,fy]
     ·linarith only[fx,lev,fy]
    ·rcases fx with fx|fx|fx
     ·linarith only[fx,lev,fy]
     ·linarith only[ut,nb,so,hiv,an,eu,cz,we,pn,au,xf,bad,gh,ff,fx,zp,lev,fy,fyU,fyV]
     ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,xf,bad,cm,ff,fx,zp,lev,fy,fyU,fyV]
    ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,xf,bad,cm,ff,zp,lev,fy,fyU,fyV]
    ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,xf,bad,cm,ff,zp,lev,fy,fyU,fyV]
 ·intro k r e w a H g c b v i p T u z L xT yT yW yV h lev gh isrc nk nw nr nl nx cost wu wv shift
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
  have hpos:(0:ℤ)<H:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have shift0:=shift rfl
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have nv2:v≤0∨2≤r:=by clear * - nr nv hiv ii;omega
  have lowZ:2*H≤g∨L≤ -1∨2*H≤L:=by clear * - shift0 step;omega
  have hghZ:2*H≤g∨L≤4*H-1∨6*H≤L:=by clear * - shift0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(700150040)*k+(1500100120)*(r-u)+(-2199849880)*e+(-10000000)*(w-u)+(672323980)*c+(20000120)*e+(42151900)*p+(69078755)*T+(-1327104898)*g+(10)*z+(163356305)*L+(98375118)*xT+(4580644)*yT+24526288*yV+1941470*yW):=by clear * - contra;omega
  rcases lowZ with lowZ|lowZ|lowZ
  ·rcases nm with nm|nm
   ·rcases my with my|my
    ·linarith only[lev,lowZ,my]
    ·linarith only[ut,nb,so,nv,hiv,an,eu,pn,au,bad,cm,nw,nl,zp,lev,lowZ,nm,ml,mx,my]
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[lev,lowZ,my]
     ·linarith only[ut,nb,so,hiv,eu,pn,ul,uv,bad,cm,nk,zp,lev,lowZ,nm,ml,mx,mg,my]
    ·rcases my with my|my
     ·linarith only[lev,lowZ,my]
     ·linarith only[ut,nb,so,hiv,rn,eu,pn,ue,bad,rb,cm,nk,zp,lev,lowZ,mx,mg,my]
  ·linarith only[nl,lowZ]
  ·rcases nm with nm|nm
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[lev,my,mz]
     ·linarith only[ut,nb,so,nv,hiv,an,eu,pn,au,bad,cm,nw,zp,lev,lowZ,nm,ml,mx,my,mz]
    ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,bad,gh,nw,zp,lev,lowZ,nm,mx,mz]
    ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,bad,gh,nw,zp,lev,lowZ,nm,mx,mz]
    ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,bad,gh,nw,zp,lev,nm,ml,mx,mz]
    ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,pn,au,bad,gh,nw,zp,lev,nm,ml,mx,mz]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases mg with mg|mg
     ·rcases my with my|my
      ·linarith only[lev,my,mz]
      ·linarith only[ut,nb,so,nv,hiv,eu,pn,uv,bad,cm,nk,zp,lev,nm,ml,mx,mg,my,mz]
     ·rcases my with my|my
      ·linarith only[lev,my,mz]
      ·linarith only[ut,nb,so,hiv,rn,eu,pn,ue,bad,rb,cm,nk,zp,lev,mx,mg,my,mz]
    ·linarith only[ut,nb,so,nv,hiv,eu,cz,pn,uv,bad,gh,nk,zp,lev,lowZ,nm,mx,mz]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,ul,uv,bad,gh,nk,zp,lev,lowZ,nm,mx,mz]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,ul,uv,bad,gh,nk,zp,lev,nm,ml,mx,mz]
    ·rcases mg with mg|mg
     ·linarith only[ut,nb,so,hiv,eu,pn,ul,uv,bad,cm,nk,zp,lev,nm,ml,mx,mg,mz]
     ·rcases hghZ with hghZ|hghZ|hghZ
      ·rcases my with my|my
       ·linarith only[lev,hghZ,my]
       ·linarith only[ut,nb,so,hiv,rn,eu,pn,ue,bad,rb,cm,nk,zp,lev,hghZ,mx,mg,my]
      ·linarith only[hghZ,mz]
      ·rcases hv with hv|hv
       ·rcases my with my|my
        ·linarith only[un,ut,nb,so,hiv,eu,hv,pn,ue,bad,cm,nk,zp,lev,hghZ,my,mz]
        ·rcases bucket with bucket|bucket|bucket|bucket
         ·linarith only[un,ut,nb,so,hiv,eu,hv,pn,ue,bad,cm,nk,zp,lev,bucket,hghZ,mg,my,mz]
         ·linarith only[ut,nb,so,hiv,rn,eu,pn,ue,bad,rb,nk,zp,lev,bucket,mx,mg,my]
         ·linarith only[ut,nb,so,hiv,rn,eu,pn,ue,bad,rb,nk,zp,lev,bucket,mx,mg,my]
         ·linarith only[ut,nb,so,hiv,rn,eu,pn,ue,bad,rb,cm,nk,zp,lev,bucket,mx,mg,my]
       ·rcases nv2 with nv2|nv2
        ·rcases my with my|my
         ·linarith only[ut,eu,hv,pn,au,ue,bad,cm,nk,nv2,zp,lev,hghZ,my,mz]
         ·rcases bucket with bucket|bucket|bucket|bucket
          ·rcases fixed with fixed|fixed
           ·linarith only[ut,eu,hv,pn,ue,fixed,bad,cm,nk,nv2,zp,lev,bucket,hghZ,mg,my,mz]
           ·rcases fixed67 with fixed67|fixed67
            ·linarith only[eu,hv,au,ue,fixed,fixed67,bad,cm,nk,nv2,zp,lev,bucket,hghZ,mg,my,mz]
            ·linarith only[un,ii,eu,hv,pn,ue,fixed67,bad,cm,nk,nv2,zp,lev,bucket,hghZ,mg,my,mz]
          ·linarith only[ut,nb,so,hiv,rn,eu,pn,ue,bad,rb,nk,zp,lev,bucket,mx,mg,my]
          ·linarith only[ut,nb,so,hiv,rn,eu,pn,ue,bad,rb,nk,zp,lev,bucket,mx,mg,my]
          ·linarith only[ut,nb,so,hiv,rn,eu,pn,ue,bad,rb,cm,nk,zp,lev,bucket,mx,mg,my]
        ·rcases my with my|my
         ·linarith only[ut,nb,so,ii,hiv,eu,pn,uv,bad,cm,nk,nv2,zp,lev,hghZ,my,mz]
         ·rcases bucket with bucket|bucket|bucket|bucket
          ·linarith only[ut,nb,so,ii,hiv,eu,pn,uv,bad,cm,nk,nv2,zp,lev,bucket,hghZ,mg,my,mz]
          ·linarith only[ut,nb,so,hiv,rn,eu,pn,ue,bad,rb,nk,zp,lev,bucket,mx,mg,my]
          ·linarith only[ut,nb,so,hiv,rn,eu,pn,ue,bad,rb,nk,zp,lev,bucket,mx,mg,my]
          ·linarith only[ut,nb,so,hiv,rn,eu,pn,ue,bad,rb,cm,nk,zp,lev,bucket,mx,mg,my]
 ·intro k r e w a H g c b v i p T u z L xT yT yW yV h lev div high cost ru wu rv wv shift three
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
  have hpos:(0:ℤ)<H:=by omega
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
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(700150040)*k+(1500100120)*(r-u)+(-2199849880)*e+(-10000000)*(w-u)+(672323980)*c+(20000120)*e+(42151900)*p+(69078755)*T+(-1327104898)*g+(10)*z+(163356305)*L+(98375118)*xT+(4580644)*yT+24526288*yV+1941470*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·linarith only[ut,nb,so,nv,hiv,an,eu,we,w2,pn,au,lf,xf,bad,cm,zp,lev,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,lev,ma]
  ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,we,pn,au,lf,bad,gh,zp,lev,ma]
  ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,we,pn,au,xf,bad,gh,zp,lev,ma]
  ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,we,pn,au,lf,xf,bad,gh,zp,lev,ma]
  ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,we,pn,au,bad,gh,zp,lev,ma]
  ·linarith only[ut,nb,so,nv,hiv,an,eu,cz,we,pn,au,lf,bad,gh,zp,lev,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[nv,hiv,eu,we,w2,w5,au,floor,fixed67,xf,bad,cm,zp,lev,ma]
   ·linarith only[ut,nv,hiv,eu,we,w2,w5,au,lit0,xf,bad,cm,zp,lev,ma]
   ·rcases fixed with fixed|fixed
    ·rcases lit10 with lit10|lit10|lit10|lit10
     ·linarith only[fixed,lit10]
     ·linarith only[ut,hiv,eu,we,w2,w5,au,lit0,lit10,xf,bad,cm,zp,lev,ma]
     ·linarith only[ut,nv,hiv,eu,we,w2,w5,au,lit10,xf,bad,cm,zp,lev,ma]
     ·linarith only[ut,hiv,eu,we,w2,w5,au,uv,lit10,xf,bad,cm,zp,lev,ma]
    ·linarith only[hiv,eu,we,w2,w5,au,uv,fixed,lit0,xf,bad,cm,zp,lev,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[nv,hiv,eu,we,w2,w5,au,floor,fixed67,lf,xf,bad,cm,zp,lev,ma]
   ·linarith only[ut,nv,hiv,eu,we,w2,w5,au,lit0,lf,xf,bad,cm,zp,lev,ma]
   ·rcases fixed with fixed|fixed
    ·rcases lit10 with lit10|lit10|lit10|lit10
     ·linarith only[fixed,lit10]
     ·linarith only[ut,hiv,eu,cz,we,w2,w5,au,lit0,lit10,lf,xf,bad,zp,lev,ma]
     ·linarith only[ut,nv,hiv,eu,we,w2,w5,au,lit10,lf,xf,bad,cm,zp,lev,ma]
     ·linarith only[ut,hiv,eu,cz,we,w2,w5,au,uv,lit10,lf,xf,bad,zp,lev,ma]
    ·linarith only[hiv,eu,we,w2,w5,au,uv,fixed,lit0,lf,xf,bad,cm,zp,lev,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[nv,hiv,eu,we,w2,w5,pn,au,fixed67,lf,xf,bad,cm,zp,lev,ma]
   ·linarith only[ut,nv,hiv,eu,we,w2,w5,au,lit0,lf,xf,bad,cm,zp,lev,ma]
   ·rcases fixed with fixed|fixed
    ·rcases lit10 with lit10|lit10|lit10|lit10
     ·linarith only[fixed,lit10]
     ·linarith only[ut,hiv,eu,cz,we,w2,w5,au,lit0,lit10,lf,xf,bad,zp,lev,ma]
     ·linarith only[ut,nv,hiv,eu,we,w2,w5,au,lit10,lf,xf,bad,cm,zp,lev,ma]
     ·linarith only[ut,hiv,eu,cz,we,w2,w5,au,uv,lit10,lf,xf,bad,zp,lev,ma]
    ·linarith only[hiv,eu,we,w2,w5,au,uv,fixed,lit0,lf,xf,bad,cm,zp,lev,ma]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

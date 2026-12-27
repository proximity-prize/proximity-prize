import ProximityPrize.SubmissionBinaryLower.JetRatesMid72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace
set_option maxRecDepth 8200
set_option maxHeartbeats 85000000 in
theorem payG128d572 : TriEligible72 .d .psi 128 ⟨1000041000,1000041000,-980436175,231830289,583874896,-815701905,-117238776,0,19708445,20120,20998066,42468103,-366479524,10,36490612,18536567,250684⟩ 27108651 0:=by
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
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have stepD:k-r+w=32*((k-r+w)/32):=by clear * - div;omega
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
  have bad:0≤ -1-((1000041000)*(i-b)+(1000041000)*b+(-980436175)*v+(231830289)*k+(583874896)*(r-u)+(-815701905)*e+(-117238776)*(w-u)+(19708445)*c+(20998066)*p+(42468103)*T+(10)*z+(36490612)*L+(18536567)*xT+(250684)*yT+27108651*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,ii,rn,hs,cz,gap,pn,bad,zp,ezr,erz,zeroC]
   ·linarith only[un,ut,ii,nv,cz,gap,pn,bad,zp,ezr,erz,zeroC]
  ·rcases gap with gap|gap
   ·rcases fixed with fixed|fixed
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[ut,nv,en,cz,hz,tight,pn,fixed,lf,xf,bad,zpay,zp,ez,zeroC]
     ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
      ·linarith only[fixed,zero67plus]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,ii,lim,cz,gap,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,ii,hiv,lim,cz,uv,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
       ·linarith only[un,ut,ii,lim,cz,lf,xf,bad,zpay,zero67plus,zero67,zp,ez,ezr,zeroC]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,hiv,en,lim,cz,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[un,ut,ii,lim,cz,lf,xf,bad,zpay,zero67plus,zero67,zp,ez,ezr,zeroC]
       ·linarith only[un,ut,ii,hiv,lim,cz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,ii,lim,cz,gap,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,ii,nv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,ii,nv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,hiv,en,lim,cz,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,ii,lim,cz,gap,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,nv,rn,en,cz,tight,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,hiv,en,lim,cz,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
     ·linarith only[nv,rn,en,cz,tight,ur,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases zpay with zpay|zpay|zpay
      ·linarith only[fixed,zpay]
      ·linarith only[ut,nv,en,cz,tight,gap,pn,fixed,lf,xf,bad,zpay,zp,ez,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,ut,ii,eu,lim,cz,lf,xf,bad,zpay,za,zp,ez,ezr,zeroC]
       ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
        ·linarith only[fixed,zero67]
        ·linarith only[un,ut,ii,eu,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
        ·linarith only[ut,ii,lim,cz,hv,gap,fixed,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[un,ut,ii,nv,lim,cz,gap,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,ii,cz,hv,gap,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
        ·linarith only[un,ut,ii,lim,cz,hv,gap,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[un,ut,ii,lim,cz,hv,gap,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[ii,nv,rn,cz,tight,gap,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
      ·linarith only[ii,nv,rn,cz,tight,gap,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
    ·rcases fixed with fixed|fixed
     ·rcases large with large|large
      ·linarith only[nv,en,hv,tight,gap,large,ez,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,nv,rn,cz,hv,fixed,lf,xf,bad,large,za,zp,ez,ezr,zeroC]
       ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
        ·linarith only[fixed,zero67]
        ·rcases zpay with zpay|zpay|zpay
         ·linarith only[fixed,zpay]
         ·linarith only[nv,en,hv,gap,zpay,za,ez,zeroC]
         ·linarith only[un,ii,nv,rn,cz,hv,lf,xf,bad,large,zpay,zero67,zp,ezr,zeroC]
        ·rcases vc with vc|vc
         ·linarith only[un,ut,ii,cz,hv,gap,vc,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
         ·linarith only[ut,ii,en,cz,hv,vc,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[un,ut,ii,nv,cz,hv,gap,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
        ·rcases vc with vc|vc
         ·linarith only[ut,ii,cz,gap,vc,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
         ·linarith only[ut,ii,en,cz,vc,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
        ·rcases vc with vc|vc
         ·linarith only[un,ut,ii,cz,hv,gap,vc,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
         ·linarith only[ut,ii,en,cz,hv,vc,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
        ·rcases vc with vc|vc
         ·linarith only[un,ut,ii,cz,hv,gap,vc,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
         ·linarith only[ut,ii,en,cz,hv,vc,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[ii,nv,rn,cz,tight,gap,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
      ·linarith only[ii,nv,rn,cz,tight,gap,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·linarith only[ut,nv,en,cz,fixed,lf,xf,bad,rb,zp,ez,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
    ·linarith only[nv,rn,cz,hz,tight,ur,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·linarith only[nv,rn,en,cz,tight,floor,lf,xf,bad,rb,zp,ez,ezr,erz,zeroC]
  ·linarith only[ut,ii,cz,pn,uk,uv,lf,xf,bad,zp,ez,kz,kwz,zeroC]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (((r-e)/2)) (32) with csplit0|csplit0
    ·linarith only[nv,stepR,ez,kwz,zeroC,csplit0]
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (e) (1) with csplit1|csplit1
      ·linarith only[ut,ii,cz,hv,pn,fixed,lf,xf,bad,zp,kz,kwz,zeroC,csplit1]
      ·rcases lt_or_ge (w) (1) with csplit2|csplit2
       ·rcases lt_or_ge (((k-r+w)/32)) (-2) with csplit3|csplit3
        ·linarith only[ut,nb,so,ii,cz,stepD,pn,uk,fixed,lf,xf,bad,zp,ez,kwz,zeroC,csplit3]
        ·linarith only[ut,ii,cz,stepR,stepD,hv,pn,fixed,lf,xf,bad,zp,zeroC,csplit0,csplit1,csplit2,csplit3]
       ·linarith only[ut,nb,so,ii,nv,cz,pn,fixed,lf,xf,bad,zp,ez,zeroC,csplit2]
     ·rcases source with source|source
      ·rcases fZ with fZ|fZ
       ·rcases lt_or_ge (e) (1) with csplit1|csplit1
        ·linarith only[ut,cz,pn,au,uk,fixed,lf,xf,bad,fZ,zp,kz,kwz,zeroC,csplit1]
        ·rcases lt_or_ge (((k-r+w)/32)) (-2) with csplit3|csplit3
         ·linarith only[nb,so,ii,cz,stepD,pn,au,uk,fixed,lf,xf,bad,fZ,zp,ez,kwz,zeroC,csplit3]
         ·linarith only[ut,nb,so,nv,cz,stepR,stepD,tight,source,fixed,lf,xf,bad,fZ,zp,zeroC,csplit1,csplit0,csplit3]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[fixed67,fZ]
        ·rcases lt_or_ge (u) (1) with csplit4|csplit4
         ·rcases lt_or_ge ((T/4)) (1) with csplit5|csplit5
          ·linarith only[tu,fZ,csplit4,csplit5]
          ·rcases lt_or_ge (w) (0) with csplit6|csplit6
           ·linarith only[ii,cz,stepR,hv,pn,au,fixed67,lf,xf,bad,zp,ez,kwz,zeroC,csplit4,csplit6,csplit0]
           ·rcases lt_or_ge (w) (1) with csplit2|csplit2
            ·rcases lt_or_ge (e) (1) with csplit1|csplit1
             ·linarith only[nb,so,cz,source,pn,uk,tu,lf,xf,bad,zp,zeroC,csplit4,csplit5,csplit6,csplit1]
             ·rcases lt_or_ge (((k-r+w)/32)) (-2) with csplit3|csplit3
              ·linarith only[nb,so,ii,nv,cz,stepD,pn,uk,lf,xf,bad,fZ,zp,ez,zeroC,csplit6,csplit3]
              ·linarith only[ii,cz,stepR,stepD,hv,pn,tu,lf,xf,bad,zp,zeroC,csplit4,csplit5,csplit0,csplit2,csplit1,csplit3]
            ·linarith only[nb,so,ii,nv,cz,pn,tu,lf,xf,bad,zp,ez,zeroC,csplit4,csplit5,csplit2]
         ·rcases lt_or_ge (w) (0) with csplit6|csplit6
          ·linarith only[ii,cz,stepR,hv,pn,au,uk,fixed67,lf,xf,bad,zp,ez,kwz,zeroC,csplit6,csplit0]
          ·rcases lt_or_ge ((T/4)) (3) with csplit7|csplit7
           ·linarith only[ii,cz,hv,au,uk,tu,fixed67,lf,xf,bad,zp,ez,zeroC,csplit4,csplit7,csplit6]
           ·linarith only[ii,cz,hv,pn,uk,tu,lf,xf,bad,zp,ez,zeroC,csplit4,csplit7,csplit6]
      ·linarith only[ii,cz,hv,source,pn,au,uk,fixed,lf,xf,bad,zp,kz,kwz,zeroC]
   ·rcases fZ with fZ|fZ
    ·rcases neg with neg|neg
     ·linarith only[ut,nb,so,ii,cz,hv,neg,pn,au,lf,xf,bad,zp,ez,zeroC]
     ·rcases vc with vc|vc
      ·rcases lt_or_ge (w) (-1) with csplit10|csplit10
       ·rcases lt_or_ge (((r-e)/2)) (32) with csplit0|csplit0
        ·linarith only[ii,nv,stepR,neg,ez,zeroC,csplit0]
        ·linarith only[ut,ii,cz,stepR,neg,vc,pn,lf,xf,bad,fZ,zp,ez,zeroC,csplit10,csplit0]
       ·rcases lt_or_ge (k) (2) with csplit11|csplit11
        ·linarith only[hv,csplit10,csplit11]
        ·linarith only[ut,ii,cz,vc,pn,lf,xf,bad,fZ,zp,ez,zeroC,csplit10,csplit11]
      ·rcases vc2 with vc2|vc2|vc2
       ·linarith only[ut,ii,cz,hv,neg,vc,vc2,pn,lf,xf,bad,fZ,zp,zeroC]
       ·linarith only[ut,nb,so,ii,cz,hv,vc2,pn,au,lf,xf,bad,zp,ez,zeroC]
       ·linarith only[ut,ii,cz,hv,vc,vc2,pn,au,lf,xf,bad,zp,ez,kz,zeroC]
    ·rcases fixed with fixed|fixed
     ·linarith only[fixed,fZ]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[fixed67,fZ]
      ·linarith only[ii,cz,hv,pn,au,fixed67,lf,xf,bad,zp,ez,kz,kwz,zeroC]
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
  have fyU:-6*128≤yW∨ -6*128+4*(k-r+w)≤yW:=by clear * - wu;omega
  have f0x:2*128≤g∨4*(k-r+w)≤128-1∨128+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000041000)*(i-b)+(1000041000)*b+(-980436175)*v+(231830289)*k+(583874896)*(r-u)+(-815701905)*e+(-117238776)*(w-u)+(19708445)*c+(20120)*e+(20998066)*p+(42468103)*T+(-366479524)*g+(10)*z+(36490612)*L+(18536567)*xT+(250684)*yT+27108651*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,eu,cz,we,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,ii,hiv,eu,cz,we,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,hiv,an,eu,cz,pn,au,uk,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,eu,cz,we,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,ii,hiv,eu,cz,we,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
  ·rcases fy with fy|fy|fy|fy|fy
   ·rcases fyU with fyU|fyU
    ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·rcases fx with fx|fx|fx
    ·rcases fyU with fyU|fyU
     ·rcases f0x with f0x|f0x|f0x|f0x
      ·linarith only[ut,nb,so,ii,nv,an,eu,pn,au,lf,xf,bad,cm,ff,fx,zp,f0x,fy,fyU]
      ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,lf,xf,bad,gh,ff,zp,f0x,fy,fyU]
      ·linarith only[fx,f0x]
      ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,lf,bad,gh,ff,fx,zp,f0x,fy,fyU]
     ·rcases f0x with f0x|f0x|f0x|f0x
      ·linarith only[ut,nb,so,ii,nv,an,eu,pn,au,lf,xf,bad,cm,ff,fx,zp,f0x,fy,fyU]
      ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,lf,xf,bad,gh,ff,zp,f0x,fy,fyU]
      ·linarith only[fx,f0x]
      ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,lf,bad,gh,ff,fx,zp,f0x,fy,fyU]
    ·linarith only[fx,fy]
    ·linarith only[fx,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[fx,fy]
    ·rcases fyU with fyU|fyU
     ·linarith only[ut,nb,so,ii,an,eu,cz,we,pn,au,xf,bad,gh,ff,fx,zp,fy,fyU]
     ·linarith only[ut,nb,so,ii,an,eu,cz,we,pn,au,xf,bad,gh,ff,fx,zp,fy,fyU]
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
  have hpos:(0:ℤ)<128:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have nv2:v≤0∨2≤r:=by clear * - nr nv hiv ii;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000041000)*(i-b)+(1000041000)*b+(-980436175)*v+(231830289)*k+(583874896)*(r-u)+(-815701905)*e+(-117238776)*(w-u)+(19708445)*c+(20120)*e+(20998066)*p+(42468103)*T+(-366479524)*g+(10)*z+(36490612)*L+(18536567)*xT+(250684)*yT+27108651*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,ii,nv,an,eu,pn,au,bad,cm,nw,nl,zp,nm,ml,mx,my,mz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,bad,gh,nw,zp,nm,mx,mz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,rn,an,eu,cz,pn,au,ue,bad,rb,gh,nw,zp,nm,ml,mx,mz]
  ·rcases mg with mg|mg
   ·rcases my with my|my
    ·rcases mz with mz|mz|mz|mz|mz
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mx,mz]
     ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nw,zp,nm,mx,mz]
     ·linarith only[ut,nb,so,ii,hiv,eu,cz,pn,uv,bad,nw,zp,nm,ml,mx,mg,mz]
     ·linarith only[ut,nb,so,hiv,eu,pn,au,uv,floor,bad,cm,nw,zp,nm,mg,my,mz]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mx,mg,my]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[un,nb,so,hiv,eu,pn,au,ue,floor,bad,rb,cm,nw,zp,mx,mg,my,mz]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (e) (1) with csplit0|csplit0
      ·rcases my with my|my
       ·linarith only[un,ut,nb,so,ii,hv,pn,ue,bad,cm,nw,zp,mg,my,mz,csplit0]
       ·linarith only[un,ut,nb,so,ii,cz,hv,pn,ue,bad,cm,nw,zp,mg,my,mz,csplit0]
      ·rcases lt_or_ge (i) (1) with csplit1|csplit1
       ·rcases lt_or_ge (k) (1) with csplit2|csplit2
        ·linarith only[un,nb,so,nv,ue,nk,csplit0,csplit1,csplit2]
        ·rcases my with my|my
         ·linarith only[un,ut,ii,eu,hv,pn,ue,bad,cm,nk,zp,mg,my,mz,csplit2]
         ·linarith only[un,ut,ii,eu,cz,hv,pn,ue,bad,cm,nk,zp,mg,my,mz,csplit2]
       ·rcases lt_or_ge (k) (0) with csplit3|csplit3
        ·rcases lt_or_ge ((T/4)) (1) with csplit4|csplit4
         ·rcases lt_or_ge (((r-e)/2)) (0) with csplit5|csplit5
          ·linarith only[rn,eu,stepR,csplit5]
          ·linarith only[nb,so,nv,hiv,stepR,isrc,nk,csplit3,csplit5]
         ·rcases my with my|my
          ·linarith only[un,nb,so,eu,hv,pn,ue,tu,bad,cm,nk,zp,mg,my,mz,csplit3,csplit4]
          ·linarith only[un,nb,so,eu,cz,hv,pn,ue,tu,bad,cm,nk,zp,mg,my,mz,csplit3,csplit4]
        ·rcases my with my|my
         ·linarith only[un,ut,eu,hv,pn,ue,bad,cm,nk,zp,mg,my,mz,csplit1,csplit3]
         ·linarith only[un,ut,eu,cz,hv,pn,ue,bad,cm,nk,zp,mg,my,mz,csplit1,csplit3]
     ·rcases lt_or_ge (w) (1) with csplit6|csplit6
      ·rcases lt_or_ge (v) (1) with csplit7|csplit7
       ·rcases my with my|my
        ·linarith only[un,ut,ii,eu,hv,pn,ue,bad,cm,nk,zp,mg,my,mz,csplit7]
        ·linarith only[un,ut,ii,eu,cz,hv,pn,ue,bad,cm,nk,zp,mg,my,mz,csplit7]
       ·rcases nv2 with nv2|nv2
        ·linarith only[nv2,csplit7]
        ·rcases lt_or_ge (k) (3) with csplit8|csplit8
         ·rcases lt_or_ge (((r-e)/2)) (1) with csplit9|csplit9
          ·linarith only[eu,stepR,nv2,csplit9]
          ·linarith only[ii,stepR,isrc,nk,csplit6,csplit7,csplit8,csplit9]
         ·rcases my with my|my
          ·linarith only[ut,ii,hiv,eu,pn,uv,bad,cm,nk,nv2,zp,mg,my,mz,csplit8]
          ·linarith only[ut,ii,hiv,eu,cz,pn,uv,bad,cm,nk,nv2,zp,mg,my,mz,csplit8]
      ·rcases my with my|my
       ·linarith only[ut,ii,eu,hv,pn,au,bad,cm,nk,nw,zp,mg,my,mz,csplit6]
       ·linarith only[ut,ii,eu,cz,hv,pn,au,bad,cm,nk,nw,zp,mg,my,mz,csplit6]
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
  have stepD:k-r+w=32*((k-r+w)/32):=by clear * - div;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have gdiv:g=128*(g/128):=by clear * - hg;omega
  have cdiv:c=256*(c/256)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  have dbl:g≤128∨3*128≤g∨4*(k-r+w)≤9*128∨4*(k-r+w)=10*128∧0≤L∨11*128≤4*(k-r+w):=by clear * - hb2 hg bucket;omega
  have trp:g≤2*128∨4*128≤g∨4*(k-r+w)≤15*128∨4*(k-r+w)=16*128∧0≤L∧ -128≤xT∨17*128≤4*(k-r+w):=by clear * - hb3 hg bucket;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000041000)*(i-b)+(1000041000)*b+(-980436175)*v+(231830289)*k+(583874896)*(r-u)+(-815701905)*e+(-117238776)*(w-u)+(19708445)*c+(20120)*e+(20998066)*p+(42468103)*T+(-366479524)*g+(10)*z+(36490612)*L+(18536567)*xT+(250684)*yT+27108651*yW):=by clear * - contra;omega
  rcases lit0 with lit0|lit0|lit0
  ·rcases fixed with fixed|fixed
   ·linarith only[fixed,lit0]
   ·rcases tv with tv|tv
    ·linarith only[tv,lit0]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[fixed67,lit0]
     ·rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
      ·rcases lt_or_ge ((g/128)) (4) with csplit0|csplit0
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[dbl,ma]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[dbl,trp]
         ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,lit0,lf,xf,bad,cm,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,xf,bad,cm,dbl,trp,zp,ma]
         ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,bad,cm,trp,zp,ma]
         ·linarith only[nv,eu,we,w2,w5,pn,au,floor,fixed,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
        ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,lit0,lf,xf,bad,cm,dbl,zp,ma]
        ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,lit0,xf,bad,cm,dbl,zp,ma]
        ·rcases lt_or_ge ((g/128)) (3) with csplit1|csplit1
         ·rcases lt_or_ge ((c/256)) (1) with csplit2|csplit2
          ·linarith only[cm,cdiv,ma,csplit2]
          ·linarith only[nv,an,eu,we,w2,w5,au,floor,fixed67,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit1]
          ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,lit0,lf,xf,bad,cm,trp,zp,ma]
          ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit1]
          ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,bad,cm,trp,zp,ma]
          ·linarith only[nv,eu,we,w2,w5,pn,au,floor,fixed,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
       ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,lit0,lf,xf,bad,gdiv,cm,zp,ma,csplit0]
      ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
      ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
      ·linarith only[nb,so,ii,nv,an,eu,cz,we,pn,au,lit0,xf,bad,gh,zp,ma]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (u) (1) with csplit3|csplit3
        ·rcases lt_or_ge ((T/4)) (1) with csplit4|csplit4
         ·linarith only[tu,lit0,csplit3,csplit4]
         ·rcases lt_or_ge (w) (141) with csplit5|csplit5
          ·linarith only[un,ii,eu,cz,hv,we,pn,au,fixed,lf,xf,bad,gh,zp,ma,csplit5]
          ·rcases lt_or_ge (k) (71) with csplit6|csplit6
           ·rcases lt_or_ge (i) (1) with csplit7|csplit7
            ·linarith only[nb,so,nv,csplit5,csplit6,csplit7]
            ·rcases lt_or_ge (b) (1) with csplit8|csplit8
             ·rcases lt_or_ge (w) (142) with csplit9|csplit9
              ·linarith only[an,eu,cz,hv,we,pn,au,tu,lf,xf,bad,gh,zp,ma,csplit4,csplit7,csplit9]
              ·linarith only[nb,so,nv,hiv,eu,pn,tu,lf,xf,bad,cm,zp,ma,csplit3,csplit4,csplit9]
             ·linarith only[so,nv,an,eu,cz,we,pn,au,tu,lf,xf,bad,gh,zp,ma,csplit4,csplit7,csplit8]
           ·linarith only[ii,eu,hv,pn,tu,lf,xf,bad,cm,zp,ma,csplit3,csplit4,csplit5,csplit6]
        ·linarith only[ut,nb,so,ii,nv,eu,cz,we,pn,au,lf,xf,bad,gh,zp,ma,csplit3]
       ·linarith only[ii,eu,cz,hv,we,pn,au,tv,fixed67,lf,xf,bad,gh,zp,ma]
      ·linarith only[nb,so,ii,nv,an,eu,cz,we,pn,au,lit0,bad,gh,zp,ma]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (u) (1) with csplit3|csplit3
        ·rcases lt_or_ge ((T/4)) (1) with csplit4|csplit4
         ·linarith only[tu,lit0,csplit3,csplit4]
         ·rcases lt_or_ge (k) (84) with csplit10|csplit10
          ·rcases lt_or_ge (i) (1) with csplit7|csplit7
           ·linarith only[nb,so,nv,an,we,gh,ma,csplit10,csplit7]
           ·linarith only[nb,so,nv,an,eu,cz,we,pn,au,tu,lf,bad,gh,zp,ma,csplit4,csplit7]
          ·linarith only[un,ii,eu,cz,hv,we,pn,au,tu,lf,bad,gh,zp,ma,csplit4,csplit10]
        ·linarith only[ut,nb,so,ii,nv,eu,cz,we,pn,au,lf,bad,gh,zp,ma,csplit3]
       ·linarith only[ii,eu,cz,hv,we,pn,au,tv,fixed67,lf,bad,gh,zp,ma]
      ·linarith only[nv,an,eu,we,w2,w5,au,floor,fixed67,xf,bad,cm,zp,ma]
      ·linarith only[nv,an,eu,we,w2,w5,au,floor,fixed67,lf,xf,bad,cm,zp,ma]
      ·linarith only[nv,hiv,eu,we,w2,w5,au,floor,fixed,lf,xf,bad,cm,zp,ma]
  ·rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
   ·rcases lt_or_ge ((g/128)) (4) with csplit0|csplit0
    ·rcases dbl with dbl|dbl|dbl|dbl|dbl
     ·linarith only[dbl,ma]
     ·rcases trp with trp|trp|trp|trp|trp
      ·linarith only[dbl,trp]
      ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,cm,trp,zp,ma]
      ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,xf,bad,cm,dbl,trp,zp,ma]
      ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
      ·linarith only[ut,hiv,eu,we,w2,w5,au,uv,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
     ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,xf,bad,cm,dbl,zp,ma]
     ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,xf,bad,cm,dbl,zp,ma]
     ·rcases lt_or_ge ((g/128)) (3) with csplit1|csplit1
      ·rcases lt_or_ge ((c/256)) (1) with csplit2|csplit2
       ·linarith only[cm,cdiv,ma,csplit2]
       ·rcases fixed with fixed|fixed
        ·rcases lt_or_ge (w) (342) with csplit11|csplit11
         ·linarith only[un,ut,ii,eu,we,w2,au,lit0,lf,xf,bad,cdiv,dbl,zp,ma,csplit2,csplit11]
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·rcases lt_or_ge (i) (1) with csplit7|csplit7
           ·rcases hv with hv|hv
            ·rcases lt_or_ge (e) (1) with csplit12|csplit12
             ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2,csplit11,csplit12]
             ·rcases lt_or_ge (k) (182) with csplit13|csplit13
              ·linarith only[w5,gdiv,dbl,csplit1,csplit7,csplit11,csplit12,csplit13]
              ·linarith only[ut,ii,eu,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,zp,ma,csplit1,csplit2,csplit11,csplit13]
            ·linarith only[hv,we,w5,lit2,gdiv,csplit1,csplit7,csplit11]
           ·rcases lt_or_ge (p) (159) with csplit14|csplit14
            ·linarith only[ut,nv,hiv,eu,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2,csplit14]
            ·linarith only[ut,hiv,eu,we,fixed,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit7,csplit2,csplit11,csplit14]
          ·rcases lt_or_ge (i) (1) with csplit7|csplit7
           ·rcases hv with hv|hv
            ·rcases lt_or_ge (e) (1) with csplit12|csplit12
             ·linarith only[ii,hv,lit2,csplit12]
             ·rcases lt_or_ge (k) (182) with csplit13|csplit13
              ·linarith only[w5,gdiv,dbl,csplit1,csplit7,csplit11,csplit12,csplit13]
              ·linarith only[ut,ii,eu,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,zp,ma,csplit1,csplit2,csplit11,csplit13]
            ·rcases lt_or_ge (v) (1) with csplit15|csplit15
             ·rcases lt_or_ge (k) (182) with csplit13|csplit13
              ·linarith only[hv,we,w5,lit2,gdiv,dbl,csplit1,csplit7,csplit15,csplit13]
              ·linarith only[ut,ii,eu,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,zp,ma,csplit1,csplit2,csplit15,csplit13]
             ·linarith only[ut,ii,eu,hv,we,w2,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2,csplit15]
           ·linarith only[hiv,eu,lit2,csplit7]
          ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
        ·rcases fixed67 with fixed67|fixed67
         ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,dbl,zp,ma,csplit1]
         ·linarith only[ii,an,eu,we,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2]
      ·rcases trp with trp|trp|trp|trp|trp
       ·linarith only[gdiv,trp,csplit1]
       ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,cm,trp,zp,ma]
       ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit1]
       ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
       ·linarith only[ut,hiv,eu,we,w2,w5,au,uv,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
    ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,gdiv,cm,zp,ma,csplit0]
   ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
   ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,we,pn,au,xf,bad,gh,zp,ma]
   ·rcases lt_or_ge (k) (73) with csplit16|csplit16
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (k) (71) with csplit6|csplit6
      ·rcases lt_or_ge (i) (1) with csplit7|csplit7
       ·linarith only[nb,so,nv,an,we,gh,ma,csplit6,csplit7]
       ·rcases lt_or_ge (w) (142) with csplit9|csplit9
        ·linarith only[un,ut,eu,cz,hv,we,pn,au,lf,xf,bad,gh,zp,ma,csplit7,csplit9]
        ·rcases lt_or_ge (u) (1) with csplit3|csplit3
         ·linarith only[ut,nb,so,nv,hiv,eu,pn,lf,xf,bad,cm,zp,ma,csplit9,csplit3]
         ·linarith only[ut,nb,so,nv,eu,cz,we,pn,au,lf,xf,bad,gh,zp,ma,csplit7,csplit3]
      ·rcases lt_or_ge (w) (141) with csplit5|csplit5
       ·linarith only[ut,ii,an,eu,cz,hv,we,pn,au,lf,xf,bad,gh,zp,ma,csplit5]
       ·rcases fixed with fixed|fixed
        ·rcases lt_or_ge (((r-e)/2)) (58) with csplit17|csplit17
         ·linarith only[eu,stepR,ma,csplit6,csplit5,csplit17]
         ·linarith only[ut,nb,so,ii,eu,stepR,hv,pn,fixed,lf,xf,bad,cm,zp,ma,csplit17]
        ·rcases lt_or_ge (u) (1) with csplit3|csplit3
         ·rcases lt_or_ge ((T/4)) (1) with csplit4|csplit4
          ·linarith only[ii,eu,hv,we,au,tu,fixed,lf,xf,bad,cm,zp,ma,csplit6,csplit3,csplit4]
          ·linarith only[ii,eu,hv,pn,tu,lf,xf,bad,cm,zp,ma,csplit6,csplit3,csplit4,csplit5]
         ·linarith only[ut,nb,so,ii,eu,cz,we,pn,au,lf,xf,bad,gh,zp,ma,csplit6,csplit3]
     ·linarith only[hv,we,gh,ma,csplit16]
    ·linarith only[un,ut,ii,hiv,eu,cz,we,pn,au,lf,xf,bad,gh,zp,ma,csplit16]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,we,pn,au,bad,gh,zp,ma]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (w) (167) with csplit18|csplit18
     ·linarith only[un,ut,ii,eu,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit18]
     ·linarith only[ut,nb,so,nv,an,eu,we,pn,au,lf,bad,cm,zp,ma,csplit18]
    ·linarith only[ut,nb,so,ii,eu,cz,hv,we,pn,au,lf,bad,gh,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases lt_or_ge (w) (171) with csplit19|csplit19
     ·linarith only[ut,ii,an,eu,cz,we,w2,au,lit0,xf,bad,gh,zp,ma,csplit19]
     ·rcases lt_or_ge (i) (1) with csplit7|csplit7
      ·rcases hv with hv|hv
       ·linarith only[ut,eu,hv,we,w5,fixed,lit0,xf,bad,cm,zp,ma,csplit19,csplit7]
       ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit0,xf,bad,cm,zp,ma,csplit7]
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (p) (374) with csplit20|csplit20
        ·linarith only[ut,nv,hiv,eu,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit20]
        ·linarith only[ut,nv,eu,we,w2,au,fixed,xf,bad,cm,zp,ma,csplit7,csplit20]
       ·linarith only[hiv,eu,lit2,csplit7]
       ·linarith only[ut,nv,hiv,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
    ·linarith only[hiv,eu,we,w2,w5,au,uv,fixed,lit0,xf,bad,cm,zp,ma]
   ·linarith only[ut,hiv,eu,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,zp,ma]
   ·linarith only[ut,hiv,eu,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,zp,ma]
  ·rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lit10 with lit10|lit10|lit10|lit10
      ·linarith only[fixed,lit10]
      ·rcases lt_or_ge ((g/128)) (4) with csplit0|csplit0
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[dbl,ma]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[dbl,trp]
         ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,cm,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,xf,bad,cm,dbl,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
         ·linarith only[ut,hiv,eu,we,w2,w5,fixed,lit0,lit10,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
        ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,xf,bad,cm,dbl,zp,ma]
        ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,xf,bad,cm,dbl,zp,ma]
        ·rcases lt_or_ge ((g/128)) (3) with csplit1|csplit1
         ·rcases lt_or_ge ((c/256)) (1) with csplit2|csplit2
          ·linarith only[cm,cdiv,ma,csplit2]
          ·rcases lt_or_ge (w) (342) with csplit11|csplit11
           ·linarith only[un,ut,ii,eu,hv,we,au,lit0,lf,xf,bad,cdiv,dbl,zp,ma,csplit2,csplit11]
           ·rcases lit2 with lit2|lit2|lit2|lit2
            ·linarith only[fixed,lit2]
            ·rcases lt_or_ge (i) (1) with csplit7|csplit7
             ·linarith only[we,w5,lit10,lit2,gdiv,csplit1,csplit7,csplit11]
             ·rcases lt_or_ge (p) (159) with csplit14|csplit14
              ·linarith only[hiv,eu,hv,we,lit0,lit10,lit2,gdiv,dbl,csplit1,csplit14]
              ·linarith only[ut,eu,hv,we,fixed,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit7,csplit2,csplit11,csplit14]
            ·rcases lt_or_ge (i) (1) with csplit7|csplit7
             ·linarith only[hv,we,w5,lit10,lit2,gdiv,csplit1,csplit7,csplit11]
             ·linarith only[eu,hv,lit2,csplit7]
            ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit1]
          ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,cm,trp,zp,ma]
          ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit1]
          ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
          ·linarith only[ut,hiv,eu,we,w2,w5,fixed,lit0,lit10,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
       ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,gdiv,cm,zp,ma,csplit0]
      ·rcases lt_or_ge ((g/128)) (4) with csplit0|csplit0
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[dbl,ma]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[dbl,trp]
         ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,cm,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,xf,bad,cm,dbl,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
         ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,lit10,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
        ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,xf,bad,cm,dbl,zp,ma]
        ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,xf,bad,cm,dbl,zp,ma]
        ·rcases lt_or_ge ((g/128)) (3) with csplit1|csplit1
         ·rcases lt_or_ge ((c/256)) (1) with csplit2|csplit2
          ·linarith only[cm,cdiv,ma,csplit2]
          ·rcases lt_or_ge (w) (342) with csplit11|csplit11
           ·linarith only[un,ut,ii,eu,hv,we,au,lit10,lf,xf,bad,cdiv,dbl,zp,ma,csplit2,csplit11]
           ·rcases lit2 with lit2|lit2|lit2|lit2
            ·linarith only[fixed,lit2]
            ·rcases lt_or_ge (i) (1) with csplit7|csplit7
             ·linarith only[ut,eu,hv,we,w5,fixed,lit10,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2,csplit11,csplit7]
             ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2,csplit11,csplit7]
            ·rcases lt_or_ge (i) (1) with csplit7|csplit7
             ·linarith only[ut,eu,hv,we,w5,fixed,lit10,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2,csplit11,csplit7]
             ·linarith only[eu,hv,lit2,csplit7]
            ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit1,csplit2]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit1]
          ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,cm,trp,zp,ma]
          ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit1]
          ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
          ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,lit10,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
       ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,gdiv,cm,zp,ma,csplit0]
      ·rcases lt_or_ge ((g/128)) (4) with csplit0|csplit0
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[dbl,ma]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[dbl,trp]
         ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,cm,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,xf,bad,cm,dbl,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
         ·linarith only[ut,hiv,eu,hv,we,w2,w5,fixed,lit10,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
        ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,xf,bad,cm,dbl,zp,ma]
        ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,xf,bad,cm,dbl,zp,ma]
        ·rcases lt_or_ge ((g/128)) (3) with csplit1|csplit1
         ·rcases lt_or_ge ((c/256)) (1) with csplit2|csplit2
          ·linarith only[cm,cdiv,ma,csplit2]
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases lt_or_ge (i) (1) with csplit7|csplit7
            ·rcases lt_or_ge (w) (343) with csplit24|csplit24
             ·rcases lt_or_ge (w) (342) with csplit11|csplit11
              ·linarith only[un,ut,ii,eu,hv,we,au,lit10,lf,xf,bad,cdiv,dbl,zp,ma,csplit2,csplit11]
              ·rcases lt_or_ge (e) (1) with csplit12|csplit12
               ·linarith only[ut,ii,nv,we,w2,au,lit10,lit2,lf,xf,bad,cdiv,dbl,zp,ma,csplit2,csplit24,csplit12]
               ·rcases lt_or_ge (k) (182) with csplit13|csplit13
                ·linarith only[w5,gdiv,dbl,csplit1,csplit7,csplit11,csplit12,csplit13]
                ·linarith only[ut,ii,eu,hv,we,w5,fixed,lit10,lf,xf,bad,gdiv,cdiv,zp,ma,csplit1,csplit2,csplit11,csplit13]
             ·linarith only[ut,ii,eu,hv,we,fixed,lit10,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2,csplit24]
            ·rcases lt_or_ge (w) (342) with csplit11|csplit11
             ·linarith only[un,ut,eu,hv,we,au,lit10,lf,xf,bad,cdiv,dbl,zp,ma,csplit7,csplit2,csplit11]
             ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit7,csplit2,csplit11]
           ·rcases lt_or_ge (i) (1) with csplit7|csplit7
            ·rcases lt_or_ge (k) (182) with csplit13|csplit13
             ·linarith only[nv,w2,w5,lit2,gdiv,dbl,csplit1,csplit7,csplit13]
             ·rcases lt_or_ge (((k-r+w)/32)) (12) with csplit25|csplit25
              ·linarith only[ut,ii,eu,stepD,hv,we,au,fixed,lit10,lf,xf,bad,gdiv,cdiv,zp,ma,csplit1,csplit2,csplit13,csplit25]
              ·linarith only[ut,eu,stepD,hv,we,w2,w5,fixed,lit10,lf,xf,bad,gdiv,cdiv,zp,ma,csplit1,csplit7,csplit2,csplit25]
            ·linarith only[eu,hv,lit2,csplit7]
           ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit1]
          ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,cm,trp,zp,ma]
          ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit1]
          ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
          ·linarith only[ut,hiv,eu,hv,we,w2,w5,fixed,lit10,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
       ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,gdiv,cm,zp,ma,csplit0]
     ·rcases lt_or_ge ((g/128)) (4) with csplit0|csplit0
      ·rcases dbl with dbl|dbl|dbl|dbl|dbl
       ·linarith only[dbl,ma]
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[dbl,trp]
        ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,lf,xf,bad,cm,trp,zp,ma]
        ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,xf,bad,cm,dbl,trp,zp,ma]
        ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,bad,cm,trp,zp,ma]
        ·linarith only[hiv,eu,hv,we,w2,w5,au,fixed,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
       ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,xf,bad,cm,dbl,zp,ma]
       ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,fixed,xf,bad,cm,dbl,zp,ma]
       ·rcases lt_or_ge ((g/128)) (3) with csplit1|csplit1
        ·rcases fixed67 with fixed67|fixed67
         ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,dbl,zp,ma,csplit1]
         ·rcases lt_or_ge ((c/256)) (1) with csplit2|csplit2
          ·linarith only[cm,cdiv,ma,csplit2]
          ·linarith only[ii,eu,hv,we,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit1]
         ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,lf,xf,bad,cm,trp,zp,ma]
         ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,fixed,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit1]
         ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,bad,cm,trp,zp,ma]
         ·linarith only[hiv,eu,hv,we,w2,w5,au,fixed,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
      ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,lf,xf,bad,gdiv,cm,zp,ma,csplit0]
    ·rcases lt_or_ge (u) (1) with csplit3|csplit3
     ·rcases lt_or_ge ((g/128)) (4) with csplit0|csplit0
      ·rcases dbl with dbl|dbl|dbl|dbl|dbl
       ·linarith only[dbl,ma]
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[dbl,trp]
        ·linarith only[ut,nb,so,ii,eu,hv,we,w2,pn,au,lf,xf,bad,cm,trp,zp,ma]
        ·linarith only[ut,nb,so,ii,an,eu,hv,we,pn,au,lf,xf,bad,cm,dbl,trp,zp,ma]
        ·linarith only[ut,ii,an,eu,hv,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
        ·rcases fixed with fixed|fixed
         ·linarith only[ut,hiv,eu,hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[ut,nv,hiv,eu,hv,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
          ·rcases tv with tv|tv
           ·rcases lt_or_ge (i) (1) with csplit7|csplit7
            ·linarith only[ut,eu,hv,we,w2,w5,tv,fixed,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit7,csplit0]
            ·linarith only[ut,hiv,eu,hv,we,w2,tv,fixed67,lf,xf,bad,cm,trp,zp,ma,csplit7]
           ·linarith only[eu,hv,we,w2,w5,tv,fixed67,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit3,csplit0]
       ·linarith only[ut,nb,so,ii,an,eu,hv,we,pn,au,lf,xf,bad,cm,dbl,zp,ma]
       ·linarith only[ut,nb,so,ii,eu,hv,we,pn,au,xf,bad,cm,dbl,zp,ma]
       ·rcases lt_or_ge ((c/256)) (1) with csplit2|csplit2
        ·linarith only[cm,cdiv,ma,csplit2]
        ·rcases fixed with fixed|fixed
         ·rcases lt_or_ge (v) (1) with csplit15|csplit15
          ·rcases lt_or_ge ((g/128)) (3) with csplit1|csplit1
           ·rcases lit2 with lit2|lit2|lit2|lit2
            ·linarith only[fixed,lit2]
            ·rcases lt_or_ge (i) (1) with csplit7|csplit7
             ·rcases lt_or_ge (k) (182) with csplit13|csplit13
              ·linarith only[hv,we,w5,lit2,gdiv,dbl,csplit1,csplit7,csplit13]
              ·rcases lt_or_ge (((k-r+w)/32)) (12) with csplit25|csplit25
               ·linarith only[ut,ii,eu,stepD,hv,we,fixed,lit0,lf,xf,bad,gdiv,cdiv,zp,ma,csplit15,csplit1,csplit2,csplit13,csplit25]
               ·linarith only[ut,eu,stepD,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,zp,ma,csplit15,csplit1,csplit7,csplit2,csplit25]
             ·rcases lt_or_ge (p) (159) with csplit14|csplit14
              ·linarith only[hiv,eu,hv,we,lit0,lit2,gdiv,dbl,csplit15,csplit1,csplit14]
              ·linarith only[ut,eu,hv,we,fixed,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit15,csplit1,csplit7,csplit2,csplit14]
            ·rcases lt_or_ge (i) (1) with csplit7|csplit7
             ·rcases lt_or_ge (k) (182) with csplit13|csplit13
              ·linarith only[hv,we,w5,lit2,gdiv,dbl,csplit15,csplit1,csplit7,csplit13]
              ·rcases lt_or_ge (((k-r+w)/32)) (12) with csplit25|csplit25
               ·linarith only[ut,ii,eu,stepD,hv,we,fixed,lit0,lf,xf,bad,gdiv,cdiv,zp,ma,csplit15,csplit1,csplit2,csplit13,csplit25]
               ·linarith only[ut,eu,stepD,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,zp,ma,csplit15,csplit1,csplit7,csplit2,csplit25]
             ·linarith only[eu,lit2,csplit15,csplit7]
            ·linarith only[ut,nv,hiv,hv,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit1]
            ·linarith only[ut,ii,eu,hv,we,w2,pn,au,lf,xf,bad,cm,trp,zp,ma,csplit15]
            ·linarith only[ut,ii,eu,hv,we,pn,fixed,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit15,csplit1]
            ·linarith only[ut,ii,an,eu,hv,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
            ·linarith only[ut,hiv,eu,hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
          ·rcases lt_or_ge ((g/128)) (3) with csplit1|csplit1
           ·linarith only[ut,ii,eu,hv,we,w2,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit15,csplit1,csplit2]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit1]
            ·linarith only[un,ut,nb,so,ii,eu,hv,we,w2,pn,au,lf,xf,bad,cm,trp,zp,ma]
            ·linarith only[ut,nb,so,ii,eu,hv,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit1]
            ·linarith only[ut,ii,an,eu,hv,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
            ·linarith only[ut,ii,eu,hv,we,w2,fixed,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit15,csplit0]
         ·rcases fixed67 with fixed67|fixed67
          ·rcases lt_or_ge ((g/128)) (3) with csplit1|csplit1
           ·linarith only[ut,nv,hiv,eu,hv,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,dbl,zp,ma,csplit1]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit1]
            ·linarith only[nb,so,ii,an,eu,hv,we,w2,au,fixed,fixed67,lf,xf,bad,cm,trp,zp,ma]
            ·linarith only[un,nb,so,ii,eu,hv,we,au,fixed,fixed67,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit1]
            ·linarith only[nb,so,ii,an,eu,hv,we,w2,au,fixed,fixed67,bad,cm,trp,zp,ma]
            ·linarith only[ut,nv,hiv,eu,hv,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
          ·rcases lt_or_ge ((g/128)) (3) with csplit1|csplit1
           ·rcases tv with tv|tv
            ·linarith only[ut,eu,hv,we,w2,w5,tv,fixed,fixed67,lf,xf,bad,gdiv,cm,dbl,zp,ma,csplit1]
            ·linarith only[eu,hv,we,w2,w5,tv,fixed67,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit3,csplit2]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit1]
            ·linarith only[nb,so,ii,an,eu,hv,we,w2,pn,au,fixed67,lf,xf,bad,cm,trp,zp,ma]
            ·rcases tv with tv|tv
             ·linarith only[nb,so,ii,eu,hv,we,au,tv,fixed,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit1]
             ·linarith only[ii,eu,hv,we,pn,au,tv,fixed67,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit1]
            ·linarith only[ii,an,eu,hv,we,w2,w5,pn,au,fixed67,bad,cm,trp,zp,ma]
            ·rcases tv with tv|tv
             ·rcases lt_or_ge (i) (1) with csplit7|csplit7
              ·linarith only[ut,eu,hv,we,w2,w5,tv,fixed,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit7,csplit0]
              ·linarith only[ut,hiv,eu,hv,we,w2,tv,fixed67,lf,xf,bad,cm,trp,zp,ma,csplit7]
             ·linarith only[eu,hv,we,w2,w5,tv,fixed67,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit3,csplit0]
      ·linarith only[ut,nb,so,ii,eu,hv,we,w2,pn,au,lf,xf,bad,gdiv,cm,zp,ma,csplit0]
     ·linarith only[nv,hv,au,csplit3]
   ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
   ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,we,pn,au,xf,bad,gh,zp,ma]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (k) (72) with csplit21|csplit21
      ·rcases lt_or_ge (i) (1) with csplit7|csplit7
       ·rcases lt_or_ge (w) (141) with csplit5|csplit5
        ·linarith only[an,we,gh,ma,csplit21,csplit5]
        ·rcases lt_or_ge (k) (71) with csplit6|csplit6
         ·linarith only[nb,so,nv,csplit7,csplit5,csplit6]
         ·rcases lt_or_ge (((r-e)/2)) (58) with csplit17|csplit17
          ·linarith only[eu,stepR,ma,csplit5,csplit6,csplit17]
          ·linarith only[ut,nb,so,ii,eu,stepR,hv,pn,fixed,lf,xf,bad,cm,zp,ma,csplit17]
       ·rcases lt_or_ge (k) (70) with csplit22|csplit22
        ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit22]
        ·linarith only[un,ut,eu,cz,hv,we,pn,au,lf,xf,bad,gh,zp,ma,csplit7,csplit22]
      ·linarith only[ut,ii,an,eu,cz,hv,we,pn,au,lit0,lf,xf,bad,zp,ma,csplit21]
     ·rcases lt_or_ge (i) (1) with csplit7|csplit7
      ·rcases lt_or_ge (k) (71) with csplit6|csplit6
       ·linarith only[nb,so,nv,an,we,gh,ma,csplit7,csplit6]
       ·rcases lt_or_ge (u) (1) with csplit3|csplit3
        ·rcases lt_or_ge ((T/4)) (1) with csplit4|csplit4
         ·linarith only[ii,eu,hv,we,au,tu,fixed,lf,xf,bad,cm,zp,ma,csplit4,csplit3,csplit6]
         ·rcases lt_or_ge (w) (141) with csplit5|csplit5
          ·linarith only[un,ii,eu,cz,hv,we,pn,au,fixed,lf,xf,bad,gh,zp,ma,csplit5]
          ·linarith only[ii,eu,hv,pn,tu,lf,xf,bad,cm,zp,ma,csplit4,csplit5,csplit6,csplit3]
        ·linarith only[ut,nb,so,ii,nv,eu,cz,we,pn,au,lf,xf,bad,gh,zp,ma,csplit3]
      ·rcases lt_or_ge (k) (70) with csplit22|csplit22
       ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit22]
       ·linarith only[un,ut,eu,cz,hv,we,pn,au,lf,xf,bad,gh,zp,ma,csplit7,csplit22]
    ·rcases lt_or_ge (k) (73) with csplit16|csplit16
     ·linarith only[hv,we,gh,ma,csplit16]
     ·linarith only[ut,ii,hiv,eu,we,au,uv,lit0,lf,xf,bad,cm,zp,ma,csplit16]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,we,pn,au,bad,gh,zp,ma]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (k) (84) with csplit10|csplit10
     ·rcases lt_or_ge (i) (1) with csplit7|csplit7
      ·linarith only[nb,so,nv,an,we,gh,ma,csplit10,csplit7]
      ·linarith only[ut,nb,so,nv,an,eu,cz,we,pn,au,lf,bad,gh,zp,ma,csplit7]
     ·linarith only[ut,ii,an,eu,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit10]
    ·linarith only[ut,nb,so,ii,eu,cz,hv,we,pn,au,lf,bad,gh,zp,ma]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (k) (107) with csplit23|csplit23
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit7|csplit7
        ·linarith only[nv,we,w2,w5,lit2,ma,csplit7,csplit23]
        ·rcases lt_or_ge (p) (374) with csplit20|csplit20
         ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit7,csplit20]
         ·linarith only[ut,nv,eu,we,w2,au,fixed,xf,bad,cm,zp,ma,csplit7,csplit20]
       ·rcases lt_or_ge (i) (1) with csplit7|csplit7
        ·linarith only[nv,w2,w5,lit2,ma,csplit7,csplit23]
        ·linarith only[eu,hv,lit2,csplit7]
       ·linarith only[ut,nv,hiv,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
      ·linarith only[ut,ii,eu,hv,we,au,fixed,lit0,xf,bad,cm,zp,ma,csplit23]
     ·linarith only[hiv,eu,hv,we,w2,w5,au,fixed,lit0,xf,bad,cm,zp,ma]
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (k) (107) with csplit23|csplit23
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit7|csplit7
        ·linarith only[hv,we,w5,lit2,ma,csplit7,csplit23]
        ·linarith only[ut,hiv,eu,hv,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit7]
       ·rcases lt_or_ge (i) (1) with csplit7|csplit7
        ·linarith only[hv,we,w2,w5,lit2,ma,csplit7,csplit23]
        ·linarith only[hiv,eu,lit2,csplit7]
       ·linarith only[ut,nv,hiv,hv,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
      ·rcases lt_or_ge (v) (1) with csplit15|csplit15
       ·linarith only[ut,ii,eu,hv,we,fixed,lit0,xf,bad,cm,zp,ma,csplit15,csplit23]
       ·linarith only[ut,ii,eu,hv,we,w2,fixed,lit0,xf,bad,cm,zp,ma,csplit15]
     ·linarith only[hiv,eu,hv,we,w2,w5,au,fixed,lit0,xf,bad,cm,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases lit10 with lit10|lit10|lit10|lit10
     ·linarith only[fixed,lit10]
     ·linarith only[ut,hiv,eu,we,w2,w5,au,lit0,lit10,lf,xf,bad,cm,zp,ma]
     ·linarith only[ut,hiv,eu,we,w2,w5,au,fixed,lit10,lf,xf,bad,cm,zp,ma]
     ·linarith only[ut,hiv,eu,we,w2,w5,uv,fixed,lit10,lf,xf,bad,cm,zp,ma]
    ·linarith only[hiv,eu,we,w2,w5,au,uv,fixed,lit0,lf,xf,bad,cm,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases lit10 with lit10|lit10|lit10|lit10
     ·linarith only[fixed,lit10]
     ·linarith only[ut,hiv,eu,we,w2,w5,au,lit0,lit10,lf,xf,bad,cm,zp,ma]
     ·linarith only[ut,hiv,eu,we,w2,w5,au,uv,lit10,lf,xf,bad,cm,zp,ma]
     ·linarith only[ut,hiv,eu,we,w2,w5,au,uv,lit10,lf,xf,bad,cm,zp,ma]
    ·linarith only[hiv,eu,we,w2,w5,au,uv,fixed,lit0,lf,xf,bad,cm,zp,ma]
set_option maxHeartbeats 85000000 in
theorem payG128e472 : TriEligible72 .e .psi 128 ⟨1000041000,941820794,-1101952400,181739332,710727664,-892463717,-135322334,0,36523655,1102013020,24959584,36380978,-403213091,10,40286067,0,1277156⟩ 29388190 13561491:=by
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
  have bad:0≤ -1-((1000041000)*(i-b)+(941820794)*b+(-1101952400)*v+(181739332)*k+(710727664)*(r-u)+(-892463717)*e+(-135322334)*(w-u)+(36523655)*c+(24959584)*p+(36380978)*T+(10)*z+(40286067)*L+(1277156)*yT+13561491*yV+29388190*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,so,ii,rn,hs,cz,gap,pn,bad,zp,ezr,erz,zeroC]
   ·linarith only[un,ut,bi,ii,nv,cz,gap,pn,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases gap with gap|gap
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[ut,bi,nv,en,cz,hz,tight,pn,fixed,lf,bad,zpay,zp,ez,zeroC]
     ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
      ·linarith only[fixed,zero67plus]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,bi,rn,lim,cz,gap,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,bi,ii,hiv,lim,cz,uv,lf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
       ·linarith only[un,ut,bi,hiv,lim,cz,lf,bad,zpay,zero67plus,zero67,zp,ez,ezr,zeroC]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,bi,hiv,en,lim,cz,lf,bad,za,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,bi,hiv,en,cz,hz,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[un,ut,bi,en,lim,cz,lf,bad,zpay,zero67plus,zero67,zp,ez,ezr,zeroC]
       ·linarith only[un,ut,bi,ii,hiv,lim,cz,lf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,bi,rn,lim,cz,gap,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,bi,hiv,en,lim,cz,lf,bad,za,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,bi,hiv,en,cz,hz,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,en,lim,cz,fixed,lf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,rn,en,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,bi,rn,lim,cz,gap,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,bi,hiv,en,cz,hz,fixed,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,bi,hiv,en,lim,cz,lf,bad,za,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,bi,hiv,en,cz,hz,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
    ·rcases hv with hv|hv
     ·rcases zpay with zpay|zpay|zpay
      ·linarith only[fixed,zpay]
      ·linarith only[ut,bi,nv,en,cz,tight,gap,pn,fixed,lf,bad,zpay,zp,ez,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,ut,bi,nv,eu,lim,cz,lf,bad,zpay,za,zp,ez,ezr,zeroC]
       ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
        ·linarith only[fixed,zero67]
        ·linarith only[un,ut,bi,nv,eu,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
        ·linarith only[ut,bi,ii,lim,cz,hv,gap,fixed,lf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[un,ut,bi,ii,lim,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,bi,ii,cz,hv,gap,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
        ·linarith only[un,ut,bi,ii,lim,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[un,ut,bi,ii,lim,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
     ·rcases large with large|large
      ·linarith only[nv,en,hv,tight,gap,large,ez,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,bi,nv,rn,cz,hv,fixed,lf,bad,large,za,zp,ez,ezr,zeroC]
       ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
        ·linarith only[fixed,zero67]
        ·rcases zpay with zpay|zpay|zpay
         ·linarith only[fixed,zpay]
         ·linarith only[nv,en,hv,gap,zpay,za,ez,zeroC]
         ·linarith only[un,bi,ii,nv,rn,cz,hv,lf,bad,large,zpay,zero67,zp,ezr,zeroC]
        ·rcases vc with vc|vc
         ·linarith only[un,ut,bi,ii,cz,hv,gap,vc,lf,bad,zero67,zp,ezr,zeroC]
         ·linarith only[ut,bi,ii,en,cz,hv,vc,lf,bad,zero67,zp,ezr,erz,zeroC]
        ·rcases vc with vc|vc
         ·linarith only[un,ut,bi,ii,cz,hv,gap,vc,lf,bad,zero67,zp,ezr,zeroC]
         ·linarith only[ut,bi,ii,en,cz,hv,vc,lf,bad,zero67,zp,ezr,erz,zeroC]
        ·rcases vc with vc|vc
         ·linarith only[ut,bi,ii,cz,gap,vc,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
         ·linarith only[ut,bi,en,cz,hv,vc,au,lf,bad,zero67,zp,ezr,erz,zeroC]
        ·rcases vc with vc|vc
         ·linarith only[un,ut,bi,ii,cz,hv,gap,vc,lf,bad,zero67,zp,ezr,zeroC]
         ·linarith only[ut,bi,ii,en,cz,hv,vc,lf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[un,ut,bi,ii,en,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[bi,nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
    ·rcases lt_or_ge ((T/4)) (67) with csplit0|csplit0
     ·linarith only[bi,nv,rn,cz,hz,tight,tu,floor,fixed67,lf,bad,zp,ezr,erz,zeroC,csplit0]
     ·linarith only[bi,nv,rn,cz,hz,tight,tu,floor,lf,bad,zp,ez,ezr,erz,zeroC,csplit0]
  ·rcases fixed with fixed|fixed
   ·rcases gap with gap|gap
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[ut,bi,nv,en,cz,tight,pn,fixed,lf,bad,zpay,zp,ez,erz,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,bi,rn,lim,cz,gap,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,bi,nv,hiv,en,lim,cz,fixed,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,hiv,rn,lim,cz,lf,bad,zero67,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,en,cz,tight,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
    ·rcases large with large|large
     ·linarith only[ut,bi,nv,en,cz,tight,gap,floor,fixed,lf,bad,large,zp,ez,zeroC]
     ·rcases zpay with zpay|zpay|zpay
      ·linarith only[fixed,zpay]
      ·linarith only[ut,bi,nv,en,cz,tight,gap,pn,fixed,lf,bad,zpay,zp,ez,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,bi,nv,lim,cz,lf,bad,large,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,bi,ii,en,lim,cz,gap,fixed,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,hiv,rn,en,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,hiv,en,cz,tight,gap,au,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,hiv,rn,en,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,ii,rn,en,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[bi,nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
    ·linarith only[bi,nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
  ·linarith only[bi,nv,rn,en,cz,tight,floor,lf,bad,rb,zp,ez,ezr,erz,zeroC]
  ·linarith only[ut,bi,so,ii,cz,pn,uk,uv,lf,bad,zp,ez,kwz,zeroC]
  ·linarith only[ut,bi,so,ii,cz,pn,uk,uv,lf,bad,zp,ez,kwz,zeroC]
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
  have bad:0≤ -1-((1000041000)*(i-b)+(941820794)*b+(-1101952400)*v+(181739332)*k+(710727664)*(r-u)+(-892463717)*e+(-135322334)*(w-u)+(36523655)*c+(1102013020)*e+(24959584)*p+(36380978)*T+(-403213091)*g+(10)*z+(40286067)*L+(1277156)*yT+13561491*yV+29388190*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,en,cz,we,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,bi,ii,hiv,cz,we,isrc,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uk,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,bi,so,hiv,cz,we,isrc,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
  ·rcases fy with fy|fy|fy|fy|fy
   ·rcases fyU with fyU|fyU
    ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,bad,gh,ff,zp,fy,fyU,fyV]
   ·rcases fx with fx|fx|fx
    ·rcases fyU with fyU|fyU
     ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
     ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
    ·linarith only[fx,fy]
    ·linarith only[fx,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[fx,fy]
    ·rcases fyU with fyU|fyU
     ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,bad,gh,ff,fx,zp,fy,fyU,fyV]
     ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,bad,gh,ff,fx,zp,fy,fyU,fyV]
    ·rcases fyU with fyU|fyU
     ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
     ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
   ·rcases fyU with fyU|fyU
    ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
   ·rcases fyU with fyU|fyU
    ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,bad,rb,ff,zp,fy,fyU,fyV]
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
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have cdiv:c=256*(c/256)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000041000)*(i-b)+(941820794)*b+(-1101952400)*v+(181739332)*k+(710727664)*(r-u)+(-892463717)*e+(-135322334)*(w-u)+(36523655)*c+(1102013020)*e+(24959584)*p+(36380978)*T+(-403213091)*g+(10)*z+(40286067)*L+(1277156)*yT+13561491*yV+29388190*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,bad,nw,nl,zp,nm,ml,my,mz]
   ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,bad,gh,nw,zp,nm,ml,mz]
   ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,bad,gh,nw,zp,nm,mz]
   ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,bad,gh,nw,zp,nm,ml,mz]
   ·rcases my with my|my
    ·linarith only[nb,so,rn,en,isrc,pn,au,uv,floor,bad,rb,cm,nw,zp,nm,ml,my,mz]
    ·linarith only[nb,so,ii,rn,an,en,cz,pn,au,floor,bad,rb,gh,nw,zp,nm,my,mz]
  ·rcases mg with mg|mg
   ·rcases my with my|my
    ·rcases mz with mz|mz|mz|mz|mz
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mz]
     ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,mz]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (w) (43) with csplit0|csplit0
       ·linarith only[ut,bi,ii,en,cz,hv,pn,uv,bad,nk,zp,nm,ml,mg,mz,csplit0]
       ·linarith only[ut,nb,so,nv,cz,isrc,pn,uv,bad,nw,zp,nm,ml,mg,mz,csplit0]
      ·rcases lt_or_ge (w) (42) with csplit1|csplit1
       ·rcases lt_or_ge (((r-e)/2)) (32) with csplit2|csplit2
        ·linarith only[ut,bi,hiv,eu,cz,stepR,hv,pn,au,bad,zp,nm,ml,mg,mz,csplit1,csplit2]
        ·linarith only[ut,bi,ii,stepR,hv,isrc,pn,au,bad,cm,nk,zp,nm,ml,my,mz,csplit1,csplit2]
       ·linarith only[ut,bi,ii,hv,isrc,pn,au,bad,cm,nk,nw,zp,my,mz,csplit1]
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nw,zp,nm,mg,my,mz]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mg,my]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·rcases lt_or_ge ((c/256)) (1) with csplit3|csplit3
      ·linarith only[cm,cdiv,mz,csplit3]
      ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,cdiv,nw,zp,nm,mg,my,mz,csplit3]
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
  have gdiv:g=128*(g/128):=by clear * - hg;omega
  have cdiv:c=256*(c/256)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  have dbl:g≤128∨3*128≤g∨4*(k-r+w)≤9*128∨4*(k-r+w)=10*128∧0≤L∨11*128≤4*(k-r+w):=by clear * - hb2 hg bucket;omega
  have trp:g≤2*128∨4*128≤g∨4*(k-r+w)≤15*128∨4*(k-r+w)=16*128∧0≤L∧ -128≤xT∨17*128≤4*(k-r+w):=by clear * - hb3 hg bucket;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000041000)*(i-b)+(941820794)*b+(-1101952400)*v+(181739332)*k+(710727664)*(r-u)+(-892463717)*e+(-135322334)*(w-u)+(36523655)*c+(1102013020)*e+(24959584)*p+(36380978)*T+(-403213091)*g+(10)*z+(40286067)*L+(1277156)*yT+13561491*yV+29388190*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases lt_or_ge ((g/128)) (4) with csplit1|csplit1
   ·rcases dbl with dbl|dbl|dbl|dbl|dbl
    ·linarith only[dbl,ma]
    ·rcases trp with trp|trp|trp|trp|trp
     ·linarith only[dbl,trp]
     ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
     ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,bad,cm,dbl,trp,zp,ma]
     ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
     ·rcases fixed with fixed|fixed
      ·rcases lit0 with lit0|lit0|lit0
       ·linarith only[fixed,lit0]
       ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
       ·rcases hv with hv|hv
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·linarith only[fixed,lit10]
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·rcases lt_or_ge (i) (1) with csplit2|csplit2
           ·linarith only[ut,bi,we,w2,w5,fixed,lit0,lit10,lit2,lf,bad,gdiv,cm,trp,zp,ma,csplit2,csplit1]
           ·linarith only[ut,bi,nv,eu,we,w2,fixed,lit0,lit2,lf,bad,gdiv,cm,trp,zp,ma,csplit2,csplit1]
          ·rcases lt_or_ge (i) (1) with csplit2|csplit2
           ·linarith only[ut,bi,we,w2,w5,fixed,lit0,lit10,lit2,lf,bad,gdiv,cm,trp,zp,ma,csplit2,csplit1]
           ·linarith only[eu,hv,lit2,csplit2]
          ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
         ·rcases lt_or_ge (e) (1) with csplit3|csplit3
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·linarith only[ut,bi,ii,nv,we,w2,au,lit10,lit2,lf,bad,gdiv,cm,trp,zp,ma,csplit3,csplit1]
           ·linarith only[ii,hv,lit2,csplit3]
           ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
          ·linarith only[ut,bi,nv,we,w2,w5,fixed,lit10,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3,csplit1]
         ·linarith only[ut,bi,hiv,hv,we,w2,w5,fixed,lit10,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases lt_or_ge (i) (1) with csplit2|csplit2
          ·linarith only[ut,bi,hv,we,w2,w5,fixed,lit0,lit2,lf,bad,gdiv,cm,trp,zp,ma,csplit2,csplit1]
          ·linarith only[ut,bi,eu,hv,we,w2,fixed,lit0,lit2,lf,bad,gdiv,cm,trp,zp,ma,csplit2,csplit1]
         ·rcases lt_or_ge (i) (1) with csplit2|csplit2
          ·linarith only[ut,bi,hv,we,w2,w5,fixed,lit0,lit2,lf,bad,gdiv,cm,trp,zp,ma,csplit2,csplit1]
          ·linarith only[hiv,eu,lit2,csplit2]
         ·linarith only[ut,bi,ii,nv,en,hv,we,w2,fixed,lit2,lf,bad,cm,trp,zp,ma]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·linarith only[bi,nv,we,w2,w5,pn,floor,fixed,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit1]
       ·rcases hv with hv|hv
        ·linarith only[bi,hv,we,w5,pn,au,floor,fixed,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit1]
        ·linarith only[nv,hv,au,csplit0]
    ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,bad,cm,dbl,zp,ma]
    ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,bad,cm,dbl,zp,ma]
    ·rcases lt_or_ge ((c/256)) (1) with csplit5|csplit5
     ·linarith only[cm,cdiv,ma,csplit5]
     ·rcases lit0 with lit0|lit0|lit0
      ·rcases fixed with fixed|fixed
       ·linarith only[fixed,lit0]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[fixed67,lit0]
        ·rcases lt_or_ge (u) (1) with csplit0|csplit0
         ·rcases lt_or_ge ((g/128)) (3) with csplit4|csplit4
          ·linarith only[bi,nv,en,we,w2,w5,floor,fixed67,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit0,csplit4,csplit5]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit4]
           ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
           ·linarith only[nb,so,ii,nv,an,en,we,pn,au,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit4]
           ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
           ·linarith only[bi,nv,we,w2,w5,pn,floor,fixed,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit1]
         ·rcases hv with hv|hv
          ·rcases lt_or_ge ((g/128)) (3) with csplit4|csplit4
           ·linarith only[bi,en,hv,we,w5,au,floor,fixed67,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit0,csplit4,csplit5]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit4]
            ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
            ·linarith only[ut,nb,so,ii,nv,en,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit4]
            ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
            ·linarith only[bi,hv,we,w5,pn,au,floor,fixed,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit1]
          ·linarith only[nv,hv,au,csplit0]
      ·rcases fixed with fixed|fixed
       ·rcases lt_or_ge ((g/128)) (3) with csplit4|csplit4
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·linarith only[ut,bi,ii,nv,we,w2,au,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit4,csplit5]
         ·rcases lt_or_ge (i) (1) with csplit2|csplit2
          ·rcases lt_or_ge (e) (1) with csplit3|csplit3
           ·linarith only[ii,lit2,isrc,csplit3]
           ·linarith only[ut,bi,we,w2,w5,au,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit4,csplit2,csplit3,csplit5]
          ·linarith only[hiv,eu,lit2,csplit2]
         ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit4]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit4]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit4]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
         ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
       ·rcases fixed67 with fixed67|fixed67
        ·rcases lt_or_ge ((g/128)) (3) with csplit4|csplit4
         ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit4]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit4]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit4]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
          ·rcases lt_or_ge (i) (1) with csplit2|csplit2
           ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,trp,zp,ma,csplit2,csplit1]
           ·linarith only[ut,bi,nv,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2,csplit1]
        ·rcases lt_or_ge ((g/128)) (3) with csplit4|csplit4
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·linarith only[bi,nv,en,we,w2,w5,fixed67,lit0,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit4,csplit0,csplit5]
          ·linarith only[bi,ii,we,w5,au,uv,fixed67,lit0,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit4,csplit0,csplit5]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit4]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit4]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
          ·linarith only[bi,nv,en,we,w2,w5,au,fixed67,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
      ·rcases fixed with fixed|fixed
       ·rcases lt_or_ge ((g/128)) (3) with csplit4|csplit4
        ·rcases hv with hv|hv
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·rcases lt_or_ge (i) (1) with csplit2|csplit2
           ·rcases lt_or_ge (e) (1) with csplit3|csplit3
            ·linarith only[ut,bi,ii,we,w2,au,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit4,csplit3,csplit5]
            ·linarith only[ut,bi,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit4,csplit2,csplit3,csplit5]
           ·linarith only[ut,bi,nv,eu,we,w2,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit4,csplit2,csplit5]
          ·rcases lt_or_ge (i) (1) with csplit2|csplit2
           ·rcases lt_or_ge (e) (1) with csplit3|csplit3
            ·linarith only[ii,hv,lit2,csplit3]
            ·linarith only[ut,bi,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit4,csplit2,csplit3,csplit5]
           ·linarith only[eu,hv,lit2,csplit2]
          ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit4]
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·rcases lt_or_ge (i) (1) with csplit2|csplit2
           ·rcases lt_or_ge (v) (1) with csplit6|csplit6
            ·rcases lt_or_ge (e) (1) with csplit3|csplit3
             ·linarith only[ut,bi,ii,hv,we,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit4,csplit6,csplit3,csplit5]
             ·linarith only[ut,bi,hv,we,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit4,csplit2,csplit6,csplit3,csplit5]
            ·linarith only[ut,bi,ii,eu,hv,we,w2,au,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit4,csplit6,csplit5]
           ·linarith only[ut,bi,hiv,eu,hv,we,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit4,csplit2,csplit5]
          ·rcases lt_or_ge (i) (1) with csplit2|csplit2
           ·rcases lt_or_ge (v) (1) with csplit6|csplit6
            ·rcases lt_or_ge (e) (1) with csplit3|csplit3
             ·linarith only[ii,lit2,csplit6,csplit3]
             ·linarith only[ut,bi,hv,we,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit4,csplit2,csplit6,csplit3,csplit5]
            ·linarith only[ut,bi,ii,eu,hv,we,w2,au,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit4,csplit6,csplit5]
           ·linarith only[hiv,eu,lit2,csplit2]
          ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit4]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit4]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit4]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
         ·rcases hv with hv|hv
          ·rcases lit10 with lit10|lit10|lit10|lit10
           ·linarith only[fixed,lit10]
           ·rcases lit2 with lit2|lit2|lit2|lit2
            ·linarith only[fixed,lit2]
            ·rcases lt_or_ge (i) (1) with csplit2|csplit2
             ·linarith only[ut,bi,we,w2,w5,fixed,lit0,lit10,lit2,lf,bad,gdiv,cm,trp,zp,ma,csplit2,csplit1]
             ·linarith only[ut,bi,nv,eu,we,w2,fixed,lit0,lit2,lf,bad,gdiv,cm,trp,zp,ma,csplit2,csplit1]
            ·rcases lt_or_ge (i) (1) with csplit2|csplit2
             ·linarith only[ut,bi,we,w2,w5,fixed,lit0,lit10,lit2,lf,bad,gdiv,cm,trp,zp,ma,csplit2,csplit1]
             ·linarith only[eu,hv,lit2,csplit2]
            ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
           ·rcases lt_or_ge (e) (1) with csplit3|csplit3
            ·rcases lit2 with lit2|lit2|lit2|lit2
             ·linarith only[fixed,lit2]
             ·linarith only[ut,bi,ii,nv,we,w2,au,lit10,lit2,lf,bad,gdiv,cm,trp,zp,ma,csplit3,csplit1]
             ·linarith only[ii,hv,lit2,csplit3]
             ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
            ·linarith only[ut,bi,nv,we,w2,w5,fixed,lit10,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3,csplit1]
           ·linarith only[ut,bi,hiv,hv,we,w2,w5,fixed,lit10,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases lt_or_ge (i) (1) with csplit2|csplit2
            ·linarith only[ut,bi,hv,we,w2,w5,fixed,lit0,lit2,lf,bad,gdiv,cm,trp,zp,ma,csplit2,csplit1]
            ·linarith only[ut,bi,eu,hv,we,w2,fixed,lit0,lit2,lf,bad,gdiv,cm,trp,zp,ma,csplit2,csplit1]
           ·rcases lt_or_ge (i) (1) with csplit2|csplit2
            ·linarith only[ut,bi,hv,we,w2,w5,fixed,lit0,lit2,lf,bad,gdiv,cm,trp,zp,ma,csplit2,csplit1]
            ·linarith only[hiv,eu,lit2,csplit2]
           ·linarith only[ut,bi,ii,nv,en,hv,we,w2,fixed,lit2,lf,bad,cm,trp,zp,ma]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases lt_or_ge ((g/128)) (3) with csplit4|csplit4
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit4]
          ·linarith only[bi,nv,en,we,w2,w5,fixed67,lit0,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit0,csplit4,csplit5]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit4]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit4]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
          ·linarith only[bi,nv,hiv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit1]
        ·rcases lt_or_ge ((g/128)) (3) with csplit4|csplit4
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[ut,fixed67,csplit0]
          ·linarith only[bi,ii,we,w5,au,uv,fixed67,lit0,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit0,csplit4,csplit5]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit4]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
          ·linarith only[ut,nb,so,ii,nv,en,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit4]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
          ·linarith only[bi,hiv,we,w2,w5,au,uv,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
   ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,gdiv,cm,zp,ma,csplit1]
  ·linarith only[ut,nb,so,nv,an,en,cz,wh,we,pn,au,bad,gh,zp,ma]
  ·linarith only[ut,nb,so,nv,an,en,cz,wh,we,pn,au,lf,bad,gh,zp,ma]
  ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,bad,gh,zp,ma]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (w) (141) with csplit7|csplit7
    ·linarith only[un,ut,bi,ii,en,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit7]
    ·rcases lt_or_ge (u) (1) with csplit0|csplit0
     ·rcases lt_or_ge (k) (71) with csplit8|csplit8
      ·rcases lt_or_ge (i) (1) with csplit2|csplit2
       ·linarith only[nb,so,nv,csplit7,csplit2,csplit8]
       ·rcases lt_or_ge (w) (142) with csplit9|csplit9
        ·linarith only[un,ut,bi,an,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit2,csplit9]
        ·linarith only[ut,nb,so,nv,hiv,pn,lf,bad,cm,isrc,zp,ma,csplit0,csplit9]
      ·rcases fixed with fixed|fixed
       ·linarith only[ut,bi,ii,en,hv,pn,fixed,lf,bad,cm,zp,ma,csplit7,csplit8]
       ·rcases lt_or_ge ((T/4)) (1) with csplit10|csplit10
        ·linarith only[bi,ii,en,hv,we,tu,fixed,lf,bad,cm,zp,ma,csplit7,csplit0,csplit10,csplit8]
        ·linarith only[bi,ii,en,hv,pn,tu,lf,bad,cm,zp,ma,csplit7,csplit0,csplit10,csplit8]
     ·linarith only[ut,nb,so,ii,nv,en,cz,we,pn,au,lf,bad,gh,zp,ma,csplit0]
   ·rcases lt_or_ge (w) (141) with csplit7|csplit7
    ·linarith only[un,ut,bi,ii,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit7]
    ·linarith only[hv,we,ma,csplit7]
  ·rcases lt_or_ge (w) (154) with csplit11|csplit11
   ·linarith only[un,ut,bi,ii,an,cz,we,pn,au,bad,gh,isrc,zp,ma,csplit11]
   ·rcases lt_or_ge (i) (1) with csplit2|csplit2
    ·rcases lt_or_ge (u) (1) with csplit0|csplit0
     ·rcases lt_or_ge (((r-e)/2)) (52) with csplit12|csplit12
      ·linarith only[ut,nb,so,nv,stepR,pn,bad,cm,zp,ma,csplit11,csplit2,csplit0,csplit12]
      ·linarith only[ut,nb,so,ii,en,stepR,pn,bad,cm,isrc,zp,ma,csplit0,csplit12]
     ·linarith only[ut,nb,so,ii,nv,en,cz,we,pn,au,bad,gh,zp,ma,csplit0]
    ·rcases lt_or_ge (k) (76) with csplit13|csplit13
     ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit13]
     ·linarith only[un,ut,so,hiv,cz,we,pn,au,bad,gh,isrc,zp,ma,csplit2,csplit13]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (k) (84) with csplit14|csplit14
    ·rcases lt_or_ge (i) (1) with csplit2|csplit2
     ·linarith only[nb,so,nv,an,we,gh,ma,csplit14,csplit2]
     ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit2]
    ·linarith only[un,ut,bi,ii,en,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit14]
   ·linarith only[ut,nb,so,ii,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma]
  ·rcases fixed with fixed|fixed
   ·rcases lit0 with lit0|lit0|lit0
    ·linarith only[fixed,lit0]
    ·rcases lit2 with lit2|lit2|lit2|lit2
     ·linarith only[fixed,lit2]
     ·rcases lt_or_ge (w) (171) with csplit20|csplit20
      ·linarith only[ut,bi,ii,an,en,cz,we,w2,au,lit0,bad,gh,zp,ma,csplit20]
      ·rcases lt_or_ge (e) (1) with csplit3|csplit3
       ·linarith only[ut,bi,ii,we,fixed,lit0,lit2,bad,cm,isrc,zp,ma,csplit20,csplit3]
       ·rcases lt_or_ge (p) (374) with csplit24|csplit24
        ·linarith only[ut,bi,nv,hiv,eu,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit24]
        ·rcases lt_or_ge (i) (1) with csplit2|csplit2
         ·linarith only[ut,bi,we,w2,w5,fixed,lit0,bad,cm,zp,ma,csplit20,csplit3,csplit2]
         ·linarith only[ut,bi,nv,we,w2,au,lit2,bad,cm,zp,ma,csplit3,csplit24,csplit2]
     ·linarith only[ut,bi,nv,eu,we,w2,w5,fixed,lit0,lit2,bad,cm,zp,ma]
     ·linarith only[ut,bi,nv,en,we,w2,w5,au,lit2,bad,cm,isrc,zp,ma]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (w) (171) with csplit20|csplit20
      ·linarith only[ut,bi,ii,an,eu,cz,we,w2,au,lit0,bad,gh,zp,ma,csplit20]
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit2|csplit2
        ·rcases lt_or_ge (e) (1) with csplit3|csplit3
         ·linarith only[ut,bi,ii,we,w2,au,fixed,lit0,lit2,bad,cm,zp,ma,csplit3]
         ·linarith only[ut,bi,hv,we,w5,fixed,lit0,bad,cm,zp,ma,csplit2,csplit3,csplit20]
        ·rcases lt_or_ge (p) (374) with csplit24|csplit24
         ·linarith only[ut,bi,eu,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit2,csplit24]
         ·linarith only[ut,bi,an,we,w2,au,lit2,bad,cm,isrc,zp,ma,csplit2,csplit24]
       ·rcases lt_or_ge (i) (1) with csplit2|csplit2
        ·rcases lt_or_ge (e) (1) with csplit3|csplit3
         ·linarith only[ii,hv,lit2,csplit3]
         ·linarith only[ut,bi,hv,we,w5,fixed,lit0,bad,cm,zp,ma,csplit2,csplit3,csplit20]
        ·linarith only[eu,hv,lit2,csplit2]
       ·linarith only[ut,bi,nv,en,we,w2,w5,au,lit2,bad,cm,isrc,zp,ma]
     ·rcases lt_or_ge (v) (1) with csplit6|csplit6
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit2|csplit2
        ·rcases lt_or_ge (e) (1) with csplit3|csplit3
         ·linarith only[ut,bi,ii,hv,we,fixed,lit0,lit2,bad,cm,isrc,zp,ma,csplit3]
         ·linarith only[ut,bi,hv,we,w5,fixed,lit0,bad,cm,zp,ma,csplit2,csplit3,csplit6]
        ·linarith only[ut,bi,hiv,eu,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit2]
       ·rcases lt_or_ge (i) (1) with csplit2|csplit2
        ·rcases lt_or_ge (e) (1) with csplit3|csplit3
         ·linarith only[ii,lit2,isrc,csplit3]
         ·linarith only[ut,bi,hv,we,w5,fixed,lit0,bad,cm,zp,ma,csplit2,csplit3,csplit6]
        ·linarith only[hiv,eu,lit2,csplit2]
       ·linarith only[ut,bi,nv,en,hv,w2,w5,au,lit2,bad,cm,isrc,zp,ma]
      ·linarith only[ut,bi,ii,eu,hv,we,w2,fixed,lit0,bad,cm,zp,ma,csplit6]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[bi,nv,an,en,w2,w5,au,fixed,fixed67,bad,cm,isrc,zp,ma]
    ·rcases lt_or_ge (u) (1) with csplit0|csplit0
     ·rcases lt_or_ge (e) (1) with csplit3|csplit3
      ·rcases lt_or_ge (k) (107) with csplit18|csplit18
       ·linarith only[nv,w2,w5,isrc,ma,csplit3,csplit18]
       ·rcases lt_or_ge ((T/4)) (44) with csplit19|csplit19
        ·linarith only[un,bi,ii,we,au,tu,fixed67,bad,cm,isrc,zp,ma,csplit3,csplit18,csplit19]
        ·linarith only[un,bi,ii,cz,we,au,tu,floor,bad,gh,isrc,zp,ma,csplit3,csplit18,csplit19]
      ·rcases lt_or_ge (w) (171) with csplit20|csplit20
       ·linarith only[bi,ii,an,cz,we,w2,au,floor,fixed67,bad,gh,zp,ma,csplit3,csplit20]
       ·rcases lt_or_ge (i) (1) with csplit2|csplit2
        ·rcases lt_or_ge ((T/4)) (44) with csplit19|csplit19
         ·linarith only[bi,ii,we,w2,w5,tu,fixed67,bad,cm,zp,ma,csplit0,csplit3,csplit19,csplit20]
         ·linarith only[bi,we,w2,w5,tu,floor,bad,cm,zp,ma,csplit0,csplit3,csplit2,csplit19,csplit20]
        ·rcases lt_or_ge ((T/4)) (46) with csplit21|csplit21
         ·rcases lt_or_ge (w) (172) with csplit16|csplit16
          ·linarith only[bi,nv,we,w2,au,tu,fixed67,bad,cm,zp,ma,csplit3,csplit2,csplit21,csplit16]
          ·linarith only[bi,we,w5,tu,fixed67,bad,cm,isrc,zp,ma,csplit0,csplit3,csplit2,csplit21,csplit16]
         ·rcases lt_or_ge (w) (172) with csplit16|csplit16
          ·rcases lt_or_ge ((T/4)) (47) with csplit22|csplit22
           ·linarith only[bi,nv,we,w2,au,tu,fixed67,bad,cm,zp,ma,csplit3,csplit2,csplit16,csplit22]
           ·linarith only[bi,nv,hiv,an,cz,we,w2,au,tu,floor,bad,isrc,zp,ma,csplit16,csplit22]
          ·linarith only[bi,nv,hiv,we,w5,tu,floor,bad,cm,isrc,zp,ma,csplit0,csplit21,csplit16]
     ·rcases lt_or_ge (k) (107) with csplit18|csplit18
      ·rcases lt_or_ge (i) (1) with csplit2|csplit2
       ·linarith only[nv,we,w5,au,isrc,ma,csplit0,csplit2,csplit18]
       ·rcases lt_or_ge ((T/4)) (46) with csplit21|csplit21
        ·linarith only[bi,nv,we,w5,au,tu,fixed67,bad,cm,isrc,zp,ma,csplit0,csplit2,csplit21]
        ·linarith only[bi,nv,hiv,we,w5,au,tu,floor,bad,cm,isrc,zp,ma,csplit0,csplit21]
      ·linarith only[bi,ii,we,au,uv,floor,fixed67,bad,cm,isrc,zp,ma,csplit0,csplit18]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[bi,nv,an,en,w2,w5,au,fixed,fixed67,lf,bad,cm,isrc,zp,ma]
     ·linarith only[bi,nv,en,we,w2,w5,au,floor,fixed67,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,bi,nv,en,we,w2,w5,au,lit0,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,bi,hiv,we,w2,w5,au,uv,lit0,lf,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·linarith only[bi,nv,hiv,we,w2,w5,au,floor,fixed,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,bi,nv,en,we,w2,w5,au,lit0,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,bi,hiv,we,w2,w5,au,uv,lit0,lf,bad,cm,isrc,zp,ma]
set_option maxHeartbeats 85000000 in
theorem payG128e572 : TriEligible72 .e .psi 128 ⟨1000041000,1000041000,-1049476730,191993826,671094509,-863085055,-131349495,0,31308047,20120,22302838,68460533,-381406450,10,37908079,0,1783304⟩ 27434527 12279481:=by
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
  have bad:0≤ -1-((1000041000)*(i-b)+(1000041000)*b+(-1049476730)*v+(191993826)*k+(671094509)*(r-u)+(-863085055)*e+(-131349495)*(w-u)+(31308047)*c+(22302838)*p+(68460533)*T+(10)*z+(37908079)*L+(1783304)*yT+12279481*yV+27434527*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,ii,rn,hs,cz,gap,pn,bad,zp,ezr,erz,zeroC]
   ·linarith only[un,ut,ii,cz,gap,pn,ue,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases gap with gap|gap
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[ut,nv,en,cz,hz,tight,pn,fixed,lf,bad,zpay,zp,ez,zeroC]
     ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
      ·linarith only[fixed,zero67plus]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,ii,lim,cz,gap,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,ii,hiv,lim,cz,uv,lf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
       ·linarith only[un,ut,ii,lim,cz,lf,bad,zpay,zero67plus,zero67,zp,ez,ezr,zeroC]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,hiv,en,lim,cz,lf,bad,za,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,hiv,en,cz,hz,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[un,ut,ii,lim,cz,lf,bad,zpay,zero67plus,zero67,zp,ez,ezr,zeroC]
       ·linarith only[un,ut,ii,hiv,lim,cz,lf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,ii,lim,cz,gap,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,nv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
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
       ·linarith only[un,ut,ii,lim,cz,gap,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,hiv,en,lim,cz,lf,bad,za,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,hiv,en,cz,hz,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
    ·rcases hv with hv|hv
     ·rcases zpay with zpay|zpay|zpay
      ·linarith only[fixed,zpay]
      ·linarith only[ut,nv,en,cz,tight,gap,pn,fixed,lf,bad,zpay,zp,ez,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,ii,eu,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,ii,lim,cz,hv,gap,fixed,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[un,ut,ii,nv,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[un,ut,cz,hv,tight,gap,au,lf,bad,zero67,zp,ez,erz,zeroC]
       ·linarith only[un,ut,ii,lim,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[un,ut,ii,lim,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
     ·rcases large with large|large
      ·linarith only[nv,en,hv,tight,gap,large,ez,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·rcases zpay with zpay|zpay|zpay
        ·linarith only[fixed,zpay]
        ·linarith only[nv,en,hv,tight,gap,zpay,ez,zeroC]
        ·linarith only[un,ii,nv,rn,cz,hv,lf,bad,large,zpay,zero67,zp,ezr,zeroC]
       ·rcases vc with vc|vc
        ·linarith only[un,ut,ii,cz,hv,gap,vc,lf,bad,zero67,zp,ezr,zeroC]
        ·linarith only[ut,ii,en,cz,hv,vc,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[un,ut,ii,nv,cz,hv,gap,lf,bad,zero67,zp,ezr,zeroC]
       ·rcases vc with vc|vc
        ·rcases za with za|za|za
         ·linarith only[fixed,za]
         ·linarith only[un,nv,rn,cz,hv,fixed,lf,bad,large,za,zp,ez,ezr,zeroC]
         ·linarith only[ut,ii,cz,gap,vc,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,ii,en,cz,hv,vc,au,lf,bad,zero67,zp,erz,zeroC]
       ·rcases vc with vc|vc
        ·linarith only[un,ut,ii,cz,hv,gap,vc,lf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,ii,en,cz,hv,vc,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·rcases vc with vc|vc
        ·linarith only[un,ut,ii,cz,hv,gap,vc,lf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,ii,en,cz,hv,vc,lf,bad,zero67,zp,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
    ·linarith only[ii,nv,rn,cz,hz,tight,ur,floor,fixed67,lf,bad,zp,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases gap with gap|gap
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[ut,nv,en,cz,tight,pn,fixed,lf,bad,zpay,zp,ez,erz,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,ii,lim,cz,gap,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,hiv,rn,lim,cz,lf,bad,zero67,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,nv,rn,en,cz,tight,lf,bad,zero67,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
    ·rcases large with large|large
     ·linarith only[ut,nv,en,cz,tight,gap,floor,fixed,lf,bad,large,zp,ez,zeroC]
     ·rcases zpay with zpay|zpay|zpay
      ·linarith only[fixed,zpay]
      ·linarith only[ut,nv,en,cz,tight,gap,pn,fixed,lf,bad,zpay,zp,ez,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[ut,ii,nv,lim,cz,lf,bad,large,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,ii,en,lim,cz,gap,fixed,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,nv,rn,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,hiv,an,en,cz,tight,gap,au,lf,bad,zero67,zp,erz,zeroC]
       ·linarith only[ut,ii,rn,en,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,ii,rn,en,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
    ·linarith only[ii,nv,rn,cz,hz,tight,ur,floor,fixed67,lf,bad,zp,erz,zeroC]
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
  have bad:0≤ -1-((1000041000)*(i-b)+(1000041000)*b+(-1049476730)*v+(191993826)*k+(671094509)*(r-u)+(-863085055)*e+(-131349495)*(w-u)+(31308047)*c+(20120)*e+(22302838)*p+(68460533)*T+(-381406450)*g+(10)*z+(37908079)*L+(1783304)*yT+12279481*yV+27434527*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,we,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,ii,hiv,eu,cz,we,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uk,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,we,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,ii,hiv,eu,cz,we,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
  ·rcases fy with fy|fy|fy|fy|fy
   ·rcases fyU with fyU|fyU
    ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,lf,bad,gh,ff,zp,fy,fyU,fyV]
   ·rcases fx with fx|fx|fx
    ·rcases fyU with fyU|fyU
     ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
     ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
    ·linarith only[fx,fy]
    ·linarith only[fx,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[fx,fy]
    ·rcases fyU with fyU|fyU
     ·linarith only[ut,nb,so,ii,an,eu,cz,we,pn,au,bad,gh,ff,fx,zp,fy,fyU,fyV]
     ·linarith only[ut,nb,so,ii,an,eu,cz,we,pn,au,bad,gh,ff,fx,zp,fy,fyU,fyV]
    ·rcases fyU with fyU|fyU
     ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
     ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
   ·rcases fyU with fyU|fyU
    ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
   ·rcases fyU with fyU|fyU
    ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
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
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have cdiv:c=256*(c/256)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have nv2:v≤0∨2≤r:=by clear * - nr nv hiv ii;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000041000)*(i-b)+(1000041000)*b+(-1049476730)*v+(191993826)*k+(671094509)*(r-u)+(-863085055)*e+(-131349495)*(w-u)+(31308047)*c+(20120)*e+(22302838)*p+(68460533)*T+(-381406450)*g+(10)*z+(37908079)*L+(1783304)*yT+12279481*yV+27434527*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,ii,nv,an,eu,pn,au,bad,cm,nw,nl,zp,nm,ml,my,mz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,bad,gh,nw,zp,nm,ml,mz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,bad,gh,nw,zp,nm,mz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,bad,gh,nw,zp,nm,ml,mz]
   ·rcases my with my|my
    ·linarith only[ut,nb,so,hiv,rn,eu,pn,au,ue,bad,rb,cm,nw,zp,nm,ml,my,mz]
    ·linarith only[ut,nb,so,ii,hs,an,eu,cz,pn,au,bad,gh,nw,zp,nm,ml,my,mz]
  ·rcases mg with mg|mg
   ·rcases my with my|my
    ·rcases mz with mz|mz|mz|mz|mz
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mz]
     ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nw,zp,nm,mz]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (w) (43) with csplit0|csplit0
       ·linarith only[ut,ii,eu,cz,hv,pn,uv,bad,nk,zp,nm,ml,mg,mz,csplit0]
       ·linarith only[ut,nb,so,hiv,eu,cz,pn,uv,bad,nw,zp,nm,ml,mg,mz,csplit0]
      ·rcases lt_or_ge (w) (42) with csplit1|csplit1
       ·rcases lt_or_ge (((r-e)/2)) (32) with csplit2|csplit2
        ·linarith only[ut,hiv,eu,cz,stepR,hv,pn,au,bad,nk,zp,nm,ml,mg,mz,csplit2]
        ·linarith only[un,ut,ii,stepR,isrc,pn,uv,bad,cm,nk,zp,my,mz,csplit1,csplit2]
       ·linarith only[ut,ii,eu,hv,pn,au,bad,cm,nk,nw,zp,my,mz,csplit1]
     ·linarith only[ut,nb,so,hiv,eu,pn,au,uv,floor,bad,cm,nw,zp,nm,mg,my,mz]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mg,my]
   ·rcases lt_or_ge (((r-e)/2)) (0) with csplit5|csplit5
    ·linarith only[rn,eu,stepR,csplit5]
    ·rcases mz with mz|mz|mz|mz|mz
     ·rcases my with my|my
      ·linarith only[my,mz]
      ·rcases lt_or_ge ((c/256)) (1) with csplit3|csplit3
       ·linarith only[cm,cdiv,mz,csplit3]
       ·rcases nv2 with nv2|nv2
        ·rcases lt_or_ge (w) (1) with csplit4|csplit4
         ·linarith only[un,ut,nb,so,ii,pn,ue,bad,cdiv,nk,nv2,zp,mg,my,mz,csplit3,csplit4]
         ·rcases lt_or_ge (u) (1) with csplit6|csplit6
          ·linarith only[ut,nb,so,nv,eu,stepR,pn,bad,cdiv,nw,zp,mg,my,mz,csplit3,csplit4,csplit5,csplit6]
          ·linarith only[ut,ii,eu,pn,uk,ue,bad,cdiv,nk,nv2,zp,mg,my,mz,csplit3,csplit6]
        ·rcases lt_or_ge (((r-e)/2)) (1) with csplit7|csplit7
         ·linarith only[eu,stepR,nv2,csplit7]
         ·linarith only[un,ut,nb,so,ii,eu,stepR,pn,uv,bad,cdiv,nw,zp,mg,my,mz,csplit3,csplit7]
     ·linarith only[gh,mg,mz]
     ·linarith only[gh,mg,mz]
     ·linarith only[gh,mg,mz]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (i) (1) with csplit8|csplit8
       ·rcases lt_or_ge (e) (1) with csplit9|csplit9
        ·rcases my with my|my
         ·linarith only[un,ut,nb,so,ii,hv,pn,ue,bad,cm,nw,zp,mg,my,mz,csplit9]
         ·linarith only[un,ut,nb,so,ii,cz,hv,pn,ue,bad,nw,zp,mg,my,mz,csplit9]
        ·rcases lt_or_ge (k) (1) with csplit10|csplit10
         ·linarith only[un,nb,so,nv,ue,nk,csplit8,csplit9,csplit10]
         ·rcases my with my|my
          ·linarith only[un,ut,ii,eu,hv,pn,ue,bad,cm,nk,zp,mg,my,mz,csplit10]
          ·linarith only[un,ut,ii,eu,cz,hv,pn,ue,bad,nk,zp,mg,my,mz,csplit10]
       ·rcases lt_or_ge (k) (0) with csplit11|csplit11
        ·linarith only[nb,so,nv,hiv,stepR,isrc,nk,csplit11,csplit5]
        ·rcases my with my|my
         ·linarith only[un,ut,eu,hv,pn,ue,bad,cm,nk,zp,mg,my,mz,csplit8,csplit11]
         ·linarith only[un,ut,eu,cz,hv,pn,ue,bad,nk,zp,mg,my,mz,csplit8,csplit11]
      ·rcases lt_or_ge (w) (1) with csplit4|csplit4
       ·rcases lt_or_ge (v) (1) with csplit13|csplit13
        ·rcases my with my|my
         ·linarith only[un,ut,ii,eu,hv,pn,ue,bad,cm,nk,zp,mg,my,mz,csplit13]
         ·linarith only[un,ut,ii,eu,cz,hv,pn,ue,bad,nk,zp,mg,my,mz,csplit13]
        ·rcases nv2 with nv2|nv2
         ·linarith only[nv2,csplit13]
         ·rcases lt_or_ge (k) (3) with csplit14|csplit14
          ·rcases lt_or_ge (((r-e)/2)) (1) with csplit7|csplit7
           ·linarith only[eu,stepR,nv2,csplit7]
           ·linarith only[ii,stepR,isrc,nk,csplit4,csplit13,csplit14,csplit7]
          ·rcases my with my|my
           ·linarith only[ut,ii,hiv,eu,pn,uv,bad,cm,nk,nv2,zp,mg,my,mz,csplit14]
           ·linarith only[ut,ii,hiv,eu,cz,pn,uv,bad,nk,nv2,zp,mg,my,mz,csplit14]
       ·rcases my with my|my
        ·linarith only[ut,ii,eu,hv,pn,au,bad,cm,nk,nw,zp,mg,my,mz,csplit4]
        ·linarith only[ut,ii,eu,cz,hv,pn,au,bad,nk,nw,zp,mg,my,mz,csplit4]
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
  have gdiv:g=128*(g/128):=by clear * - hg;omega
  have cdiv:c=256*(c/256)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  have dbl:g≤128∨3*128≤g∨4*(k-r+w)≤9*128∨4*(k-r+w)=10*128∧0≤L∨11*128≤4*(k-r+w):=by clear * - hb2 hg bucket;omega
  have trp:g≤2*128∨4*128≤g∨4*(k-r+w)≤15*128∨4*(k-r+w)=16*128∧0≤L∧ -128≤xT∨17*128≤4*(k-r+w):=by clear * - hb3 hg bucket;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000041000)*(i-b)+(1000041000)*b+(-1049476730)*v+(191993826)*k+(671094509)*(r-u)+(-863085055)*e+(-131349495)*(w-u)+(31308047)*c+(20120)*e+(22302838)*p+(68460533)*T+(-381406450)*g+(10)*z+(37908079)*L+(1783304)*yT+12279481*yV+27434527*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[fixed67,lit0]
     ·rcases lt_or_ge ((g/128)) (4) with csplit0|csplit0
      ·rcases dbl with dbl|dbl|dbl|dbl|dbl
       ·linarith only[dbl,ma]
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[dbl,trp]
        ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,lf,bad,cm,trp,zp,ma]
        ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,trp,zp,ma]
        ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,bad,cm,trp,zp,ma]
        ·linarith only[ii,an,eu,we,w2,w5,pn,au,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
       ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,zp,ma]
       ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,lit0,bad,cm,dbl,zp,ma]
       ·rcases lt_or_ge ((g/128)) (3) with csplit1|csplit1
        ·linarith only[ii,an,eu,we,w2,w5,au,floor,fixed67,lf,bad,gdiv,cm,dbl,zp,ma,csplit1]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit1]
         ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,lf,bad,cm,trp,zp,ma]
         ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
         ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,bad,cm,trp,zp,ma]
         ·linarith only[ii,an,eu,we,w2,w5,pn,au,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
      ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,lit0,lf,bad,gdiv,cm,zp,ma,csplit0]
   ·rcases lt_or_ge ((g/128)) (4) with csplit0|csplit0
    ·rcases dbl with dbl|dbl|dbl|dbl|dbl
     ·linarith only[dbl,ma]
     ·rcases trp with trp|trp|trp|trp|trp
      ·linarith only[dbl,trp]
      ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
      ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,trp,zp,ma]
      ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
      ·linarith only[ut,eu,we,w2,w5,pn,au,uv,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
     ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,zp,ma]
     ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,bad,cm,dbl,zp,ma]
     ·rcases lt_or_ge ((g/128)) (3) with csplit1|csplit1
      ·rcases fixed with fixed|fixed
       ·rcases lt_or_ge ((c/256)) (1) with csplit10|csplit10
        ·linarith only[cm,cdiv,ma,csplit10]
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases lt_or_ge (i) (1) with csplit5|csplit5
          ·linarith only[ut,eu,we,w2,w5,au,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit5,csplit10]
          ·linarith only[ut,nv,eu,we,w2,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit5,csplit10]
         ·rcases lt_or_ge (i) (1) with csplit5|csplit5
          ·linarith only[ut,eu,we,w2,w5,au,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit5,csplit10]
          ·linarith only[hiv,eu,lit2,csplit5]
         ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,dbl,zp,ma,csplit1]
        ·linarith only[ii,an,eu,we,w2,w5,au,fixed67,lit0,lf,bad,gdiv,cm,dbl,zp,ma,csplit1]
      ·rcases trp with trp|trp|trp|trp|trp
       ·linarith only[gdiv,trp,csplit1]
       ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
       ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
       ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
       ·linarith only[ut,eu,we,w2,w5,pn,au,uv,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
    ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,bad,gdiv,cm,zp,ma,csplit0]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge ((g/128)) (4) with csplit0|csplit0
      ·rcases dbl with dbl|dbl|dbl|dbl|dbl
       ·linarith only[dbl,ma]
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[dbl,trp]
        ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
        ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,trp,zp,ma]
        ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
        ·linarith only[ut,ii,eu,we,w2,w5,pn,fixed,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
       ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,zp,ma]
       ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,bad,cm,dbl,zp,ma]
       ·rcases lt_or_ge ((g/128)) (3) with csplit1|csplit1
        ·rcases lt_or_ge ((c/256)) (1) with csplit10|csplit10
         ·linarith only[cm,cdiv,ma,csplit10]
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·rcases lt_or_ge (i) (1) with csplit5|csplit5
           ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit5,csplit10]
           ·linarith only[ut,nv,eu,we,w2,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit5,csplit10]
          ·rcases lt_or_ge (i) (1) with csplit5|csplit5
           ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit5,csplit10]
           ·linarith only[eu,hv,lit2,csplit5]
          ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit1]
         ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
         ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
         ·linarith only[ut,ii,eu,we,w2,w5,pn,fixed,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
      ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,bad,gdiv,cm,zp,ma,csplit0]
     ·rcases lt_or_ge ((g/128)) (4) with csplit0|csplit0
      ·rcases dbl with dbl|dbl|dbl|dbl|dbl
       ·linarith only[dbl,ma]
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[dbl,trp]
        ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,lf,bad,cm,trp,zp,ma]
        ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,trp,zp,ma]
        ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,bad,cm,trp,zp,ma]
        ·linarith only[ii,an,eu,we,w2,w5,pn,au,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
       ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,zp,ma]
       ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,bad,cm,dbl,zp,ma]
       ·rcases lt_or_ge ((g/128)) (3) with csplit1|csplit1
        ·rcases lt_or_ge (i) (1) with csplit5|csplit5
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[nv,an,eu,w2,w5,au,fixed,fixed67,lf,bad,gdiv,cm,dbl,zp,ma,csplit5,csplit1]
          ·linarith only[ii,an,eu,we,w2,w5,au,fixed67,lit0,lf,bad,gdiv,cm,dbl,zp,ma,csplit1]
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,dbl,zp,ma,csplit1]
          ·linarith only[nv,eu,we,w2,w5,au,fixed67,lit0,lf,bad,gdiv,cm,dbl,zp,ma,csplit5,csplit1]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit1]
         ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,lf,bad,cm,trp,zp,ma]
         ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
         ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,bad,cm,trp,zp,ma]
         ·linarith only[ii,an,eu,we,w2,w5,pn,au,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
      ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,lf,bad,gdiv,cm,zp,ma,csplit0]
    ·rcases dbl with dbl|dbl|dbl|dbl|dbl
     ·linarith only[dbl,ma]
     ·rcases fixed with fixed|fixed
      ·rcases trp with trp|trp|trp|trp|trp
       ·linarith only[dbl,trp]
       ·linarith only[ut,ii,an,eu,hv,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
       ·linarith only[ut,nb,so,ii,an,eu,hv,we,pn,au,lf,bad,cm,dbl,trp,zp,ma]
       ·linarith only[ut,ii,an,eu,hv,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
       ·linarith only[ut,ii,eu,hv,we,w2,w5,pn,fixed,lf,bad,cm,trp,zp,ma]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[nb,so,ii,eu,hv,we,w2,au,fixed,fixed67,lf,bad,cm,dbl,zp,ma]
       ·linarith only[ii,eu,hv,we,w2,w5,pn,au,fixed67,lf,bad,cm,dbl,zp,ma]
     ·linarith only[ut,nb,so,ii,an,eu,hv,we,pn,au,lf,bad,cm,dbl,zp,ma]
     ·linarith only[ut,nb,so,ii,an,eu,hv,we,pn,au,bad,cm,dbl,zp,ma]
     ·rcases fixed with fixed|fixed
      ·rcases lt_or_ge ((c/256)) (1) with csplit10|csplit10
       ·linarith only[cm,cdiv,ma,csplit10]
       ·rcases lt_or_ge (v) (1) with csplit20|csplit20
        ·rcases lt_or_ge ((g/128)) (3) with csplit1|csplit1
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·rcases lt_or_ge (i) (1) with csplit5|csplit5
           ·linarith only[ut,eu,hv,we,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit20,csplit1,csplit5,csplit10]
           ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit20,csplit1,csplit5,csplit10]
          ·rcases lt_or_ge (i) (1) with csplit5|csplit5
           ·linarith only[ut,eu,hv,we,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit20,csplit1,csplit5,csplit10]
           ·linarith only[eu,lit2,csplit20,csplit5]
          ·linarith only[ut,nv,hiv,hv,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit1]
          ·linarith only[ut,ii,an,eu,hv,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
          ·linarith only[ut,ii,eu,hv,we,pn,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit20,csplit1]
          ·linarith only[ut,ii,an,eu,hv,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
          ·linarith only[ut,ii,eu,hv,we,w2,w5,pn,fixed,lf,bad,cm,trp,zp,ma]
        ·rcases lt_or_ge ((g/128)) (3) with csplit1|csplit1
         ·linarith only[ut,ii,eu,hv,we,w2,au,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit20,csplit1,csplit10]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit1]
          ·linarith only[ut,ii,an,eu,hv,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
          ·linarith only[ut,nb,so,ii,eu,hv,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
          ·linarith only[ut,ii,an,eu,hv,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
          ·linarith only[ut,ii,eu,hv,we,w2,pn,au,lf,bad,cm,trp,zp,ma,csplit20]
      ·rcases lt_or_ge (u) (1) with csplit2|csplit2
       ·rcases lt_or_ge ((g/128)) (3) with csplit1|csplit1
        ·rcases fixed67 with fixed67|fixed67
         ·linarith only[ut,nv,hiv,eu,hv,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,dbl,zp,ma,csplit1]
         ·rcases tv with tv|tv
          ·rcases lt_or_ge (i) (1) with csplit5|csplit5
           ·rcases lt_or_ge (v) (1) with csplit20|csplit20
            ·linarith only[ut,hv,we,w2,w5,tv,fixed,lf,bad,gdiv,cm,dbl,zp,ma,csplit5,csplit20,csplit1]
            ·linarith only[ut,eu,hv,we,w2,tv,fixed,lf,bad,gdiv,cm,dbl,zp,ma,csplit5,csplit20,csplit1]
           ·linarith only[ut,eu,hv,we,w2,w5,tv,fixed67,lf,bad,gdiv,cm,dbl,zp,ma,csplit5,csplit1]
          ·linarith only[ii,eu,hv,we,w5,tv,fixed67,lit0,lf,bad,gdiv,cm,dbl,zp,ma,csplit2,csplit1]
        ·rcases fixed67 with fixed67|fixed67
         ·linarith only[un,ii,eu,hv,we,w2,au,fixed,fixed67,lf,bad,gdiv,cm,zp,ma,csplit1]
         ·rcases tv with tv|tv
          ·linarith only[nb,so,ii,eu,hv,we,w2,au,tv,fixed,lf,bad,gdiv,cm,zp,ma,csplit1]
          ·linarith only[ii,eu,hv,we,w5,pn,tv,fixed67,lf,bad,gdiv,cm,zp,ma,csplit2,csplit1]
       ·linarith only[nv,hv,au,csplit2]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[ut,nb,so,ii,nv,an,eu,cz,we,pn,au,bad,gh,zp,ma]
  ·rcases lt_or_ge (w) (141) with csplit7|csplit7
   ·linarith only[un,ut,ii,hiv,eu,cz,we,pn,au,lf,bad,gh,zp,ma,csplit7]
   ·rcases lt_or_ge (u) (1) with csplit2|csplit2
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (k) (71) with csplit4|csplit4
      ·rcases lt_or_ge (i) (1) with csplit5|csplit5
       ·linarith only[nb,so,nv,csplit7,csplit5,csplit4]
       ·rcases lt_or_ge (w) (142) with csplit6|csplit6
        ·linarith only[un,ut,eu,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit5,csplit6]
        ·linarith only[ut,nb,so,nv,hiv,eu,pn,lf,bad,cm,zp,ma,csplit2,csplit6]
      ·rcases fixed with fixed|fixed
       ·rcases lt_or_ge (((r-e)/2)) (58) with csplit11|csplit11
        ·linarith only[eu,stepR,ma,csplit7,csplit4,csplit11]
        ·linarith only[ut,nb,so,ii,eu,stepR,hv,pn,fixed,lf,bad,cm,zp,ma,csplit11]
       ·rcases lt_or_ge ((T/4)) (1) with csplit3|csplit3
        ·linarith only[ii,eu,hv,we,tu,fixed,lf,bad,cm,zp,ma,csplit7,csplit2,csplit3,csplit4]
        ·linarith only[ii,eu,hv,pn,tu,lf,bad,cm,zp,ma,csplit7,csplit2,csplit3,csplit4]
     ·linarith only[hv,we,ma,csplit7]
    ·linarith only[ut,nb,so,ii,nv,eu,cz,we,pn,au,lf,bad,gh,zp,ma,csplit2]
  ·rcases lt_or_ge (w) (154) with csplit8|csplit8
   ·linarith only[un,ut,ii,hiv,eu,cz,we,pn,au,bad,gh,zp,ma,csplit8]
   ·rcases lt_or_ge (i) (1) with csplit5|csplit5
    ·rcases fixed with fixed|fixed
     ·linarith only[ut,nb,so,nv,eu,pn,fixed,bad,cm,zp,ma,csplit8,csplit5]
     ·rcases lt_or_ge (u) (1) with csplit2|csplit2
      ·linarith only[nb,so,nv,eu,we,pn,fixed,bad,cm,zp,ma,csplit8,csplit5,csplit2]
      ·linarith only[ut,nb,so,ii,nv,eu,cz,we,pn,au,bad,gh,zp,ma,csplit2]
    ·rcases lt_or_ge (k) (76) with csplit14|csplit14
     ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit14]
     ·linarith only[un,ut,hiv,eu,cz,we,pn,au,bad,gh,zp,ma,csplit5,csplit14]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (w) (167) with csplit9|csplit9
    ·linarith only[un,ut,ii,eu,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit9]
    ·linarith only[ut,nb,so,nv,an,eu,cz,we,pn,au,lf,bad,gh,zp,ma,csplit9]
   ·linarith only[ut,nb,so,ii,eu,cz,hv,we,pn,au,lf,bad,gh,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[ii,an,eu,we,w2,w5,au,floor,fixed67,bad,cm,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases lit2 with lit2|lit2|lit2|lit2
     ·linarith only[fixed,lit2]
     ·rcases lt_or_ge (i) (1) with csplit5|csplit5
      ·linarith only[ut,eu,we,w2,w5,au,fixed,lit0,bad,cm,zp,ma,csplit5]
      ·rcases lt_or_ge (p) (374) with csplit15|csplit15
       ·linarith only[ut,nv,hiv,eu,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit15]
       ·linarith only[ut,nv,eu,we,w2,au,fixed,bad,cm,zp,ma,csplit5,csplit15]
     ·rcases lt_or_ge (i) (1) with csplit5|csplit5
      ·linarith only[ut,eu,we,w2,w5,au,fixed,lit0,bad,cm,zp,ma,csplit5]
      ·linarith only[hiv,eu,lit2,csplit5]
     ·linarith only[ut,nv,hiv,we,w2,w5,au,lit2,bad,cm,isrc,zp,ma]
    ·linarith only[nv,hiv,eu,we,w2,w5,au,fixed,lit0,bad,cm,zp,ma]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (k) (107) with csplit19|csplit19
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit5|csplit5
        ·linarith only[nv,we,w2,w5,lit2,ma,csplit5,csplit19]
        ·rcases lt_or_ge (p) (374) with csplit15|csplit15
         ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit5,csplit15]
         ·linarith only[ut,nv,eu,we,w2,au,fixed,bad,cm,zp,ma,csplit5,csplit15]
       ·rcases lt_or_ge (i) (1) with csplit5|csplit5
        ·linarith only[nv,w2,w5,lit2,ma,csplit5,csplit19]
        ·linarith only[eu,hv,lit2,csplit5]
       ·linarith only[ut,nv,hiv,we,w2,w5,au,lit2,bad,cm,isrc,zp,ma]
      ·rcases lt_or_ge (w) (171) with csplit18|csplit18
       ·linarith only[un,ut,ii,eu,cz,hv,we,au,lit0,bad,gh,zp,ma,csplit18]
       ·linarith only[ut,ii,eu,hv,we,fixed,lit0,bad,cm,zp,ma,csplit18,csplit19]
     ·linarith only[hiv,eu,hv,we,w2,w5,au,fixed,lit0,bad,cm,zp,ma]
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (k) (107) with csplit19|csplit19
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit5|csplit5
        ·linarith only[hv,we,w5,lit2,ma,csplit5,csplit19]
        ·linarith only[ut,hiv,eu,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit5]
       ·rcases lt_or_ge (i) (1) with csplit5|csplit5
        ·linarith only[hv,we,w2,w5,lit2,ma,csplit5,csplit19]
        ·linarith only[hiv,eu,lit2,csplit5]
       ·linarith only[ut,nv,hiv,hv,w2,w5,au,lit2,bad,cm,isrc,zp,ma]
      ·rcases lt_or_ge (v) (1) with csplit20|csplit20
       ·linarith only[ut,ii,eu,hv,we,fixed,lit0,bad,cm,zp,ma,csplit20,csplit19]
       ·linarith only[ut,ii,eu,hv,we,w2,fixed,lit0,bad,cm,zp,ma,csplit20]
     ·linarith only[hiv,eu,hv,we,w2,w5,au,fixed,lit0,bad,cm,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[ii,an,eu,we,w2,w5,au,floor,fixed67,lf,bad,cm,zp,ma]
   ·linarith only[ut,nv,hiv,eu,we,w2,w5,au,lit0,lf,bad,cm,zp,ma]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lit10 with lit10|lit10|lit10|lit10
      ·linarith only[fixed,lit10]
      ·linarith only[ut,hiv,eu,we,w2,w5,fixed,lit0,lit10,lf,bad,cm,zp,ma]
      ·linarith only[ut,nv,hiv,eu,w2,w5,au,fixed,lit10,lf,bad,cm,zp,ma]
      ·linarith only[ut,hiv,eu,hv,we,w2,w5,fixed,lit10,lf,bad,cm,zp,ma]
     ·linarith only[hiv,eu,we,w2,w5,au,uv,fixed,lit0,lf,bad,cm,zp,ma]
    ·linarith only[ut,hiv,eu,hv,we,w2,w5,au,lit0,lf,bad,cm,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·linarith only[nv,hiv,eu,we,w2,w5,au,floor,fixed,lf,bad,cm,zp,ma]
   ·linarith only[ut,nv,hiv,eu,we,w2,w5,au,lit0,lf,bad,cm,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases lit10 with lit10|lit10|lit10|lit10
     ·linarith only[fixed,lit10]
     ·linarith only[ut,hiv,eu,we,w2,w5,au,lit0,lit10,lf,bad,cm,zp,ma]
     ·linarith only[ut,nv,hiv,eu,we,w2,w5,au,lit10,lf,bad,cm,zp,ma]
     ·linarith only[ut,hiv,eu,we,w2,w5,au,uv,lit10,lf,bad,cm,zp,ma]
    ·linarith only[hiv,eu,we,w2,w5,au,uv,fixed,lit0,lf,bad,cm,zp,ma]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

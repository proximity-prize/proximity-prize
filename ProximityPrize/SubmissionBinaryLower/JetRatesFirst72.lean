import ProximityPrize.SubmissionBinaryLower.JetRatesLow72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace
set_option maxRecDepth 8200
set_option maxHeartbeats 85000000 in
theorem payG128dLow72 : TriEligible72 .d .psi 128 ⟨1002501000,1002501000,-1685382092,290364078,726310689,-1016394487,-161562291,0,28350565,1690882712,25275402,52919883,-448449555,10,43240125,17377198,2109239⟩ 34062851 0:=by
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
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have large:8*k-4*w-34-31*i≤0∨5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u):=by clear * - f2;omega
  have fZ:T≤0∨2≤T:=by clear * - pl;omega
  have zpay:1≤T∨8*k-4*w-34-31*i+a+e≤ -1∨5*(8*k-4*w+a+e)-40*r+10*a-2≤3*(p+34+31*i):=by clear * - pl z0;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1002501000)*(i-b)+(1002501000)*b+(-1685382092)*v+(290364078)*k+(726310689)*(r-u)+(-1016394487)*e+(-161562291)*(w-u)+(28350565)*c+(25275402)*p+(52919883)*T+(10)*z+(43240125)*L+(17377198)*xT+(2109239)*yT+34062851*yW):=by clear * - contra;omega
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
      ·linarith only[ut,hiv,rn,en,cz,hz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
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
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,hiv,rn,en,cz,hz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
     ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
    ·linarith only[nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases large with large|large
    ·linarith only[ut,nv,en,cz,tight,floor,fixed,lf,xf,bad,large,zp,ez,erz,zeroC]
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[ut,nv,en,cz,tight,pn,fixed,lf,xf,bad,zpay,zp,ez,erz,zeroC]
     ·linarith only[ut,nv,rn,en,cz,tight,lf,xf,bad,zpay,zp,ez,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
    ·linarith only[nv,rn,cz,hz,tight,pn,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·linarith only[nv,rn,en,cz,tight,floor,lf,xf,bad,rb,zp,ez,ezr,erz,zeroC]
  ·linarith only[ut,ii,cz,pn,uk,uv,lf,xf,bad,zp,ez,kz,kwz,zeroC]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (((r-e)/2)) (32) with csplit1|csplit1
    ·linarith only[nv,stepR,ez,kwz,zeroC,csplit1]
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (w) (1) with csplit7|csplit7
      ·rcases lt_or_ge (((k-r+w)/32)) (-2) with csplit8|csplit8
       ·linarith only[ut,nb,so,ii,cz,stepD,pn,fixed,lf,xf,bad,zp,ez,kz,kwz,zeroC,csplit8]
       ·linarith only[ut,nb,so,ii,cz,stepR,stepD,hv,pn,fixed,lf,xf,bad,zp,zeroC,csplit1,csplit7,csplit8]
      ·linarith only[ut,nb,so,ii,nv,cz,pn,fixed,lf,xf,bad,zp,ez,zeroC,csplit7]
     ·rcases fZ with fZ|fZ
      ·rcases source with source|source
       ·rcases lt_or_ge (e) (1) with csplit9|csplit9
        ·linarith only[ut,cz,source,pn,au,fixed,lf,xf,bad,fZ,zp,kz,kwz,zeroC,csplit9]
        ·rcases lt_or_ge (((k-r+w)/32)) (-2) with csplit8|csplit8
         ·linarith only[nb,so,ii,cz,stepD,pn,au,uk,fixed,lf,xf,bad,fZ,zp,ez,kwz,zeroC,csplit8]
         ·rcases za with za|za|za
          ·linarith only[fZ,za]
          ·linarith only[ut,nb,so,nv,cz,stepR,stepD,source,fixed,lf,xf,bad,fZ,za,zp,zeroC,csplit9,csplit1,csplit8]
          ·linarith only[un,nb,so,nv,cz,stepR,source,uk,fixed,lf,xf,bad,fZ,za,zp,ez,zeroC,csplit1]
       ·rcases lt_or_ge (i) (1) with csplit0|csplit0
        ·linarith only[ut,cz,source,pn,au,fixed,lf,xf,bad,fZ,zp,kz,kwz,zeroC,csplit0]
        ·rcases neg with neg|neg
         ·rcases lt_or_ge (k) (0) with csplit2|csplit2
          ·linarith only[ut,cz,stepR,source,pn,uk,lf,xf,bad,fZ,zp,kz,zeroC,csplit2,csplit1]
          ·linarith only[cz,hv,source,neg,pn,au,fixed,lf,xf,bad,fZ,zp,zeroC,csplit0,csplit2]
         ·linarith only[ut,cz,hv,source,neg,pn,lf,xf,bad,fZ,zp,kz,zeroC,csplit0]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[fixed67,fZ]
       ·rcases lt_or_ge (u) (1) with csplit10|csplit10
        ·rcases lt_or_ge ((T/4)) (1) with csplit11|csplit11
         ·linarith only[tu,fZ,csplit10,csplit11]
         ·rcases lt_or_ge (w) (0) with csplit12|csplit12
          ·linarith only[ii,cz,stepR,hv,pn,au,fixed67,lf,xf,bad,zp,ez,kwz,zeroC,csplit10,csplit12,csplit1]
          ·rcases lt_or_ge (w) (1) with csplit7|csplit7
           ·rcases lt_or_ge (e) (1) with csplit9|csplit9
            ·linarith only[cz,stepR,pn,uk,tu,lf,xf,bad,zp,kz,zeroC,csplit10,csplit11,csplit12,csplit1,csplit9]
            ·rcases lt_or_ge (((k-r+w)/32)) (-2) with csplit8|csplit8
             ·linarith only[nb,so,ii,nv,cz,stepD,pn,uk,lf,xf,bad,fZ,zp,ez,zeroC,csplit12,csplit8]
             ·linarith only[ii,cz,stepR,stepD,hv,pn,tu,lf,xf,bad,zp,zeroC,csplit10,csplit11,csplit1,csplit7,csplit9,csplit8]
           ·linarith only[nb,so,ii,nv,cz,pn,tu,lf,xf,bad,zp,ez,zeroC,csplit10,csplit11,csplit7]
        ·rcases lt_or_ge (w) (0) with csplit12|csplit12
         ·linarith only[ii,cz,stepR,hv,pn,au,uk,fixed67,lf,xf,bad,zp,ez,kwz,zeroC,csplit12,csplit1]
         ·rcases lt_or_ge ((T/4)) (3) with csplit13|csplit13
          ·linarith only[ii,cz,hv,au,uk,tu,fixed67,lf,xf,bad,zp,ez,zeroC,csplit10,csplit13,csplit12]
          ·linarith only[ii,cz,hv,pn,uk,tu,lf,xf,bad,zp,ez,zeroC,csplit10,csplit13,csplit12]
   ·rcases fZ with fZ|fZ
    ·rcases neg with neg|neg
     ·linarith only[ut,nb,so,ii,cz,hv,neg,pn,au,lf,xf,bad,zp,ez,zeroC]
     ·rcases vc with vc|vc
      ·rcases lt_or_ge (w) (-1) with csplit16|csplit16
       ·rcases lt_or_ge (((r-e)/2)) (32) with csplit1|csplit1
        ·linarith only[ii,nv,stepR,neg,ez,zeroC,csplit1]
        ·linarith only[ut,ii,cz,stepR,neg,vc,pn,lf,xf,bad,fZ,zp,ez,zeroC,csplit16,csplit1]
       ·rcases lt_or_ge (k) (2) with csplit17|csplit17
        ·linarith only[hv,csplit16,csplit17]
        ·linarith only[ut,ii,cz,vc,pn,lf,xf,bad,fZ,zp,ez,zeroC,csplit16,csplit17]
      ·rcases vc2 with vc2|vc2|vc2
       ·linarith only[ut,ii,cz,hv,neg,vc,vc2,pn,lf,xf,bad,fZ,zp,zeroC]
       ·linarith only[ut,nb,so,ii,cz,hv,vc2,pn,au,lf,xf,bad,zp,ez,zeroC]
       ·rcases lt_or_ge (v) (1) with csplit3|csplit3
        ·linarith only[ut,ii,cz,hv,vc,vc2,pn,lf,xf,bad,fZ,zp,zeroC,csplit3]
        ·rcases lt_or_ge (((r-e)/2)) (33) with csplit4|csplit4
         ·linarith only[stepR,vc,vc2,zeroC,csplit4]
         ·linarith only[ut,ii,cz,stepR,hv,pn,au,uv,lf,xf,bad,zp,ez,kz,zeroC,csplit4]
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
  have bad:0≤ -1-((1002501000)*(i-b)+(1002501000)*b+(-1685382092)*v+(290364078)*k+(726310689)*(r-u)+(-1016394487)*e+(-161562291)*(w-u)+(28350565)*c+(1690882712)*e+(25275402)*p+(52919883)*T+(-448449555)*g+(10)*z+(43240125)*L+(17377198)*xT+(2109239)*yT+34062851*yW):=by clear * - contra;omega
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
      ·linarith only[ut,nb,so,ii,an,en,cz,isrc,pn,au,lf,xf,bad,gh,ff,zp,f0x,fy,fyU]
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
  have hpos:(0:ℤ)<128:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1002501000)*(i-b)+(1002501000)*b+(-1685382092)*v+(290364078)*k+(726310689)*(r-u)+(-1016394487)*e+(-161562291)*(w-u)+(28350565)*c+(1690882712)*e+(25275402)*p+(52919883)*T+(-448449555)*g+(10)*z+(43240125)*L+(17377198)*xT+(2109239)*yT+34062851*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,nw,nl,zp,nm,ml,mx,my,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,mx,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[nb,so,rn,an,en,cz,isrc,pn,au,floor,bad,rb,gh,nw,zp,nm,ml,mx,mz]
  ·rcases mg with mg|mg
   ·rcases my with my|my
    ·rcases mz with mz|mz|mz|mz|mz
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mx,mz]
     ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,mx,mz]
     ·linarith only[ut,nb,so,ii,en,cz,isrc,pn,uv,bad,nw,zp,nm,ml,mx,mg,mz]
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nw,zp,nm,mg,my,mz]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mx,mg,my]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[nb,so,rn,en,isrc,pn,au,uv,floor,bad,rb,cm,nw,zp,mx,mg,my,mz]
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
  have bad:0≤ -1-((1002501000)*(i-b)+(1002501000)*b+(-1685382092)*v+(290364078)*k+(726310689)*(r-u)+(-1016394487)*e+(-161562291)*(w-u)+(28350565)*c+(1690882712)*e+(25275402)*p+(52919883)*T+(-448449555)*g+(10)*z+(43240125)*L+(17377198)*xT+(2109239)*yT+34062851*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[fixed67,lit0]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge ((c/256)) (1) with csplit4|csplit4
       ·linarith only[cm,cdiv,ma,csplit4]
       ·rcases lt_or_ge (((k-r+w)/32)) (22) with csplit1|csplit1
        ·rcases dbl with dbl|dbl|dbl|dbl|dbl
         ·linarith only[dbl,ma]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[dbl,trp]
          ·linarith only[nb,so,ii,an,en,stepD,hv,we,pn,au,lit0,lf,xf,bad,cm,trp,zp,ma,csplit1]
          ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,lf,xf,bad,cm,isrc,dbl,trp,zp,ma]
          ·linarith only[nb,so,ii,nv,an,en,we,w2,pn,au,lit0,bad,cm,trp,zp,ma]
          ·rcases lt_or_ge (u) (1) with csplit0|csplit0
           ·rcases lt_or_ge ((g/128)) (4) with csplit3|csplit3
            ·linarith only[nv,en,we,w2,w5,floor,fixed,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit3]
            ·linarith only[nb,so,ii,an,en,stepD,we,pn,au,lit0,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit3,csplit1]
           ·rcases lt_or_ge ((g/128)) (4) with csplit3|csplit3
            ·linarith only[en,hv,we,w5,au,floor,fixed,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit3]
            ·linarith only[ut,nb,so,ii,en,stepD,we,pn,au,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit0,csplit3,csplit1]
         ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,lf,xf,bad,cm,isrc,dbl,zp,ma]
         ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,xf,bad,cdiv,isrc,dbl,zp,ma,csplit4]
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·rcases lt_or_ge ((g/128)) (3) with csplit5|csplit5
           ·rcases lt_or_ge ((T/4)) (21) with csplit6|csplit6
            ·linarith only[ii,nv,en,we,w2,w5,tu,fixed67,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit0,csplit5,csplit4,csplit6]
            ·linarith only[nv,en,we,w2,w5,tu,floor,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit0,csplit5,csplit4,csplit6]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit5]
            ·linarith only[nb,so,ii,an,en,stepD,hv,we,pn,au,lit0,lf,xf,bad,cm,trp,zp,ma,csplit1]
            ·linarith only[nb,so,ii,an,en,we,pn,au,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit5]
            ·linarith only[nb,so,ii,nv,an,en,we,w2,pn,au,lit0,bad,cm,trp,zp,ma]
            ·rcases lt_or_ge ((g/128)) (4) with csplit3|csplit3
             ·linarith only[nv,en,we,w2,w5,floor,fixed,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit3]
             ·linarith only[nb,so,ii,an,en,stepD,we,pn,au,lit0,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit3,csplit1]
          ·rcases lt_or_ge ((g/128)) (3) with csplit5|csplit5
           ·linarith only[ii,en,we,w5,au,floor,fixed67,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit0,csplit5,csplit4]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit5]
            ·linarith only[ut,nb,so,ii,en,stepD,we,pn,au,fixed,lf,xf,bad,cm,trp,zp,ma,csplit0,csplit1]
            ·linarith only[ut,nb,so,ii,en,we,pn,au,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit5]
            ·linarith only[nb,so,ii,nv,an,en,we,w2,pn,au,lit0,bad,cm,trp,zp,ma]
            ·rcases lt_or_ge ((g/128)) (4) with csplit3|csplit3
             ·linarith only[en,hv,we,w5,au,floor,fixed,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit3]
             ·linarith only[ut,nb,so,ii,en,stepD,we,pn,au,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit0,csplit3,csplit1]
        ·rcases lt_or_ge ((g/128)) (5) with csplit2|csplit2
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·linarith only[ii,nv,en,stepD,we,w2,w5,pn,fixed,lf,xf,bad,gdiv,cm,zp,ma,csplit0,csplit1,csplit2]
          ·linarith only[ii,stepD,hv,we,w5,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit0,csplit1,csplit2]
         ·linarith only[nb,so,ii,nv,an,en,we,w2,pn,au,lit0,lf,xf,bad,gdiv,cm,zp,ma,csplit2]
      ·rcases tv with tv|tv
       ·linarith only[tv,lit0]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases dbl with dbl|dbl|dbl|dbl|dbl
         ·linarith only[dbl,ma]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[dbl,trp]
          ·linarith only[ii,en,hv,we,w2,pn,tv,fixed67,lf,xf,bad,cm,trp,zp,ma,csplit0]
          ·linarith only[nb,so,ii,an,en,hv,we,pn,au,fixed67,lf,xf,bad,cm,dbl,trp,zp,ma]
          ·linarith only[nb,so,ii,an,en,hv,we,w2,pn,au,fixed67,bad,cm,trp,zp,ma]
          ·rcases lt_or_ge ((g/128)) (4) with csplit3|csplit3
           ·linarith only[nv,en,we,w2,w5,floor,fixed67,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit3]
           ·linarith only[ii,en,hv,we,w2,pn,tv,fixed67,lf,xf,bad,gdiv,cm,zp,ma,csplit0,csplit3]
         ·linarith only[nb,so,ii,an,en,hv,we,pn,au,fixed67,lf,xf,bad,cm,dbl,zp,ma]
         ·linarith only[ii,en,hv,we,pn,au,tv,fixed67,xf,bad,cm,dbl,zp,ma]
         ·rcases lt_or_ge ((g/128)) (3) with csplit5|csplit5
          ·rcases lt_or_ge ((c/256)) (1) with csplit4|csplit4
           ·linarith only[cm,cdiv,ma,csplit4]
           ·rcases lt_or_ge ((T/4)) (21) with csplit6|csplit6
            ·linarith only[ii,en,hv,we,w2,w5,tu,fixed67,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit5,csplit0,csplit4,csplit6]
            ·linarith only[nv,en,hv,w2,w5,tu,floor,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit5,csplit0,csplit4,csplit6]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit5]
           ·linarith only[ii,en,hv,we,w2,pn,tv,fixed67,lf,xf,bad,cm,trp,zp,ma,csplit0]
           ·linarith only[ii,en,hv,we,pn,au,tv,fixed67,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit5]
           ·linarith only[nb,so,ii,an,en,hv,we,w2,pn,au,fixed67,bad,cm,trp,zp,ma]
           ·rcases lt_or_ge ((g/128)) (4) with csplit3|csplit3
            ·linarith only[nv,en,we,w2,w5,floor,fixed67,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit3]
            ·linarith only[ii,en,hv,we,w2,pn,tv,fixed67,lf,xf,bad,gdiv,cm,zp,ma,csplit0,csplit3]
        ·linarith only[nv,hv,au,csplit0]
   ·rcases lt_or_ge ((c/256)) (1) with csplit4|csplit4
    ·linarith only[cm,cdiv,ma,csplit4]
    ·rcases lt_or_ge (((k-r+w)/32)) (22) with csplit1|csplit1
     ·rcases lt_or_ge ((g/128)) (4) with csplit3|csplit3
      ·rcases dbl with dbl|dbl|dbl|dbl|dbl
       ·linarith only[dbl,ma]
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[dbl,trp]
        ·linarith only[ut,nb,so,ii,an,en,stepD,we,pn,au,lf,xf,bad,cm,isrc,trp,zp,ma,csplit1]
        ·linarith only[ut,nb,so,ii,an,en,we,pn,au,lf,xf,bad,cm,isrc,dbl,trp,zp,ma]
        ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
        ·rcases fixed with fixed|fixed
         ·linarith only[ut,nv,en,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
          ·linarith only[ii,en,we,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
       ·linarith only[ut,nb,so,ii,an,en,we,pn,au,lf,xf,bad,cm,isrc,dbl,zp,ma]
       ·rcases hv with hv|hv
        ·linarith only[un,ut,nb,so,ii,en,hv,we,pn,au,xf,bad,cdiv,dbl,zp,ma,csplit4]
        ·linarith only[ut,nb,so,ii,hv,we,pn,au,xf,bad,cm,isrc,dbl,zp,ma]
       ·rcases fixed with fixed|fixed
        ·rcases lt_or_ge ((g/128)) (3) with csplit5|csplit5
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·rcases lt_or_ge (w) (342) with csplit14|csplit14
           ·rcases lt_or_ge (p) (195) with csplit15|csplit15
            ·rcases lt_or_ge (i) (1) with csplit10|csplit10
             ·linarith only[an,lit0,dbl,csplit14,csplit15,csplit10]
             ·linarith only[un,ut,an,we,au,lit0,lf,xf,bad,cdiv,isrc,dbl,zp,ma,csplit4,csplit14,csplit10]
            ·rcases hv with hv|hv
             ·rcases lt_or_ge (((r-e)/2)) (86) with csplit16|csplit16
              ·linarith only[un,ut,ii,an,stepR,we,au,lf,xf,bad,cdiv,dbl,zp,ma,csplit4,csplit14,csplit15,csplit16]
              ·linarith only[ut,ii,an,stepR,hv,we,au,lf,xf,bad,cdiv,isrc,dbl,zp,ma,csplit4,csplit14,csplit15,csplit16]
             ·linarith only[ut,ii,hv,we,w2,fixed,lit0,lf,xf,bad,cdiv,isrc,dbl,zp,ma,csplit4,csplit14]
           ·rcases lt_or_ge (v) (1) with csplit13|csplit13
            ·rcases lt_or_ge (e) (1) with csplit7|csplit7
             ·linarith only[ut,ii,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit5,csplit4,csplit14,csplit13,csplit7]
             ·rcases lt_or_ge (i) (1) with csplit10|csplit10
              ·linarith only[ut,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit5,csplit4,csplit14,csplit13,csplit7,csplit10]
              ·linarith only[ut,eu,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit5,csplit4,csplit14,csplit13,csplit10]
            ·rcases hv with hv|hv
             ·linarith only[hv,csplit13]
             ·linarith only[hiv,hv,we,w2,gdiv,csplit5,csplit14,csplit13]
          ·rcases lt_or_ge (i) (1) with csplit10|csplit10
           ·rcases lt_or_ge (e) (1) with csplit7|csplit7
            ·linarith only[ii,lit2,isrc,csplit7]
            ·rcases hv with hv|hv
             ·rcases lt_or_ge (w) (342) with csplit14|csplit14
              ·linarith only[un,ut,ii,hv,we,au,lit0,lf,xf,bad,cdiv,dbl,zp,ma,csplit7,csplit4,csplit14]
              ·linarith only[ut,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit5,csplit7,csplit10,csplit4,csplit14]
             ·rcases lt_or_ge (v) (1) with csplit13|csplit13
              ·linarith only[ut,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit5,csplit7,csplit10,csplit13,csplit4]
              ·linarith only[ut,hv,we,w2,au,lit0,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit5,csplit7,csplit13,csplit4]
           ·linarith only[hiv,eu,lit2,csplit10]
          ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit5]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit5]
          ·linarith only[ut,nb,so,ii,an,en,stepD,we,pn,au,lf,xf,bad,cm,isrc,trp,zp,ma,csplit1]
          ·linarith only[ut,nb,so,ii,an,en,we,pn,au,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit5]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
          ·linarith only[ut,nv,en,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
        ·rcases fixed67 with fixed67|fixed67
         ·rcases lt_or_ge ((g/128)) (3) with csplit5|csplit5
          ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit5]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit5]
           ·linarith only[nb,so,an,en,stepD,we,pn,au,fixed,fixed67,lf,xf,bad,cm,isrc,trp,zp,ma,csplit1]
           ·linarith only[nb,so,an,en,we,pn,au,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit5]
           ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
           ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
         ·rcases lt_or_ge ((g/128)) (3) with csplit5|csplit5
          ·rcases lt_or_ge (u) (1) with csplit0|csplit0
           ·linarith only[ii,nv,en,we,w2,w5,fixed67,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit5,csplit0,csplit4]
           ·linarith only[ii,en,we,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit5,csplit0,csplit4]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit5]
           ·linarith only[nb,so,ii,an,en,stepD,we,pn,au,fixed,lf,xf,bad,cm,isrc,trp,zp,ma,csplit1]
           ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit5]
           ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
           ·linarith only[ii,en,we,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
      ·linarith only[ut,nb,so,ii,an,en,stepD,we,pn,au,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit3,csplit1]
     ·rcases lt_or_ge ((g/128)) (5) with csplit2|csplit2
      ·rcases fixed with fixed|fixed
       ·linarith only[ut,nv,en,stepD,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit1,csplit2]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[ut,nv,en,stepD,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit1,csplit2]
        ·linarith only[ii,en,stepD,we,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit1,csplit2]
      ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,gdiv,cm,zp,ma,csplit2]
   ·rcases lt_or_ge ((c/256)) (1) with csplit4|csplit4
    ·linarith only[cm,cdiv,ma,csplit4]
    ·rcases lt_or_ge ((g/128)) (5) with csplit2|csplit2
     ·rcases hv with hv|hv
      ·rcases fixed with fixed|fixed
       ·rcases lt_or_ge (((k-r+w)/32)) (22) with csplit1|csplit1
        ·rcases lt_or_ge ((g/128)) (4) with csplit3|csplit3
         ·rcases lit10 with lit10|lit10|lit10|lit10
          ·linarith only[fixed,lit10]
          ·rcases dbl with dbl|dbl|dbl|dbl|dbl
           ·linarith only[dbl,ma]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[dbl,trp]
            ·linarith only[ut,nb,so,ii,an,en,stepD,hv,we,pn,au,lf,xf,bad,cm,trp,zp,ma,csplit1]
            ·linarith only[ut,nb,so,an,en,we,pn,au,lit0,lf,xf,bad,cm,isrc,dbl,trp,zp,ma]
            ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
            ·linarith only[ut,nv,en,w2,w5,fixed,lit0,lit10,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
           ·linarith only[ut,nb,so,an,en,we,pn,au,lit0,lf,xf,bad,cm,isrc,dbl,zp,ma]
           ·linarith only[ut,nb,so,ii,an,en,hv,we,pn,au,xf,bad,cdiv,dbl,zp,ma,csplit4]
           ·rcases lt_or_ge ((g/128)) (3) with csplit5|csplit5
            ·rcases lit2 with lit2|lit2|lit2|lit2
             ·linarith only[fixed,lit2]
             ·rcases lt_or_ge (w) (342) with csplit14|csplit14
              ·linarith only[un,ut,ii,en,hv,we,au,lit0,lf,xf,bad,cdiv,dbl,zp,ma,csplit4,csplit14]
              ·rcases lt_or_ge (e) (1) with csplit7|csplit7
               ·linarith only[we,lit10,lit2,gdiv,csplit5,csplit7,csplit14]
               ·rcases lt_or_ge (i) (1) with csplit10|csplit10
                ·linarith only[we,w5,lit10,gdiv,csplit5,csplit7,csplit10,csplit14]
                ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit5,csplit10,csplit4,csplit14]
             ·rcases lt_or_ge (e) (1) with csplit7|csplit7
              ·linarith only[ii,hv,lit2,csplit7]
              ·rcases lt_or_ge (i) (1) with csplit10|csplit10
               ·rcases lt_or_ge (w) (342) with csplit14|csplit14
                ·linarith only[un,ut,ii,hv,we,au,lit0,lf,xf,bad,cdiv,dbl,zp,ma,csplit7,csplit4,csplit14]
                ·linarith only[we,w5,lit10,gdiv,csplit5,csplit7,csplit10,csplit14]
               ·linarith only[eu,hv,lit2,csplit10]
             ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit5]
            ·rcases trp with trp|trp|trp|trp|trp
             ·linarith only[gdiv,trp,csplit5]
             ·linarith only[un,ut,nb,so,ii,en,stepD,hv,we,pn,au,lf,xf,bad,cm,trp,zp,ma,csplit1]
             ·linarith only[ut,nb,so,ii,an,en,we,pn,au,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit5]
             ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
             ·linarith only[ut,nv,en,w2,w5,fixed,lit0,lit10,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
          ·rcases dbl with dbl|dbl|dbl|dbl|dbl
           ·linarith only[dbl,ma]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[dbl,trp]
            ·linarith only[ut,nb,so,ii,an,en,stepD,hv,we,pn,au,lf,xf,bad,cm,trp,zp,ma,csplit1]
            ·linarith only[ut,nb,so,an,en,we,pn,au,lit0,lf,xf,bad,cm,isrc,dbl,trp,zp,ma]
            ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
            ·rcases lt_or_ge (e) (1) with csplit7|csplit7
             ·rcases lit2 with lit2|lit2|lit2|lit2
              ·linarith only[fixed,lit2]
              ·linarith only[ut,ii,we,w2,au,fixed,lit0,lit10,lit2,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit3]
              ·linarith only[ii,hv,lit2,csplit7]
              ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
             ·linarith only[ut,nv,we,w2,w5,fixed,lit10,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit7,csplit3]
           ·linarith only[ut,nb,so,an,en,we,pn,au,lit0,lf,xf,bad,cm,isrc,dbl,zp,ma]
           ·linarith only[ut,nb,so,ii,an,en,hv,we,pn,au,xf,bad,cdiv,dbl,zp,ma,csplit4]
           ·rcases lt_or_ge (e) (1) with csplit7|csplit7
            ·rcases lit2 with lit2|lit2|lit2|lit2
             ·linarith only[fixed,lit2]
             ·rcases lt_or_ge ((g/128)) (3) with csplit5|csplit5
              ·rcases lt_or_ge (w) (342) with csplit14|csplit14
               ·linarith only[un,ut,ii,en,hv,we,au,lit0,lf,xf,bad,cdiv,dbl,zp,ma,csplit4,csplit14]
               ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit7,csplit5,csplit4,csplit14]
              ·rcases trp with trp|trp|trp|trp|trp
               ·linarith only[gdiv,trp,csplit5]
               ·linarith only[ut,nb,so,ii,an,en,stepD,hv,we,pn,au,lf,xf,bad,cm,trp,zp,ma,csplit1]
               ·linarith only[un,ut,nb,so,ii,en,hv,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit5]
               ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
               ·linarith only[ut,ii,we,w2,au,fixed,lit0,lit10,lit2,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit3]
             ·linarith only[ii,hv,lit2,csplit7]
             ·rcases lt_or_ge ((g/128)) (3) with csplit5|csplit5
              ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit5]
              ·rcases trp with trp|trp|trp|trp|trp
               ·linarith only[gdiv,trp,csplit5]
               ·linarith only[ut,nb,so,ii,an,en,stepD,we,pn,au,lf,xf,bad,cm,isrc,trp,zp,ma,csplit1]
               ·linarith only[un,ut,nb,so,ii,en,hv,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit5]
               ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
               ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
            ·rcases lt_or_ge ((g/128)) (3) with csplit5|csplit5
             ·rcases lt_or_ge (w) (342) with csplit14|csplit14
              ·linarith only[un,ut,ii,hv,we,au,lit10,lf,xf,bad,cdiv,dbl,zp,ma,csplit7,csplit4,csplit14]
              ·rcases lit2 with lit2|lit2|lit2|lit2
               ·linarith only[fixed,lit2]
               ·rcases lt_or_ge (i) (1) with csplit10|csplit10
                ·linarith only[ut,hv,we,w5,fixed,lit10,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit7,csplit5,csplit4,csplit14,csplit10]
                ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit5,csplit4,csplit14,csplit10]
               ·rcases lt_or_ge (i) (1) with csplit10|csplit10
                ·linarith only[ut,hv,we,w5,fixed,lit10,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit7,csplit5,csplit4,csplit10,csplit14]
                ·linarith only[eu,hv,lit2,csplit10]
               ·linarith only[ut,nv,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit7,csplit5,csplit4]
             ·rcases trp with trp|trp|trp|trp|trp
              ·linarith only[gdiv,trp,csplit5]
              ·linarith only[ut,nb,so,ii,an,stepD,hv,we,pn,au,lf,xf,bad,cm,trp,zp,ma,csplit7,csplit1]
              ·linarith only[un,ut,nb,so,ii,hv,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit7,csplit5]
              ·linarith only[ut,nb,so,ii,nv,an,we,w2,pn,au,bad,cm,trp,zp,ma,csplit7]
              ·linarith only[ut,nv,we,w2,w5,fixed,lit10,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit7,csplit3]
          ·rcases dbl with dbl|dbl|dbl|dbl|dbl
           ·linarith only[dbl,ma]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[dbl,trp]
            ·linarith only[ut,nb,so,ii,an,en,stepD,hv,we,pn,au,lf,xf,bad,cm,trp,zp,ma,csplit1]
            ·linarith only[ut,nb,so,an,en,we,pn,au,lit10,lf,xf,bad,cm,isrc,dbl,trp,zp,ma]
            ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
            ·linarith only[ut,en,hv,we,w2,w5,fixed,lit10,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
           ·linarith only[ut,nb,so,an,en,we,pn,au,lit10,lf,xf,bad,cm,isrc,dbl,zp,ma]
           ·linarith only[un,ut,nb,so,ii,en,hv,we,pn,au,xf,bad,cdiv,dbl,zp,ma,csplit4]
           ·rcases lt_or_ge ((g/128)) (3) with csplit5|csplit5
            ·rcases lit2 with lit2|lit2|lit2|lit2
             ·linarith only[fixed,lit2]
             ·rcases lt_or_ge (w) (342) with csplit14|csplit14
              ·linarith only[un,ut,ii,en,hv,we,au,lit10,lf,xf,bad,cdiv,dbl,zp,ma,csplit4,csplit14]
              ·rcases lt_or_ge (e) (1) with csplit7|csplit7
               ·linarith only[ut,ii,hv,we,fixed,lit10,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit5,csplit7,csplit4,csplit14]
               ·rcases lt_or_ge (i) (1) with csplit10|csplit10
                ·rcases lt_or_ge (k) (182) with csplit22|csplit22
                 ·linarith only[w5,gdiv,dbl,csplit5,csplit7,csplit10,csplit14,csplit22]
                 ·linarith only[ut,ii,hv,we,w5,fixed,lit10,lf,xf,bad,gdiv,cdiv,zp,ma,csplit5,csplit7,csplit4,csplit14,csplit22]
                ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit5,csplit10,csplit4,csplit14]
             ·rcases lt_or_ge (i) (1) with csplit10|csplit10
              ·rcases lt_or_ge (e) (1) with csplit7|csplit7
               ·linarith only[ii,hv,lit2,csplit7]
               ·rcases lt_or_ge (w) (342) with csplit14|csplit14
                ·linarith only[un,ut,ii,hv,we,au,lit10,lf,xf,bad,cdiv,dbl,zp,ma,csplit7,csplit4,csplit14]
                ·rcases lt_or_ge (k) (182) with csplit22|csplit22
                 ·linarith only[w5,gdiv,dbl,csplit5,csplit10,csplit7,csplit14,csplit22]
                 ·linarith only[ut,ii,hv,we,w5,fixed,lit10,lf,xf,bad,gdiv,cdiv,zp,ma,csplit5,csplit7,csplit4,csplit14,csplit22]
              ·linarith only[eu,hv,lit2,csplit10]
             ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit5]
            ·rcases trp with trp|trp|trp|trp|trp
             ·linarith only[gdiv,trp,csplit5]
             ·linarith only[un,ut,nb,so,ii,en,stepD,hv,we,pn,au,lf,xf,bad,cm,trp,zp,ma,csplit1]
             ·linarith only[ut,nb,so,ii,an,en,we,pn,au,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit5]
             ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
             ·linarith only[ut,en,hv,we,w2,w5,fixed,lit10,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
         ·linarith only[ut,nb,so,ii,an,en,stepD,hv,we,pn,au,lf,xf,bad,gdiv,cm,zp,ma,csplit3,csplit1]
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases lt_or_ge (e) (1) with csplit7|csplit7
          ·linarith only[ut,ii,stepD,we,w2,au,fixed,lit0,lit2,lf,xf,bad,gdiv,cm,zp,ma,csplit7,csplit1,csplit2]
          ·linarith only[ut,ii,stepD,we,w2,w5,pn,au,fixed,lf,xf,bad,gdiv,cm,zp,ma,csplit7,csplit1,csplit2]
         ·rcases lt_or_ge (e) (1) with csplit7|csplit7
          ·linarith only[ii,hv,lit2,csplit7]
          ·linarith only[ut,ii,stepD,we,w2,w5,pn,au,fixed,lf,xf,bad,gdiv,cm,zp,ma,csplit7,csplit1,csplit2]
         ·linarith only[ut,nv,en,stepD,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit1,csplit2]
       ·rcases lt_or_ge (((k-r+w)/32)) (22) with csplit1|csplit1
        ·rcases dbl with dbl|dbl|dbl|dbl|dbl
         ·linarith only[dbl,ma]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[dbl,trp]
          ·linarith only[nb,so,ii,an,en,stepD,we,pn,au,fixed,lf,xf,bad,cm,isrc,trp,zp,ma,csplit1]
          ·linarith only[nb,so,an,en,we,pn,au,fixed,lit0,lf,xf,bad,cm,isrc,dbl,trp,zp,ma]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
          ·rcases lt_or_ge ((g/128)) (4) with csplit3|csplit3
           ·linarith only[en,hv,we,w2,w5,au,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
           ·linarith only[nb,so,ii,an,en,stepD,we,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit3,csplit1]
         ·linarith only[nb,so,an,en,we,pn,au,fixed,lit0,lf,xf,bad,cm,isrc,dbl,zp,ma]
         ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,xf,bad,cdiv,isrc,dbl,zp,ma,csplit4]
         ·rcases lt_or_ge ((g/128)) (3) with csplit5|csplit5
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit5]
           ·rcases lt_or_ge (u) (1) with csplit0|csplit0
            ·linarith only[ii,en,hv,we,w2,w5,fixed67,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit5,csplit0,csplit4]
            ·linarith only[ii,hv,we,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit5,csplit0,csplit4]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit5]
           ·linarith only[nb,so,ii,an,en,stepD,we,pn,au,fixed,lf,xf,bad,cm,isrc,trp,zp,ma,csplit1]
           ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit5]
           ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
           ·rcases lt_or_ge ((g/128)) (4) with csplit3|csplit3
            ·linarith only[en,hv,we,w2,w5,au,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
            ·linarith only[nb,so,ii,an,en,stepD,we,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit3,csplit1]
        ·linarith only[en,stepD,hv,we,w2,w5,au,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit1,csplit2]
      ·rcases lt_or_ge ((g/128)) (4) with csplit3|csplit3
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[dbl,ma]
        ·rcases fixed with fixed|fixed
         ·rcases lt_or_ge (((k-r+w)/32)) (22) with csplit1|csplit1
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[dbl,trp]
           ·linarith only[ut,nb,so,ii,stepD,hv,we,pn,au,lf,xf,bad,cm,isrc,trp,zp,ma,csplit1]
           ·linarith only[ut,nb,so,an,en,we,pn,au,lit0,lf,xf,bad,cm,isrc,dbl,trp,zp,ma]
           ·linarith only[ut,nb,so,ii,en,hv,we,w2,pn,au,lit0,bad,cm,trp,zp,ma]
           ·linarith only[ut,nv,en,hv,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
          ·rcases lt_or_ge (v) (1) with csplit13|csplit13
           ·linarith only[ut,ii,en,stepD,hv,we,w2,fixed,lit0,lf,xf,bad,cm,zp,ma,csplit1,csplit13]
           ·linarith only[ut,ii,stepD,hv,we,w2,au,lit0,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit1,csplit13,csplit2]
         ·rcases fixed67 with fixed67|fixed67
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[dbl,trp]
           ·linarith only[ii,en,hv,we,w2,au,fixed,fixed67,lf,xf,bad,cm,isrc,trp,zp,ma]
           ·linarith only[nb,so,an,en,hv,we,au,fixed,fixed67,lf,xf,bad,cm,isrc,dbl,trp,zp,ma]
           ·linarith only[nb,so,ii,an,en,hv,we,w2,au,fixed,fixed67,bad,cm,trp,zp,ma]
           ·linarith only[ut,nv,en,hv,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[dbl,trp]
           ·rcases tv with tv|tv
            ·linarith only[ii,en,hv,we,w2,au,tv,fixed,lf,xf,bad,cm,isrc,trp,zp,ma]
            ·linarith only[ii,en,hv,we,w2,au,tv,fixed67,lit0,lf,xf,bad,cm,trp,zp,ma]
           ·linarith only[nb,so,ii,an,en,hv,we,pn,au,fixed67,lf,xf,bad,cm,dbl,trp,zp,ma]
           ·linarith only[nb,so,ii,an,en,hv,we,w2,pn,au,fixed67,bad,cm,trp,zp,ma]
           ·linarith only[ii,en,hv,we,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit3]
        ·linarith only[ut,nb,so,an,en,we,pn,au,lit0,lf,xf,bad,cm,isrc,dbl,zp,ma]
        ·linarith only[ut,nb,so,ii,hv,we,pn,au,xf,bad,cm,isrc,dbl,zp,ma]
        ·rcases fixed with fixed|fixed
         ·rcases lt_or_ge (v) (1) with csplit13|csplit13
          ·rcases lt_or_ge (e) (1) with csplit7|csplit7
           ·rcases lit2 with lit2|lit2|lit2|lit2
            ·linarith only[fixed,lit2]
            ·rcases lt_or_ge ((g/128)) (3) with csplit5|csplit5
             ·rcases lt_or_ge (w) (342) with csplit14|csplit14
              ·linarith only[ut,ii,en,hv,we,fixed,lit0,lf,xf,bad,cdiv,dbl,zp,ma,csplit13,csplit4,csplit14]
              ·linarith only[hv,we,lit2,gdiv,csplit7,csplit5,csplit14]
             ·rcases trp with trp|trp|trp|trp|trp
              ·linarith only[gdiv,trp,csplit5]
              ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,lf,xf,bad,cm,trp,zp,ma,csplit13,csplit7]
              ·linarith only[ut,ii,en,hv,we,fixed,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit13,csplit5]
              ·linarith only[ut,nb,so,ii,en,hv,we,w2,pn,au,lit0,bad,cm,trp,zp,ma]
              ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit13,csplit7,csplit3]
            ·linarith only[ii,lit2,csplit13,csplit7]
            ·rcases lt_or_ge ((g/128)) (3) with csplit5|csplit5
             ·linarith only[ut,nv,en,hv,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit5]
             ·rcases trp with trp|trp|trp|trp|trp
              ·linarith only[gdiv,trp,csplit5]
              ·linarith only[ut,ii,en,hv,we,w2,au,lit2,lf,xf,bad,cm,isrc,trp,zp,ma]
              ·linarith only[ut,ii,en,hv,we,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit5]
              ·linarith only[ut,nb,so,an,en,hv,we,w2,au,lit2,bad,cm,isrc,trp,zp,ma]
              ·linarith only[ut,nv,en,hv,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
           ·rcases lt_or_ge ((g/128)) (3) with csplit5|csplit5
            ·rcases lt_or_ge (i) (1) with csplit10|csplit10
             ·rcases lt_or_ge (k) (182) with csplit22|csplit22
              ·linarith only[hv,we,w5,gdiv,dbl,csplit7,csplit5,csplit10,csplit22]
              ·linarith only[ut,ii,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,zp,ma,csplit13,csplit7,csplit5,csplit4,csplit22]
             ·rcases lit2 with lit2|lit2|lit2|lit2
              ·linarith only[fixed,lit2]
              ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit13,csplit5,csplit10,csplit4]
              ·linarith only[eu,lit2,csplit13,csplit10]
              ·linarith only[ut,nv,hv,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit7,csplit5]
            ·rcases trp with trp|trp|trp|trp|trp
             ·linarith only[gdiv,trp,csplit5]
             ·linarith only[ut,ii,hv,we,w5,pn,fixed,lf,xf,bad,cm,trp,zp,ma,csplit13,csplit7]
             ·linarith only[ut,ii,hv,we,pn,fixed,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit13,csplit7,csplit5]
             ·linarith only[ut,nb,so,ii,en,hv,we,w2,pn,au,lit0,bad,cm,trp,zp,ma]
             ·linarith only[ut,nv,hv,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit7,csplit3]
          ·rcases lt_or_ge ((g/128)) (3) with csplit5|csplit5
           ·linarith only[ut,ii,hv,we,w2,au,lit0,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit13,csplit5,csplit4]
           ·rcases lt_or_ge (((k-r+w)/32)) (22) with csplit1|csplit1
            ·rcases trp with trp|trp|trp|trp|trp
             ·linarith only[gdiv,trp,csplit5]
             ·linarith only[ut,nb,so,ii,stepD,hv,we,pn,au,lf,xf,bad,cm,isrc,trp,zp,ma,csplit1]
             ·linarith only[ut,nb,so,ii,hv,we,pn,au,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit5]
             ·linarith only[ut,nb,so,ii,en,hv,we,w2,pn,au,lit0,bad,cm,trp,zp,ma]
             ·linarith only[ut,ii,hv,we,w2,au,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit13,csplit3]
            ·linarith only[ut,ii,stepD,hv,we,w2,au,lit0,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit13,csplit1,csplit2]
         ·rcases fixed67 with fixed67|fixed67
          ·rcases lt_or_ge ((g/128)) (3) with csplit5|csplit5
           ·linarith only[ut,nv,en,hv,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit5]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit5]
            ·linarith only[ii,en,hv,we,w2,au,fixed,fixed67,lf,xf,bad,cm,isrc,trp,zp,ma]
            ·linarith only[nb,so,ii,hv,we,au,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit5]
            ·linarith only[nb,so,ii,an,en,hv,we,w2,au,fixed,fixed67,bad,cm,trp,zp,ma]
            ·linarith only[ut,nv,en,hv,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
          ·rcases lt_or_ge ((g/128)) (3) with csplit5|csplit5
           ·rcases lt_or_ge (u) (1) with csplit0|csplit0
            ·linarith only[ii,en,hv,we,w2,w5,fixed67,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit5,csplit0,csplit4]
            ·linarith only[nv,hv,au,csplit0]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit5]
            ·rcases tv with tv|tv
             ·linarith only[ii,en,hv,we,w2,au,tv,fixed,lf,xf,bad,cm,isrc,trp,zp,ma]
             ·linarith only[ii,en,hv,we,w2,au,tv,fixed67,lit0,lf,xf,bad,cm,trp,zp,ma]
            ·rcases tv with tv|tv
             ·linarith only[nb,so,ii,hv,we,au,tv,fixed,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit5]
             ·linarith only[ii,en,hv,we,au,tv,fixed67,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit5]
            ·linarith only[nb,so,ii,an,en,hv,we,w2,pn,au,fixed67,bad,cm,trp,zp,ma]
            ·linarith only[ii,en,hv,we,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit3]
       ·rcases fixed with fixed|fixed
        ·rcases lt_or_ge (((k-r+w)/32)) (22) with csplit1|csplit1
         ·linarith only[ut,nb,so,ii,stepD,hv,we,pn,au,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit3,csplit1]
         ·rcases lt_or_ge (v) (1) with csplit13|csplit13
          ·linarith only[ut,ii,en,stepD,hv,we,w2,fixed,lit0,lf,xf,bad,cm,zp,ma,csplit1,csplit13]
          ·linarith only[ut,ii,stepD,hv,we,w2,au,lit0,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit1,csplit13,csplit2]
        ·rcases fixed67 with fixed67|fixed67
         ·linarith only[ut,ii,en,hv,we,w2,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit3]
         ·rcases tv with tv|tv
          ·linarith only[ut,ii,en,hv,we,w2,tv,fixed,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit3]
          ·linarith only[ii,en,hv,we,w2,au,tv,fixed67,lit0,lf,xf,bad,gdiv,cm,zp,ma,csplit3]
     ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,gdiv,cm,zp,ma,csplit2]
  ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,bad,gh,isrc,zp,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,xf,bad,gh,isrc,zp,ma]
  ·rcases lt_or_ge (k) (71) with csplit9|csplit9
   ·rcases lt_or_ge (i) (1) with csplit10|csplit10
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit9,csplit10]
    ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,lf,xf,bad,gh,isrc,zp,ma,csplit10]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (w) (141) with csplit11|csplit11
     ·linarith only[ut,ii,an,cz,hv,we,pn,au,lf,xf,bad,gh,isrc,zp,ma,csplit11]
     ·rcases fixed with fixed|fixed
      ·linarith only[ut,ii,hv,pn,fixed,lf,xf,bad,cm,isrc,zp,ma,csplit9,csplit11]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·linarith only[ii,en,hv,we,pn,fixed,lf,xf,bad,cm,zp,ma,csplit9,csplit11,csplit0]
       ·linarith only[ut,nb,so,ii,en,cz,hv,we,pn,au,lf,xf,bad,gh,zp,ma,csplit0]
    ·rcases lt_or_ge (w) (141) with csplit11|csplit11
     ·linarith only[un,ut,ii,cz,hv,we,pn,au,lf,xf,bad,gh,isrc,zp,ma,csplit11]
     ·linarith only[hv,we,ma,csplit11]
  ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,bad,gh,isrc,zp,ma]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (w) (167) with csplit17|csplit17
    ·linarith only[un,ut,ii,en,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit17]
    ·rcases fixed with fixed|fixed
     ·linarith only[ut,nb,so,nv,en,pn,fixed,lf,bad,cm,isrc,zp,ma,csplit17]
     ·rcases lt_or_ge (u) (1) with csplit0|csplit0
      ·linarith only[ut,nb,so,nv,we,pn,fixed,lf,bad,cm,isrc,zp,ma,csplit17,csplit0]
      ·linarith only[ut,nb,so,ii,en,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit0]
   ·linarith only[ut,nb,so,ii,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[nv,en,we,w2,w5,au,floor,fixed67,xf,bad,cm,isrc,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases lit2 with lit2|lit2|lit2|lit2
     ·linarith only[fixed,lit2]
     ·rcases lt_or_ge (e) (1) with csplit7|csplit7
      ·rcases lt_or_ge (w) (171) with csplit18|csplit18
       ·linarith only[un,ut,ii,an,cz,we,au,lit0,xf,bad,gh,isrc,zp,ma,csplit18]
       ·rcases lt_or_ge (p) (400) with csplit19|csplit19
        ·linarith only[ut,nv,we,fixed,lit0,lit2,xf,bad,cm,isrc,zp,ma,csplit7,csplit19]
        ·linarith only[ut,ii,we,fixed,lit2,xf,bad,cm,isrc,zp,ma,csplit7,csplit18,csplit19]
      ·rcases lt_or_ge (p) (374) with csplit20|csplit20
       ·linarith only[ut,nv,hiv,eu,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit20]
       ·rcases lt_or_ge (i) (1) with csplit10|csplit10
        ·linarith only[ut,we,w2,w5,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit7,csplit10]
        ·linarith only[ut,we,w2,au,fixed,lit2,xf,bad,cm,zp,ma,csplit7,csplit20,csplit10]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (e) (1) with csplit7|csplit7
       ·linarith only[ii,hv,lit2,csplit7]
       ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit7]
      ·rcases lt_or_ge (e) (1) with csplit7|csplit7
       ·linarith only[ii,lit2,isrc,csplit7]
       ·rcases lt_or_ge (i) (1) with csplit10|csplit10
        ·linarith only[ut,hv,we,w2,w5,fixed,lit0,xf,bad,cm,zp,ma,csplit7,csplit10]
        ·linarith only[hiv,eu,lit2,csplit10]
     ·linarith only[ut,nv,en,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
    ·linarith only[ii,en,we,w2,w5,au,fixed,lit0,xf,bad,cm,isrc,zp,ma]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (w) (171) with csplit18|csplit18
      ·linarith only[ut,ii,an,en,cz,we,w2,au,lit0,xf,bad,gh,zp,ma,csplit18]
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (e) (1) with csplit7|csplit7
        ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit7,csplit18]
        ·rcases lt_or_ge (i) (1) with csplit10|csplit10
         ·linarith only[ut,hv,we,w5,fixed,lit0,xf,bad,cm,zp,ma,csplit7,csplit10,csplit18]
         ·rcases lt_or_ge (p) (374) with csplit20|csplit20
          ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit10,csplit20]
          ·linarith only[ut,we,w2,au,fixed,lit2,xf,bad,cm,zp,ma,csplit7,csplit10,csplit20]
       ·rcases lt_or_ge (e) (1) with csplit7|csplit7
        ·linarith only[ii,hv,lit2,csplit7]
        ·rcases lt_or_ge (i) (1) with csplit10|csplit10
         ·linarith only[ut,hv,we,w5,fixed,lit0,xf,bad,cm,zp,ma,csplit7,csplit10,csplit18]
         ·linarith only[eu,hv,lit2,csplit10]
       ·linarith only[ut,nv,en,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
     ·linarith only[en,hv,we,w2,w5,au,fixed,lit0,xf,bad,cm,isrc,zp,ma]
    ·rcases fixed with fixed|fixed
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (e) (1) with csplit7|csplit7
       ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,xf,bad,cm,isrc,zp,ma,csplit7]
       ·rcases lt_or_ge (i) (1) with csplit10|csplit10
        ·rcases lt_or_ge (v) (1) with csplit13|csplit13
         ·linarith only[ut,hv,we,w5,fixed,lit0,xf,bad,cm,zp,ma,csplit7,csplit10,csplit13]
         ·linarith only[ut,ii,hv,we,w2,fixed,lit0,xf,bad,cm,zp,ma,csplit7,csplit13]
        ·linarith only[ut,hiv,eu,hv,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit10]
      ·rcases lt_or_ge (e) (1) with csplit7|csplit7
       ·linarith only[ii,lit2,isrc,csplit7]
       ·rcases lt_or_ge (i) (1) with csplit10|csplit10
        ·rcases lt_or_ge (v) (1) with csplit13|csplit13
         ·linarith only[ut,hv,we,w5,fixed,lit0,xf,bad,cm,zp,ma,csplit7,csplit10,csplit13]
         ·linarith only[ut,ii,hv,we,w2,fixed,lit0,xf,bad,cm,zp,ma,csplit7,csplit13]
        ·linarith only[hiv,eu,lit2,csplit10]
      ·linarith only[ut,nv,en,hv,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
     ·linarith only[nv,en,hv,w2,w5,au,fixed,lit0,xf,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[nv,en,we,w2,w5,au,floor,fixed67,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,en,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,ii,en,we,w2,w5,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·linarith only[nv,en,we,w2,w5,au,floor,fixed,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,en,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,ii,en,we,w2,w5,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]
set_option maxHeartbeats 85000000 in
theorem payG128aux72 {mode:FifthJet.Branch} : TriEligible72 mode .aux 128 ⟨1005001000,1005001000,-2997499500,463453373,1500100120,563453453,-10000000,0,617827520,3020000120,100025080,155000120,-1208636671,210373413,66900103,135900997,833340⟩ 35062232 0:=by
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
  have neg:0≤w∨0≤k+w:=by clear * - n0;omega
  have vc2:v≤0∨0≤w∨1≤k+w:=by clear * - v0 hiv nv ii;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have large:8*k-4*w-34-31*i≤0∨5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u):=by clear * - f2;omega
  have fZ:T≤0∨2≤T:=by clear * - pl;omega
  have ax:2*(a/2)≤a∧a≤2*(a/2)+1:=by clear * - an;omega
  have zpay:1≤T∨8*k-4*w-34-31*i+a+e≤ -1∨5*(8*k-4*w+a+e)-40*r+10*a-2≤3*(p+34+31*i):=by clear * - pl z0;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  have negx:4*(k-r+w)≤ -128-1∨1-128≤4*(k-r+w)∨ -128≤xT∨128≤z:=by clear * - wu hpos;omega
  have auxz:128≤z∨4*(k-r+w)= -128∧ -4*128≤yW∨4*(k-r+w)=128∧ -4*128≤yW∨4*(k-r+w)=0∧0≤yW∨4*(k-r+w)≤ -2*128∨2*128≤4*(k-r+w):=by clear * - wu hpos;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(463453373)*k+(1500100120)*(r-u)+(563453453)*e+(-10000000)*(w-u)+(617827520)*c+(100025080)*p+(155000120)*T+(210373413)*z+(66900103)*L+(135900997)*xT+(833340)*yT+35062232*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases auxz with auxz|auxz|auxz|auxz|auxz|auxz
   ·linarith only[un,ut,nb,so,ii,rn,en,cz,pn,bad,ezr,zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[un,ut,nb,so,ii,rn,en,cz,pn,bad,zp,ezr,zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
  ·rcases auxz with auxz|auxz|auxz|auxz|auxz|auxz
   ·rcases zpay with zpay|zpay|zpay
    ·rcases fZ with fZ|fZ
     ·linarith only[fZ,zpay]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[fixed67,fZ]
      ·linarith only[nv,rn,en,cz,tight,pn,floor,fixed67,lf,xf,bad,ezr,erz,zeroC,auxz]
    ·linarith only[ut,nv,hiv,en,cz,hz,tight,pn,ul,lf,xf,bad,zpay,zeroC,auxz]
    ·linarith only[ut,nv,hiv,en,cz,hz,tight,ul,lf,xf,bad,zpay,ezr,zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·rcases fixed with fixed|fixed
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[nb,so,nv,hiv,en,hz,tight,zpay,auxz]
     ·rcases za with za|za|za
      ·linarith only[fixed,za]
      ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,xf,bad,zpay,za,zp,ezr,zeroC,auxz]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,xf,bad,zpay,zero67,zp,ezr,zeroC,auxz]
       ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
        ·linarith only[fixed,zero67plus]
        ·linarith only[ut,hiv,en,lim,cz,pn,fixed,lf,xf,bad,zpay,zero67plus,zero67,zp,zeroC,auxz]
        ·linarith only[ut,hiv,rn,en,cz,lf,xf,bad,za,zero67plus,zero67,zp,ezr,erz,zeroC,auxz]
        ·rcases lt_or_ge (w) (23) with csplit0|csplit0
         ·rcases lt_or_ge (((r-e)/2)) (11) with csplit1|csplit1
          ·linarith only[ut,nv,hiv,en,lim,cz,stepR,fixed,lf,xf,bad,zero67plus,zp,erz,zeroC,auxz,csplit1]
          ·rcases hv with hv|hv
           ·linarith only[ut,en,lim,cz,stepR,hv,fixed,lf,xf,bad,zpay,zero67plus,zp,zeroC,auxz,csplit0,csplit1]
           ·linarith only[ut,hiv,en,cz,stepR,hv,uv,lf,xf,bad,za,zero67plus,zp,erz,zeroC,auxz,csplit1]
         ·rcases lt_or_ge (p) (136) with csplit3|csplit3
          ·rcases lt_or_ge (w) (24) with csplit4|csplit4
           ·linarith only[nv,hiv,en,floor,zero67plus,erz,auxz,csplit3,csplit4]
           ·linarith only[ut,nv,hiv,en,cz,hz,tight,floor,fixed,lf,xf,bad,zp,zeroC,auxz,csplit4]
          ·linarith only[ut,nv,hiv,en,cz,fixed,lf,xf,bad,zp,erz,zeroC,auxz,csplit0,csplit3]
        ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ezr,zeroC,auxz]
        ·linarith only[ut,nv,hiv,en,cz,hz,tight,fixed,lf,xf,bad,za,zero67plus,zp,zeroC,auxz]
        ·linarith only[ut,nv,hiv,en,lim,cz,hz,fixed,lf,xf,bad,zero67plus,zp,ezr,zeroC,auxz]
        ·linarith only[ut,nv,hiv,en,lim,cz,hz,fixed,lf,xf,bad,zero67plus,zp,ezr,zeroC,auxz]
       ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67,zp,ezr,zeroC,auxz]
       ·linarith only[ut,nv,hiv,en,cz,hz,tight,fixed,lf,xf,bad,za,zero67,zp,zeroC,auxz]
       ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,xf,bad,zero67,zp,ezr,erz,zeroC,auxz]
       ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,xf,bad,zero67,zp,ezr,erz,zeroC,auxz]
    ·rcases fixed67 with fixed67|fixed67
     ·rcases za with za|za|za
      ·linarith only[fixed67,za]
      ·linarith only[nv,hiv,rn,en,lim,cz,fixed,fixed67,lf,xf,bad,za,zp,ezr,zeroC,auxz]
      ·linarith only[ut,nv,hiv,en,cz,fixed,fixed67,lf,xf,bad,za,zp,ezr,erz,zeroC,auxz]
     ·linarith only[nv,hiv,rn,en,cz,tight,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
  ·rcases auxz with auxz|auxz|auxz|auxz|auxz|auxz
   ·rcases zpay with zpay|zpay|zpay
    ·rcases fZ with fZ|fZ
     ·linarith only[fZ,zpay]
     ·rcases fixed with fixed|fixed
      ·linarith only[fixed,fZ]
      ·linarith only[nv,hiv,rn,en,cz,tight,floor,fixed,lf,xf,bad,ezr,erz,zeroC,auxz]
    ·linarith only[ut,nv,hiv,en,cz,hz,tight,pn,ul,lf,xf,bad,zpay,zeroC,auxz]
    ·linarith only[ut,nv,hiv,en,cz,hz,tight,ul,lf,xf,bad,zpay,ezr,zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·rcases fixed with fixed|fixed
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[nb,so,nv,hiv,en,hz,tight,zpay,auxz]
     ·rcases za with za|za|za
      ·linarith only[fixed,za]
      ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,xf,bad,zpay,za,zp,ezr,zeroC]
      ·linarith only[ut,nv,hiv,en,cz,fixed,lf,xf,bad,zpay,za,zp,ezr,erz,zeroC]
    ·rcases fixed67 with fixed67|fixed67
     ·rcases za with za|za|za
      ·linarith only[fixed67,za]
      ·linarith only[nv,hiv,rn,en,lim,cz,fixed,fixed67,lf,xf,bad,za,zp,ezr,zeroC]
      ·linarith only[ut,nv,hiv,en,cz,fixed,fixed67,lf,xf,bad,za,zp,ezr,erz,zeroC]
     ·linarith only[nv,rn,en,cz,tight,pn,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·rcases auxz with auxz|auxz|auxz|auxz|auxz|auxz
   ·rcases zpay with zpay|zpay|zpay
    ·rcases fZ with fZ|fZ
     ·linarith only[fZ,zpay]
     ·rcases fixed with fixed|fixed
      ·linarith only[fixed,fZ]
      ·linarith only[nv,rn,en,cz,tight,pn,floor,fixed,lf,xf,bad,ezr,erz,zeroC,auxz]
    ·linarith only[ut,nv,hiv,en,cz,tight,pn,ul,lf,xf,bad,zpay,erz,zeroC,auxz]
    ·linarith only[ut,nv,hiv,en,cz,hz,tight,ul,lf,xf,bad,zpay,ezr,zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·rcases fixed with fixed|fixed
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[nb,so,nv,hiv,en,hz,tight,zpay,auxz]
     ·rcases za with za|za|za
      ·linarith only[fixed,za]
      ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,xf,bad,zpay,za,zp,ezr,zeroC]
      ·linarith only[ut,nv,hiv,en,cz,fixed,lf,xf,bad,zpay,za,zp,ezr,erz,zeroC]
    ·rcases fixed67 with fixed67|fixed67
     ·rcases za with za|za|za
      ·linarith only[fixed67,za]
      ·linarith only[nv,hiv,rn,en,lim,cz,fixed,fixed67,lf,xf,bad,za,zp,ezr,zeroC]
      ·linarith only[ut,nv,hiv,en,cz,fixed,fixed67,lf,xf,bad,za,zp,ezr,erz,zeroC]
     ·linarith only[nv,rn,en,cz,tight,pn,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·rcases auxz with auxz|auxz|auxz|auxz|auxz|auxz
   ·linarith only[ut,hiv,en,cz,pn,uk,uv,lf,xf,bad,kz,kwz,zeroC,auxz]
   ·rcases negx with negx|negx|negx|negx
    ·linarith only[negx,auxz]
    ·linarith only[negx,auxz]
    ·rcases fZ with fZ|fZ
     ·rcases vc2 with vc2|vc2|vc2
      ·linarith only[ut,hiv,en,cz,vc2,pn,lf,bad,fZ,zp,kz,kwz,zeroC,negx,auxz]
      ·linarith only[ut,hiv,en,cz,vc2,pn,uk,lf,bad,fZ,zp,kz,zeroC,negx,auxz]
      ·linarith only[ut,ii,hiv,en,cz,vc2,pn,uv,lf,bad,zp,kz,zeroC,negx,auxz]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[fixed67,fZ]
      ·rcases neg with neg|neg
       ·linarith only[hiv,en,cz,neg,pn,au,uk,fixed67,lf,bad,fZ,zp,kz,zeroC,negx,auxz]
       ·linarith only[ii,en,cz,neg,pn,au,uk,fixed67,lf,bad,fZ,zp,kz,zeroC,negx,auxz]
    ·linarith only[ut,hiv,en,cz,pn,uk,uv,lf,xf,bad,kz,kwz,zeroC,negx,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
  ·linarith only[ut,hiv,en,cz,pn,uk,uv,lf,xf,bad,zp,kz,kwz,zeroC]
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
  have fyU:-6*128≤yW:=by clear * - wu;omega
  have f0x:2*128≤g∨4*(k-r+w)≤128-1∨128+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(463453373)*k+(1500100120)*(r-u)+(563453453)*e+(-10000000)*(w-u)+(617827520)*c+(3020000120)*e+(100025080)*p+(155000120)*T+(-1208636671)*g+(210373413)*z+(66900103)*L+(135900997)*xT+(833340)*yT+35062232*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fy with fy|fy|fy|fy|fy
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·linarith only[ut,en,cz,we,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
  ·rcases fy with fy|fy|fy|fy|fy
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·rcases fx with fx|fx|fx
    ·rcases f0x with f0x|f0x|f0x|f0x
     ·linarith only[ut,nb,so,an,en,isrc,pn,au,floor,lf,xf,bad,cm,ff,fx,zp,f0x,fy,fyU]
     ·linarith only[ut,nb,so,ii,an,en,cz,isrc,pn,au,lf,xf,bad,gh,ff,zp,f0x,fy,fyU]
     ·linarith only[fx,f0x]
     ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,bad,gh,ff,fx,zp,f0x,fy,fyU]
    ·linarith only[fx,fy]
    ·linarith only[fx,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[fx,fy]
    ·linarith only[ut,nb,so,ii,an,en,cz,isrc,pn,au,xf,bad,gh,ff,fx,zp,fy,fyU]
    ·linarith only[ut,ii,an,en,cz,we,isrc,au,floor,lf,xf,bad,cm,ff,fx,zp,fy,fyU]
   ·linarith only[ut,ii,an,en,cz,we,isrc,au,floor,lf,xf,bad,cm,ff,zp,fy,fyU]
   ·linarith only[ut,ii,an,en,cz,we,isrc,au,floor,lf,xf,bad,cm,ff,zp,fy,fyU]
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
  have gdiv:g=128*(g/128):=by clear * - hg;omega
  have cdiv:c=256*(c/256)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(463453373)*k+(1500100120)*(r-u)+(563453453)*e+(-10000000)*(w-u)+(617827520)*c+(3020000120)*e+(100025080)*p+(155000120)*T+(-1208636671)*g+(210373413)*z+(66900103)*L+(135900997)*xT+(833340)*yT+35062232*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,an,en,isrc,pn,au,floor,bad,cm,nw,nl,zp,nm,ml,mx,my,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,mx,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,rn,an,en,cz,isrc,pn,au,bad,rb,gh,nw,zp,nm,ml,mx,mz]
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nk,zp,nm,ml,mx,mg,my,mz]
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·rcases lt_or_ge ((c/256)) (1) with csplit0|csplit0
      ·linarith only[cm,cdiv,mz,csplit0]
      ·linarith only[ut,nb,so,ii,rn,en,isrc,pn,ur,bad,cm,cdiv,nk,zp,nm,mx,mg,my,csplit0]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nk,zp,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nk,zp,nm,mx,mz]
   ·rcases lt_or_ge (i) (1) with csplit1|csplit1
    ·rcases lt_or_ge (k) (22) with csplit2|csplit2
     ·linarith only[nb,so,nv,gh,nk,nm,mz,csplit1,csplit2]
     ·rcases fixed with fixed|fixed
      ·linarith only[ut,ii,en,cz,isrc,pn,fixed,bad,gh,nk,zp,nm,ml,mx,mz,csplit2]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[an,en,isrc,pn,au,fixed,fixed67,bad,cm,nk,nw,zp,nm,ml,mx,mz,csplit2]
       ·rcases lt_or_ge (u) (1) with csplit3|csplit3
        ·linarith only[ii,en,cz,isrc,pn,au,fixed67,bad,gh,nk,zp,nm,ml,mx,mz,csplit2,csplit3]
        ·rcases lt_or_ge ((g/128)) (2) with csplit4|csplit4
         ·rcases lt_or_ge (e) (1) with csplit5|csplit5
          ·rcases lt_or_ge ((T/4)) (2) with csplit6|csplit6
           ·linarith only[ii,en,isrc,pn,au,uv,tu,fixed67,bad,cm,nk,zp,nm,ml,mx,mz,csplit2,csplit6]
           ·linarith only[ii,en,cz,isrc,pn,uv,tu,bad,gh,nk,zp,nm,ml,mx,mz,csplit2,csplit6]
          ·linarith only[nb,so,cz,pn,au,uv,fixed67,bad,gh,nw,zp,nm,ml,mx,mz,csplit2,csplit3,csplit5]
         ·linarith only[ut,nb,so,en,isrc,pn,au,uv,fixed67,bad,gdiv,cm,nk,zp,nm,ml,mx,mz,csplit4]
    ·linarith only[ut,nb,so,nv,cz,isrc,pn,ul,bad,gh,nk,zp,nm,ml,mx,mz,csplit1]
   ·rcases mg with mg|mg
    ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nk,zp,nm,ml,mx,mg,mz]
    ·rcases my with my|my
     ·linarith only[ut,nb,so,ii,rn,en,isrc,pn,ur,bad,cm,nk,zp,mg,my,mz]
     ·rcases lt_or_ge ((g/128)) (2) with csplit4|csplit4
      ·linarith only[ut,nb,so,ii,rn,en,isrc,pn,ur,bad,gdiv,cm,nk,zp,nm,mg,my,mz,csplit4]
      ·linarith only[ut,nb,so,ii,rn,en,isrc,pn,ur,bad,gdiv,cm,nk,zp,mx,mg,my,mz,csplit4]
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
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(463453373)*k+(1500100120)*(r-u)+(563453453)*e+(-10000000)*(w-u)+(617827520)*c+(3020000120)*e+(100025080)*p+(155000120)*T+(-1208636671)*g+(210373413)*z+(66900103)*L+(135900997)*xT+(833340)*yT+35062232*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·linarith only[ut,nb,so,nv,an,en,we,w2,pn,au,lf,xf,bad,cm,isrc,zp,ma]
  ·linarith only[ut,nb,so,nv,an,cz,wh,we,pn,au,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,lf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,xf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,lf,xf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,an,en,cz,we,pn,au,floor,bad,gh,isrc,zp,ma]
  ·rcases lt_or_ge (w) (167) with csplit10|csplit10
   ·linarith only[ut,ii,an,en,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit10]
   ·rcases lt_or_ge (u) (1) with csplit0|csplit0
    ·linarith only[ut,nb,so,nv,en,pn,lf,bad,cm,isrc,zp,ma,csplit10,csplit0]
    ·linarith only[ut,nb,so,nv,en,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit0]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·rcases hv with hv|hv
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[nv,an,en,w2,w5,au,fixed,fixed67,xf,bad,cm,isrc,zp,ma]
      ·rcases lt_or_ge (k) (107) with csplit7|csplit7
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases lt_or_ge (e) (1) with csplit3|csplit3
         ·linarith only[nv,w2,w5,isrc,ma,csplit3,csplit7]
         ·linarith only[nv,we,w2,w5,floor,fixed67,xf,bad,cm,isrc,zp,ma,csplit0,csplit3]
        ·rcases lt_or_ge (i) (1) with csplit9|csplit9
         ·linarith only[nv,en,we,w5,au,ma,csplit0,csplit9,csplit7]
         ·linarith only[nv,we,w5,au,floor,fixed67,xf,bad,cm,isrc,zp,ma,csplit0,csplit9]
       ·linarith only[ii,an,en,hv,we,au,floor,fixed67,xf,bad,cm,zp,ma,csplit7]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[fixed67,lit0]
      ·rcases tv with tv|tv
       ·linarith only[tv,lit0]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases lt_or_ge ((T/4)) (41) with csplit4|csplit4
         ·linarith only[nv,en,we,w2,w5,tu,fixed67,xf,bad,cm,isrc,zp,ma,csplit0,csplit4]
         ·rcases lt_or_ge ((T/4)) (42) with csplit5|csplit5
          ·rcases lt_or_ge (w) (172) with csplit6|csplit6
           ·linarith only[ii,en,cz,hv,we,w2,tu,fixed67,xf,bad,gh,zp,ma,csplit0,csplit5,csplit6]
           ·linarith only[nv,hv,we,w5,tu,fixed67,xf,bad,cm,isrc,zp,ma,csplit0,csplit5,csplit6]
          ·rcases lt_or_ge (i) (1) with csplit9|csplit9
           ·rcases lt_or_ge (k) (107) with csplit7|csplit7
            ·linarith only[nv,en,w2,w5,ma,csplit9,csplit7]
            ·linarith only[ii,en,hv,we,tv,floor,fixed67,xf,bad,cm,zp,ma,csplit0,csplit7]
           ·linarith only[nv,hv,w2,w5,floor,fixed67,xf,bad,cm,isrc,zp,ma,csplit0,csplit9]
        ·linarith only[nv,hv,au,csplit0]
   ·rcases fixed with fixed|fixed
    ·rcases lit2 with lit2|lit2|lit2|lit2
     ·linarith only[fixed,lit2]
     ·rcases lt_or_ge (p) (400) with csplit12|csplit12
      ·rcases lt_or_ge (e) (1) with csplit3|csplit3
       ·linarith only[ut,nv,we,fixed,lit0,lit2,xf,bad,cm,isrc,zp,ma,csplit3,csplit12]
       ·linarith only[ut,an,we,w2,au,lit0,lit2,xf,bad,cm,isrc,zp,ma,csplit3]
      ·rcases lt_or_ge (w) (171) with csplit11|csplit11
       ·linarith only[ut,ii,an,en,cz,we,au,lit0,xf,bad,gh,isrc,zp,ma,csplit11]
       ·rcases hv with hv|hv
        ·linarith only[ut,ii,en,hv,we,fixed,lit2,xf,bad,cm,zp,ma,csplit11,csplit12]
        ·rcases lt_or_ge (v) (1) with csplit13|csplit13
         ·linarith only[ut,ii,cz,hv,we,fixed,lit2,xf,bad,cm,isrc,zp,ma,csplit13,csplit12]
         ·linarith only[ut,ii,hv,we,w2,au,lit0,xf,bad,cm,isrc,zp,ma,csplit13]
     ·linarith only[ut,ii,we,w2,w5,fixed,lit0,lit2,xf,bad,cm,isrc,zp,ma]
     ·linarith only[ut,nv,an,en,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
    ·linarith only[nv,en,we,w2,w5,au,fixed,lit0,xf,bad,cm,isrc,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases hv with hv|hv
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·linarith only[ut,en,cz,we,w2,au,fixed,lit0,lit2,xf,bad,isrc,zp,ma]
      ·linarith only[ut,eu,cz,hv,we,w2,w5,fixed,lit0,lit2,xf,bad,zp,ma]
      ·linarith only[ut,nv,an,en,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·linarith only[ut,ii,cz,hv,we,w2,fixed,lit0,lit2,xf,bad,isrc,zp,ma]
      ·rcases lt_or_ge (i) (1) with csplit9|csplit9
       ·linarith only[ut,cz,hv,we,w2,w5,fixed,lit0,lit2,xf,bad,zp,ma,csplit9]
       ·linarith only[hiv,eu,lit2,csplit9]
      ·linarith only[ut,nv,an,en,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
    ·linarith only[nv,en,we,w5,au,uv,fixed,lit0,xf,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·linarith only[nv,en,we,w2,w5,au,floor,fixed,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,nv,an,en,we,w5,au,lit0,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,nv,en,we,w5,au,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·linarith only[nv,en,we,w2,w5,au,floor,fixed,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,nv,an,en,we,w5,au,lit0,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,nv,en,we,w5,au,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

import ProximityPrize.SubmissionBinaryLower.StableGuard72
import ProximityPrize.SubmissionBinaryLower.Price71
import ProximityPrize.SubmissionBinaryLower.SourceBounds72
import ProximityPrize.SubmissionBinaryLower.Fits72
import ProximityPrize.SubmissionBinaryLower.TriCases72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.CompactGate32a71
import ProximityPrize.SubmissionBinaryLower.CompactGate32b71
import ProximityPrize.SubmissionBinaryLower.PriceCaseG32y60Part1N71
import ProximityPrize.SubmissionBinaryLower.PriceCaseG32y60Part3N71
import ProximityPrize.SubmissionBinaryLower.PriceLive1x89q3N70
import ProximityPrize.SubmissionBinaryLower.PriceLive0x92q4N70
import ProximityPrize.SubmissionBinaryLower.AffineLocal1x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal5x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal7x68
import ProximityPrize.SubmissionBinaryLower.LocalG32At32x65
import ProximityPrize.SubmissionBinaryLower.PointG32Aux63
import ProximityPrize.SubmissionBinaryLower.PointG32Psi63
import ProximityPrize.SubmissionBinaryLower.PointG32Skip63
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteG32y60
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.ScoreSiteG32x60
import ProximityPrize.SubmissionBinaryLower.BranchF32Cert0x66
import ProximityPrize.SubmissionBinaryLower.StationaryG32Bound64

set_option linter.all false
set_option maxRecDepth 8200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace
set_option maxHeartbeats 85000000 in
theorem quoteM320psitopx72 : TriEligible72 .e .psi 32 ⟨1000041000,1000041000,-1750389187,249363896,625843108,-875203523,-177813604,0,34118916,944319850,18478465,23689327,-345652436,10,36589243,0,12672010⟩ 14208078 0:=by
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
  have hpos:(0:ℤ)<32:=by omega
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
  have fZ:T≤0∨2≤T:=by clear * - pl;omega
  have zpay:1≤T∨8*k-4*w-34-31*i+a+e≤ -1∨5*(8*k-4*w+a+e)-40*r+10*a-2≤3*(p+34+31*i):=by clear * - pl z0;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000041000)*(i-b)+(1000041000)*b+(-1750389187)*v+(249363896)*k+(625843108)*(r-u)+(-875203523)*e+(-177813604)*(w-u)+(34118916)*c+(18478465)*p+(23689327)*T+(10)*z+(36589243)*L+(12672010)*yT+14208078*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,nb,so,ii,hs,cz,gap,pn,bad,zp,ezr,erz,zeroC]
   ·linarith only[un,ut,ii,nv,cz,gap,pn,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases za with za|za|za
    ·rcases fZ with fZ|fZ
     ·linarith only[fZ,za]
     ·linarith only[fixed,fZ]
    ·linarith only[un,ii,hiv,lim,cz,floor,lf,bad,rb,za,zp,ez,ezr,zeroC]
    ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
     ·linarith only[fixed,zero67]
     ·rcases large with large|large
      ·rcases zpay with zpay|zpay|zpay
       ·rcases fZ with fZ|fZ
        ·linarith only[fZ,zpay]
        ·linarith only[fixed,fZ]
       ·linarith only[ut,hiv,rn,lim,cz,pn,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,hiv,lim,cz,uv,lf,bad,large,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ii,hiv,lim,cz,uv,fixed,lf,bad,large,zero67,zp,ez,ezr,zeroC]
     ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
      ·linarith only[fixed,zero67plus]
      ·linarith only[ut,ii,hiv,lim,cz,uv,lf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,ii,nv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[un,ut,rn,en,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,hiv,en,cz,fixed,lf,bad,za,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[un,ut,hiv,rn,en,lim,cz,lf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
     ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
      ·linarith only[fixed,zero67plus]
      ·linarith only[un,ut,ii,en,lim,cz,lf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·linarith only[un,ut,ii,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[un,ut,rn,en,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[un,ut,rn,en,cz,lf,bad,za,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[un,ut,hiv,rn,en,lim,cz,lf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
     ·linarith only[ut,hiv,en,cz,uv,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
     ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
      ·linarith only[fixed,zero67plus]
      ·linarith only[un,ut,ii,hiv,lim,cz,lf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·linarith only[un,ut,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[un,ut,rn,en,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,hiv,en,cz,fixed,lf,bad,za,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[un,ut,hiv,rn,en,lim,cz,lf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
     ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
      ·linarith only[fixed,zero67plus]
      ·linarith only[un,ut,ii,hiv,lim,cz,lf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,hiv,rn,en,cz,lf,bad,za,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[un,ut,rn,en,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,hiv,en,cz,fixed,lf,bad,za,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[un,ut,hiv,rn,en,lim,cz,lf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
    ·rcases lt_or_ge ((T/4)) (17) with csplit0|csplit0
     ·linarith only[ii,nv,rn,en,cz,tight,ur,tu,fixed67,lf,bad,zp,erz,zeroC,csplit0]
     ·rcases lt_or_ge (i) (1) with csplit1|csplit1
      ·linarith only[un,rn,an,en,cz,tu,floor,lf,bad,zp,ezr,erz,zeroC,csplit0,csplit1]
      ·linarith only[nv,rn,en,cz,tight,pn,fixed67,lf,bad,zp,ezr,erz,zeroC,csplit1]
  ·rcases fixed with fixed|fixed
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fixed,zpay]
    ·linarith only[ut,nv,hiv,cz,hz,tight,pn,fixed,lf,bad,zpay,zp,ez,zeroC]
    ·rcases za with za|za|za
     ·linarith only[fixed,za]
     ·linarith only[un,ut,ii,hiv,lim,cz,lf,bad,zpay,za,zp,ez,ezr,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,ii,hiv,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[un,ut,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,hiv,en,cz,uv,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
      ·linarith only[un,ut,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
    ·linarith only[rn,en,cz,hz,tight,pn,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
  ·linarith only[hiv,rn,cz,hz,tight,floor,lf,bad,rb,zp,ez,ezr,erz,zeroC]
  ·rcases hv with hv|hv
   ·linarith only[ut,ii,cz,hv,pn,uk,lf,bad,zp,ez,kz,kwz,zeroC]
   ·linarith only[ut,ii,cz,hv,pn,au,lf,bad,zp,ez,kz,kwz,zeroC]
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
  have hpos:(0:ℤ)<32:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fyU:-6*32≤yW∨ -6*32+4*(k-r+w)≤yW:=by clear * - wu;omega
  have f0x:2*32≤g∨4*(k-r+w)≤32-1∨32+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000041000)*(i-b)+(1000041000)*b+(-1750389187)*v+(249363896)*k+(625843108)*(r-u)+(-875203523)*e+(-177813604)*(w-u)+(34118916)*c+(944319850)*e+(18478465)*p+(23689327)*T+(-345652436)*g+(10)*z+(36589243)*L+(12672010)*yT+14208078*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,au,uk,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,cz,we,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,ii,hiv,cz,we,isrc,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,au,uk,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,ii,hiv,cz,we,isrc,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU]
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,pn,au,lf,bad,gh,ff,zp,fy,fyU]
    ·rcases fx with fx|fx|fx
     ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,pn,au,lf,bad,gh,ff,fx,zp,fy,fyU]
     ·linarith only[fx,fy]
     ·linarith only[fx,fy]
    ·rcases fx with fx|fx|fx
     ·linarith only[fx,fy]
     ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,pn,au,bad,gh,ff,fx,zp,fy,fyU]
     ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,zp,fy,fyU]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,pn,au,lf,bad,gh,ff,zp,fy,fyU]
    ·rcases fx with fx|fx|fx
     ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,pn,au,lf,bad,gh,ff,fx,zp,fy,fyU]
     ·linarith only[fx,fy]
     ·linarith only[fx,fy]
    ·rcases fx with fx|fx|fx
     ·linarith only[fx,fy]
     ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,pn,au,bad,gh,ff,fx,zp,fy,fyU]
     ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,zp,fy,fyU]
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
  have hpos:(0:ℤ)<32:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have nv2:v≤0∨2≤r:=by clear * - nr nv hiv ii;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000041000)*(i-b)+(1000041000)*b+(-1750389187)*v+(249363896)*k+(625843108)*(r-u)+(-875203523)*e+(-177813604)*(w-u)+(34118916)*c+(944319850)*e+(18478465)*p+(23689327)*T+(-345652436)*g+(10)*z+(36589243)*L+(12672010)*yT+14208078*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,hiv,an,isrc,pn,au,floor,bad,cm,nw,nl,zp,nm,ml,my,mz]
   ·linarith only[un,ut,nb,so,hiv,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,ml,mz]
   ·linarith only[un,ut,nb,so,hiv,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,mz]
   ·linarith only[un,ut,nb,so,hiv,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,ml,mz]
   ·rcases my with my|my
    ·linarith only[un,nb,so,ii,hiv,rn,isrc,au,floor,bad,rb,cm,nw,zp,nm,ml,my,mz]
    ·linarith only[ut,nb,so,hiv,an,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,ml,my,mz]
  ·rcases mg with mg|mg
   ·rcases my with my|my
    ·rcases mz with mz|mz|mz|mz|mz
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mz]
     ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,mz]
     ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,bad,nw,zp,nm,ml,mg,mz]
     ·linarith only[ut,nb,so,hiv,isrc,pn,au,uv,floor,bad,cm,nw,zp,nm,mg,my,mz]
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mg,my]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[nb,so,ii,hiv,rn,isrc,pn,uv,bad,rb,cm,nw,zp,mg,my,mz]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·rcases hv with hv|hv
     ·rcases my with my|my
      ·linarith only[ut,nb,so,ii,rn,en,hv,pn,ur,bad,cm,nw,zp,mg,my,mz]
      ·linarith only[ut,nb,so,ii,rn,en,cz,hv,pn,ur,bad,nw,zp,nm,mg,my,mz]
     ·rcases nv2 with nv2|nv2
      ·rcases fixed with fixed|fixed
       ·rcases my with my|my
        ·linarith only[ut,ii,hv,isrc,pn,fixed,bad,cm,nk,nv2,zp,mg,my,mz]
        ·linarith only[ut,ii,cz,hv,isrc,pn,fixed,bad,nk,nv2,zp,mg,my,mz]
       ·rcases fixed67 with fixed67|fixed67
        ·rcases my with my|my
         ·linarith only[ii,hv,isrc,au,fixed,fixed67,bad,cm,nw,nv2,zp,mg,my,mz]
         ·linarith only[ii,cz,hv,isrc,au,fixed,fixed67,bad,nw,nv2,zp,mg,my,mz]
        ·rcases my with my|my
         ·linarith only[ii,hv,isrc,pn,au,fixed67,bad,cm,nk,nv2,zp,mg,my,mz]
         ·linarith only[ii,cz,hv,isrc,pn,au,fixed67,bad,nk,nv2,zp,mg,my,mz]
      ·rcases my with my|my
       ·linarith only[ut,nb,so,ii,hiv,isrc,pn,uv,bad,cm,nw,nv2,zp,mg,my,mz]
       ·linarith only[ut,nb,so,ii,hiv,cz,isrc,pn,uv,bad,nw,nv2,zp,mg,my,mz]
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
  have hpos:(0:ℤ)<32:=by omega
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
  have stepD:k-r+w=8*((k-r+w)/8):=by clear * - div;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have gdiv:g=32*(g/32):=by clear * - hg;omega
  have cdiv:c=64*(c/64)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  have dbl:g≤32∨3*32≤g∨4*(k-r+w)≤9*32∨4*(k-r+w)=10*32∧0≤L∨11*32≤4*(k-r+w):=by clear * - hb2 hg bucket;omega
  have trp:g≤2*32∨4*32≤g∨4*(k-r+w)≤15*32∨4*(k-r+w)=16*32∧0≤L∧ -32≤xT∨17*32≤4*(k-r+w):=by clear * - hb3 hg bucket;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000041000)*(i-b)+(1000041000)*b+(-1750389187)*v+(249363896)*k+(625843108)*(r-u)+(-875203523)*e+(-177813604)*(w-u)+(34118916)*c+(944319850)*e+(18478465)*p+(23689327)*T+(-345652436)*g+(10)*z+(36589243)*L+(12672010)*yT+14208078*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[fixed67,lit0]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge ((g/32)) (4) with csplit1|csplit1
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[dbl,ma]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[dbl,trp]
         ·linarith only[nb,so,ii,an,en,hv,we,w2,pn,au,lit0,lf,bad,cm,trp,zp,ma]
         ·linarith only[un,nb,so,ii,en,hv,we,pn,au,fixed,lf,bad,cm,dbl,trp,zp,ma]
         ·linarith only[nb,so,ii,an,en,hv,we,w2,pn,au,lit0,bad,cm,trp,zp,ma]
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·linarith only[ii,nv,en,we,w2,w5,pn,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit1]
          ·linarith only[ii,en,hv,we,w5,pn,au,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit1]
        ·linarith only[un,nb,so,ii,hv,we,pn,au,fixed,lf,bad,cm,isrc,dbl,zp,ma]
        ·linarith only[un,nb,so,ii,en,hv,we,pn,au,fixed,bad,cm,dbl,zp,ma]
        ·rcases lt_or_ge ((c/64)) (1) with csplit4|csplit4
         ·linarith only[cm,cdiv,ma,csplit4]
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·rcases lt_or_ge ((g/32)) (3) with csplit2|csplit2
           ·rcases lt_or_ge ((T/4)) (4) with csplit5|csplit5
            ·linarith only[ii,nv,en,we,w2,w5,tu,fixed67,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit0,csplit2,csplit4,csplit5]
            ·rcases lt_or_ge (w) (86) with csplit6|csplit6
             ·linarith only[un,ii,en,hv,we,pn,au,fixed67,lf,bad,cdiv,dbl,zp,ma,csplit4,csplit6]
             ·rcases lt_or_ge (((k-r+w)/8)) (12) with csplit7|csplit7
              ·rcases lt_or_ge (e) (1) with csplit8|csplit8
               ·rcases lt_or_ge (k) (46) with csplit9|csplit9
                ·rcases lt_or_ge (((r-e)/2)) (22) with csplit10|csplit10
                 ·linarith only[nv,stepR,w2,isrc,csplit6,csplit8,csplit10]
                 ·linarith only[ii,en,stepR,hv,w5,pn,tu,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit0,csplit2,csplit4,csplit5,csplit10]
                ·linarith only[ii,an,en,stepD,hv,we,pn,au,tu,fixed67,lf,bad,cdiv,zp,ma,csplit4,csplit5,csplit7,csplit9]
               ·linarith only[hv,we,w2,w5,pn,fixed67,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit0,csplit2,csplit4,csplit6,csplit8]
              ·linarith only[ii,nv,en,stepD,we,w2,w5,pn,fixed67,lf,bad,gdiv,cdiv,zp,ma,csplit0,csplit2,csplit4,csplit7]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit2]
            ·linarith only[nb,so,ii,an,en,hv,we,w2,pn,au,lit0,lf,bad,cm,trp,zp,ma]
            ·linarith only[nb,so,ii,an,hv,we,pn,au,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
            ·linarith only[nb,so,ii,an,en,hv,we,w2,pn,au,lit0,bad,cm,trp,zp,ma]
            ·linarith only[ii,nv,en,we,w2,w5,pn,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit1]
          ·rcases lt_or_ge ((g/32)) (3) with csplit2|csplit2
           ·linarith only[ii,en,hv,we,w5,pn,au,fixed67,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit0,csplit2,csplit4]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit2]
            ·linarith only[nb,so,ii,en,hv,we,w5,pn,au,fixed,lf,bad,cm,trp,zp,ma,csplit0]
            ·linarith only[ut,nb,so,ii,en,hv,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit2]
            ·linarith only[nb,so,ii,en,hv,we,w5,pn,au,fixed,bad,cm,trp,zp,ma,csplit0]
            ·linarith only[ii,en,hv,we,w5,pn,au,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit1]
       ·linarith only[nb,so,ii,an,en,hv,we,w2,pn,au,lit0,lf,bad,gdiv,cm,zp,ma,csplit1]
      ·rcases tv with tv|tv
       ·linarith only[tv,lit0]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases lt_or_ge ((c/64)) (1) with csplit4|csplit4
         ·linarith only[cm,cdiv,ma,csplit4]
         ·rcases lt_or_ge ((T/4)) (4) with csplit5|csplit5
          ·linarith only[ii,en,hv,we,w2,tu,tv,fixed67,lf,bad,cdiv,zp,ma,csplit0,csplit4,csplit5]
          ·rcases lt_or_ge (((k-r+w)/8)) (12) with csplit7|csplit7
           ·rcases lt_or_ge (k) (46) with csplit9|csplit9
            ·rcases lt_or_ge (e) (1) with csplit8|csplit8
             ·rcases dbl with dbl|dbl|dbl|dbl|dbl
              ·linarith only[dbl,ma]
              ·linarith only[nb,so,an,en,hv,we,pn,au,fixed,fixed67,lf,bad,cm,dbl,zp,ma,csplit9]
              ·linarith only[ii,en,hv,we,pn,au,tu,tv,lf,bad,cm,dbl,zp,ma,csplit5]
              ·linarith only[ii,en,hv,we,pn,au,tu,tv,bad,cm,dbl,zp,ma,csplit5]
              ·rcases lt_or_ge (((r-e)/2)) (22) with csplit10|csplit10
               ·linarith only[nv,stepR,hv,we,w2,isrc,ma,csplit8,csplit10]
               ·linarith only[en,stepR,hv,dbl,csplit9,csplit10]
             ·linarith only[ii,hv,we,w5,pn,tu,tv,lf,bad,cdiv,zp,ma,csplit0,csplit4,csplit5,csplit8]
            ·linarith only[ii,en,stepD,hv,we,pn,tu,tv,fixed67,lf,bad,cdiv,zp,ma,csplit0,csplit4,csplit5,csplit7,csplit9]
           ·rcases lt_or_ge (((k-r+w)/8)) (15) with csplit26|csplit26
            ·rcases lt_or_ge ((g/32)) (3) with csplit2|csplit2
             ·linarith only[ii,en,stepD,hv,we,w2,w5,pn,fixed67,lf,bad,gdiv,cdiv,zp,ma,csplit0,csplit4,csplit7,csplit2]
             ·linarith only[ii,en,stepD,hv,we,pn,au,tu,tv,lf,bad,gdiv,cm,zp,ma,csplit5,csplit26,csplit2]
            ·linarith only[ii,en,stepD,hv,we,w2,pn,tu,tv,lf,bad,cdiv,zp,ma,csplit0,csplit4,csplit5,csplit26]
        ·linarith only[nv,hv,au,csplit0]
   ·rcases lt_or_ge (((k-r+w)/8)) (22) with csplit27|csplit27
    ·rcases dbl with dbl|dbl|dbl|dbl|dbl
     ·linarith only[dbl,ma]
     ·rcases trp with trp|trp|trp|trp|trp
      ·linarith only[dbl,trp]
      ·linarith only[un,ut,nb,so,ii,hiv,stepD,we,pn,au,lf,bad,cm,isrc,trp,zp,ma,csplit27]
      ·linarith only[un,ut,nb,so,ii,hiv,we,pn,au,lf,bad,cm,isrc,dbl,trp,zp,ma]
      ·linarith only[un,ut,nb,so,ii,we,w2,pn,au,uv,bad,cm,isrc,trp,zp,ma]
      ·rcases lt_or_ge ((g/32)) (4) with csplit1|csplit1
       ·rcases fixed with fixed|fixed
        ·linarith only[ut,ii,we,w2,w5,uv,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
        ·rcases fixed67 with fixed67|fixed67
         ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
         ·linarith only[ii,we,w2,w5,au,uv,fixed67,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
       ·linarith only[un,ut,nb,so,ii,hiv,stepD,we,pn,au,lf,bad,gdiv,cm,isrc,zp,ma,csplit1,csplit27]
     ·linarith only[un,ut,nb,so,ii,hiv,we,pn,au,lf,bad,cm,isrc,dbl,zp,ma]
     ·linarith only[un,ut,nb,so,ii,hiv,we,pn,au,bad,cm,isrc,dbl,zp,ma]
     ·rcases lt_or_ge ((c/64)) (1) with csplit4|csplit4
      ·linarith only[cm,cdiv,ma,csplit4]
      ·rcases lt_or_ge ((g/32)) (4) with csplit1|csplit1
       ·rcases fixed with fixed|fixed
        ·rcases lt_or_ge ((g/32)) (3) with csplit2|csplit2
         ·rcases hv with hv|hv
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·linarith only[ut,ii,hv,we,w2,w5,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit4]
           ·rcases lt_or_ge (i) (1) with csplit12|csplit12
            ·rcases lt_or_ge (e) (1) with csplit8|csplit8
             ·linarith only[ii,hv,lit2,csplit8]
             ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit12,csplit8,csplit4]
            ·linarith only[eu,hv,lit2,csplit12]
           ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit4]
          ·rcases lt_or_ge (v) (1) with csplit28|csplit28
           ·rcases lit2 with lit2|lit2|lit2|lit2
            ·linarith only[fixed,lit2]
            ·rcases lt_or_ge (e) (1) with csplit8|csplit8
             ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit28,csplit8,csplit4]
             ·linarith only[ut,hv,we,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit28,csplit8,csplit4]
            ·rcases lt_or_ge (e) (1) with csplit8|csplit8
             ·linarith only[ii,lit2,csplit28,csplit8]
             ·linarith only[ut,hv,we,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit28,csplit8,csplit4]
            ·linarith only[ut,ii,en,hv,we,w2,fixed,lit2,lf,bad,cdiv,dbl,zp,ma,csplit28,csplit4]
           ·linarith only[ut,ii,hv,we,w2,fixed,lit0,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit28,csplit4]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit2]
          ·linarith only[un,ut,nb,so,ii,stepD,we,pn,au,uv,lf,bad,cm,isrc,trp,zp,ma,csplit27]
          ·linarith only[un,ut,nb,so,ii,hiv,we,pn,au,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
          ·linarith only[un,ut,nb,so,ii,we,w2,pn,au,uv,bad,cm,isrc,trp,zp,ma]
          ·linarith only[ut,ii,we,w2,w5,uv,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
        ·rcases fixed67 with fixed67|fixed67
         ·rcases lt_or_ge ((g/32)) (3) with csplit2|csplit2
          ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit2]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit2]
           ·linarith only[nb,so,ii,an,en,we,w2,pn,au,fixed,fixed67,lf,bad,cm,trp,zp,ma]
           ·linarith only[un,nb,so,an,we,pn,au,fixed,fixed67,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
           ·linarith only[nb,so,ii,an,en,we,w2,pn,au,fixed,fixed67,bad,cm,trp,zp,ma]
           ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
         ·rcases lt_or_ge ((g/32)) (3) with csplit2|csplit2
          ·rcases lt_or_ge (u) (1) with csplit0|csplit0
           ·rcases hv with hv|hv
            ·linarith only[ii,en,hv,we,w2,w5,fixed67,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit0,csplit4]
            ·linarith only[ii,hv,we,w2,fixed67,lit0,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit0,csplit4]
           ·linarith only[ii,we,w5,au,uv,fixed67,lit0,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit0,csplit4]
          ·rcases hv with hv|hv
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit2]
            ·linarith only[un,nb,so,ii,en,hv,we,w2,pn,au,fixed,lf,bad,cm,trp,zp,ma]
            ·linarith only[nb,so,ii,an,en,hv,we,pn,au,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit2]
            ·linarith only[un,nb,so,ii,en,hv,we,w2,pn,au,fixed,bad,cm,trp,zp,ma]
            ·linarith only[en,hv,we,w2,w5,au,fixed67,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
           ·rcases tv with tv|tv
            ·linarith only[nb,so,ii,hv,we,w2,au,tv,fixed,lf,bad,gdiv,cm,isrc,zp,ma,csplit2]
            ·linarith only[ii,en,hv,we,w2,au,tv,fixed67,lit0,lf,bad,gdiv,cm,zp,ma,csplit2]
       ·linarith only[un,ut,nb,so,ii,hiv,stepD,we,pn,au,lf,bad,gdiv,cm,isrc,zp,ma,csplit1,csplit27]
    ·linarith only[un,ut,nb,so,ii,stepD,we,w2,pn,au,uv,lf,bad,cm,isrc,zp,ma,csplit27]
   ·rcases lt_or_ge (((k-r+w)/8)) (22) with csplit27|csplit27
    ·rcases lt_or_ge ((c/64)) (1) with csplit4|csplit4
     ·linarith only[cm,cdiv,ma,csplit4]
     ·rcases lt_or_ge ((g/32)) (4) with csplit1|csplit1
      ·rcases hv with hv|hv
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[dbl,ma]
        ·rcases fixed with fixed|fixed
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[dbl,trp]
          ·linarith only[un,ut,nb,so,ii,en,hv,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
          ·linarith only[un,ut,nb,so,ii,en,hv,we,pn,au,lf,bad,cm,dbl,trp,zp,ma]
          ·linarith only[ut,nb,so,ii,an,en,hv,we,w2,pn,au,bad,cm,trp,zp,ma]
          ·linarith only[ut,hv,we,w2,w5,pn,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[dbl,trp]
          ·linarith only[un,nb,so,ii,en,hv,we,w2,pn,au,fixed,lf,bad,cm,trp,zp,ma]
          ·linarith only[un,nb,so,ii,en,hv,we,pn,au,fixed,lf,bad,cm,dbl,trp,zp,ma]
          ·linarith only[un,nb,so,ii,en,hv,we,w2,pn,au,fixed,bad,cm,trp,zp,ma]
          ·rcases lt_or_ge (u) (1) with csplit0|csplit0
           ·linarith only[hv,we,w2,w5,pn,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit1]
           ·linarith only[hv,we,w5,pn,au,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit1]
        ·linarith only[un,ut,nb,so,ii,en,hv,we,pn,au,lf,bad,cm,dbl,zp,ma]
        ·linarith only[ut,nb,so,ii,an,en,hv,we,pn,au,bad,cm,dbl,zp,ma]
        ·rcases fixed with fixed|fixed
         ·rcases lt_or_ge ((g/32)) (3) with csplit2|csplit2
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases lt_or_ge (i) (1) with csplit12|csplit12
            ·rcases lt_or_ge (e) (1) with csplit8|csplit8
             ·linarith only[ut,ii,hv,we,w2,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit4,csplit8]
             ·rcases lt_or_ge (w) (86) with csplit6|csplit6
              ·linarith only[un,ut,ii,eu,hv,we,au,lit0,lf,bad,cdiv,dbl,zp,ma,csplit4,csplit6]
              ·linarith only[ut,hv,we,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit12,csplit4,csplit8,csplit6]
            ·linarith only[ut,we,w2,pn,au,fixed,lit2,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit12,csplit4]
           ·rcases lt_or_ge (i) (1) with csplit12|csplit12
            ·rcases lt_or_ge (e) (1) with csplit8|csplit8
             ·linarith only[ii,hv,lit2,csplit8]
             ·rcases lt_or_ge (w) (86) with csplit6|csplit6
              ·linarith only[un,ut,ii,eu,hv,we,au,lit0,lf,bad,cdiv,dbl,zp,ma,csplit4,csplit6]
              ·linarith only[ut,hv,we,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit12,csplit4,csplit8,csplit6]
            ·linarith only[eu,hv,lit2,csplit12]
           ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit4]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit2]
           ·linarith only[un,ut,nb,so,ii,en,hv,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
           ·linarith only[un,ut,nb,so,ii,hv,we,pn,au,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
           ·linarith only[ut,nb,so,ii,an,en,hv,we,w2,pn,au,bad,cm,trp,zp,ma]
           ·linarith only[ut,hv,we,w2,w5,pn,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·rcases lt_or_ge ((g/32)) (3) with csplit2|csplit2
           ·rcases fixed67 with fixed67|fixed67
            ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit2]
            ·linarith only[ii,en,hv,we,w2,w5,fixed67,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit0,csplit2,csplit4]
           ·rcases lt_or_ge (i) (1) with csplit12|csplit12
            ·rcases trp with trp|trp|trp|trp|trp
             ·linarith only[gdiv,trp,csplit2]
             ·linarith only[un,nb,so,ii,en,hv,we,w2,pn,au,fixed,lf,bad,cm,trp,zp,ma]
             ·linarith only[un,nb,so,ii,hv,we,pn,au,fixed,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
             ·linarith only[un,nb,so,ii,en,hv,we,w2,pn,au,fixed,bad,cm,trp,zp,ma]
             ·linarith only[hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit12,csplit1]
            ·rcases trp with trp|trp|trp|trp|trp
             ·linarith only[gdiv,trp,csplit2]
             ·linarith only[un,ut,nb,so,hv,we,w2,pn,au,lf,bad,cm,isrc,trp,zp,ma,csplit12]
             ·linarith only[un,ut,nb,so,hv,we,pn,au,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit12,csplit2]
             ·linarith only[ut,nb,so,an,we,w2,pn,au,fixed,bad,cm,isrc,trp,zp,ma,csplit12]
             ·linarith only[nv,we,w2,w5,pn,fixed,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit12,csplit1]
          ·rcases lt_or_ge ((g/32)) (3) with csplit2|csplit2
           ·rcases fixed67 with fixed67|fixed67
            ·linarith only[ut,fixed67,csplit0]
            ·linarith only[ii,en,hv,we,w5,pn,au,fixed67,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit0,csplit2,csplit4]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit2]
            ·linarith only[nb,so,ii,en,hv,we,w5,pn,au,fixed,lf,bad,cm,trp,zp,ma,csplit0]
            ·linarith only[ut,nb,so,ii,en,hv,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit2]
            ·linarith only[nb,so,ii,en,hv,we,w5,pn,au,fixed,bad,cm,trp,zp,ma,csplit0]
            ·linarith only[hv,we,w5,pn,au,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit1]
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[dbl,ma]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[dbl,trp]
         ·linarith only[un,ut,nb,so,ii,hiv,stepD,we,pn,au,lf,bad,cm,isrc,trp,zp,ma,csplit27]
         ·linarith only[un,ut,nb,so,ii,hiv,we,pn,au,lf,bad,cm,isrc,dbl,trp,zp,ma]
         ·linarith only[un,ut,nb,so,ii,hiv,we,w2,pn,au,bad,cm,isrc,trp,zp,ma]
         ·linarith only[ut,ii,eu,hv,we,w2,w5,au,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
        ·linarith only[un,ut,nb,so,ii,hiv,we,pn,au,lit0,lf,bad,cm,dbl,zp,ma]
        ·linarith only[un,ut,nb,so,ii,hiv,we,pn,au,bad,cm,isrc,dbl,zp,ma]
        ·rcases fixed with fixed|fixed
         ·rcases lt_or_ge (v) (1) with csplit28|csplit28
          ·rcases lt_or_ge (e) (1) with csplit8|csplit8
           ·rcases lit2 with lit2|lit2|lit2|lit2
            ·linarith only[fixed,lit2]
            ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,lf,bad,cdiv,dbl,zp,ma,csplit28,csplit8,csplit4]
            ·linarith only[ii,lit2,csplit28,csplit8]
            ·linarith only[ut,ii,en,hv,we,w2,fixed,lit2,lf,bad,cdiv,dbl,zp,ma,csplit28,csplit4]
           ·rcases lt_or_ge ((g/32)) (3) with csplit2|csplit2
            ·rcases lt_or_ge (i) (1) with csplit12|csplit12
             ·linarith only[ut,hv,we,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit28,csplit8,csplit2,csplit12,csplit4]
             ·rcases lit2 with lit2|lit2|lit2|lit2
              ·linarith only[fixed,lit2]
              ·linarith only[ut,eu,hv,we,pn,fixed,lit2,lf,bad,cdiv,dbl,zp,ma,csplit28,csplit12,csplit4]
              ·linarith only[eu,lit2,csplit28,csplit12]
              ·linarith only[ut,hv,we,w2,fixed,lit2,lf,bad,cm,dbl,zp,ma,csplit28,csplit8,csplit12]
            ·rcases trp with trp|trp|trp|trp|trp
             ·linarith only[gdiv,trp,csplit2]
             ·linarith only[ut,ii,hv,we,w2,pn,au,lit0,lf,bad,cm,trp,zp,ma,csplit28]
             ·linarith only[ut,ii,hv,we,pn,fixed,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit28,csplit2]
             ·linarith only[ut,ii,hv,we,w2,pn,au,lit0,bad,cm,trp,zp,ma,csplit28]
             ·linarith only[ut,ii,hv,we,w5,pn,fixed,lf,bad,cm,trp,zp,ma,csplit28,csplit8]
          ·rcases lt_or_ge ((g/32)) (3) with csplit2|csplit2
           ·linarith only[ut,ii,eu,hv,we,w2,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit28,csplit2,csplit4]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit2]
            ·linarith only[un,ut,nb,so,ii,hiv,stepD,we,pn,au,lf,bad,cm,isrc,trp,zp,ma,csplit27]
            ·linarith only[un,ut,nb,so,ii,hiv,we,pn,au,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
            ·linarith only[un,ut,nb,so,ii,hiv,we,w2,pn,au,bad,cm,isrc,trp,zp,ma]
            ·linarith only[ut,ii,eu,hv,we,w2,au,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit28,csplit1]
         ·rcases fixed67 with fixed67|fixed67
          ·rcases lt_or_ge ((g/32)) (3) with csplit2|csplit2
           ·linarith only[ut,ii,hv,we,w2,fixed,fixed67,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit2]
           ·linarith only[un,nb,so,ii,hv,we,w2,au,fixed,fixed67,lf,bad,gdiv,cm,isrc,zp,ma,csplit2]
          ·rcases tv with tv|tv
           ·rcases lt_or_ge (v) (1) with csplit28|csplit28
            ·linarith only[ut,ii,en,hv,we,w2,tv,fixed,lf,bad,cm,dbl,zp,ma,csplit28]
            ·rcases lt_or_ge ((g/32)) (3) with csplit2|csplit2
             ·linarith only[ut,ii,hv,we,w2,tv,fixed,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit28,csplit2]
             ·linarith only[nb,so,ii,hv,we,w2,au,tv,fixed,lf,bad,gdiv,cm,isrc,zp,ma,csplit2]
           ·rcases lt_or_ge (u) (1) with csplit0|csplit0
            ·linarith only[ii,hv,we,w5,pn,tv,fixed67,lit0,lf,bad,cdiv,dbl,zp,ma,csplit0,csplit4]
            ·linarith only[nv,hv,au,csplit0]
      ·linarith only[un,ut,nb,so,ii,hiv,stepD,we,pn,au,lf,bad,gdiv,cm,isrc,zp,ma,csplit1,csplit27]
    ·linarith only[un,ut,nb,so,ii,stepD,we,w2,pn,au,uv,lf,bad,cm,isrc,zp,ma,csplit27]
  ·linarith only[ut,nb,so,hiv,an,cz,wh,we,pn,au,bad,gh,isrc,zp,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[un,ut,nb,so,an,cz,wh,we,pn,au,bad,gh,isrc,zp,ma]
  ·rcases lt_or_ge (k) (20) with csplit15|csplit15
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (k) (18) with csplit11|csplit11
     ·rcases lt_or_ge (i) (1) with csplit12|csplit12
      ·linarith only[nb,so,nv,an,we,gh,ma,csplit11,csplit12]
      ·rcases lt_or_ge (k) (17) with csplit29|csplit29
       ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit29]
       ·linarith only[ut,an,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit12,csplit29]
     ·rcases fixed with fixed|fixed
      ·rcases lt_or_ge (((r-e)/2)) (15) with csplit30|csplit30
       ·linarith only[ut,ii,an,cz,stepR,hv,we,pn,au,lf,bad,gh,zp,ma,csplit11,csplit30]
       ·linarith only[ut,nb,so,ii,en,stepR,hv,pn,fixed,lf,bad,cm,zp,ma,csplit30]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·rcases lt_or_ge ((T/4)) (1) with csplit3|csplit3
        ·linarith only[ii,hv,we,au,tu,fixed,lf,bad,cm,isrc,zp,ma,csplit11,csplit0,csplit3]
        ·linarith only[ii,an,en,cz,hv,we,pn,au,tu,lf,bad,gh,zp,ma,csplit11,csplit3]
       ·linarith only[nb,so,ii,en,cz,hv,we,pn,au,fixed,lf,bad,gh,zp,ma,csplit0]
    ·linarith only[hv,we,gh,ma,csplit15]
   ·rcases lt_or_ge (w) (35) with csplit31|csplit31
    ·linarith only[un,ut,ii,hiv,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit31]
    ·linarith only[ut,ii,hiv,pn,uv,lf,bad,cm,isrc,zp,ma,csplit15,csplit31]
  ·linarith only[un,ut,nb,so,ii,hiv,cz,we,pn,au,bad,gh,isrc,zp,ma]
  ·rcases lt_or_ge (((r-e)/2)) (12) with csplit33|csplit33
   ·rcases lt_or_ge (k) (23) with csplit32|csplit32
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (w) (42) with csplit13|csplit13
      ·linarith only[ut,ii,an,en,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit13]
      ·rcases lt_or_ge (i) (1) with csplit12|csplit12
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·linarith only[ut,nb,so,nv,stepR,pn,lf,bad,cm,zp,ma,csplit13,csplit12,csplit0,csplit33]
        ·linarith only[ut,nb,so,ii,en,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit0]
       ·rcases lt_or_ge (k) (20) with csplit15|csplit15
        ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit15]
        ·linarith only[ut,an,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit12,csplit15]
     ·linarith only[hv,we,gh,ma,csplit32]
    ·linarith only[un,ut,ii,eu,cz,stepR,we,pn,au,lf,bad,gh,zp,ma,csplit32,csplit33]
   ·linarith only[un,ut,nb,so,ii,stepR,pn,uv,lf,bad,cm,isrc,zp,ma,csplit33]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (i) (1) with csplit12|csplit12
      ·rcases lt_or_ge (k) (27) with csplit19|csplit19
       ·linarith only[nv,w2,w5,isrc,ma,csplit12,csplit19]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases lt_or_ge ((T/4)) (12) with csplit20|csplit20
         ·linarith only[ii,an,en,hv,we,au,tu,fixed67,bad,cm,zp,ma,csplit19,csplit20]
         ·rcases lt_or_ge (w) (43) with csplit21|csplit21
          ·linarith only[un,ii,en,cz,hv,we,au,floor,fixed67,bad,gh,zp,ma,csplit21]
          ·linarith only[ii,en,hv,we,tu,floor,bad,cm,zp,ma,csplit0,csplit19,csplit20,csplit21]
        ·linarith only[ii,en,hv,we,au,floor,fixed67,bad,cm,zp,ma,csplit0,csplit19]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·linarith only[nv,we,w2,w5,pn,fixed67,bad,cm,isrc,zp,ma,csplit0,csplit12]
       ·linarith only[hv,we,w5,pn,au,fixed67,bad,cm,isrc,zp,ma,csplit0,csplit12]
     ·rcases tv with tv|tv
      ·linarith only[tv,lit0]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·rcases lt_or_ge ((T/4)) (7) with csplit17|csplit17
        ·linarith only[ii,en,hv,we,w2,w5,tu,fixed67,bad,cm,zp,ma,csplit0,csplit17]
        ·rcases lt_or_ge (i) (1) with csplit12|csplit12
         ·rcases lt_or_ge ((T/4)) (10) with csplit16|csplit16
          ·rcases lt_or_ge (w) (44) with csplit18|csplit18
           ·linarith only[ii,en,cz,hv,we,tu,tv,fixed67,bad,gh,zp,ma,csplit0,csplit16,csplit18]
           ·linarith only[en,hv,we,w5,ma,csplit12,csplit18]
          ·rcases lt_or_ge (k) (27) with csplit19|csplit19
           ·linarith only[nv,en,w2,w5,ma,csplit12,csplit19]
           ·linarith only[ii,en,hv,we,tv,floor,fixed67,bad,cm,zp,ma,csplit0,csplit19]
         ·linarith only[nv,hv,w2,w5,pn,fixed67,bad,cm,isrc,zp,ma,csplit0,csplit12]
       ·linarith only[nv,hv,au,csplit0]
   ·rcases fixed with fixed|fixed
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (w) (43) with csplit21|csplit21
      ·linarith only[un,ut,ii,en,cz,hv,we,au,lit0,bad,gh,zp,ma,csplit21]
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (e) (1) with csplit8|csplit8
        ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit8,csplit21]
        ·rcases lt_or_ge (i) (1) with csplit12|csplit12
         ·linarith only[ut,hv,we,w5,fixed,lit0,bad,cm,zp,ma,csplit8,csplit12,csplit21]
         ·rcases lt_or_ge (p) (54) with csplit34|csplit34
          ·linarith only[ut,nv,hiv,eu,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit34]
          ·linarith only[ut,hv,we,w2,au,fixed,bad,cm,zp,ma,csplit8,csplit12,csplit34]
       ·rcases lt_or_ge (e) (1) with csplit8|csplit8
        ·linarith only[ii,hv,lit2,csplit8]
        ·rcases lt_or_ge (i) (1) with csplit12|csplit12
         ·linarith only[ut,hv,we,w5,fixed,lit0,bad,cm,zp,ma,csplit8,csplit12,csplit21]
         ·linarith only[eu,hv,lit2,csplit12]
       ·linarith only[ut,nv,en,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (e) (1) with csplit8|csplit8
       ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,bad,cm,isrc,zp,ma,csplit8]
       ·rcases lt_or_ge (i) (1) with csplit12|csplit12
        ·rcases lt_or_ge (v) (1) with csplit28|csplit28
         ·linarith only[ut,hv,we,w5,fixed,lit0,bad,cm,zp,ma,csplit8,csplit12,csplit28]
         ·linarith only[ut,ii,hv,we,w2,fixed,lit0,bad,cm,zp,ma,csplit8,csplit28]
        ·linarith only[ut,hiv,eu,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit12]
      ·rcases lt_or_ge (e) (1) with csplit8|csplit8
       ·linarith only[ii,lit2,isrc,csplit8]
       ·rcases lt_or_ge (i) (1) with csplit12|csplit12
        ·rcases lt_or_ge (v) (1) with csplit28|csplit28
         ·linarith only[ut,hv,we,w5,fixed,lit0,bad,cm,zp,ma,csplit8,csplit12,csplit28]
         ·linarith only[ut,ii,hv,we,w2,fixed,lit0,bad,cm,zp,ma,csplit8,csplit28]
        ·linarith only[hiv,eu,lit2,csplit12]
      ·linarith only[ut,nv,en,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,en,we,w2,w5,au,fixed,fixed67,bad,cm,isrc,zp,ma]
     ·linarith only[ii,we,w2,w5,au,uv,fixed67,lit0,bad,cm,isrc,zp,ma]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (k) (27) with csplit19|csplit19
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit12|csplit12
        ·rcases lt_or_ge (e) (1) with csplit8|csplit8
         ·linarith only[ut,ii,hv,we,w2,fixed,lit0,lit2,bad,cm,zp,ma,csplit8]
         ·linarith only[nv,w2,w5,ma,csplit12,csplit8,csplit19]
        ·rcases lt_or_ge (p) (54) with csplit34|csplit34
         ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit12,csplit34]
         ·linarith only[ut,we,w2,au,fixed,lit2,bad,cm,isrc,zp,ma,csplit12,csplit34]
       ·rcases lt_or_ge (i) (1) with csplit12|csplit12
        ·rcases lt_or_ge (e) (1) with csplit8|csplit8
         ·linarith only[ii,hv,lit2,csplit8]
         ·linarith only[nv,w2,w5,ma,csplit12,csplit8,csplit19]
        ·linarith only[eu,hv,lit2,csplit12]
       ·linarith only[ut,nv,en,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
      ·rcases lt_or_ge (w) (43) with csplit21|csplit21
       ·linarith only[un,ut,ii,eu,cz,hv,we,au,lit0,bad,gh,zp,ma,csplit21]
       ·linarith only[ut,ii,eu,hv,we,fixed,lit0,bad,cm,zp,ma,csplit21,csplit19]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[nv,en,we,w2,w5,au,fixed,fixed67,bad,cm,isrc,zp,ma]
      ·linarith only[en,hv,we,w2,w5,au,fixed67,lit0,bad,cm,isrc,zp,ma]
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (v) (1) with csplit28|csplit28
      ·rcases lt_or_ge (k) (27) with csplit19|csplit19
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·rcases lt_or_ge (i) (1) with csplit12|csplit12
         ·rcases lt_or_ge (e) (1) with csplit8|csplit8
          ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit28,csplit8]
          ·linarith only[hv,we,w5,ma,csplit12,csplit8,csplit19]
         ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit28,csplit12]
        ·rcases lt_or_ge (i) (1) with csplit12|csplit12
         ·rcases lt_or_ge (e) (1) with csplit8|csplit8
          ·linarith only[ii,lit2,csplit28,csplit8]
          ·linarith only[hv,we,w5,ma,csplit12,csplit8,csplit19]
         ·linarith only[eu,lit2,csplit28,csplit12]
        ·linarith only[ut,nv,en,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
       ·linarith only[ut,ii,eu,hv,we,fixed,lit0,bad,cm,zp,ma,csplit28,csplit19]
      ·linarith only[ut,ii,eu,hv,we,w2,fixed,lit0,bad,cm,zp,ma,csplit28]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[nv,en,we,w2,w5,au,fixed,fixed67,bad,cm,isrc,zp,ma]
      ·linarith only[ii,en,hv,we,w2,w5,au,fixed67,lit0,bad,cm,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (u) (1) with csplit0|csplit0
      ·rcases lt_or_ge (e) (1) with csplit8|csplit8
       ·rcases lt_or_ge (k) (35) with csplit25|csplit25
        ·linarith only[nv,w2,w5,isrc,ma,csplit8,csplit25]
        ·linarith only[ii,en,hv,we,w2,au,floor,fixed67,lf,bad,cm,zp,ma,csplit25]
       ·linarith only[nv,we,w2,w5,au,floor,fixed67,lf,bad,cm,zp,ma,csplit0,csplit8]
      ·linarith only[en,hv,we,w5,au,floor,fixed67,lf,bad,cm,isrc,zp,ma,csplit0]
     ·rcases tv with tv|tv
      ·linarith only[tv,lit0]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·rcases lt_or_ge (i) (1) with csplit12|csplit12
        ·rcases lt_or_ge (k) (35) with csplit25|csplit25
         ·linarith only[nv,en,w2,w5,ma,csplit12,csplit25]
         ·linarith only[ii,en,hv,we,tv,floor,fixed67,lf,bad,cm,zp,ma,csplit0,csplit25]
        ·linarith only[nv,hv,w2,w5,floor,fixed67,lf,bad,cm,isrc,zp,ma,csplit0,csplit12]
       ·linarith only[nv,hv,au,csplit0]
   ·linarith only[ut,ii,we,w2,w5,au,uv,lit0,lf,bad,cm,isrc,zp,ma]
   ·rcases hv with hv|hv
    ·linarith only[ut,hiv,hv,we,w2,w5,au,lit0,lf,bad,cm,isrc,zp,ma]
    ·linarith only[ut,ii,eu,hv,we,w2,w5,au,lit0,lf,bad,cm,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[en,we,w2,w5,au,uv,floor,fixed67,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,en,we,w2,w5,au,uv,lit0,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,ii,hiv,we,w2,w5,uv,lit0,lf,bad,cm,isrc,zp,ma]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 42000000
private theorem motion32x72 {z y j c x:ℚ} (b:Band53 32 z y j c x) :
 y≤1408 ∨ 7104≤y ∨ (y=2048∧z=0∧j≤1800) ∨ (y=2048∧z=0∧c≤0) ∨ 128*j≤17408+68*y:=by
 rcases b.joint32x71 rfl with a|a|⟨a,u⟩|a
 ·exact .inl a
 ·exact .inr (.inl a)
 ·rcases b.extra32x71 rfl a u with v|v
  ·exact .inr (.inr (.inl ⟨a,u,v⟩))
  exact .inr (.inr (.inr (.inl ⟨a,u,v⟩)))
 exact .inr (.inr (.inr (.inr a)))

theorem activeG32y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (gd:Guard53 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6))
 (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:TriWitness72 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨mode,sel,joint,cr,xr,sr,sw,sv,band,fee,prices,mfee,duo,jet,_,trio⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only [Fee53] at fee
  constructor
  ·right
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have rateG11:=prices ⟨264685501,165684469,-365024249,83831344,106451163,-190281867,-48510876,0,446166,0,0,5000002400,-56204987,320,5703514,169236,3728944⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x2x60⟩
    norm_num[Line53.total,Line53.offset] at rateG11
    have rateG3:=prices ⟨3042049818,2657061153,-2556555489,916938091,1175308079,-2092230170,-573584606,0,40516876,1326370706,0,6000,-613732856,100,55980389,0,43313034⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceCaseG32y60x44q0⟩
    norm_num[Line53.total,Line53.offset] at rateG3
    linarith only[band.cc,fee,band.xx,b.un,b.n0,b.sn,b.tn,b.n3,b.r6,b.p8,b.n1,rateG3,rateG11,b.p16,b.r0,gate.short41b,band.cap,mn,b.p15,b.ha,b.p10,b.p17]
   ·rw[max_eq_right cut] at fee
    have rateG11:=prices ⟨264685501,165684469,-365024249,83831344,106451163,-190281867,-48510876,0,446166,0,0,5000002400,-56204987,320,5703514,169236,3728944⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x2x60⟩
    norm_num[Line53.total,Line53.offset] at rateG11
    have rateG3:=prices ⟨3042049818,2657061153,-2556555489,916938091,1175308079,-2092230170,-573584606,0,40516876,1326370706,0,6000,-613732856,100,55980389,0,43313034⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceCaseG32y60x44q0⟩
    norm_num[Line53.total,Line53.offset] at rateG3
    linarith only[band.cc,fee,band.xx,b.p11,b.n3,b.tn,b.p8,b.hb,rateG3,b.n0,b.hm,b.p15,b.un,cut,b.sn,mn,b.ha,gate.short41b,band.cap,rateG11,b.n1]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have rateG2:=prices ⟨34805262,2399847,-30426064,7331990,7881642,-15213032,-4595526,2357837,1054845,35141889,0,5000000000,-4480678,20,586583,0,237155⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceG32rangei0b0x68⟩
    norm_num[Line53.total,Line53.offset] at rateG2
    have rateG6:=prices ⟨12274767480,8158260031,-23060216746,5091863207,6438250526,-5137679725,-3066378344,94070585,195221372,1152035274,0,960,-3459533873,2120,360315922,23459155,216432761⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y60p4⟩
    norm_num[Line53.total,Line53.offset] at rateG6
    linarith only[band.cc,rateG6,fee,band.xx,b.un,b.n1,b.sn,b.dn,b.tn,b.n3,b.ixn,b.p11,mn,rateG2,b.p16,gate.short41b,mv.core.plain53.r0,gate.cross15,band.cap,b.p15,b.ha,b.p10,b.p17]
   ·rw[max_eq_right cut] at fee
    have rateG2:=prices ⟨34805262,2399847,-30426064,7331990,7881642,-15213032,-4595526,2357837,1054845,35141889,0,5000000000,-4480678,20,586583,0,237155⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceG32rangei0b0x68⟩
    norm_num[Line53.total,Line53.offset] at rateG2
    have rateG6:=prices ⟨12274767480,8158260031,-23060216746,5091863207,6438250526,-5137679725,-3066378344,94070585,195221372,1152035274,0,960,-3459533873,2120,360315922,23459155,216432761⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y60p4⟩
    norm_num[Line53.total,Line53.offset] at rateG6
    linarith only[band.cc,b.tn,band.xx,b.p11,b.n3,b.dn,b.p8,b.ixn,rateG6,b.n1,b.p10,b.p15,b.un,cut,b.sn,mn,b.ha,gate.cross15,band.cap,rateG2,fee,gate.short41b]
  ·intro eqdb eqdt eqdu eqix
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have guard:=(gd.1 rfl).1 cut
    cases sel with
    | aux =>
      simp only[MixFee62] at mfee
      have rateG0:=prices ⟨35266273,2633261,-30632811,7130991,8186014,-15316406,-4349901,0,216028,10562446,0,5000000000,-4226529,20,478639,0,256891⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG32range0x64⟩
      norm_num[Line53.total,Line53.offset] at rateG0
      have rateG14:=prices ⟨264685501,165684469,-365024249,83831344,106451163,-190281867,-48510876,0,446166,0,0,5000002400,-56204987,320,5703514,169236,3728944⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x2x60⟩
      norm_num[Line53.total,Line53.offset] at rateG14
      have rateG2:=prices ⟨34805262,2399847,-30426064,7331990,7881642,-15213032,-4595526,2357837,1054845,35141889,0,5000000000,-4480678,20,586583,0,237155⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceG32rangei0b0x68⟩
      norm_num[Line53.total,Line53.offset] at rateG2
      have rateG4:=prices ⟨608215414,1844367135,-1220481922,216390695,393867767,-610242461,-142633130,0,31894997,1031540051,8038600,5000000006000,-224666588,100,26374673,6218932,11168567⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71Shared32x56072⟩
      norm_num[Line53.total,Line53.offset] at rateG4
      have rateG8:=prices ⟨12274767480,8158260031,-23060216746,5091863207,6438250526,-5137679725,-3066378344,94070585,195221372,1152035274,0,960,-3459533873,2120,360315922,23459155,216432761⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y60p4⟩
      norm_num[Line53.total,Line53.offset] at rateG8
      have rateaux11:=duo ⟨1836495974,1832705402,-1721865895,610809257,811668088,-1422461345,-154159784,0,198745090,1657170724,25879235,36625397,-697391661,115735026,53242838,45320648,6569672⟩ 19289154 ⟨by decide,by decide,by decide,cost701x105q0⟩
      norm_num[Line53.total,Line53.offset] at rateaux11
      have rateaux5:=duo ⟨17666459,17809038,-16728228,5583983,8237592,-13820975,-952758,0,3672310,27642099,251455,2111051,-7575330,1864541,569401,0,70719⟩ 310753 ⟨by decide,by decide,by decide,mixG32_aux_1_63⟩
      norm_num[Line53.total,Line53.offset] at rateaux5
      have rateaux6:=duo ⟨17141283,17984189,-16893928,6359680,7598247,-13957328,-1322748,0,2002446,50,253935,1142783,-6636298,1195607,427245,315446,110229⟩ 199265 ⟨by decide,by decide,by decide,mixG32_aux_2_63⟩
      norm_num[Line53.total,Line53.offset] at rateaux6
      rcases band.layer32 rfl with w2x0|w2x0|w2x0
      ·linarith only[band.cc,band.cap,fee,mfee,band.xx,b.un,b.n0,b.sn,b.dn,gate.crossFour68,b.ixn,b.p8,b.p9,b.p16,rateG2,mn,b.p11,b.hb,rateG4,rateG8,b.p15,w2x0,rateaux5,mv.core.plain53.r0,eqdt]
      ·linarith only[gate.short41b,rateG14,mfee,band.xx,b.ixn,b.un,rateaux6,b.sn,b.n0,mn,band.cap,b.p8,b.dn,b.p9,b.hb,b.p17,eqdt,w2x0,fee,b.p15,b.n3,b.p11,band.cc]
      ·linarith only[band.cc,fee,b.bn,band.xx,b.un,b.n0,b.sn,b.dn,w2x0,rateG2,b.ixn,mn,b.p8,b.p9,b.p11,b.hb,gate.crossFour68,rateG4,mfee,rateG0,b.p15,rateaux11,b.p17,eqdt]
    | skip =>
      simp only[MixFee62] at mfee
      have rateG15:=prices ⟨264685501,165684469,-365024249,83831344,106451163,-190281867,-48510876,0,446166,0,0,5000002400,-56204987,320,5703514,169236,3728944⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x2x60⟩
      norm_num[Line53.total,Line53.offset] at rateG15
      have rateG3:=prices ⟨3042049818,2657061153,-2556555489,916938091,1175308079,-2092230170,-573584606,0,40516876,1326370706,0,6000,-613732856,100,55980389,0,43313034⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceCaseG32y60x44q0⟩
      norm_num[Line53.total,Line53.offset] at rateG3
      have rateG4:=prices ⟨608215414,1844367135,-1220481922,216390695,393867767,-610242461,-142633130,0,31894997,1031540051,8038600,5000000006000,-224666588,100,26374673,6218932,11168567⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71Shared32x56072⟩
      norm_num[Line53.total,Line53.offset] at rateG4
      have rateskip11:=duo ⟨18094073,17666424,-16593310,3967370,9743182,-13709952,-4263857,0,786705,50,249437,1585774,-3581316,0,0,140710,351026⟩ 0 ⟨by decide,by decide,by decide,mixG32_skip_0_63⟩
      norm_num[Line53.total,Line53.offset] at rateskip11
      have rateskip16:=duo ⟨1731521856,1176525461,-1704341222,360745012,989038132,1349767145,-368606339,0,141251002,5000,27476527,40484075,-467620194,100,38357282,0,34910785⟩ 0 ⟨by decide,by decide,by decide,cashG32x68p11897e1fef⟩
      norm_num[Line53.total,Line53.offset] at rateskip16
      have rateskip6:=duo ⟨1897938076,1812213825,-1702480109,397649944,1008875006,-1406508949,-459617478,0,143788392,1272423880,25589192,36738154,-378631432,100,0,37028755,29727907⟩ 0 ⟨by decide,by decide,by decide,cashG32x68pf2cd2723a3⟩
      norm_num[Line53.total,Line53.offset] at rateskip6
      have rateskip7:=duo ⟨4116344785,3592618437,-3916348565,847840659,2351307656,-3199132315,-1033428264,12787133,340732664,3033298125,67491961,71315355,-884091833,100,731906,81689294,70678037⟩ 0 ⟨by decide,by decide,by decide,pay71Shared32x156167⟩
      norm_num[Line53.total,Line53.offset] at rateskip7
      rcases band.layer32 rfl with w2x0|w2x0|w2x0
      ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p11,b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.hb,b.ixn,b.r6,band.cc,mn,band.cap,rateG3,rateskip16,fee,w2x0]
      ·linarith only[band.cc,b.p15,fee,band.xx,b.un,b.dn,b.n0,b.p8,b.n3,b.p11,rateskip11,b.p9,b.p16,b.tn,band.cap,w2x0,gate.short41b,rateG15,mv.core.plain53.r0,mn,b.p10]
      ·linarith only[rateskip7,fee,band.xx,b.dn,b.sn,b.un,w2x0,b.n3,b.ixn,gate.crossFour68,b.p11,b.hb,rateG4,band.cc,b.p16,mv.core.plain53.r0,rateskip6,eqdt,mn,rateG3,b.p15,guard,b.ha,b.p17]
    | psi =>
      simp only[MixFee62] at mfee
      rw[max_eq_left cut] at mfee
      have rateG16:=prices ⟨264685501,165684469,-365024249,83831344,106451163,-190281867,-48510876,0,446166,0,0,5000002400,-56204987,320,5703514,169236,3728944⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x2x60⟩
      norm_num[Line53.total,Line53.offset] at rateG16
      have rateG3:=prices ⟨3042049818,2657061153,-2556555489,916938091,1175308079,-2092230170,-573584606,0,40516876,1326370706,0,6000,-613732856,100,55980389,0,43313034⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceCaseG32y60x44q0⟩
      norm_num[Line53.total,Line53.offset] at rateG3
      have rateG4:=prices ⟨608215414,1844367135,-1220481922,216390695,393867767,-610242461,-142633130,0,31894997,1031540051,8038600,5000000006000,-224666588,100,26374673,6218932,11168567⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71Shared32x56072⟩
      norm_num[Line53.total,Line53.offset] at rateG4
      have ratepsi13:=duo ⟨1832550515,1834021253,-1723110739,448494558,975007158,-1423485716,-309317013,0,72957910,2089172861,25897860,37233455,-550462096,100,59455840,0,17938691⟩ 25199420 ⟨by decide,by decide,by decide,cost701x80q0⟩
      norm_num[Line53.total,Line53.offset] at ratepsi13
      have ratepsi20:=duo ⟨1833653422,1833653422,-1722762757,437384641,985830724,-1423199365,-315404317,0,58134158,1519145907,25892654,33750900,-531538527,100,53073984,0,17371865⟩ 27150301 ⟨by decide,by decide,by decide,cashG32x68pc70e8dc82a⟩
      norm_num[Line53.total,Line53.offset] at ratepsi20
      have ratepsi21:=duo ⟨1579128823,1429694177,-1597838869,344405010,958992610,1303381620,-264698386,0,86802531,5000,29142612,41897786,-542787096,100,65801673,0,31065156⟩ 0 ⟨by decide,by decide,by decide,pay71PriceCaseG32y60x91q3⟩
      norm_num[Line53.total,Line53.offset] at ratepsi21
      have ratepsi22:=duo ⟨17773454,17773354,-16694470,4527347,9266448,-13793195,-3155729,0,143519,50,250950,1618444,-4647349,20,410616,0,166709⟩ 250758 ⟨by decide,by decide,by decide,mixG32_psi_0_63⟩
      norm_num[Line53.total,Line53.offset] at ratepsi22
      have ratepsi8:=duo ⟨1847026953,1829193211,-1718543233,459090392,960652764,-1419727156,-320717301,0,62477561,1706377263,25829523,37135220,-525967605,100,53778841,0,0⟩ 51809707 ⟨by decide,by decide,by decide,cost701x93q0⟩
      norm_num[Line53.total,Line53.offset] at ratepsi8
      have rgM32_0_psi_top:=duo _ _ (TriEligible72.toMix quoteM320psitopx72)
      norm_num[Line53.total,Line53.offset] at rgM32_0_psi_top
      rcases band.layer32 rfl with w2x0|w2x0|w2x0
      ·linarith only[b.n0,b.n3,b.p8,b.p10,b.p11,b.p15,b.p16,b.dn,b.un,b.sn,b.ha,b.ixn,b.r6,band.cc,mn,band.cap,band.xx,rateG3,rateG4,ratepsi21,fee,eqdt,w2x0]
      ·linarith only[band.cc,b.n3,fee,mn,band.xx,b.un,ratepsi22,b.dn,b.n0,band.cap,rateG16,b.p11,gate.short41b,b.p10,b.p9,b.p16,eqdt,w2x0,mv.core.plain53.r0,b.p15,mfee,b.p17]
      ·linarith only[band.cc,ratepsi8,ratepsi20,rateG3,b.n0,b.dn,b.un,w2x0,rgM32_0_psi_top,b.n3,b.p11,b.p9,b.tn,b.p10,mv.core.plain53.r0,b.p16,mfee,ratepsi13,b.p15,fee,b.p17]
   ·rw[max_eq_right cut] at fee
    have guard:=(gd.1 rfl).2 cut
    cases sel with
    | aux =>
      simp only[MixFee62] at mfee
      have rateG0:=prices ⟨35266273,2633261,-30632811,7130991,8186014,-15316406,-4349901,0,216028,10562446,0,5000000000,-4226529,20,478639,0,256891⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG32range0x64⟩
      norm_num[Line53.total,Line53.offset] at rateG0
      have rateG14:=prices ⟨264685501,165684469,-365024249,83831344,106451163,-190281867,-48510876,0,446166,0,0,5000002400,-56204987,320,5703514,169236,3728944⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x2x60⟩
      norm_num[Line53.total,Line53.offset] at rateG14
      have rateG2:=prices ⟨34805262,2399847,-30426064,7331990,7881642,-15213032,-4595526,2357837,1054845,35141889,0,5000000000,-4480678,20,586583,0,237155⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceG32rangei0b0x68⟩
      norm_num[Line53.total,Line53.offset] at rateG2
      have rateG4:=prices ⟨608215414,1844367135,-1220481922,216390695,393867767,-610242461,-142633130,0,31894997,1031540051,8038600,5000000006000,-224666588,100,26374673,6218932,11168567⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71Shared32x56072⟩
      norm_num[Line53.total,Line53.offset] at rateG4
      have rateG8:=prices ⟨12274767480,8158260031,-23060216746,5091863207,6438250526,-5137679725,-3066378344,94070585,195221372,1152035274,0,960,-3459533873,2120,360315922,23459155,216432761⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y60p4⟩
      norm_num[Line53.total,Line53.offset] at rateG8
      have rateaux11:=duo ⟨1836495974,1832705402,-1721865895,610809257,811668088,-1422461345,-154159784,0,198745090,1657170724,25879235,36625397,-697391661,115735026,53242838,45320648,6569672⟩ 19289154 ⟨by decide,by decide,by decide,cost701x105q0⟩
      norm_num[Line53.total,Line53.offset] at rateaux11
      have rateaux5:=duo ⟨17666459,17809038,-16728228,5583983,8237592,-13820975,-952758,0,3672310,27642099,251455,2111051,-7575330,1864541,569401,0,70719⟩ 310753 ⟨by decide,by decide,by decide,mixG32_aux_1_63⟩
      norm_num[Line53.total,Line53.offset] at rateaux5
      have rateaux6:=duo ⟨17141283,17984189,-16893928,6359680,7598247,-13957328,-1322748,0,2002446,50,253935,1142783,-6636298,1195607,427245,315446,110229⟩ 199265 ⟨by decide,by decide,by decide,mixG32_aux_2_63⟩
      norm_num[Line53.total,Line53.offset] at rateaux6
      rcases band.layer32 rfl with w2x0|w2x0|w2x0
      ·linarith only[band.cc,w2x0,fee,mfee,band.xx,b.sn,cut,b.n0,rateG4,b.p8,gate.crossFour68,b.dn,mn,b.p15,band.cap,b.p11,b.p9,b.un,b.ixn,b.hb,eqdt,rateG2,rateaux5,rateG8]
      ·linarith only[band.cc,cut,b.ha,mfee,band.xx,b.p8,b.ixn,band.cap,b.n3,mn,rateG14,b.n0,b.dn,b.p15,b.sn,fee,b.tn,rateaux6,b.un,b.p11,b.p10,gate.short41b,w2x0]
      ·linarith only[fee,gate.crossFour68,rateG2,mfee,band.xx,b.sn,cut,b.n0,b.bn,b.p8,b.p10,b.p11,b.dn,rateaux11,b.ha,b.p15,band.cc,b.un,b.ixn,mn,rateG4,w2x0,eqdt,rateG0]
    | skip =>
      simp only[MixFee62] at mfee
      have rateG14:=prices ⟨1032950539,792508551,-954105272,245203487,549186489,-273167331,-266524267,-137093273,17001943,0,0,5000000000,-175254952,20,21889642,652568,9526523⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x1x60⟩
      norm_num[Line53.total,Line53.offset] at rateG14
      have rateG15:=prices ⟨264685501,165684469,-365024249,83831344,106451163,-190281867,-48510876,0,446166,0,0,5000002400,-56204987,320,5703514,169236,3728944⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x2x60⟩
      norm_num[Line53.total,Line53.offset] at rateG15
      have rateG2:=prices ⟨34805262,2399847,-30426064,7331990,7881642,-15213032,-4595526,2357837,1054845,35141889,0,5000000000,-4480678,20,586583,0,237155⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceG32rangei0b0x68⟩
      norm_num[Line53.total,Line53.offset] at rateG2
      have rateG3:=prices ⟨3042049818,2657061153,-2556555489,916938091,1175308079,-2092230170,-573584606,0,40516876,1326370706,0,6000,-613732856,100,55980389,0,43313034⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceCaseG32y60x44q0⟩
      norm_num[Line53.total,Line53.offset] at rateG3
      have rateG4:=prices ⟨608215414,1844367135,-1220481922,216390695,393867767,-610242461,-142633130,0,31894997,1031540051,8038600,5000000006000,-224666588,100,26374673,6218932,11168567⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71Shared32x56072⟩
      norm_num[Line53.total,Line53.offset] at rateG4
      have rateskip11:=duo ⟨18094073,17666424,-16593310,3967370,9743182,-13709952,-4263857,0,786705,50,249437,1585774,-3581316,0,0,140710,351026⟩ 0 ⟨by decide,by decide,by decide,mixG32_skip_0_63⟩
      norm_num[Line53.total,Line53.offset] at rateskip11
      have rateskip12:=duo ⟨18308514,17594906,-16525651,4077222,9577654,-13654276,-4711508,0,1687218,19277031,248425,1468482,-3551037,0,0,197867,328610⟩ 0 ⟨by decide,by decide,by decide,mixG32_skip_1_63⟩
      norm_num[Line53.total,Line53.offset] at rateskip12
      have rateskip16:=duo ⟨1731521856,1176525461,-1704341222,360745012,989038132,1349767145,-368606339,0,141251002,5000,27476527,40484075,-467620194,100,38357282,0,34910785⟩ 0 ⟨by decide,by decide,by decide,cashG32x68p11897e1fef⟩
      norm_num[Line53.total,Line53.offset] at rateskip16
      have rateskip6:=duo ⟨1897938076,1812213825,-1702480109,397649944,1008875006,-1406508949,-459617478,0,143788392,1272423880,25589192,36738154,-378631432,100,0,37028755,29727907⟩ 0 ⟨by decide,by decide,by decide,cashG32x68pf2cd2723a3⟩
      norm_num[Line53.total,Line53.offset] at rateskip6
      have rateskip7:=duo ⟨4116344785,3592618437,-3916348565,847840659,2351307656,-3199132315,-1033428264,12787133,340732664,3033298125,67491961,71315355,-884091833,100,731906,81689294,70678037⟩ 0 ⟨by decide,by decide,by decide,pay71Shared32x156167⟩
      norm_num[Line53.total,Line53.offset] at rateskip7
      rcases band.layer32 rfl with w2x0|w2x0|w2x0
      ·linarith only[band.cc,mn,band.xx,b.p11,b.un,rateG4,b.n3,band.cap,eqdt,b.dn,b.p15,b.p10,b.p9,rateskip12,w2x0,b.p8,fee,rateskip16,rateG2,b.n1,rateG14]
      ·linarith only[band.cc,rateG15,fee,band.cap,b.un,b.p15,band.xx,eqdt,b.p11,b.n0,b.p8,b.n3,b.p9,cut,b.dn,mn,gate.short41b,b.p10,rateskip11,w2x0]
      ·linarith only[band.cc,rateG3,band.xx,mn,b.n3,rateskip7,b.p8,b.un,w2x0,guard,b.dn,b.p9,b.p10,rateG4,b.p11,rateskip6,b.p15,fee,eqdt,cut,gate.crossFour68]
    | psi =>
      simp only[MixFee62] at mfee
      rw[max_eq_right cut] at mfee
      have rateG0:=prices ⟨35266273,2633261,-30632811,7130991,8186014,-15316406,-4349901,0,216028,10562446,0,5000000000,-4226529,20,478639,0,256891⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG32range0x64⟩
      norm_num[Line53.total,Line53.offset] at rateG0
      have rateG15:=prices ⟨1032950539,792508551,-954105272,245203487,549186489,-273167331,-266524267,-137093273,17001943,0,0,5000000000,-175254952,20,21889642,652568,9526523⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x1x60⟩
      norm_num[Line53.total,Line53.offset] at rateG15
      have rateG16:=prices ⟨264685501,165684469,-365024249,83831344,106451163,-190281867,-48510876,0,446166,0,0,5000002400,-56204987,320,5703514,169236,3728944⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x2x60⟩
      norm_num[Line53.total,Line53.offset] at rateG16
      have rateG2:=prices ⟨34805262,2399847,-30426064,7331990,7881642,-15213032,-4595526,2357837,1054845,35141889,0,5000000000,-4480678,20,586583,0,237155⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceG32rangei0b0x68⟩
      norm_num[Line53.total,Line53.offset] at rateG2
      have rateG4:=prices ⟨608215414,1844367135,-1220481922,216390695,393867767,-610242461,-142633130,0,31894997,1031540051,8038600,5000000006000,-224666588,100,26374673,6218932,11168567⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71Shared32x56072⟩
      norm_num[Line53.total,Line53.offset] at rateG4
      have ratepsi13:=duo ⟨1832550515,1834021253,-1723110739,448494558,975007158,-1423485716,-309317013,0,72957910,2089172861,25897860,37233455,-550462096,100,59455840,0,17938691⟩ 25199420 ⟨by decide,by decide,by decide,cost701x80q0⟩
      norm_num[Line53.total,Line53.offset] at ratepsi13
      have ratepsi21:=duo ⟨1579128823,1429694177,-1597838869,344405010,958992610,1303381620,-264698386,0,86802531,5000,29142612,41897786,-542787096,100,65801673,0,31065156⟩ 0 ⟨by decide,by decide,by decide,pay71PriceCaseG32y60x91q3⟩
      norm_num[Line53.total,Line53.offset] at ratepsi21
      have ratepsi22:=duo ⟨17773454,17773354,-16694470,4527347,9266448,-13793195,-3155729,0,143519,50,250950,1618444,-4647349,20,410616,0,166709⟩ 250758 ⟨by decide,by decide,by decide,mixG32_psi_0_63⟩
      norm_num[Line53.total,Line53.offset] at ratepsi22
      have ratepsi5:=duo ⟨1718283214,1180940685,-1708518186,407884523,945335809,1353204332,-303314041,0,91192342,5000,27539021,39592624,-527983765,100,63321523,0,20029710⟩ 15739381 ⟨by decide,by decide,by decide,cashG32x68p0e0e53e45e⟩
      norm_num[Line53.total,Line53.offset] at ratepsi5
      have ratepsi8:=duo ⟨1847026953,1829193211,-1718543233,459090392,960652764,-1419727156,-320717301,0,62477561,1706377263,25829523,37135220,-525967605,100,53778841,0,0⟩ 51809707 ⟨by decide,by decide,by decide,cost701x93q0⟩
      norm_num[Line53.total,Line53.offset] at ratepsi8
      have ratepsi9:=duo ⟨28032529409,21392090487,-29999997000,6489782725,17647609610,-24137376335,-4641297136,0,911403346,27961902516,650315724,776771406,-9891485494,100,1079450622,0,350945083⟩ 402530543 ⟨by decide,by decide,by decide,pay71PriceCaseG32y60x102q0⟩
      norm_num[Line53.total,Line53.offset] at ratepsi9
      have rgM32_0_psi_top:=duo _ _ (TriEligible72.toMix quoteM320psitopx72)
      norm_num[Line53.total,Line53.offset] at rgM32_0_psi_top
      rcases band.layer32 rfl with w2x0|w2x0|w2x0
      ·linarith only[band.cc,rateG15,fee,band.xx,b.p11,b.n3,b.p8,mfee,band.cap,b.n0,b.p15,b.p10,b.un,rateG2,b.p9,b.dn,eqdt,w2x0,mn,ratepsi5,rateG4,ratepsi21]
      ·linarith only[band.cc,b.n3,mn,mfee,band.xx,b.p8,ratepsi22,b.ixn,b.p11,b.n0,fee,b.dn,b.tn,b.sn,gate.short41b,cut,b.un,b.p15,rateG16,b.p10,b.ha,w2x0,band.cap]
      ·linarith only[band.cc,b.dn,mn,rgM32_0_psi_top,ratepsi13,b.n3,rateG0,ratepsi9,b.p15,b.p10,b.p9,b.p8,ratepsi8,b.un,fee,mfee,cut,w2x0,b.p11,eqdt]
  intro j l g jn hn jn1 ln l1 gn gd0 hbad
  constructor
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    cases sel with
    | aux =>
      simp only[MixFee62] at mfee
      have rateG14:=prices ⟨264685501,165684469,-365024249,83831344,106451163,-190281867,-48510876,0,446166,0,0,5000002400,-56204987,320,5703514,169236,3728944⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x2x60⟩
      norm_num[Line53.total,Line53.offset] at rateG14
      have rateG8:=prices ⟨12274767480,8158260031,-23060216746,5091863207,6438250526,-5137679725,-3066378344,94070585,195221372,1152035274,0,960,-3459533873,2120,360315922,23459155,216432761⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y60p4⟩
      norm_num[Line53.total,Line53.offset] at rateG8
      have rateaux11:=duo ⟨1836495974,1832705402,-1721865895,610809257,811668088,-1422461345,-154159784,0,198745090,1657170724,25879235,36625397,-697391661,115735026,53242838,45320648,6569672⟩ 19289154 ⟨by decide,by decide,by decide,cost701x105q0⟩
      norm_num[Line53.total,Line53.offset] at rateaux11
      have rateaux5:=duo ⟨17666459,17809038,-16728228,5583983,8237592,-13820975,-952758,0,3672310,27642099,251455,2111051,-7575330,1864541,569401,0,70719⟩ 310753 ⟨by decide,by decide,by decide,mixG32_aux_1_63⟩
      norm_num[Line53.total,Line53.offset] at rateaux5
      have rateaux6:=duo ⟨17141283,17984189,-16893928,6359680,7598247,-13957328,-1322748,0,2002446,50,253935,1142783,-6636298,1195607,427245,315446,110229⟩ 199265 ⟨by decide,by decide,by decide,mixG32_aux_2_63⟩
      norm_num[Line53.total,Line53.offset] at rateaux6
      rcases band.layer32 rfl with w2x0|w2x0|w2x0
      ·rcases motion32x72 band with w6x0|w6x0|⟨w6x0,w6x1,w6x2⟩|⟨w6x0,w6x1,w6x2⟩|w6x0
       ·linarith only[b.p8,fee,mfee,u0,mn,b.r3,rateaux5,fit65.variation,band.cc,w6x0,b.r0,bad0,l1,b.dn,b.p9,bad5,b.n0,fit65.high,b.p16,gd0,jn,hbad,b.p15,band.cap,b.p10,b.r6]
       ·linarith only[w6x0,w2x0]
       ·linarith only[band.cc,b.r0,fee,mfee,b.n0,w6x1,bad0,b.dn,w6x2,fit65.variation,rateaux5,u0,b.p8,b.p9,bad5,b.p16,l1,fit65.high,gd0,jn,hbad,b.p15,band.cap,b.r6,b.r3,b.p10]
       ·linarith only[b.dn,fee,mfee,u0,b.r6,b.r3,w6x2,b.p8,l1,bad0,rateaux5,fit65.variation,b.p9,bad5,b.n0,w6x0,b.p16,b.r0,fit65.high,gd0,jn,hbad,b.p15,band.cap,b.p10,band.zn]
       ·linarith only[fee,w6x0,mfee,band.xx,u0,b.dn,l1,b.r0,b.n0,jn,b.p8,w2x0,bad0,mn,bad5,b.p9,b.r6,b.p10,band.cc,b.p16,fit65.variation,gd0,gate.crossFour68,hbad,b.p15,rateaux5,rateG8,b.r3]
      ·linarith only[band.cc,mn,band.cap,mfee,band.xx,u0,bad0,b.dn,fit65.variation,rateG8,b.r3,fee,l1,b.p8,bad5,b.p10,b.p9,gate.crossFour68,b.r0,b.p16,b.n0,jn,gd0,w2x0,hbad,b.p15,rateaux6,b.r6]
      ·linarith only[band.cc,w2x0,fee,gd0,band.xx,u0,b.dn,l1,b.r0,jn,b.p8,bad5,bad0,mn,fit65.variation,b.p9,b.r3,b.r4,b.r6,b.p16,gate.crossFour68,rateaux6,rateG8,hbad,b.p15,mfee,rateaux11,rateG14]
    | skip =>
      simp only[MixFee62] at mfee
      have rateG8:=prices ⟨12274767480,8158260031,-23060216746,5091863207,6438250526,-5137679725,-3066378344,94070585,195221372,1152035274,0,960,-3459533873,2120,360315922,23459155,216432761⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y60p4⟩
      norm_num[Line53.total,Line53.offset] at rateG8
      have rateskip11:=duo ⟨18094073,17666424,-16593310,3967370,9743182,-13709952,-4263857,0,786705,50,249437,1585774,-3581316,0,0,140710,351026⟩ 0 ⟨by decide,by decide,by decide,mixG32_skip_0_63⟩
      norm_num[Line53.total,Line53.offset] at rateskip11
      have rateskip16:=duo ⟨1731521856,1176525461,-1704341222,360745012,989038132,1349767145,-368606339,0,141251002,5000,27476527,40484075,-467620194,100,38357282,0,34910785⟩ 0 ⟨by decide,by decide,by decide,cashG32x68p11897e1fef⟩
      norm_num[Line53.total,Line53.offset] at rateskip16
      have rateskip7:=duo ⟨4116344785,3592618437,-3916348565,847840659,2351307656,-3199132315,-1033428264,12787133,340732664,3033298125,67491961,71315355,-884091833,100,731906,81689294,70678037⟩ 0 ⟨by decide,by decide,by decide,pay71Shared32x156167⟩
      norm_num[Line53.total,Line53.offset] at rateskip7
      rcases band.layer32 rfl with w2x0|w2x0|w2x0
      ·linarith only[gd0,b.r0,fee,u0,band.cap,b.dn,jn,band.cc,mn,b.n3,b.r6,bad3,b.p8,b.p9,b.n1,b.r3,b.p16,bad1,b.n0,rateskip16,hbad,b.p15,l1,w2x0,b.r4]
      ·linarith only[band.cc,mn,fee,band.xx,u0,fit65.variation,b.dn,rateG8,w2x0,b.r6,b.r0,jn,b.p8,b.n0,rateskip11,b.p9,gate.crossFour68,band.cap,b.r3,b.p16,gd0,bad0,hbad,b.p15,bad2,bad5,b.p10]
      ·rcases band.earlyLine32 rfl with w3x0|w3x0|w3x0
       ·linarith only[b.r0,b.un,w2x0,b.dn,fee,jn,w3x0,mn,b.tn,b.n3,b.r3,bad3,b.p8,b.p9,gate.crossFour68,band.xx,bad5,b.p16,gd0,fan72,band.cc,hbad,b.p15,l1,rateskip7,b.r6,b.p10]
       ·linarith only[rateskip11,bad2,band.xx,bad5,b.n0,u0,fit65.variation,b.dn,rateG8,w3x0,b.r6,jn,b.p8,b.r0,w2x0,b.p9,gate.crossFour68,mn,b.r3,b.p16,gd0,bad0,hbad,b.p15,band.cc,fee,b.p10]
       ·linarith only[jn,b.r0,gate.crossFour68,band.xx,b.r3,w3x0,b.dn,fee,rateskip11,mn,bad5,b.n3,b.un,b.tn,b.p8,b.p9,bad3,b.p16,gd0,fan72,band.cc,hbad,b.p15,l1,rateskip7,b.r6,b.p10]
    | psi =>
      simp only[MixFee62] at mfee
      rw[max_eq_left cut] at mfee
      have rateG10:=prices ⟨12274767480,8158260031,-23060216746,5091863207,6438250526,-5137679725,-3066378344,94070585,195221372,1152035274,0,960,-3459533873,2120,360315922,23459155,216432761⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y60p4⟩
      norm_num[Line53.total,Line53.offset] at rateG10
      have rateG15:=prices ⟨1032950539,792508551,-954105272,245203487,549186489,-273167331,-266524267,-137093273,17001943,0,0,5000000000,-175254952,20,21889642,652568,9526523⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x1x60⟩
      norm_num[Line53.total,Line53.offset] at rateG15
      have ratepsi13:=duo ⟨1832550515,1834021253,-1723110739,448494558,975007158,-1423485716,-309317013,0,72957910,2089172861,25897860,37233455,-550462096,100,59455840,0,17938691⟩ 25199420 ⟨by decide,by decide,by decide,cost701x80q0⟩
      norm_num[Line53.total,Line53.offset] at ratepsi13
      have ratepsi21:=duo ⟨1579128823,1429694177,-1597838869,344405010,958992610,1303381620,-264698386,0,86802531,5000,29142612,41897786,-542787096,100,65801673,0,31065156⟩ 0 ⟨by decide,by decide,by decide,pay71PriceCaseG32y60x91q3⟩
      norm_num[Line53.total,Line53.offset] at ratepsi21
      have ratepsi22:=duo ⟨17773454,17773354,-16694470,4527347,9266448,-13793195,-3155729,0,143519,50,250950,1618444,-4647349,20,410616,0,166709⟩ 250758 ⟨by decide,by decide,by decide,mixG32_psi_0_63⟩
      norm_num[Line53.total,Line53.offset] at ratepsi22
      have ratepsi8:=duo ⟨1847026953,1829193211,-1718543233,459090392,960652764,-1419727156,-320717301,0,62477561,1706377263,25829523,37135220,-525967605,100,53778841,0,0⟩ 51809707 ⟨by decide,by decide,by decide,cost701x93q0⟩
      norm_num[Line53.total,Line53.offset] at ratepsi8
      have ratepsi9:=duo ⟨28032529409,21392090487,-29999997000,6489782725,17647609610,-24137376335,-4641297136,0,911403346,27961902516,650315724,776771406,-9891485494,100,1079450622,0,350945083⟩ 402530543 ⟨by decide,by decide,by decide,pay71PriceCaseG32y60x102q0⟩
      norm_num[Line53.total,Line53.offset] at ratepsi9
      have rgM32_0_psi_top:=duo _ _ (TriEligible72.toMix quoteM320psitopx72)
      norm_num[Line53.total,Line53.offset] at rgM32_0_psi_top
      rcases band.layer32 rfl with w2x0|w2x0|w2x0
      ·linarith only[band.cc,fee,mfee,u0,b.r0,b.dn,bad3,ratepsi21,mn,rgM32_0_psi_top,b.r6,b.n1,b.p8,b.p9,gn,b.r3,b.p16,band.cap,b.n0,bad4,hbad,b.p15,jn,w2x0,l1,b.r4]
      ·linarith only[bad5,fit65.variation,gate.crossFour68,band.cc,band.xx,u0,ratepsi22,b.dn,band.cap,w2x0,b.r0,b.r3,l1,b.p8,b.p10,b.p9,mfee,fee,rateG10,b.p16,b.n0,bad0,gd0,jn,hbad,b.p15,mn,b.r6]
      ·rcases band.earlyLine32 rfl with w3x0|w3x0|w3x0
       ·linarith only[band.cc,ratepsi9,fee,mfee,band.xx,w3x0,b.r0,b.dn,jn,gd0,w2x0,rateG15,b.n3,mn,b.p8,b.p9,ratepsi13,b.r3,b.r6,b.p16,rateG10,b.n0,hbad,b.p15,bad5,u0,l1,b.r4]
       ·linarith only[mfee,bad5,u0,rgM32_0_psi_top,mn,b.p10,w3x0,gate.short41b,band.cc,b.r0,b.p8,b.p9,fee,w2x0,b.r6,b.p16,b.n0,jn,gd0,b.dn,hbad,b.p15,ratepsi22,l1,bad0,b.r3]
       ·linarith only[band.cc,bad3,fee,mfee,b.dn,b.r0,bad1,jn,ratepsi9,ratepsi8,b.n3,b.r6,b.p8,b.p9,rgM32_0_psi_top,b.r3,w3x0,b.p16,gn,b.n0,hbad,b.p15,bad5,u0,l1,b.r4]
   ·rw[max_eq_right cut] at fee
    cases sel with
    | aux =>
      simp only[MixFee62] at mfee
      have rateG14:=prices ⟨264685501,165684469,-365024249,83831344,106451163,-190281867,-48510876,0,446166,0,0,5000002400,-56204987,320,5703514,169236,3728944⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x2x60⟩
      norm_num[Line53.total,Line53.offset] at rateG14
      have rateG8:=prices ⟨12274767480,8158260031,-23060216746,5091863207,6438250526,-5137679725,-3066378344,94070585,195221372,1152035274,0,960,-3459533873,2120,360315922,23459155,216432761⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y60p4⟩
      norm_num[Line53.total,Line53.offset] at rateG8
      have rateaux11:=duo ⟨1836495974,1832705402,-1721865895,610809257,811668088,-1422461345,-154159784,0,198745090,1657170724,25879235,36625397,-697391661,115735026,53242838,45320648,6569672⟩ 19289154 ⟨by decide,by decide,by decide,cost701x105q0⟩
      norm_num[Line53.total,Line53.offset] at rateaux11
      have rateaux5:=duo ⟨17666459,17809038,-16728228,5583983,8237592,-13820975,-952758,0,3672310,27642099,251455,2111051,-7575330,1864541,569401,0,70719⟩ 310753 ⟨by decide,by decide,by decide,mixG32_aux_1_63⟩
      norm_num[Line53.total,Line53.offset] at rateaux5
      have rateaux6:=duo ⟨17141283,17984189,-16893928,6359680,7598247,-13957328,-1322748,0,2002446,50,253935,1142783,-6636298,1195607,427245,315446,110229⟩ 199265 ⟨by decide,by decide,by decide,mixG32_aux_2_63⟩
      norm_num[Line53.total,Line53.offset] at rateaux6
      rcases band.layer32 rfl with w2x0|w2x0|w2x0
      ·rcases band.band66 rfl with w5x0|w5x0|⟨w5x0,w5x1⟩
       ·linarith only[band.cc,hbad,fee,mfee,mn,b.dn,gd0,l1,b.p10,b.n0,b.r3,b.p8,b.p16,u0,b.p15,b.r6,band.cap,fit65.high,b.p9,fit65.variation,rateaux5,jn,bad0,bad5,b.r0,w5x0]
       ·linarith only[w5x0,w2x0]
       ·linarith only[fit65.variation,b.r4,rateaux5,fee,band.xx,rateG8,b.n0,l1,b.p8,bad5,mfee,b.r0,gd0,b.p16,w2x0,b.p15,band.cc,jn,b.p9,u0,mn,b.dn,gate.cross15,b.r6,bad0,w5x1,hbad,b.p10]
      ·linarith only[band.cc,l1,bad5,mfee,band.xx,w2x0,b.r3,gd0,b.n0,bad0,mn,b.p8,jn,gate.short63,b.p15,b.dn,u0,b.p9,rateaux6,band.cap,b.r0,b.p10,fit65.high,fee,hbad]
      ·linarith only[b.r3,gate.crossFour68,fee,mfee,band.xx,rateaux6,b.p8,b.p16,gd0,fit65.variation,b.p10,rateG14,bad5,b.dn,b.r0,rateG8,u0,b.p15,band.cc,b.p9,b.r6,rateaux11,bad0,mn,w2x0,jn,hbad,l1]
    | skip =>
      simp only[MixFee62] at mfee
      have rateG8:=prices ⟨12274767480,8158260031,-23060216746,5091863207,6438250526,-5137679725,-3066378344,94070585,195221372,1152035274,0,960,-3459533873,2120,360315922,23459155,216432761⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y60p4⟩
      norm_num[Line53.total,Line53.offset] at rateG8
      have rateG9:=prices ⟨5643263,5643263,-5622896,1441668,3363116,-3371433,-1101595,0,339421,8176175,100000,575000,-1851189,0,216450,13712,104917⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y62p6⟩
      norm_num[Line53.total,Line53.offset] at rateG9
      have rateskip11:=duo ⟨18094073,17666424,-16593310,3967370,9743182,-13709952,-4263857,0,786705,50,249437,1585774,-3581316,0,0,140710,351026⟩ 0 ⟨by decide,by decide,by decide,mixG32_skip_0_63⟩
      norm_num[Line53.total,Line53.offset] at rateskip11
      have rateskip12:=duo ⟨18308514,17594906,-16525651,4077222,9577654,-13654276,-4711508,0,1687218,19277031,248425,1468482,-3551037,0,0,197867,328610⟩ 0 ⟨by decide,by decide,by decide,mixG32_skip_1_63⟩
      norm_num[Line53.total,Line53.offset] at rateskip12
      have rateskip16:=duo ⟨1731521856,1176525461,-1704341222,360745012,989038132,1349767145,-368606339,0,141251002,5000,27476527,40484075,-467620194,100,38357282,0,34910785⟩ 0 ⟨by decide,by decide,by decide,cashG32x68p11897e1fef⟩
      norm_num[Line53.total,Line53.offset] at rateskip16
      have rateskip7:=duo ⟨4116344785,3592618437,-3916348565,847840659,2351307656,-3199132315,-1033428264,12787133,340732664,3033298125,67491961,71315355,-884091833,100,731906,81689294,70678037⟩ 0 ⟨by decide,by decide,by decide,pay71Shared32x156167⟩
      norm_num[Line53.total,Line53.offset] at rateskip7
      rcases band.layer32 rfl with w2x0|w2x0|w2x0
      ·rcases motion32x72 band with w6x0|w6x0|⟨w6x0,w6x1,w6x2⟩|⟨w6x0,w6x1,w6x2⟩|w6x0
       ·linarith only[band.cc,b.dn,fee,b.n0,bad5,rateskip16,b.r0,mn,b.p8,gate.short41b,bad1,b.r3,gd0,rateskip12,b.n3,b.p15,band.cap,l1,b.p9,b.n1,band.xx,jn,b.p10,hbad,w6x0]
       ·linarith only[w2x0,w6x0]
       ·linarith only[band.cc,b.dn,fee,band.xx,b.p8,bad5,rateskip16,b.r0,b.n0,gd0,gate.short41b,rateskip12,b.n3,b.p15,w6x1,l1,b.p9,bad1,b.r3,b.n1,jn,w6x0,b.p10,hbad,w6x2]
       ·linarith only[w6x2,b.dn,fee,band.xx,bad5,rateskip16,b.r0,b.p8,gate.short41b,b.n0,b.r3,bad1,rateskip12,b.n3,b.p15,band.cap,l1,b.p9,gd0,b.n1,jn,w6x1,b.p10,hbad,w6x0]
       ·linarith only[band.cc,b.dn,fee,band.xx,b.p8,jn,gate.crossFour68,b.r0,fit65.high,b.n1,u0,b.n0,l1,gd0,b.p15,rateG8,w2x0,b.p9,rateskip12,mn,bad5,b.p10,rateG9,b.r3,hbad,w6x0]
      ·linarith only[band.cc,b.n0,rateG8,band.xx,gate.crossFour68,mn,band.cap,bad2,b.p8,b.r3,u0,b.p16,gd0,jn,b.r6,fit65.variation,b.p15,b.dn,bad5,b.p9,bad0,b.r0,b.p10,w2x0,fee,hbad,rateskip11]
      ·rcases band.earlyLine32 rfl with w3x0|w3x0|w3x0
       ·linarith only[band.cc,b.dn,band.xx,b.n3,fee,mn,b.tn,b.r3,b.p15,jn,b.r0,b.un,gd0,b.p8,w3x0,rateskip7,bad3,gate.crossFour68,hbad,bad5,fan72,b.p9,b.p10,l1,cut,w2x0]
       ·linarith only[band.cc,b.r3,rateG8,bad5,gate.crossFour68,mn,bad2,band.xx,jn,b.p8,fee,gd0,b.p16,bad0,b.r6,fit65.variation,b.p15,b.dn,b.n0,b.p9,u0,b.r0,b.p10,w3x0,rateskip11,hbad,w2x0]
       ·linarith only[band.cc,b.dn,b.tn,gd0,bad5,band.xx,mn,gate.crossFour68,fan72,jn,b.r6,b.p10,b.r0,fee,b.p15,bad3,b.r3,b.p9,b.p16,rateskip11,b.un,b.n3,b.p8,rateskip7,l1,hbad,w3x0]
    | psi =>
      simp only[MixFee62] at mfee
      rw[max_eq_right cut] at mfee
      have rateG10:=prices ⟨12274767480,8158260031,-23060216746,5091863207,6438250526,-5137679725,-3066378344,94070585,195221372,1152035274,0,960,-3459533873,2120,360315922,23459155,216432761⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y60p4⟩
      norm_num[Line53.total,Line53.offset] at rateG10
      have rateG15:=prices ⟨1032950539,792508551,-954105272,245203487,549186489,-273167331,-266524267,-137093273,17001943,0,0,5000000000,-175254952,20,21889642,652568,9526523⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x1x60⟩
      norm_num[Line53.total,Line53.offset] at rateG15
      have ratepsi13:=duo ⟨1832550515,1834021253,-1723110739,448494558,975007158,-1423485716,-309317013,0,72957910,2089172861,25897860,37233455,-550462096,100,59455840,0,17938691⟩ 25199420 ⟨by decide,by decide,by decide,cost701x80q0⟩
      norm_num[Line53.total,Line53.offset] at ratepsi13
      have ratepsi17:=duo ⟨17547086,17848850,-16765892,4423612,9428956,-11835856,-3257110,0,945316,25687974,252019,1449180,-5217718,0,619825,0,238578⟩ 98545 ⟨by decide,by decide,by decide,cLocalG32At32x65_0⟩
      norm_num[Line53.total,Line53.offset] at ratepsi17
      have ratepsi21:=duo ⟨1579128823,1429694177,-1597838869,344405010,958992610,1303381620,-264698386,0,86802531,5000,29142612,41897786,-542787096,100,65801673,0,31065156⟩ 0 ⟨by decide,by decide,by decide,pay71PriceCaseG32y60x91q3⟩
      norm_num[Line53.total,Line53.offset] at ratepsi21
      have ratepsi22:=duo ⟨17773454,17773354,-16694470,4527347,9266448,-13793195,-3155729,0,143519,50,250950,1618444,-4647349,20,410616,0,166709⟩ 250758 ⟨by decide,by decide,by decide,mixG32_psi_0_63⟩
      norm_num[Line53.total,Line53.offset] at ratepsi22
      have ratepsi5:=duo ⟨1718283214,1180940685,-1708518186,407884523,945335809,1353204332,-303314041,0,91192342,5000,27539021,39592624,-527983765,100,63321523,0,20029710⟩ 15739381 ⟨by decide,by decide,by decide,cashG32x68p0e0e53e45e⟩
      norm_num[Line53.total,Line53.offset] at ratepsi5
      have ratepsi7:=duo ⟨1612758065,1132327567,-1587228403,374834672,919831687,1294650360,-285366441,0,89087572,5000,28983862,41669583,-512144064,100,60867585,0,17707771⟩ 18218297 ⟨by decide,by decide,by decide,cost701x89q3⟩
      norm_num[Line53.total,Line53.offset] at ratepsi7
      have ratepsi8:=duo ⟨1847026953,1829193211,-1718543233,459090392,960652764,-1419727156,-320717301,0,62477561,1706377263,25829523,37135220,-525967605,100,53778841,0,0⟩ 51809707 ⟨by decide,by decide,by decide,cost701x93q0⟩
      norm_num[Line53.total,Line53.offset] at ratepsi8
      have ratepsi9:=duo ⟨28032529409,21392090487,-29999997000,6489782725,17647609610,-24137376335,-4641297136,0,911403346,27961902516,650315724,776771406,-9891485494,100,1079450622,0,350945083⟩ 402530543 ⟨by decide,by decide,by decide,pay71PriceCaseG32y60x102q0⟩
      norm_num[Line53.total,Line53.offset] at ratepsi9
      have rgM32_0_psi_top:=duo _ _ (TriEligible72.toMix quoteM320psitopx72)
      norm_num[Line53.total,Line53.offset] at rgM32_0_psi_top
      rcases band.layer32 rfl with w2x0|w2x0|w2x0
      ·rcases motion32x72 band with w6x0|w6x0|⟨w6x0,w6x1,w6x2⟩|⟨w6x0,w6x1,w6x2⟩|w6x0
       ·linarith only[band.cc,bad3,fee,mfee,b.r0,bad1,gd0,ratepsi21,mn,b.n1,b.r3,b.n0,ratepsi5,b.p8,b.p15,u0,l1,b.p9,b.dn,ratepsi7,band.cap,jn,w6x0,hbad,b.p10]
       ·linarith only[w2x0,w6x0]
       ·linarith only[band.cc,l1,fee,mfee,b.n0,bad1,gd0,b.dn,ratepsi5,b.r3,u0,ratepsi7,ratepsi17,b.p15,w6x0,b.p9,b.p8,b.r0,w6x1,jn,bad3,ri,w6x2,hbad,b.p10]
       ·linarith only[w6x2,bad3,fee,mfee,b.r0,bad1,gd0,ratepsi21,b.r3,b.n0,w6x1,b.n1,b.p8,b.p15,u0,l1,b.p9,b.dn,ratepsi7,band.cap,jn,ratepsi5,w6x0,hbad,b.p10]
       ·linarith only[band.cc,bad0,mfee,gd0,u0,jn,w2x0,ratepsi17,l1,b.n0,mn,ratepsi8,gate.short41b,b.p15,b.p9,b.p8,b.dn,b.r0,rgM32_0_psi_top,bad5,b.p10,fee,w6x0,hbad,b.r3]
      ·linarith only[band.cc,fit65.variation,fee,jn,band.xx,b.r3,mfee,ratepsi22,b.r6,band.cap,mn,b.p16,u0,b.p8,l1,gd0,b.p15,b.n0,bad5,gate.crossFour68,b.p9,b.dn,rateG10,b.r0,w2x0,b.p10,bad0,hbad]
      ·rcases band.earlyLine32 rfl with w3x0|w3x0|w3x0
       ·linarith only[band.cc,ratepsi9,fee,b.dn,band.xx,ratepsi13,rateG15,ratepsi8,u0,b.n0,rateG10,bad5,gd0,mfee,b.p15,mn,w3x0,b.p9,b.p8,b.r0,jn,b.r3,b.p10,b.n3,w2x0,hbad,l1]
       ·linarith only[band.cc,mn,fee,mfee,l1,b.n0,jn,gate.short41b,ratepsi22,b.p16,u0,b.r3,b.r6,b.p8,b.p15,gd0,b.p9,b.dn,bad5,b.r0,w3x0,b.p10,w2x0,rgM32_0_psi_top,hbad,bad0]
       ·linarith only[band.cc,ratepsi9,fee,mfee,b.r3,l1,hbad,ratepsi8,b.n3,b.p16,u0,gd0,b.r6,b.p15,mn,b.p9,b.p8,b.dn,b.r0,b.n0,ratepsi13,b.p10,bad3,w3x0,bad1,jn]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have rateG6:=prices ⟨12274767480,8158260031,-23060216746,5091863207,6438250526,-5137679725,-3066378344,94070585,195221372,1152035274,0,960,-3459533873,2120,360315922,23459155,216432761⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y60p4⟩
    norm_num[Line53.total,Line53.offset] at rateG6
    have rateG8:=prices ⟨5826126,5826126,-6570735,1880284,3574810,-5455094,-1346598,0,316768,7683664,100000,574967,-1921018,0,184546,56919,112453⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y62p7⟩
    norm_num[Line53.total,Line53.offset] at rateG8
    have rateG9:=prices ⟨245977845,109817879,-415363707,93948152,113733752,-70781547,-55979498,0,2561144,0,0,5000000000,-61012905,20,6278476,0,3988781⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x0x60⟩
    norm_num[Line53.total,Line53.offset] at rateG9
    linarith only[band.cc,b.p11,band.xx,b.un,gate.crossFour68,b.hb,fit65.low,b.dn,fit65.range,rateG8,jn,mn,fee,b.p16,rateG6,b.sn,rateG9,b.n0,b.r4,b.bn,mv.core.plain53.r0,b.p15,band.cap,b.r6,b.p9]
   ·rw[max_eq_right cut] at fee
    have rateG6:=prices ⟨12274767480,8158260031,-23060216746,5091863207,6438250526,-5137679725,-3066378344,94070585,195221372,1152035274,0,960,-3459533873,2120,360315922,23459155,216432761⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y60p4⟩
    norm_num[Line53.total,Line53.offset] at rateG6
    have rateG8:=prices ⟨5826126,5826126,-6570735,1880284,3574810,-5455094,-1346598,0,316768,7683664,100000,574967,-1921018,0,184546,56919,112453⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG32y62p7⟩
    norm_num[Line53.total,Line53.offset] at rateG8
    have rateG9:=prices ⟨245977845,109817879,-415363707,93948152,113733752,-70781547,-55979498,0,2561144,0,0,5000000000,-61012905,20,6278476,0,3988781⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG32x0x60⟩
    norm_num[Line53.total,Line53.offset] at rateG9
    linarith only[b.p9,jn,band.xx,fee,fit65.low,b.sn,fit65.range,gate.crossFour68,b.r4,rateG9,b.p8,rateG6,b.bn,b.p15,b.un,cut,b.hb,b.dn,b.n0,band.cap,rateG8,mn,band.cc,b.p11]

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

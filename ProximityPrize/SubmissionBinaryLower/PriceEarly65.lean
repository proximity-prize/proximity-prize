import ProximityPrize.SubmissionBinaryLower.TriCases72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Fits72
import ProximityPrize.SubmissionBinaryLower.PriceEarly65Part0N71
import ProximityPrize.SubmissionBinaryLower.PriceJointAt16x70
import ProximityPrize.SubmissionBinaryLower.Ledger65_s4_3_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s6_5_01
import ProximityPrize.SubmissionBinaryLower.ScoreEarly60
import ProximityPrize.SubmissionBinaryLower.Price60

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace
set_option maxRecDepth 7600
/- The same height-sixteen row pays the first work alternative for either
   sign of the fee correction. Both extra jet coefficients are zero, so
   TriEligible72.toMix supplies it to the early witness. -/
set_option maxHeartbeats 85000000 in
theorem payEarlyWide72 : TriEligible72 .e .psi 16 ⟨1000001000,1000001000,-1093038601,249907910,568309416,-818217045,-206696901,0,59181122,636434451,17528958,90891537,-292216965,10,34536664,0,17118957⟩ 0 0:=by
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
  have hpos:(0:ℤ)<16:=by omega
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
  have large:8*k-4*w-34-31*i≤0∨5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u):=by clear * - f2;omega
  have fZ:T≤0∨2≤T:=by clear * - pl;omega
  have zpay:1≤T∨8*k-4*w-34-31*i+a+e≤ -1∨5*(8*k-4*w+a+e)-40*r+10*a-2≤3*(p+34+31*i):=by clear * - pl z0;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-1093038601)*v+(249907910)*k+(568309416)*(r-u)+(-818217045)*e+(-206696901)*(w-u)+(59181122)*c+(17528958)*p+(90891537)*T+(10)*z+(34536664)*L+(17118957)*yT):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,nb,so,ii,hs,cz,gap,pn,bad,zp,ezr,erz,zeroC]
   ·linarith only[un,ut,ii,cz,gap,pn,ue,bad,zp,ezr,erz,zeroC]
  ·rcases gap with gap|gap
   ·rcases fixed with fixed|fixed
    ·rcases fZ with fZ|fZ
     ·rcases zpay with zpay|zpay|zpay
      ·linarith only[fZ,zpay]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,lim,cz,gap,pn,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
        ·linarith only[fZ,zero67plus]
        ·linarith only[ut,hiv,en,lim,cz,uv,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,nv,hiv,en,lim,cz,lf,bad,fZ,zero67plus,zp,ezr,erz,zeroC]
        ·linarith only[ut,nv,rn,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
        ·linarith only[ut,nv,hiv,en,cz,lf,bad,fZ,zero67plus,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67plus,zp,ezr,erz,zeroC]
        ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67plus,zp,ezr,erz,zeroC]
       ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
        ·linarith only[fZ,zero67plus]
        ·linarith only[un,ut,en,lim,cz,lf,bad,zpay,zero67plus,zero67,zp,ez,ezr,zeroC]
        ·linarith only[ut,nv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,hiv,en,lim,cz,hz,lf,bad,fZ,zero67plus,zp,ezr,erz,zeroC]
        ·linarith only[ut,nv,rn,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
        ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67plus,zp,ezr,erz,zeroC]
        ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67plus,zp,ezr,erz,zeroC]
       ·rcases za with za|za|za
        ·linarith only[fZ,za]
        ·linarith only[un,ut,hiv,en,lim,cz,lf,bad,za,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,nv,hiv,en,cz,lf,bad,fZ,za,zero67,zp,ezr,erz,zeroC]
       ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
        ·linarith only[fZ,zero67plus]
        ·linarith only[un,ut,en,lim,cz,lf,bad,zpay,zero67plus,zero67,zp,ez,ezr,zeroC]
        ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,nv,hiv,en,lim,cz,lf,bad,fZ,zero67plus,zp,ezr,erz,zeroC]
        ·linarith only[ut,nv,rn,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
        ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67plus,zp,ezr,erz,zeroC]
        ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67plus,zp,ezr,erz,zeroC]
       ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
        ·linarith only[fZ,zero67plus]
        ·linarith only[un,ut,en,lim,cz,lf,bad,zero67plus,zero67,zp,ez,ezr,erz,zeroC]
        ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,nv,hiv,en,lim,cz,lf,bad,fZ,zero67plus,zp,ezr,erz,zeroC]
        ·linarith only[ut,nv,rn,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
        ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67plus,zp,ezr,erz,zeroC]
        ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fZ,za]
       ·linarith only[un,ut,lim,cz,gap,lf,bad,zpay,za,zp,ez,ezr,erz,zeroC]
       ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
        ·linarith only[fZ,zero67plus]
        ·linarith only[un,ut,lim,cz,gap,lf,bad,zpay,zero67plus,zp,ez,ezr,erz,zeroC]
        ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
         ·linarith only[fixed,zero67]
         ·linarith only[un,ut,lim,cz,gap,lf,bad,zpay,zero67,zp,ez,ezr,erz,zeroC]
         ·linarith only[ut,nv,rn,en,cz,lf,bad,za,zero67plus,zero67,zp,ezr,erz,zeroC]
         ·linarith only[ut,nv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
         ·linarith only[ut,nv,hiv,en,cz,lf,bad,fZ,za,zero67,zp,ezr,erz,zeroC]
         ·linarith only[ut,nv,rn,en,cz,lf,bad,za,zero67plus,zero67,zp,ezr,erz,zeroC]
         ·linarith only[ut,nv,rn,en,cz,lf,bad,za,zero67plus,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,nv,hiv,en,lim,cz,lf,bad,fZ,zero67plus,zp,ezr,erz,zeroC]
        ·linarith only[ut,nv,rn,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
        ·linarith only[ut,nv,hiv,en,cz,lf,bad,fZ,za,zero67plus,zp,ezr,erz,zeroC]
        ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67plus,zp,ezr,erz,zeroC]
        ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67plus,zp,ezr,erz,zeroC]
     ·linarith only[fixed,fZ]
    ·linarith only[ii,nv,rn,en,cz,tight,pn,fixed,lf,bad,zp,ezr,erz,zeroC]
   ·rcases hv with hv|hv
    ·rcases fZ with fZ|fZ
     ·rcases source with source|source
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fZ,zero67]
       ·rcases zpay with zpay|zpay|zpay
        ·linarith only[fZ,zpay]
        ·linarith only[ut,cz,hv,tight,source,gap,pn,lf,bad,fZ,zpay,zp,ez,zeroC]
        ·linarith only[un,ut,ii,lim,cz,hv,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,ii,lim,cz,hv,gap,lf,bad,fZ,zero67,zp,ezr,erz,zeroC]
       ·linarith only[un,ut,ii,nv,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,an,cz,hv,tight,gap,au,lf,bad,zero67,zp,ez,erz,zeroC]
       ·linarith only[un,ut,ii,lim,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[un,ut,ii,lim,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·rcases large with large|large
       ·linarith only[un,ut,an,cz,hv,source,gap,floor,lf,bad,large,zp,ezr,zeroC]
       ·linarith only[ut,ii,cz,hv,source,gap,lf,bad,large,fZ,zp,ezr,zeroC]
     ·rcases fixed with fixed|fixed
      ·linarith only[fixed,fZ]
      ·linarith only[un,ii,nv,an,cz,gap,floor,fixed,lf,bad,zp,ezr,erz,zeroC]
    ·rcases large with large|large
     ·rcases source with source|source
      ·linarith only[hv,tight,source,gap,large,zeroC]
      ·rcases vc with vc|vc
       ·linarith only[ut,cz,hv,source,gap,vc,au,floor,lf,bad,large,zp,ezr,zeroC]
       ·linarith only[ut,en,cz,vc,au,floor,lf,bad,large,zp,ez,ezr,zeroC]
     ·rcases fZ with fZ|fZ
      ·rcases vc with vc|vc
       ·rcases source with source|source
        ·rcases za with za|za|za
         ·linarith only[fZ,za]
         ·linarith only[un,ii,nv,cz,hv,lf,bad,large,fZ,za,zp,ezr,zeroC]
         ·rcases zpay with zpay|zpay|zpay
          ·linarith only[fZ,zpay]
          ·linarith only[ut,cz,hv,source,gap,vc,pn,lf,bad,fZ,zpay,za,zp,zeroC]
          ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
           ·linarith only[fZ,zero67]
           ·linarith only[un,ut,ii,nv,cz,hv,lf,bad,zpay,zero67,zp,ezr,zeroC]
           ·linarith only[un,ut,ii,cz,hv,gap,vc,lf,bad,zero67,zp,ezr,erz,zeroC]
           ·linarith only[un,ut,ii,nv,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
           ·linarith only[ut,ii,cz,gap,vc,lf,bad,fZ,za,zero67,zp,ezr,erz,zeroC]
           ·linarith only[un,ut,ii,cz,hv,gap,vc,lf,bad,zero67,zp,ezr,erz,zeroC]
           ·linarith only[un,ut,ii,cz,hv,gap,vc,lf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,ii,cz,hv,source,gap,vc,lf,bad,large,fZ,zp,zeroC]
       ·linarith only[cz,vc,lf,bad,large,fZ,zp,ez,ezr,erz,zeroC]
      ·rcases fixed with fixed|fixed
       ·linarith only[fixed,fZ]
       ·linarith only[un,ii,nv,cz,hv,gap,floor,fixed,lf,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases fZ with fZ|fZ
    ·rcases za with za|za|za
     ·linarith only[fZ,za]
     ·linarith only[un,ut,ii,lim,cz,floor,lf,bad,rb,za,zp,ez,ezr,zeroC]
     ·rcases zpay with zpay|zpay|zpay
      ·linarith only[fZ,zpay]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,lim,cz,pn,lf,bad,rb,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,nv,en,lim,cz,pn,ul,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,nv,rn,lim,cz,lf,bad,zero67,zp,ez,ezr,erz,zeroC]
       ·linarith only[ut,nv,hiv,en,cz,pn,lf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,rn,en,cz,lf,bad,zpay,za,zp,ez,ezr,erz,zeroC]
    ·linarith only[fixed,fZ]
   ·linarith only[nv,rn,en,cz,tight,pn,floor,fixed,lf,bad,zp,ezr,erz,zeroC]
  ·linarith only[ut,nv,cz,hz,tight,floor,lf,bad,rb,zp,ez,ezr,erz,zeroC]
  ·linarith only[ut,nb,so,ii,nv,cz,pn,uk,lf,bad,zp,ez,kwz,zeroC]
  ·linarith only[ut,nb,so,ii,nv,cz,pn,uk,lf,bad,zp,ez,kwz,zeroC]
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
  have hpos:(0:ℤ)<16:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have f0x:2*16≤g∨4*(k-r+w)≤16-1∨16+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-1093038601)*v+(249907910)*k+(568309416)*(r-u)+(-818217045)*e+(-206696901)*(w-u)+(59181122)*c+(636434451)*e+(17528958)*p+(90891537)*T+(-292216965)*g+(10)*z+(34536664)*L+(17118957)*yT):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fy with fy|fy|fy|fy|fy
   ·linarith only[ut,nb,so,ii,hiv,ki,eu,cz,pn,uv,lf,bad,gh,ff,zp,fy]
   ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy]
   ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy]
   ·linarith only[ut,nb,so,hiv,eu,cz,we,pn,au,uv,floor,lf,bad,gh,ff,zp,fy]
   ·linarith only[ut,ii,hiv,eu,cz,we,au,uv,floor,lf,bad,gh,ff,zp,fy]
  ·rcases fy with fy|fy|fy|fy|fy
   ·linarith only[un,ut,nb,so,ii,an,eu,cz,pn,au,lf,bad,gh,ff,zp,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[un,ut,nb,so,ii,an,eu,cz,pn,au,lf,bad,gh,ff,fx,zp,fy]
    ·linarith only[fx,fy]
    ·linarith only[fx,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[fx,fy]
    ·linarith only[un,ut,nb,so,ii,an,eu,cz,pn,au,bad,gh,ff,fx,zp,fy]
    ·linarith only[un,ut,ii,hiv,eu,cz,we,pn,au,lf,bad,gh,ff,fx,zp,fy]
   ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,bad,cm,ff,zp,fy]
   ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,bad,cm,ff,zp,fy]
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
  have hpos:(0:ℤ)<16:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have nv2:v≤0∨2≤r:=by clear * - nr nv hiv ii;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-1093038601)*v+(249907910)*k+(568309416)*(r-u)+(-818217045)*e+(-206696901)*(w-u)+(59181122)*c+(636434451)*e+(17528958)*p+(90891537)*T+(-292216965)*g+(10)*z+(34536664)*L+(17118957)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,ii,an,eu,cz,pn,au,floor,bad,nw,nl,zp,nm,ml,my,mz]
   ·linarith only[un,ut,nb,so,ii,an,eu,cz,pn,au,bad,gh,nw,zp,nm,ml,mz]
   ·linarith only[ut,nb,so,ii,an,eu,cz,pn,au,floor,bad,gh,nw,zp,nm,mz]
   ·linarith only[ut,nb,so,ii,an,eu,cz,pn,au,floor,bad,gh,nw,zp,nm,ml,mz]
   ·linarith only[un,ut,nb,so,hiv,rn,cz,pn,au,ue,bad,rb,cm,nw,zp,nm,ml,mz]
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,hiv,eu,pn,au,uv,floor,bad,cm,nw,zp,nm,ml,mg,my,mz]
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,hiv,rn,pn,uv,ue,bad,rb,cm,nw,zp,mg,my,mz]
   ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mz]
   ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nw,zp,nm,mz]
   ·rcases mg with mg|mg
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,nw,zp,nm,ml,mg,mz]
    ·linarith only[gh,mg,mz]
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[ut,nb,so,hiv,eu,pn,au,uv,floor,bad,cm,nw,zp,nm,mg,my,mz]
     ·linarith only[ut,nb,so,hiv,eu,pn,au,uv,floor,bad,cm,nw,zp,nm,ml,mg,my,mz]
    ·rcases hv with hv|hv
     ·rcases my with my|my
      ·linarith only[un,ut,nb,so,ii,rn,hv,pn,ue,bad,cm,nw,zp,mg,my,mz]
      ·linarith only[un,ut,nb,so,ii,rn,cz,hv,pn,ue,bad,nw,zp,nm,mg,my,mz]
     ·rcases nv2 with nv2|nv2
      ·rcases my with my|my
       ·linarith only[un,ut,ii,hv,pn,ue,bad,cm,nk,nv2,zp,mg,my,mz]
       ·linarith only[un,ut,ii,cz,hv,pn,ue,bad,nk,nv2,zp,mg,my,mz]
      ·rcases my with my|my
       ·linarith only[ut,nb,so,ii,hiv,eu,pn,uv,bad,cm,nw,nv2,zp,mg,my,mz]
       ·linarith only[ut,nb,so,ii,hiv,eu,cz,pn,uv,bad,nw,nv2,zp,mg,my,mz]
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
  have hpos:(0:ℤ)<16:=by omega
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
  have stepD:k-r+w=4*((k-r+w)/4):=by clear * - div;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have gdiv:g=16*(g/16):=by clear * - hg;omega
  have cdiv:c=32*(c/32)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  have dbl:g≤16∨3*16≤g∨4*(k-r+w)≤9*16∨4*(k-r+w)=10*16∧0≤L∨11*16≤4*(k-r+w):=by clear * - hb2 hg bucket;omega
  have trp:g≤2*16∨4*16≤g∨4*(k-r+w)≤15*16∨4*(k-r+w)=16*16∧0≤L∧ -16≤xT∨17*16≤4*(k-r+w):=by clear * - hb3 hg bucket;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-1093038601)*v+(249907910)*k+(568309416)*(r-u)+(-818217045)*e+(-206696901)*(w-u)+(59181122)*c+(636434451)*e+(17528958)*p+(90891537)*T+(-292216965)*g+(10)*z+(34536664)*L+(17118957)*yT):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases lt_or_ge ((c/32)) (1) with csplit4|csplit4
   ·linarith only[cm,cdiv,ma,csplit4]
   ·rcases lt_or_ge (((k-r+w)/4)) (22) with csplit0|csplit0
    ·rcases dbl with dbl|dbl|dbl|dbl|dbl
     ·linarith only[dbl,ma]
     ·rcases trp with trp|trp|trp|trp|trp
      ·linarith only[dbl,trp]
      ·linarith only[un,ut,nb,so,ii,an,eu,stepD,we,pn,au,lf,bad,cm,trp,zp,ma,csplit0]
      ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,lf,bad,cm,dbl,trp,zp,ma]
      ·rcases lt_or_ge (((r-e)/2)) (16) with csplit2|csplit2
       ·linarith only[ut,nv,an,eu,stepR,we,w2,pn,au,bad,cm,dbl,trp,zp,ma,csplit2]
       ·linarith only[ut,nb,so,ii,nv,an,stepR,we,w2,pn,au,bad,cm,trp,zp,ma,csplit2]
      ·rcases lt_or_ge ((g/16)) (4) with csplit3|csplit3
       ·linarith only[ut,ii,an,eu,we,w2,w5,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit3]
       ·linarith only[un,ut,nb,so,ii,an,eu,stepD,we,pn,au,lf,bad,gdiv,cm,zp,ma,csplit3,csplit0]
     ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,lf,bad,cm,dbl,zp,ma]
     ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,bad,cdiv,dbl,zp,ma,csplit4]
     ·rcases lt_or_ge ((g/16)) (4) with csplit3|csplit3
      ·rcases lit0 with lit0|lit0|lit0
       ·rcases fixed with fixed|fixed
        ·linarith only[fixed,lit0]
        ·rcases lt_or_ge ((g/16)) (3) with csplit5|csplit5
         ·rcases lt_or_ge (u) (1) with csplit6|csplit6
          ·rcases lt_or_ge ((T/4)) (1) with csplit9|csplit9
           ·linarith only[tu,lit0,csplit6,csplit9]
           ·linarith only[ii,an,eu,we,w2,w5,pn,au,tu,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit5,csplit9,csplit4]
          ·linarith only[ut,nb,so,ii,eu,we,w5,pn,au,fixed,lf,bad,gdiv,cdiv,zp,ma,csplit5,csplit6,csplit4]
         ·rcases hv with hv|hv
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit5]
           ·linarith only[nb,so,ii,nv,an,eu,stepD,we,pn,au,lit0,lf,bad,cm,trp,zp,ma,csplit0]
           ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit5]
           ·rcases lt_or_ge ((T/4)) (1) with csplit9|csplit9
            ·linarith only[nb,so,ii,eu,hv,we,w5,pn,au,tu,lit0,bad,cm,trp,zp,ma,csplit9]
            ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,tu,bad,cm,trp,zp,ma,csplit9]
           ·linarith only[ii,en,hv,we,w2,w5,pn,au,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit3]
          ·linarith only[un,nb,so,ii,eu,hv,we,w2,pn,au,fixed,lf,bad,gdiv,cm,zp,ma,csplit5]
       ·rcases lt_or_ge ((g/16)) (3) with csplit5|csplit5
        ·rcases fixed with fixed|fixed
         ·rcases lt_or_ge (i) (1) with csplit7|csplit7
          ·rcases lt_or_ge (e) (1) with csplit8|csplit8
           ·linarith only[ut,ii,nv,w2,w5,pn,fixed,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit5,csplit8,csplit4]
           ·rcases hv with hv|hv
            ·rcases lt_or_ge (k) (23) with csplit10|csplit10
             ·linarith only[nv,w2,w5,gdiv,dbl,csplit5,csplit7,csplit8,csplit10]
             ·linarith only[ut,ii,eu,hv,we,w2,au,fixed,lit0,lf,bad,gdiv,cdiv,zp,ma,csplit5,csplit4,csplit10]
            ·rcases lt_or_ge (v) (1) with csplit11|csplit11
             ·linarith only[ut,ii,eu,hv,we,w5,fixed,lit0,lf,bad,gdiv,cdiv,zp,ma,csplit5,csplit11,csplit4]
             ·linarith only[ut,ii,eu,hv,we,w2,pn,au,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit5,csplit11,csplit4]
          ·linarith only[ut,nv,eu,w2,w5,pn,fixed,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit5,csplit7,csplit4]
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[ut,nv,we,w2,w5,pn,fixed,fixed67,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit5,csplit4]
          ·rcases lt_or_ge ((T/4)) (1) with csplit9|csplit9
           ·rcases lt_or_ge (e) (1) with csplit8|csplit8
            ·linarith only[nv,we,w2,w5,au,tu,fixed,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit5,csplit8,csplit9,csplit4]
            ·rcases hv with hv|hv
             ·rcases lt_or_ge (i) (1) with csplit7|csplit7
              ·linarith only[hv,we,w2,w5,au,tu,fixed,lf,bad,gdiv,cm,dbl,zp,ma,csplit5,csplit8,csplit9,csplit7]
              ·rcases lt_or_ge (u) (1) with csplit6|csplit6
               ·linarith only[ut,nv,eu,w2,w5,pn,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit5,csplit7,csplit6,csplit4]
               ·linarith only[ut,hv,we,w5,au,fixed67,lf,bad,gdiv,cm,dbl,zp,ma,csplit5,csplit8,csplit7,csplit6]
             ·linarith only[ii,eu,hv,we,w2,au,tu,fixed,lf,bad,cm,dbl,zp,ma,csplit9]
           ·linarith only[ii,an,eu,we,w2,w5,pn,au,tu,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit5,csplit9,csplit4]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit5]
         ·linarith only[un,ut,nb,so,ii,an,eu,stepD,we,pn,au,lf,bad,cm,trp,zp,ma,csplit0]
         ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit5]
         ·rcases lt_or_ge (i) (1) with csplit7|csplit7
          ·rcases lt_or_ge (w) (65) with csplit13|csplit13
           ·rcases lt_or_ge (k) (33) with csplit14|csplit14
            ·rcases lt_or_ge (e) (1) with csplit8|csplit8
             ·linarith only[ut,nb,so,ii,nv,an,we,w2,pn,au,bad,cm,trp,zp,ma,csplit8]
             ·rcases lt_or_ge (((r-e)/2)) (16) with csplit2|csplit2
              ·linarith only[nv,eu,stepR,w2,trp,csplit7,csplit14,csplit2]
              ·linarith only[stepR,trp,csplit13,csplit14,csplit8,csplit2]
            ·linarith only[un,ut,nb,so,ii,eu,we,w2,pn,au,bad,cm,trp,zp,ma,csplit14]
           ·linarith only[ut,nb,so,nv,an,eu,we,pn,au,bad,cm,trp,zp,ma,csplit7,csplit13]
          ·linarith only[ut,nb,so,nv,an,eu,we,w2,pn,au,bad,cm,trp,zp,ma,csplit7]
         ·linarith only[ut,we,w2,w5,pn,au,uv,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
       ·rcases lt_or_ge (e) (1) with csplit8|csplit8
        ·rcases lt_or_ge ((g/16)) (3) with csplit5|csplit5
         ·rcases fixed with fixed|fixed
          ·linarith only[ut,ii,nv,w2,w5,pn,fixed,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit8,csplit5,csplit4]
          ·rcases lt_or_ge (u) (1) with csplit6|csplit6
           ·linarith only[ii,nv,we,w2,w5,pn,fixed,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit8,csplit5,csplit6,csplit4]
           ·linarith only[ut,nb,so,ii,we,w5,pn,au,fixed,lf,bad,gdiv,cdiv,zp,ma,csplit8,csplit5,csplit6,csplit4]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit5]
          ·linarith only[ut,nb,so,ii,nv,an,we,w2,pn,au,lf,bad,cm,trp,zp,ma,csplit8]
          ·linarith only[un,ut,nb,so,ii,an,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit8,csplit5]
          ·linarith only[ut,nb,so,ii,nv,an,we,w2,pn,au,bad,cm,trp,zp,ma,csplit8]
          ·linarith only[ut,ii,we,w2,w5,au,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit8,csplit3]
        ·rcases hv with hv|hv
         ·rcases lt_or_ge ((g/16)) (3) with csplit5|csplit5
          ·rcases lt_or_ge (((k-r+w)/4)) (12) with csplit12|csplit12
           ·rcases lt_or_ge (w) (43) with csplit16|csplit16
            ·linarith only[un,ut,ii,eu,hv,we,au,lit0,lf,bad,cdiv,dbl,zp,ma,csplit4,csplit16]
            ·linarith only[ut,ii,hv,we,w5,pn,au,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit8,csplit4,csplit5,csplit16]
           ·linarith only[ut,eu,stepD,hv,we,w2,w5,pn,au,lit0,lf,bad,gdiv,cdiv,zp,ma,csplit4,csplit5,csplit12]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit5]
           ·linarith only[un,ut,nb,so,ii,an,eu,stepD,we,pn,au,lf,bad,cm,trp,zp,ma,csplit0]
           ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit5]
           ·rcases lt_or_ge (i) (1) with csplit7|csplit7
            ·rcases lt_or_ge (k) (33) with csplit14|csplit14
             ·rcases lt_or_ge (((r-e)/2)) (16) with csplit2|csplit2
              ·linarith only[nv,eu,stepR,w2,trp,csplit7,csplit14,csplit2]
              ·linarith only[ut,nb,so,nv,an,stepR,we,pn,au,bad,cm,trp,zp,ma,csplit8,csplit14,csplit2]
             ·linarith only[un,ut,ii,eu,hv,we,w2,pn,au,bad,cm,trp,zp,ma,csplit14]
            ·linarith only[ut,nb,so,nv,an,eu,we,w2,pn,au,bad,cm,trp,zp,ma,csplit7]
           ·linarith only[ut,eu,hv,we,w2,w5,pn,au,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit3]
         ·rcases fixed with fixed|fixed
          ·rcases lt_or_ge (v) (1) with csplit11|csplit11
           ·rcases lt_or_ge (((k-r+w)/4)) (12) with csplit12|csplit12
            ·linarith only[ut,ii,eu,stepD,hv,we,pn,fixed,lf,bad,cdiv,zp,ma,csplit11,csplit12,csplit4]
            ·rcases lt_or_ge ((g/16)) (3) with csplit5|csplit5
             ·linarith only[ut,eu,stepD,hv,we,w2,w5,pn,fixed,lit0,lf,bad,gdiv,cm,zp,ma,csplit12,csplit5]
             ·linarith only[ut,ii,eu,hv,we,w5,pn,fixed,lf,bad,gdiv,cm,zp,ma,csplit11,csplit5]
           ·rcases lt_or_ge ((g/16)) (3) with csplit5|csplit5
            ·linarith only[ut,ii,eu,hv,we,w2,au,lit0,lf,bad,gdiv,cm,dbl,zp,ma,csplit11,csplit5]
            ·rcases trp with trp|trp|trp|trp|trp
             ·linarith only[gdiv,trp,csplit5]
             ·linarith only[ut,nb,so,ii,eu,hv,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
             ·linarith only[un,ut,nb,so,ii,eu,hv,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit5]
             ·linarith only[un,ut,nb,so,ii,eu,hv,we,w2,pn,au,bad,cm,trp,zp,ma]
             ·linarith only[ut,ii,eu,hv,we,w2,au,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit11,csplit3]
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[un,ii,eu,hv,we,w2,au,fixed,fixed67,lf,bad,cm,dbl,zp,ma]
           ·linarith only[un,ii,eu,hv,we,w2,au,fixed,fixed67,lf,bad,cm,dbl,zp,ma]
      ·linarith only[un,ut,nb,so,ii,an,eu,stepD,we,pn,au,lf,bad,gdiv,cm,zp,ma,csplit3,csplit0]
    ·rcases lt_or_ge ((g/16)) (5) with csplit1|csplit1
     ·linarith only[ut,ii,an,eu,stepD,we,w2,w5,pn,au,lf,bad,gdiv,cm,zp,ma,csplit0,csplit1]
     ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,bad,gdiv,cm,zp,ma,csplit1]
  ·linarith only[ut,nb,so,nv,an,eu,cz,wh,we,pn,au,bad,gh,zp,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[ut,nb,so,nv,an,eu,cz,wh,we,pn,au,bad,gh,zp,ma]
  ·rcases lt_or_ge (w) (18) with csplit17|csplit17
   ·linarith only[un,ut,ii,hiv,eu,cz,we,pn,au,lf,bad,gh,zp,ma,csplit17]
   ·rcases lt_or_ge (i) (1) with csplit7|csplit7
    ·rcases fixed with fixed|fixed
     ·linarith only[ut,nb,so,nv,eu,pn,fixed,lf,bad,cm,zp,ma,csplit17,csplit7]
     ·rcases lt_or_ge (u) (1) with csplit6|csplit6
      ·linarith only[nb,so,nv,eu,we,pn,fixed,lf,bad,cm,zp,ma,csplit17,csplit7,csplit6]
      ·linarith only[ut,nb,so,ii,nv,eu,cz,we,pn,au,lf,bad,gh,zp,ma,csplit6]
    ·rcases lt_or_ge (k) (8) with csplit18|csplit18
     ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit18]
     ·linarith only[un,ut,hiv,eu,cz,we,pn,au,lf,bad,gh,zp,ma,csplit7,csplit18]
  ·linarith only[un,ut,nb,so,ii,an,eu,cz,we,pn,au,bad,gh,zp,ma]
  ·rcases lt_or_ge (w) (21) with csplit19|csplit19
   ·linarith only[un,ut,ii,hiv,eu,cz,we,pn,au,lf,bad,gh,zp,ma,csplit19]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (u) (1) with csplit6|csplit6
     ·rcases lt_or_ge (i) (1) with csplit7|csplit7
      ·rcases lt_or_ge (k) (11) with csplit20|csplit20
       ·linarith only[nb,so,nv,csplit19,csplit7,csplit20]
       ·rcases fixed with fixed|fixed
        ·rcases lt_or_ge (((r-e)/2)) (6) with csplit21|csplit21
         ·linarith only[eu,stepR,ma,csplit19,csplit20,csplit21]
         ·linarith only[ut,ii,cz,stepR,hv,pn,fixed,lf,bad,zp,ma,csplit19,csplit20,csplit21]
        ·rcases lt_or_ge ((T/4)) (1) with csplit9|csplit9
         ·linarith only[ii,eu,hv,we,tu,fixed,lf,bad,cm,zp,ma,csplit19,csplit9,csplit6,csplit20]
         ·linarith only[ii,eu,hv,we,pn,au,tu,lf,bad,cm,zp,ma,csplit19,csplit9,csplit20]
      ·rcases lt_or_ge (w) (22) with csplit22|csplit22
       ·linarith only[un,ut,eu,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit7,csplit22]
       ·rcases lt_or_ge (k) (10) with csplit23|csplit23
        ·linarith only[nb,so,nv,hiv,csplit22,csplit23]
        ·linarith only[ut,eu,hv,pn,lf,bad,cm,zp,ma,csplit7,csplit22,csplit6,csplit23]
     ·linarith only[ut,nb,so,ii,nv,eu,cz,we,pn,au,lf,bad,gh,zp,ma,csplit6]
    ·linarith only[hv,we,ma,csplit19]
  ·rcases fixed with fixed|fixed
   ·rcases lit0 with lit0|lit0|lit0
    ·linarith only[fixed,lit0]
    ·rcases lt_or_ge (w) (22) with csplit22|csplit22
     ·rcases hv with hv|hv
      ·linarith only[un,ut,ii,eu,cz,hv,we,au,lit0,bad,gh,zp,ma,csplit22]
      ·linarith only[ut,ii,eu,cz,hv,we,w2,fixed,lit0,bad,gh,zp,ma,csplit22]
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (v) (1) with csplit11|csplit11
       ·rcases lt_or_ge (i) (1) with csplit7|csplit7
        ·rcases lt_or_ge (e) (1) with csplit8|csplit8
         ·linarith only[ut,ii,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit22,csplit11,csplit8]
         ·rcases lt_or_ge (k) (14) with csplit24|csplit24
          ·linarith only[w5,ma,csplit22,csplit7,csplit8,csplit24]
          ·linarith only[ut,ii,eu,we,fixed,lit0,bad,cm,zp,ma,csplit22,csplit11,csplit24]
        ·linarith only[ut,eu,we,pn,fixed,lit2,bad,cm,zp,ma,csplit22,csplit11,csplit7]
       ·rcases hv with hv|hv
        ·linarith only[hv,csplit11]
        ·linarith only[hiv,hv,we,w2,ma,csplit22,csplit11]
      ·rcases lt_or_ge (e) (1) with csplit8|csplit8
       ·linarith only[ii,lit2,isrc,csplit8]
       ·rcases lt_or_ge (i) (1) with csplit7|csplit7
        ·rcases hv with hv|hv
         ·rcases lt_or_ge (k) (14) with csplit24|csplit24
          ·linarith only[w5,ma,csplit7,csplit8,csplit22,csplit24]
          ·linarith only[ut,ii,eu,hv,we,fixed,lit0,bad,cm,zp,ma,csplit22,csplit24]
         ·rcases lt_or_ge (v) (1) with csplit11|csplit11
          ·rcases lt_or_ge (k) (14) with csplit24|csplit24
           ·linarith only[hv,we,w5,ma,csplit7,csplit8,csplit24]
           ·linarith only[ut,ii,eu,hv,we,fixed,lit0,bad,cm,zp,ma,csplit11,csplit24]
          ·linarith only[ut,ii,eu,hv,we,w2,au,lit0,bad,cm,zp,ma,csplit11]
        ·linarith only[hiv,eu,lit2,csplit7]
      ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,bad,cm,isrc,zp,ma]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (i) (1) with csplit7|csplit7
      ·rcases lt_or_ge (k) (14) with csplit24|csplit24
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·linarith only[nv,we,w2,w5,lit2,ma,csplit7,csplit24]
        ·linarith only[nv,w2,w5,lit2,ma,csplit7,csplit24]
        ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,bad,cm,isrc,zp,ma]
       ·linarith only[ut,ii,eu,hv,we,au,fixed,lit0,bad,cm,zp,ma,csplit24]
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (w) (22) with csplit22|csplit22
        ·linarith only[un,ut,eu,cz,hv,we,au,lit0,bad,gh,zp,ma,csplit7,csplit22]
        ·linarith only[ut,eu,hv,we,pn,fixed,lit2,bad,cm,zp,ma,csplit7,csplit22]
       ·linarith only[eu,hv,lit2,csplit7]
       ·linarith only[ut,nv,we,w2,w5,fixed,lit2,bad,cm,isrc,zp,ma,csplit7]
     ·rcases lt_or_ge (i) (1) with csplit7|csplit7
      ·rcases lt_or_ge (v) (1) with csplit11|csplit11
       ·rcases lt_or_ge (k) (14) with csplit24|csplit24
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·linarith only[hv,we,w5,lit2,ma,csplit7,csplit24]
         ·linarith only[hv,we,w2,w5,lit2,ma,csplit7,csplit24]
         ·linarith only[ut,ii,en,hv,we,w2,fixed,lit2,bad,cm,zp,ma]
        ·linarith only[ut,ii,eu,hv,we,fixed,lit0,bad,cm,zp,ma,csplit11,csplit24]
       ·linarith only[ut,ii,eu,hv,we,w2,au,lit0,bad,cm,zp,ma,csplit11]
      ·linarith only[ut,hiv,eu,cz,hv,we,pn,fixed,bad,gh,zp,ma,csplit7]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[ut,nv,hiv,cz,we,w2,w5,fixed,fixed67,bad,isrc,zp,ma]
    ·linarith only[ii,nv,en,cz,we,w2,w5,au,fixed,fixed67,bad,zp,ma]
  ·rcases fixed with fixed|fixed
   ·rcases lit0 with lit0|lit0|lit0
    ·linarith only[fixed,lit0]
    ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,lit0,lf,bad,cm,zp,ma]
    ·rcases hv with hv|hv
     ·linarith only[ut,hiv,eu,hv,we,w2,w5,fixed,lit0,lf,bad,cm,zp,ma]
     ·linarith only[ut,hiv,eu,hv,we,w2,w5,fixed,lit0,lf,bad,cm,zp,ma]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,we,w2,w5,au,fixed,fixed67,lf,bad,cm,isrc,zp,ma]
    ·linarith only[ii,nv,an,en,w2,w5,au,fixed,fixed67,lf,bad,cm,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·linarith only[nv,we,w2,w5,pn,au,floor,fixed,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,hiv,we,w2,w5,au,uv,lit0,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,ii,hiv,eu,we,w2,w5,uv,lit0,lf,bad,cm,zp,ma]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 22000000
set_option maxRecDepth 6400
/-- Pay the moving cut directly from the height-sixteen rows, using
    the range and variation bounds for the last two obligations. -/
theorem priceEarly65 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z)
 (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
 (a:Early53 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) ∧
  EarlyWitness72 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z))
 :Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.base53
 have b:=mv.core.plain53
 have dn:=mv.dn
 have tn:=mv.tn
 have un:2*dt≤2*dt+du:=by linarith only[mv.un]
 obtain ⟨⟨mn,split⟩,sel,joint,cr,xr,sr,w2,band,wide,fee,_,mfee,duo⟩:=a
 simp only[Fee53] at fee
 cases sel with
 | psi =>
  have earlyWide:=duo ⟨1000001000,1000001000,-1093038601,249907910,568309416,-818217045,-206696901,0,59181122,636434451,17528958,90891537,-292216965,10,34536664,0,17118957⟩ 0 (TriEligible72.toMix payEarlyWide72)
  norm_num[Line53.total,Line53.offset] at earlyWide
  have s4_3_01:=duo ⟨100004,100004,-93671,27958,49621,-22425,-23227,0,6157,4,1811,20493,-23379,4,2563,0,442⟩ 1525 ⟨by decide,by decide,by decide,charge65_s4_3_01⟩
  norm_num[Line53.total,Line53.offset] at s4_3_01
  have s4_big_01:=duo ⟨100004,100004,-93868,31649,45938,-77576,-20232,4,994,4,0,90425,-23071,4,3129,4,999⟩ 259 ⟨by decide,by decide,by decide,charge65_s4_big_01⟩
  norm_num[Line53.total,Line53.offset] at s4_big_01
  have s4_high_01:=duo ⟨100004,164626,-258036,58625,70402,-129016,-41375,4,11102,158043,0,143526,-35663,4,3129,499,610⟩ 2694 ⟨by decide,by decide,by decide,charge65_s4_high_01⟩
  norm_num[Line53.total,Line53.offset] at s4_high_01
  have s4_joint_01:=duo ⟨100004,112854,-105947,36667,50895,-87551,-26021,0,5902,75113,0,99984,-26088,4,3129,0,1507⟩ 2 ⟨by decide,by decide,by decide,charge65_s4_joint_01⟩
  norm_num[Line53.total,Line53.offset] at s4_joint_01
  have s4_range_01:=duo ⟨100004,100004,-205561,58072,72161,-130223,-41928,4,11357,160456,0,145336,-35877,4,3129,0,597⟩ 2999 ⟨by decide,by decide,by decide,charge65_s4_range_01⟩
  norm_num[Line53.total,Line53.offset] at s4_range_01
  simp only[MixFee62] at mfee
  rcases split with ⟨cut,h⟩|⟨cut,h⟩
  ·rw[max_eq_left cut] at fee mfee
   constructor
   ·linarith only[dn,un,mn,fee,mfee,s4_big_01,s4_joint_01,s4_range_01,h,base.n3,base.p9,base.p10,base.p15,base.p16,base.p17,base.ht,base.r0,base.r4,base.r6,gate.cross15,band.cap,band.cc,band.xx]
   ·linarith only[dn,tn,un,mn,fee,mfee,s4_big_01,s4_joint_01,s4_range_01,base.n3,base.p9,base.p10,base.p11,base.p15,base.p16,base.p17,base.ixn,base.r6,gate.short41b,gate.cross15,band.cap,band.cc,band.xx]
   ·intro db0 dt0 du0 ix0
    linarith only[dn,tn,un,fee,mfee,s4_3_01,s4_big_01,s4_high_01,s4_joint_01,s4_range_01,h,base.p9,base.p10,base.p11,base.p14,base.p15,base.p16,base.p17,base.ixn,base.r6,gate.cross15,band.cap,band.cc,band.xx]
   ·intro j l g jn jt jo ln0 ln gn gd failure
    refine ⟨?_,?_⟩
    ·rcases wide with bound71|⟨bound71,_⟩
     ·exfalso;linarith only[base.n0,base.n3,base.p8,base.p9,base.p10,base.p11,base.p14,base.p15,base.p16,base.op1,base.dn,base.tn,base.un,base.ixn,base.r6,gate.short41b,fit65.range,band.cc,band.cap,band.xx,s4_big_01,fee,mfee,bound71]
     ·left;linarith only[jn,gate.cross15,base.p16,bound71,base.ht,base.p11,base.r6,mfee,fee,h,base.p10,band.cap,band.cc,mn,base.p9,s4_joint_01,base.p8,base.n3,base.n1,base.ha,base.un,base.sn,base.dn,base.p15,ln,failure,earlyWide]
    ·linarith only[dn,un,mn,fee,mfee,s4_3_01,s4_big_01,s4_range_01,h,jt,ln,gn,failure,base.n3,base.p10,base.p15,base.p16,base.sn,base.ha,base.ixn,base.r0,base.r4,base.r6,gate.cross15,band.cap,band.cc,band.xx,fit65.range]
  ·rw[max_eq_right cut] at fee mfee
   constructor
   ·linarith only[dn,un,mn,fee,mfee,s4_big_01,s4_joint_01,s4_range_01,cut,h,base.n3,base.p10,base.p15,base.sn,base.ht,base.ha,base.ixn,base.r4,gate.cross15,band.cap,band.cc,band.xx]
   ·linarith only[dn,tn,un,mn,fee,mfee,s4_big_01,s4_joint_01,s4_range_01,cut,base.n3,base.p9,base.p10,base.p15,base.sn,base.hm,base.ixn,gate.short41b,gate.cross15,band.cap,band.cc,band.xx]
   ·intro db0 dt0 du0 ix0
    linarith only[dn,tn,un,mn,fee,mfee,s4_3_01,s4_big_01,s4_high_01,s4_joint_01,s4_range_01,cut,h,base.p9,base.p10,base.p15,base.sn,base.hm,base.ixn,gate.cross15,band.cap,band.cc,band.xx]
   ·intro j l g jn jt jo ln0 ln gn gd failure
    refine ⟨?_,?_⟩
    ·rcases wide with bound71|⟨bound71,_⟩
     ·exfalso;linarith only[band.cc,band.cap,mn,base.n3,base.dn,bound71,mfee,s4_big_01,base.un,fit65.range,base.op1,band.xx,base.n0,base.p9,fee,base.p11,base.p10,base.tn,gate.short41b,cut,base.p8,base.p15]
     ·left;linarith only[base.sn,base.n3,earlyWide,mn,fee,base.p15,base.p8,base.tn,base.p10,failure,base.n0,base.n1,bound71,h,base.op1,jn,base.ha,gd,base.dn,base.hz,band.cc,band.cap,base.un,base.p17,base.p11]
    ·linarith only[dn,un,mn,fee,mfee,s4_3_01,s4_big_01,s4_range_01,cut,h,jt,ln,gn,failure,base.n3,base.p10,base.p15,base.sn,base.ha,base.ixn,base.r4,gate.cross15,band.cap,band.cc,band.xx,fit65.range]
 | aux =>
  have hearlyPrice70at111b0:=duo ⟨50000003000,50000003000,-47214168786,20573774918,18453357118,-39027116036,-5818416474,0,4707940323,5000,0,50000006000,-16147732412,2652531269,1562500000,541274433,182509688⟩ 442088528 ⟨by decide,by decide,by decide,earlyPrice70at111b0⟩
  norm_num[Line53.total,Line53.offset] at hearlyPrice70at111b0
  have hearlyPrice70at111b2:=duo ⟨50000003000,44618834747,-42135219031,17691346996,17138305903,-14208025933,-4784609235,0,7321016567,4418836085,0,50000006000,-16104647292,3713182846,1394338492,0,138260273⟩ 618863791 ⟨by decide,by decide,by decide,earlyPrice70at111b2⟩
  norm_num[Line53.total,Line53.offset] at hearlyPrice70at111b2
  have hNew70:=duo ⟨40000003000,40000003000,-15311858380,11796949376,11414621424,-16788445200,-3020390824,4197111300,3828589635,5000,0,6000,-10798634612,1975361188,1250000000,0,95581988⟩ 329226848 ⟨by decide,by decide,by decide,cost70U16x68⟩
  norm_num[Line53.total,Line53.offset] at hNew70
  have row:=duo ⟨25004,25004,-23544,10341,9099,-5566,-3222,0,2978,0,0,22378,-8385,1582,781,247,64⟩ 263 ⟨by decide,by decide,by decide,earlyaux64⟩
  norm_num[Line53.total,Line53.offset] at row
  simp only[MixFee62] at mfee
  have new1170q0:=duo ⟨5000003000,4415238867,-4173774655,1772579655,1676839366,-3449403021,-502399959,0,657929541,2483575175,0,587221704,-1565568141,339949090,137976121,8603078,15331994⟩ 56658165 ⟨by decide,by decide,by decide,pay71ScoreEarly60x1170q0⟩
  norm_num[Line53.total,Line53.offset] at new1170q0
  rcases split with ⟨cut,h⟩|⟨cut,h⟩
  ·rw[max_eq_left cut] at fee
   rcases band.joint16 rfl with ej|⟨ej,_⟩
   ·exfalso;linarith only[base.n0,base.p8,base.p9,base.p10,base.p11,base.p14,base.p15,base.p16,base.dn,base.un,base.ht,base.ixn,base.r6,fit65.variation,gate.short41b,gate.cross15,band.cap,band.cc,band.xx,fee,mfee,hNew70,hearlyPrice70at111b0,ej]
   ·constructor
    ·linarith only[base.n0,base.n1,base.p9,base.p11,base.p15,base.p16,base.dn,base.un,base.sn,base.hb,base.hm,base.ixn,base.r6,gate.short41b,gate.short63,band.cap,band.cc,band.xx,mn,fee,mfee,ej,new1170q0]
    ·linarith only[base.n1,base.p8,base.p9,base.p10,base.p11,base.p15,base.p16,base.dn,base.tn,base.un,base.ixn,base.r6,gate.short41b,gate.short63,band.cap,band.cc,band.xx,mn,fee,mfee,ej,new1170q0]
    ·intro db0 dt0 du0 ix0
     linarith only[base.p8,base.p9,base.p10,base.p11,base.p15,base.p17,base.bn,base.dn,base.tn,base.un,fit65.range,fit65.variation,gate.short41b,band.cap,band.cc,band.xx,mn,fee,mfee,ej,new1170q0]
    ·intro j l g jn jt jo ln0 ln gn gd failure
     refine ⟨?_,?_⟩
     ·left;linarith only[base.n1,base.p8,base.p9,base.p11,base.p15,base.p17,base.bn,base.dn,base.tn,base.un,base.sn,base.ha,base.hb,gate.short41b,gate.short63,band.cc,mn,band.cap,band.xx,new1170q0,fee,mfee,ej,ln,gn,failure]
     ·linarith only[jn,base.p14,fit65.low,base.r6,h,mn,fit65.range,base.p11,base.p10,base.ha,base.dn,base.tn,base.un,base.sn,base.bn,base.p17,base.p9,base.p16,base.p15,base.n0]
  ·rw[max_eq_right cut] at fee
   rcases band.joint16 rfl with ej|⟨ej,_⟩
   ·exfalso;linarith only[base.n0,base.p8,base.p9,base.p10,base.p11,base.p15,base.dn,base.un,base.ht,fit65.variation,gate.short41b,gate.cross15,band.cap,band.cc,band.xx,mn,fee,mfee,cut,hNew70,hearlyPrice70at111b0,ej]
   ·constructor
    ·linarith only[base.n0,base.n1,base.p8,base.p10,base.p15,base.dn,base.un,base.sn,base.ha,base.ixn,base.r0,gate.short41b,gate.short63,band.cap,band.cc,band.xx,mn,fee,mfee,cut,ej,new1170q0]
    ·linarith only[base.n1,base.p8,base.p9,base.p10,base.p11,base.p15,base.dn,base.tn,base.un,gate.short41b,gate.short63,band.cap,band.cc,band.xx,mn,fee,mfee,cut,ej,new1170q0]
    ·intro db0 dt0 du0 ix0
     linarith only[base.p8,base.p9,base.p10,base.p11,base.p15,base.bn,base.dn,base.tn,base.un,fit65.range,fit65.variation,gate.short41b,band.cap,band.cc,band.xx,mn,fee,mfee,cut,ej,new1170q0]
    ·intro j l g jn jt jo ln0 ln gn gd failure
     refine ⟨?_,?_⟩
     ·left;linarith only[band.xx,mn,base.bn,band.cap,base.hm,base.sn,base.un,fee,cut,ln,gn,base.p11,failure,band.cc,base.tn,base.dn,gate.short41b,gate.short63,mfee,new1170q0,ej,base.n1,base.hb,base.ha,base.p8,base.p15]
     ·linarith only[base.bn,band.cc,gn,band.cap,mn,base.p10,mfee,base.dn,cut,base.p9,base.p8,base.p15,fit65.range,new1170q0,gate.short41b,base.un,base.n0,failure,base.tn,base.r0,fee,band.xx,base.n3,ej,ln]
 | skip =>
  have s6_3_01:=duo ⟨100004,100004,-93671,25299,52280,-77568,-25783,0,8360,55147,1811,20544,-21221,4,1532,3,1676⟩ 0 ⟨by decide,by decide,by decide,charge65_s6_3_01⟩
  norm_num[Line53.total,Line53.offset] at s6_3_01
  have s6_5_01:=duo ⟨100004,100004,-245270,52009,70635,22640,-47991,2584,16246,4,864,0,-25731,4,4,2826,1916⟩ 0 ⟨by decide,by decide,by decide,charge65_s6_5_01⟩
  norm_num[Line53.total,Line53.offset] at s6_5_01
  have s6_big_01:=duo ⟨100004,100004,-93739,31592,45761,-77343,-25809,1357,3219,4,0,87316,-17404,4,1335,1795,743⟩ 0 ⟨by decide,by decide,by decide,charge65_s6_big_01⟩
  norm_num[Line53.total,Line53.offset] at s6_big_01
  have s6_high_01:=duo ⟨100004,154080,-241506,52362,68400,20758,-47638,4,15805,4,0,131129,-24761,4,4,3128,1707⟩ 0 ⟨by decide,by decide,by decide,charge65_s6_high_01⟩
  norm_num[Line53.total,Line53.offset] at s6_high_01
  have s6_joint_01:=duo ⟨100004,115766,-108671,38015,51805,-89810,-33952,0,10087,79630,0,98733,-19538,4,880,2250,1030⟩ 0 ⟨by decide,by decide,by decide,charge65_s6_joint_01⟩
  norm_num[Line53.total,Line53.offset] at s6_joint_01
  have s6_range_01:=duo ⟨100004,100004,-194473,54170,70837,25004,-45830,4,14587,4,0,137496,-29163,3,1045,2085,2081⟩ 0 ⟨by decide,by decide,by decide,charge65_s6_range_01⟩
  norm_num[Line53.total,Line53.offset] at s6_range_01
  simp only[MixFee62] at mfee
  rcases split with ⟨cut,h⟩|⟨cut,h⟩
  ·rw[max_eq_left cut] at fee
   constructor
   ·linarith only[dn,un,mn,fee,s6_big_01,s6_joint_01,s6_range_01,h,base.n3,base.p8,base.p9,base.p10,base.p15,base.p16,base.sn,base.ht,base.ha,base.r0,b.r0,gate.cross15,band.cap,band.cc,band.xx]
   ·linarith only[dn,tn,un,mn,fee,s6_big_01,s6_joint_01,s6_range_01,base.n3,base.p8,base.p9,base.p10,base.p11,base.p15,base.p16,base.ixn,base.r6,gate.short41b,gate.cross15,band.cap,band.cc,band.xx]
   ·intro db0 dt0 du0 ix0
    linarith only[dn,tn,un,mn,fee,s6_3_01,s6_5_01,s6_big_01,h,base.n0,base.p9,base.p10,base.p11,base.p15,base.p16,base.p17,base.ixn,base.r6,gate.cross15,band.cap,band.cc,band.xx,fit65.range]
   ·intro j l g jn jt jo ln0 ln gn gd failure
    refine ⟨?_,?_⟩
    ·rcases (band.pair1671 rfl).1 with ej|⟨ej,_⟩
     ·exfalso;linarith only[base.p8,fee,mn,base.r6,base.ixn,base.tn,band.xx,base.p16,base.p10,base.p15,base.dn,fit65.range,gate.short41b,base.n3,band.cc,base.un,ej,base.p11,base.n0,s6_big_01,base.op1,band.cap,base.p9]
     ·left;linarith only[base.n1,base.n3,base.p9,base.p10,base.p11,base.p15,base.p16,base.p17,base.r4,base.r6,gate.crossFour68,band.cap,band.cc,band.xx,bound,mn,fee,s6_3_01,s6_5_01,s6_joint_01,h,jn,ln0,gd,failure,ej]
    ·linarith only[dn,un,mn,fee,s6_3_01,s6_big_01,s6_range_01,h,jt,ln,gn,failure,base.n3,base.p15,base.p16,base.p17,base.sn,base.ha,base.hb,base.r0,base.r4,base.r6,gate.cross15,band.cap,band.cc,band.xx,fit65.range]
  ·rw[max_eq_right cut] at fee
   constructor
   ·linarith only[dn,un,mn,fee,s6_big_01,s6_joint_01,s6_range_01,cut,h,base.n3,base.p9,base.p10,base.p15,base.ht,base.ixn,base.r4,gate.cross15,band.cap,band.cc,band.xx]
   ·linarith only[dn,tn,un,mn,fee,s6_big_01,s6_joint_01,s6_range_01,cut,base.n3,base.p8,base.p9,base.p10,base.p11,base.p15,gate.short41b,gate.cross15,band.cap,band.cc,band.xx]
   ·intro db0 dt0 du0 ix0
    linarith only[dn,tn,un,mn,fee,s6_3_01,s6_5_01,s6_big_01,cut,h,base.n0,base.p8,base.p9,base.p10,base.p11,base.p15,gate.cross15,band.cap,band.cc,band.xx,fit65.range]
   ·intro j l g jn jt jo ln0 ln gn gd failure
    refine ⟨?_,?_⟩
    ·rcases (band.pair1671 rfl).1 with ej|⟨ej,_⟩
     ·exfalso;linarith only[fee,base.n3,base.p15,gate.crossFour68,base.p10,base.p8,band.cc,base.n0,s6_big_01,band.xx,cut,mn,base.tn,gate.short41b,base.p11,band.cap,base.un,base.p9,ej,base.dn,base.short39]
     ·left;linarith only[base.n1,base.n3,base.p9,base.p10,base.p15,base.ixn,base.r4,gate.crossFour68,band.cap,band.cc,band.xx,bound,mn,fee,s6_3_01,s6_5_01,s6_joint_01,cut,h,jn,ln0,gd,failure,ej]
    ·linarith only[dn,un,mn,fee,s6_3_01,s6_big_01,s6_range_01,cut,h,jt,ln,gn,failure,base.n3,base.p15,base.sn,base.ha,base.hb,base.ixn,base.r4,gate.cross15,band.cap,band.cc,band.xx,fit65.range]

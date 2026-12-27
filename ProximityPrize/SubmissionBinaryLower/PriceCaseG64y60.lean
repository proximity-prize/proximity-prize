import ProximityPrize.SubmissionBinaryLower.StableGuard72
import ProximityPrize.SubmissionBinaryLower.GridWitness72
import ProximityPrize.SubmissionBinaryLower.Price71
import ProximityPrize.SubmissionBinaryLower.SourceBounds72
import ProximityPrize.SubmissionBinaryLower.Fits72
import ProximityPrize.SubmissionBinaryLower.TriCases72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.LocalPay71ScoreCaseP32x60x828p2r0
import ProximityPrize.SubmissionBinaryLower.CompactGate64a71
import ProximityPrize.SubmissionBinaryLower.CompactGate64b71
import ProximityPrize.SubmissionBinaryLower.PriceCaseG64y60Part0N71
import ProximityPrize.SubmissionBinaryLower.PriceCaseG64y60Part1N71
import ProximityPrize.SubmissionBinaryLower.PriceCaseG64y60Part3N71
import ProximityPrize.SubmissionBinaryLower.PriceLive0x92q4N70
import ProximityPrize.SubmissionBinaryLower.PriceLive0x129q3N70
import ProximityPrize.SubmissionBinaryLower.Pay69PriceProofG25663N4
import ProximityPrize.SubmissionBinaryLower.Pay69PriceCaseG64y60N0
import ProximityPrize.SubmissionBinaryLower.Pay69PriceCaseG64y60N1
import ProximityPrize.SubmissionBinaryLower.AffineLocal0x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal2x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal3x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal4x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal5x68
import ProximityPrize.SubmissionBinaryLower.LocalG64At64x65
import ProximityPrize.SubmissionBinaryLower.PointG64Aux63
import ProximityPrize.SubmissionBinaryLower.PointG64Psi63
import ProximityPrize.SubmissionBinaryLower.PointG64Skip63
import ProximityPrize.SubmissionBinaryLower.PriceSiteG64y60
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.ScoreCaseG64x60
import ProximityPrize.SubmissionBinaryLower.StationaryG64Bound64
import ProximityPrize.SubmissionBinaryLower.ScoreBands69

set_option linter.all false
set_option maxRecDepth 8200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace
set_option maxHeartbeats 85000000 in
theorem quoteM640auxmidx72 : TriEligible72 .e .aux 64 ⟨1003001000,1003001000,-2998499500,76318301,1500060120,-1576138141,-10000000,0,382097197,3012000120,100015080,140138582,-1004006719,167466182,54100882,12417157,36860733⟩ 27911027 0:=by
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
  have hpos:(0:ℤ)<64:=by omega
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
  have source:i≤0∨e=0:=by clear * - s0 hiv nv ii;omega
  have neg:0≤w∨0≤k+w:=by clear * - n0;omega
  have vc2:v≤0∨0≤w∨1≤k+w:=by clear * - v0 hiv nv ii;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have large:8*k-4*w-34-31*i≤0∨5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u):=by clear * - f2;omega
  have fZ:T≤0∨2≤T:=by clear * - pl;omega
  have zpay:1≤T∨8*k-4*w-34-31*i+a+e≤ -1∨5*(8*k-4*w+a+e)-40*r+10*a-2≤3*(p+34+31*i):=by clear * - pl z0;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  have negx:4*(k-r+w)≤ -64-1∨1-64≤4*(k-r+w)∨ -64≤xT∨64≤z:=by clear * - wu hpos;omega
  have auxz:64≤z∨4*(k-r+w)= -64∧ -4*64≤yW∨4*(k-r+w)=64∧ -4*64≤yW∨4*(k-r+w)=0∧0≤yW∨4*(k-r+w)≤ -2*64∨2*64≤4*(k-r+w):=by clear * - wu hpos;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1003001000)*(i-b)+(1003001000)*b+(-2998499500)*v+(76318301)*k+(1500060120)*(r-u)+(-1576138141)*e+(-10000000)*(w-u)+(382097197)*c+(100015080)*p+(140138582)*T+(167466182)*z+(54100882)*L+(12417157)*xT+(36860733)*yT+27911027*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases auxz with auxz|auxz|auxz|auxz|auxz|auxz
   ·linarith only[un,ut,ii,nv,hs,cz,pn,bad,ezr,erz,zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[un,ut,ii,nv,hs,cz,pn,bad,zp,ezr,erz,zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
  ·rcases auxz with auxz|auxz|auxz|auxz|auxz|auxz
   ·rcases fZ with fZ|fZ
    ·rcases large with large|large
     ·linarith only[ut,nv,hiv,cz,hz,tight,floor,lf,xf,bad,large,fZ,ez,zeroC,auxz]
     ·rcases zpay with zpay|zpay|zpay
      ·linarith only[fZ,zpay]
      ·linarith only[ut,nv,hiv,cz,hz,tight,pn,lf,xf,bad,fZ,zpay,ez,zeroC,auxz]
      ·linarith only[ut,nv,hiv,cz,hz,tight,lf,xf,bad,fZ,zpay,ez,ezr,zeroC,auxz]
    ·rcases fixed with fixed|fixed
     ·linarith only[fixed,fZ]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[nv,hiv,rn,cz,hz,tight,fixed,fixed67,lf,xf,bad,ez,ezr,zeroC,auxz]
      ·linarith only[nv,rn,en,cz,tight,pn,floor,fixed67,lf,xf,bad,ezr,erz,zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·rcases fZ with fZ|fZ
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fZ,zpay]
     ·linarith only[ut,nv,hiv,cz,hz,tight,pn,lf,xf,bad,fZ,zpay,zp,ez,zeroC,auxz]
     ·rcases za with za|za|za
      ·linarith only[fZ,za]
      ·linarith only[ut,nv,hiv,lim,cz,lf,xf,bad,fZ,zpay,za,zp,ez,ezr,zeroC,auxz]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fZ,zero67]
       ·linarith only[ut,nv,hiv,lim,cz,lf,xf,bad,fZ,zpay,zero67,zp,ez,ezr,zeroC,auxz]
       ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
        ·linarith only[fZ,zero67plus]
        ·linarith only[ut,hiv,lim,cz,uv,lf,xf,bad,fZ,zpay,zero67plus,zero67,zp,ez,zeroC,auxz]
        ·linarith only[ut,hiv,rn,en,cz,lf,xf,bad,za,zero67plus,zero67,zp,ezr,erz,zeroC,auxz]
        ·rcases lt_or_ge (w) (13) with csplit0|csplit0
         ·rcases lt_or_ge (((r-e)/2)) (6) with csplit1|csplit1
          ·linarith only[ut,nv,hiv,en,lim,cz,stepR,lf,xf,bad,fZ,zero67plus,zp,erz,zeroC,auxz,csplit1]
          ·rcases hv with hv|hv
           ·linarith only[ut,hiv,en,cz,stepR,hv,floor,lf,xf,bad,fZ,zero67plus,zp,zeroC,auxz,csplit0,csplit1]
           ·linarith only[ut,hiv,en,cz,stepR,hv,lf,xf,bad,za,zero67plus,zp,ezr,erz,zeroC,auxz,csplit1]
         ·linarith only[ut,nv,en,cz,hz,tight,floor,lf,xf,bad,fZ,zp,ez,zeroC,auxz,csplit0]
        ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ezr,zeroC,auxz]
        ·linarith only[ut,nv,hiv,en,cz,hz,tight,lf,xf,bad,fZ,za,zero67plus,zp,zeroC,auxz]
        ·linarith only[ut,nv,hiv,en,lim,cz,hz,lf,xf,bad,fZ,zero67plus,zp,ezr,zeroC,auxz]
        ·linarith only[ut,nv,hiv,en,lim,cz,hz,lf,xf,bad,fZ,zero67plus,zp,ezr,zeroC,auxz]
       ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67,zp,ezr,zeroC,auxz]
       ·linarith only[ut,nv,hiv,en,cz,hz,tight,lf,xf,bad,fZ,za,zero67,zp,zeroC,auxz]
       ·linarith only[ut,nv,hiv,en,lim,cz,lf,xf,bad,fZ,zero67,zp,ezr,erz,zeroC,auxz]
       ·linarith only[ut,nv,hiv,en,lim,cz,lf,xf,bad,fZ,zero67,zp,ezr,erz,zeroC,auxz]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[fixed67,fZ]
     ·linarith only[nv,hiv,rn,en,cz,tight,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
  ·rcases auxz with auxz|auxz|auxz|auxz|auxz|auxz
   ·rcases fixed with fixed|fixed
    ·linarith only[ut,nv,hiv,en,cz,tight,floor,fixed,lf,xf,bad,rb,erz,zeroC,auxz]
    ·linarith only[nv,hiv,rn,cz,hz,tight,floor,fixed,lf,xf,bad,ez,ezr,zeroC,auxz]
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
      ·linarith only[ut,nv,hiv,lim,cz,fixed,lf,xf,bad,zpay,za,zp,ez,ezr,zeroC]
      ·linarith only[ut,nv,hiv,en,cz,fixed,lf,xf,bad,zpay,za,zp,ezr,erz,zeroC]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
     ·linarith only[nv,rn,en,cz,tight,pn,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·rcases auxz with auxz|auxz|auxz|auxz|auxz|auxz
   ·linarith only[nv,hiv,rn,en,cz,tight,floor,lf,xf,bad,rb,ezr,erz,zeroC,auxz]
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
      ·linarith only[ut,nv,hiv,lim,cz,fixed,lf,xf,bad,zpay,za,zp,ez,ezr,zeroC]
      ·linarith only[ut,nv,hiv,en,cz,fixed,lf,xf,bad,zpay,za,zp,ezr,erz,zeroC]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
     ·linarith only[nv,rn,en,cz,tight,pn,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·rcases auxz with auxz|auxz|auxz|auxz|auxz|auxz
   ·linarith only[ut,ii,cz,pn,au,uv,floor,lf,xf,bad,ez,kz,kwz,zeroC,auxz]
   ·rcases negx with negx|negx|negx|negx
    ·linarith only[negx,auxz]
    ·linarith only[negx,auxz]
    ·rcases vc2 with vc2|vc2|vc2
     ·rcases fixed with fixed|fixed
      ·linarith only[ut,ii,cz,vc2,pn,fixed,lf,bad,zp,ez,kz,kwz,zeroC,negx,auxz]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[ut,cz,pn,au,uk,fixed,fixed67,lf,bad,zp,ez,kz,kwz,zeroC,negx,auxz]
       ·linarith only[nb,so,ii,cz,pn,au,uk,fixed,fixed67,lf,bad,zp,ez,kwz,zeroC,negx,auxz]
     ·rcases fZ with fZ|fZ
      ·linarith only[ut,nb,so,ii,cz,vc2,pn,uk,lf,bad,fZ,zp,ez,zeroC,negx,auxz]
      ·rcases fixed with fixed|fixed
       ·linarith only[fixed,fZ]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[fixed67,fZ]
        ·linarith only[nb,so,ii,cz,vc2,pn,au,uk,fixed,fixed67,lf,bad,zp,ez,zeroC,negx,auxz]
     ·linarith only[ut,ii,en,cz,vc2,pn,uv,lf,bad,zp,ez,kz,zeroC,negx,auxz]
    ·linarith only[ut,ii,cz,pn,au,uv,floor,lf,xf,bad,ez,kz,kwz,zeroC,negx,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
  ·linarith only[ut,ii,cz,pn,au,uv,floor,lf,xf,bad,zp,ez,kz,kwz,zeroC]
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
  have hpos:(0:ℤ)<64:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  have stepD:k-r+w=16*((k-r+w)/16):=by clear * - div;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have large:8*k-4*w-34-31*i≤0∨5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u):=by clear * - f2;omega
  have fyU:-6*64≤yW:=by clear * - wu;omega
  have f0x:2*64≤g∨4*(k-r+w)≤64-1∨64+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1003001000)*(i-b)+(1003001000)*b+(-2998499500)*v+(76318301)*k+(1500060120)*(r-u)+(-1576138141)*e+(-10000000)*(w-u)+(382097197)*c+(3012000120)*e+(100015080)*p+(140138582)*T+(-1004006719)*g+(167466182)*z+(54100882)*L+(12417157)*xT+(36860733)*yT+27911027*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fy with fy|fy|fy|fy|fy
   ·rcases lt_or_ge (((k-r+w)/16)) (-48) with csplit0|csplit0
    ·rcases large with large|large
     ·linarith only[un,ut,nv,hiv,an,stepD,isrc,uk,floor,lf,xf,bad,large,cm,ff,zp,fy,fyU,csplit0]
     ·linarith only[nv,hiv,an,cz,stepD,isrc,au,uk,floor,lf,xf,bad,large,gh,ff,zp,fy,fyU,csplit0]
    ·linarith only[un,ut,nv,hiv,an,cz,stepD,isrc,uk,floor,lf,xf,bad,gh,ff,zp,fy,fyU,csplit0]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·linarith only[ut,hiv,cz,we,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
  ·rcases fy with fy|fy|fy|fy|fy
   ·linarith only[ut,nb,so,ii,an,en,cz,isrc,pn,au,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·rcases fx with fx|fx|fx
    ·rcases f0x with f0x|f0x|f0x|f0x
     ·linarith only[ut,nb,so,an,en,isrc,pn,au,floor,lf,xf,bad,cm,ff,fx,zp,f0x,fy,fyU]
     ·linarith only[f0x,fy]
     ·linarith only[fx,f0x]
     ·linarith only[ut,nb,so,ii,an,en,cz,isrc,pn,au,lf,bad,gh,ff,fx,zp,f0x,fy,fyU]
    ·linarith only[fx,fy]
    ·linarith only[fx,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[fx,fy]
    ·linarith only[ut,nb,so,ii,an,en,cz,isrc,pn,au,xf,bad,gh,ff,fx,zp,fy,fyU]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,fx,zp,fy,fyU]
   ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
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
  have hpos:(0:ℤ)<64:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have cdiv:c=128*(c/128)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1003001000)*(i-b)+(1003001000)*b+(-2998499500)*v+(76318301)*k+(1500060120)*(r-u)+(-1576138141)*e+(-10000000)*(w-u)+(382097197)*c+(3012000120)*e+(100015080)*p+(140138582)*T+(-1004006719)*g+(167466182)*z+(54100882)*L+(12417157)*xT+(36860733)*yT+27911027*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,an,en,isrc,pn,au,floor,bad,cm,nw,nl,zp,nm,ml,mx,my,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,mx,mz]
   ·rcases mg with mg|mg
    ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,nw,zp,nm,ml,mg,mz]
    ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,mx,mg,mz]
   ·rcases my with my|my
    ·linarith only[nb,so,rn,en,isrc,pn,au,uv,floor,bad,rb,cm,nw,zp,nm,ml,mx,my,mz]
    ·linarith only[ut,nb,so,rn,an,en,cz,isrc,pn,au,bad,rb,gh,nw,zp,nm,ml,mx,my,mz]
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·rcases mg with mg|mg
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nk,zp,nm,ml,mx,mg,my,mz]
     ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
      ·linarith only[cm,cdiv,mz,csplit0]
      ·linarith only[un,ut,nb,so,ii,isrc,pn,ue,bad,cm,cdiv,nk,zp,nm,mx,mg,my,csplit0]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nk,zp,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nk,zp,nm,mx,mz]
   ·linarith only[ut,nb,so,ii,cz,isrc,pn,au,uv,floor,bad,gh,nk,zp,nm,ml,mx,mz]
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nk,zp,nm,mg,my,mz]
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nk,zp,nm,ml,mg,my,mz]
    ·rcases my with my|my
     ·linarith only[un,ut,nb,so,ii,rn,isrc,pn,ue,bad,cm,nk,zp,mg,my,mz]
     ·linarith only[un,ut,nb,so,ii,cz,isrc,pn,ue,bad,cm,nk,zp,nm,mg,my,mz]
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
  have hpos:(0:ℤ)<64:=by omega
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
  have bad:0≤ -1-((1003001000)*(i-b)+(1003001000)*b+(-2998499500)*v+(76318301)*k+(1500060120)*(r-u)+(-1576138141)*e+(-10000000)*(w-u)+(382097197)*c+(3012000120)*e+(100015080)*p+(140138582)*T+(-1004006719)*g+(167466182)*z+(54100882)*L+(12417157)*xT+(36860733)*yT+27911027*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·linarith only[ut,nb,so,an,en,we,w2,pn,au,floor,lf,xf,bad,cm,isrc,zp,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[ut,nb,so,nv,an,cz,wh,we,pn,au,xf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,lf,xf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,bad,gh,isrc,zp,ma]
  ·rcases lt_or_ge (k) (42) with csplit3|csplit3
   ·rcases lt_or_ge (i) (1) with csplit4|csplit4
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit3,csplit4]
    ·rcases lt_or_ge (k) (41) with csplit18|csplit18
     ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit18]
     ·linarith only[un,ut,hiv,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit4,csplit18]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (((r-e)/2)) (23) with csplit5|csplit5
     ·linarith only[ut,ii,an,cz,stepR,hv,we,pn,au,lf,bad,gh,zp,ma,csplit3,csplit5]
     ·rcases lt_or_ge (u) (1) with csplit1|csplit1
      ·linarith only[ut,nb,so,ii,en,stepR,pn,lf,bad,cm,isrc,zp,ma,csplit5,csplit1]
      ·rcases lt_or_ge (w) (85) with csplit19|csplit19
       ·linarith only[ut,ii,en,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit1,csplit19]
       ·linarith only[ut,nb,so,nv,en,pn,ul,lf,bad,cm,isrc,zp,ma,csplit19]
    ·rcases lt_or_ge (k) (44) with csplit20|csplit20
     ·linarith only[hv,we,gh,ma,csplit20]
     ·rcases lt_or_ge (w) (83) with csplit21|csplit21
      ·linarith only[un,ut,ii,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit21]
      ·linarith only[hv,we,ma,csplit20,csplit21]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases tv with tv|tv
    ·linarith only[tv,lit0]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[fixed67,lit0]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (k) (53) with csplit15|csplit15
       ·linarith only[nv,hiv,w2,w5,isrc,ma,csplit15]
       ·rcases lt_or_ge (u) (1) with csplit1|csplit1
        ·rcases lt_or_ge (w) (86) with csplit10|csplit10
         ·linarith only[un,ii,an,cz,we,au,floor,fixed67,xf,bad,gh,isrc,zp,ma,csplit10]
         ·rcases lt_or_ge (e) (1) with csplit6|csplit6
          ·rcases lt_or_ge (((r-e)/2)) (22) with csplit9|csplit9
           ·linarith only[nv,stepR,w2,isrc,csplit6,csplit10,csplit9]
           ·rcases lt_or_ge (k) (54) with csplit11|csplit11
            ·linarith only[nv,stepR,w5,isrc,ma,csplit6,csplit11,csplit9]
            ·linarith only[ii,hv,we,floor,fixed67,xf,bad,cm,isrc,zp,ma,csplit1,csplit10,csplit11]
          ·rcases lt_or_ge (i) (1) with csplit4|csplit4
           ·linarith only[nv,we,w2,w5,au,floor,fixed67,xf,bad,cm,zp,ma,csplit6,csplit4]
           ·linarith only[hv,we,floor,fixed67,xf,bad,cm,zp,ma,csplit1,csplit6,csplit4,csplit15,csplit10]
        ·rcases lt_or_ge (i) (1) with csplit4|csplit4
         ·rcases lt_or_ge (k) (54) with csplit11|csplit11
          ·linarith only[nv,we,w5,au,isrc,ma,csplit1,csplit4,csplit11]
          ·linarith only[ii,hv,we,au,floor,fixed67,xf,bad,cm,isrc,zp,ma,csplit1,csplit11]
         ·linarith only[hv,we,au,floor,fixed67,xf,bad,cm,isrc,zp,ma,csplit1,csplit15,csplit4]
      ·rcases lt_or_ge (u) (1) with csplit1|csplit1
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·rcases lt_or_ge (k) (54) with csplit11|csplit11
         ·rcases lt_or_ge (((r-e)/2)) (22) with csplit9|csplit9
          ·linarith only[stepR,hv,we,w5,ma,csplit4,csplit11,csplit9]
          ·linarith only[en,stepR,hv,we,ma,csplit11,csplit9]
         ·linarith only[ii,hv,we,tv,floor,fixed67,xf,bad,cm,isrc,zp,ma,csplit1,csplit11]
        ·rcases lt_or_ge (k) (53) with csplit15|csplit15
         ·linarith only[nv,hiv,w2,w5,isrc,ma,csplit15]
         ·linarith only[hv,we,tv,floor,fixed67,xf,bad,cm,isrc,zp,ma,csplit1,csplit15,csplit4]
       ·linarith only[nv,hv,au,csplit1]
   ·rcases fixed with fixed|fixed
    ·rcases lit2 with lit2|lit2|lit2|lit2
     ·linarith only[fixed,lit2]
     ·rcases lt_or_ge (w) (86) with csplit10|csplit10
      ·linarith only[ut,an,en,cz,we,w2,au,lit0,xf,bad,gh,isrc,zp,ma,csplit10]
      ·rcases lt_or_ge (v) (1) with csplit22|csplit22
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·linarith only[ut,we,w2,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit10,csplit22,csplit4]
        ·rcases lt_or_ge (p) (159) with csplit23|csplit23
         ·linarith only[ut,nv,hiv,eu,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit23]
         ·linarith only[ut,eu,we,fixed,lit2,xf,bad,cm,zp,ma,csplit10,csplit22,csplit4,csplit23]
       ·linarith only[ut,hiv,we,w2,fixed,lit0,lit2,xf,bad,cm,isrc,zp,ma,csplit22]
     ·rcases hv with hv|hv
      ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit0,lit2,xf,bad,cm,zp,ma]
      ·rcases lt_or_ge (i) (1) with csplit4|csplit4
       ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit4]
       ·linarith only[hiv,eu,lit2,csplit4]
     ·linarith only[ut,nv,an,en,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
    ·linarith only[nv,hiv,we,w2,w5,au,fixed,lit0,xf,bad,cm,isrc,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases lit2 with lit2|lit2|lit2|lit2
     ·linarith only[fixed,lit2]
     ·rcases lt_or_ge (i) (1) with csplit4|csplit4
      ·rcases hv with hv|hv
       ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit4]
       ·rcases lt_or_ge (e) (1) with csplit6|csplit6
        ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,xf,bad,cm,isrc,zp,ma,csplit6]
        ·rcases lt_or_ge (v) (1) with csplit22|csplit22
         ·linarith only[ut,hv,we,w5,fixed,lit0,xf,bad,cm,zp,ma,csplit4,csplit6,csplit22]
         ·linarith only[ut,eu,hv,we,w2,fixed,lit0,xf,bad,cm,zp,ma,csplit4,csplit22]
      ·rcases hv with hv|hv
       ·rcases lit10 with lit10|lit10|lit10|lit10
        ·linarith only[fixed,lit10]
        ·rcases lt_or_ge (p) (159) with csplit23|csplit23
         ·linarith only[hiv,eu,hv,we,lit0,lit10,lit2,ma,csplit23]
         ·rcases lt_or_ge (w) (86) with csplit10|csplit10
          ·linarith only[ut,an,eu,cz,we,w2,au,lit0,xf,bad,gh,zp,ma,csplit4,csplit10]
          ·linarith only[ut,eu,hv,we,fixed,lit2,xf,bad,cm,zp,ma,csplit4,csplit23,csplit10]
        ·rcases lt_or_ge (w) (86) with csplit10|csplit10
         ·linarith only[ut,an,cz,we,w2,au,lit0,lit10,xf,bad,gh,isrc,zp,ma,csplit10]
         ·linarith only[ut,hiv,eu,hv,we,fixed,lit10,lit2,xf,bad,cm,zp,ma,csplit10]
        ·rcases lt_or_ge (w) (86) with csplit10|csplit10
         ·linarith only[ut,an,eu,cz,we,w2,au,lit10,xf,bad,gh,zp,ma,csplit4,csplit10]
         ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,cm,zp,ma,csplit4,csplit10]
       ·rcases lt_or_ge (p) (159) with csplit23|csplit23
        ·linarith only[hiv,eu,hv,we,lit0,lit2,ma,csplit4,csplit23]
        ·linarith only[ut,hiv,cz,hv,we,fixed,lit2,xf,bad,cm,isrc,zp,ma,csplit4,csplit23]
     ·rcases lt_or_ge (i) (1) with csplit4|csplit4
      ·rcases hv with hv|hv
       ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit4]
       ·rcases lt_or_ge (e) (1) with csplit6|csplit6
        ·linarith only[ii,lit2,isrc,csplit6]
        ·rcases lt_or_ge (v) (1) with csplit22|csplit22
         ·linarith only[ut,hv,we,w5,fixed,lit0,xf,bad,cm,zp,ma,csplit4,csplit6,csplit22]
         ·linarith only[ut,eu,hv,we,w2,fixed,lit0,xf,bad,cm,zp,ma,csplit4,csplit22]
      ·linarith only[hiv,eu,lit2,csplit4]
     ·linarith only[ut,nv,an,en,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,hiv,an,w2,w5,au,fixed,fixed67,xf,bad,cm,isrc,zp,ma]
     ·linarith only[en,we,w2,w5,au,uv,fixed67,lit0,xf,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[nv,en,we,w2,w5,au,floor,fixed67,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,nv,hiv,an,we,w5,au,lit0,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,hiv,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·linarith only[nv,hiv,we,w2,w5,au,floor,fixed,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,nv,hiv,an,we,w5,au,lit0,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,hiv,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]

set_option maxHeartbeats 85000000 in
theorem quoteM640psimidx72 : TriEligible72 .e .psi 64 ⟨1000051000,1000051000,-1116277666,204028969,706609407,-910634096,-183582265,0,47472186,1433861859,20336266,29483943,-366707498,10,34107165,0,21011065⟩ 6863424 0:=by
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
  have hpos:(0:ℤ)<64:=by omega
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
  have bad:0≤ -1-((1000051000)*(i-b)+(1000051000)*b+(-1116277666)*v+(204028969)*k+(706609407)*(r-u)+(-910634096)*e+(-183582265)*(w-u)+(47472186)*c+(20336266)*p+(29483943)*T+(10)*z+(34107165)*L+(21011065)*yT+6863424*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,ii,rn,hs,cz,gap,pn,bad,zp,ezr,erz,zeroC]
   ·linarith only[un,ut,ii,nv,cz,gap,pn,bad,zp,ezr,erz,zeroC]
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
       ·linarith only[un,ut,ii,en,lim,cz,lf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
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
      ·linarith only[ut,nv,rn,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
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
       ·linarith only[un,ut,ii,nv,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[un,ut,ii,nv,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
     ·rcases large with large|large
      ·linarith only[nv,en,hv,tight,gap,large,ez,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·rcases zpay with zpay|zpay|zpay
        ·linarith only[fixed,zpay]
        ·linarith only[nv,en,hv,tight,gap,zpay,ez,zeroC]
        ·linarith only[un,ut,nv,rn,lim,cz,hv,lf,bad,zpay,zero67,zp,ezr,zeroC]
       ·rcases vc with vc|vc
        ·linarith only[un,ut,ii,cz,hv,gap,vc,lf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,ii,en,cz,hv,vc,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[un,ut,ii,nv,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·rcases vc with vc|vc
        ·rcases za with za|za|za
         ·linarith only[fixed,za]
         ·linarith only[un,nv,rn,cz,hv,fixed,lf,bad,large,za,zp,ez,ezr,zeroC]
         ·linarith only[ut,ii,cz,gap,vc,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,ii,en,cz,hv,vc,au,lf,bad,zero67,zp,erz,zeroC]
       ·linarith only[un,ut,ii,nv,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[un,ut,ii,nv,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
    ·linarith only[nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases gap with gap|gap
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[ut,nv,en,cz,tight,pn,fixed,lf,bad,zpay,zp,ez,erz,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,ii,lim,cz,gap,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,rn,lim,cz,lf,bad,zero67,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,nv,rn,en,cz,tight,lf,bad,zero67,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[ut,nv,en,cz,tight,gap,pn,fixed,lf,bad,zpay,zp,ez,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,ii,eu,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,ii,en,lim,cz,gap,fixed,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,ii,nv,rn,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,hiv,an,en,cz,tight,gap,au,lf,bad,zero67,zp,erz,zeroC]
      ·linarith only[ut,ii,nv,rn,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,ii,nv,rn,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
    ·linarith only[nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases large with large|large
    ·linarith only[ut,nv,en,cz,tight,floor,fixed,lf,bad,large,zp,ez,erz,zeroC]
    ·linarith only[ut,nv,en,cz,fixed,lf,bad,large,zp,ez,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
    ·linarith only[nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
  ·linarith only[ut,ii,cz,pn,uk,uv,lf,bad,zp,ez,kz,kwz,zeroC]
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
  have hpos:(0:ℤ)<64:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have stepD:k-r+w=16*((k-r+w)/16):=by clear * - div;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have gdiv:g=64*(g/64):=by clear * - hg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have large:8*k-4*w-34-31*i≤0∨5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u):=by clear * - f2;omega
  have fyU:-6*64≤yW∨ -6*64+4*(k-r+w)≤yW:=by clear * - wu;omega
  have f0x:2*64≤g∨4*(k-r+w)≤64-1∨64+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000051000)*(i-b)+(1000051000)*b+(-1116277666)*v+(204028969)*k+(706609407)*(r-u)+(-910634096)*e+(-183582265)*(w-u)+(47472186)*c+(1433861859)*e+(20336266)*p+(29483943)*T+(-366707498)*g+(10)*z+(34107165)*L+(21011065)*yT+6863424*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,au,uk,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,en,cz,we,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,ii,hiv,cz,we,isrc,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU]
   ·rcases fy with fy|fy|fy|fy|fy
    ·rcases lt_or_ge (((k-r+w)/16)) (-46) with csplit0|csplit0
     ·rcases fixed with fixed|fixed
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (((k-r+w)/16)) (-48) with csplit1|csplit1
        ·rcases large with large|large
         ·linarith only[ut,nv,hiv,ki,an,stepD,isrc,uk,floor,lf,bad,large,cm,ff,zp,fy,fyU,csplit1]
         ·linarith only[hiv,ki,an,stepD,hv,isrc,uk,floor,fixed,lf,bad,large,cm,ff,zp,fy,fyU,csplit1]
        ·linarith only[ut,hiv,ki,an,cz,stepD,hv,isrc,uk,floor,lf,bad,gh,ff,zp,fy,fyU,csplit1]
       ·rcases lt_or_ge (v) (1) with csplit2|csplit2
        ·rcases lt_or_ge (((k-r+w)/16)) (-48) with csplit1|csplit1
         ·rcases large with large|large
          ·linarith only[ut,nv,hiv,ki,an,stepD,isrc,uk,floor,lf,bad,large,cm,ff,zp,fy,fyU,csplit1]
          ·linarith only[un,hiv,stepD,hv,isrc,uk,floor,fixed,lf,bad,large,cm,ff,zp,fy,fyU,csplit2,csplit1]
         ·linarith only[ut,hiv,ki,cz,stepD,hv,isrc,uk,floor,lf,bad,gh,ff,zp,fy,fyU,csplit2,csplit1]
        ·rcases lt_or_ge ((g/64)) (2) with csplit3|csplit3
         ·rcases lt_or_ge (((r-e)/2)) (64) with csplit7|csplit7
          ·linarith only[hiv,eu,stepR,gh,ff,csplit2,csplit7]
          ·rcases lt_or_ge (w) (-624) with csplit4|csplit4
           ·rcases large with large|large
            ·linarith only[nv,hiv,ki,large,csplit4]
            ·rcases lt_or_ge (((k-r+w)/16)) (-48) with csplit1|csplit1
             ·linarith only[ii,hiv,ki,stepD,isrc,au,uk,floor,fixed,lf,bad,large,cm,ff,zp,fy,fyU,csplit1]
             ·linarith only[ut,ii,hiv,ki,stepR,stepD,isrc,au,uk,floor,lf,bad,gdiv,cm,zp,fy,fyU,csplit3,csplit1,csplit7]
           ·linarith only[ut,ii,hiv,ki,stepR,isrc,au,uk,floor,lf,bad,cm,ff,zp,fy,fyU,csplit4,csplit7]
         ·linarith only[ii,hiv,ki,isrc,au,uk,floor,fixed,lf,bad,rb,gdiv,cm,ff,zp,fy,fyU,csplit3]
      ·linarith only[ii,hiv,ki,cz,stepD,isrc,au,uk,floor,fixed,lf,bad,gh,ff,zp,fy,fyU,csplit0]
     ·linarith only[un,ut,ii,hiv,cz,stepD,isrc,au,uk,floor,lf,bad,gh,ff,zp,fy,fyU,csplit0]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,en,cz,we,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,ii,hiv,cz,we,isrc,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU]
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,bad,gh,ff,zp,fy,fyU]
    ·rcases fx with fx|fx|fx
     ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,bad,gh,ff,fx,zp,fy,fyU]
     ·linarith only[fx,fy]
     ·linarith only[fx,fy]
    ·rcases fx with fx|fx|fx
     ·linarith only[fx,fy]
     ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,bad,gh,ff,fx,zp,fy,fyU]
     ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,zp,fy,fyU]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,bad,gh,ff,zp,fy,fyU]
    ·rcases fx with fx|fx|fx
     ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,bad,gh,ff,fx,zp,fy,fyU]
     ·linarith only[fx,fy]
     ·linarith only[fx,fy]
    ·rcases fx with fx|fx|fx
     ·linarith only[fx,fy]
     ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,bad,gh,ff,fx,zp,fy,fyU]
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
  have hpos:(0:ℤ)<64:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000051000)*(i-b)+(1000051000)*b+(-1116277666)*v+(204028969)*k+(706609407)*(r-u)+(-910634096)*e+(-183582265)*(w-u)+(47472186)*c+(1433861859)*e+(20336266)*p+(29483943)*T+(-366707498)*g+(10)*z+(34107165)*L+(21011065)*yT+6863424*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,bad,nw,nl,zp,nm,ml,my,mz]
   ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,bad,gh,nw,zp,nm,ml,mz]
   ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,bad,gh,nw,zp,nm,mz]
   ·linarith only[ut,nb,so,ii,hs,an,en,cz,pn,au,bad,gh,nw,zp,nm,ml,mz]
   ·rcases my with my|my
    ·linarith only[ut,nb,so,rn,en,pn,au,uv,floor,bad,rb,cm,nw,zp,nm,ml,my,mz]
    ·linarith only[ut,nb,so,ii,rn,an,en,cz,pn,au,bad,rb,gh,nw,zp,nm,my,mz]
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
     ·linarith only[ut,nb,so,rn,en,lim,pn,au,uv,floor,bad,cm,nw,zp,mg,my,mz]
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
  have hpos:(0:ℤ)<64:=by omega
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
  have dbl:g≤64∨3*64≤g∨4*(k-r+w)≤9*64∨4*(k-r+w)=10*64∧0≤L∨11*64≤4*(k-r+w):=by clear * - hb2 hg bucket;omega
  have trp:g≤2*64∨4*64≤g∨4*(k-r+w)≤15*64∨4*(k-r+w)=16*64∧0≤L∧ -64≤xT∨17*64≤4*(k-r+w):=by clear * - hb3 hg bucket;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000051000)*(i-b)+(1000051000)*b+(-1116277666)*v+(204028969)*k+(706609407)*(r-u)+(-910634096)*e+(-183582265)*(w-u)+(47472186)*c+(1433861859)*e+(20336266)*p+(29483943)*T+(-366707498)*g+(10)*z+(34107165)*L+(21011065)*yT+6863424*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases lt_or_ge ((g/64)) (4) with csplit0|csplit0
   ·rcases dbl with dbl|dbl|dbl|dbl|dbl
    ·linarith only[dbl,ma]
    ·rcases trp with trp|trp|trp|trp|trp
     ·linarith only[dbl,trp]
     ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
     ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,bad,cm,dbl,trp,zp,ma]
     ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
     ·linarith only[ut,nv,en,we,w2,w5,au,floor,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
    ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,bad,cm,dbl,zp,ma]
    ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,bad,cm,dbl,zp,ma]
    ·rcases lt_or_ge ((g/64)) (3) with csplit2|csplit2
     ·rcases lt_or_ge ((c/128)) (1) with csplit5|csplit5
      ·linarith only[cm,cdiv,ma,csplit5]
      ·rcases lit0 with lit0|lit0|lit0
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[fixed67,lit0]
        ·rcases lt_or_ge (u) (1) with csplit1|csplit1
         ·linarith only[ii,nv,en,we,w2,w5,pn,fixed67,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2,csplit5]
         ·linarith only[ii,en,we,w5,pn,au,fixed67,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit1,csplit2,csplit5]
       ·rcases fixed with fixed|fixed
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·linarith only[ut,ii,an,en,we,w2,au,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit5]
         ·rcases lt_or_ge (i) (1) with csplit4|csplit4
          ·rcases lt_or_ge (e) (1) with csplit6|csplit6
           ·linarith only[ii,lit2,isrc,csplit6]
           ·linarith only[ut,we,w2,w5,au,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit6,csplit4,csplit5]
          ·linarith only[hiv,eu,lit2,csplit4]
         ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit5]
        ·rcases fixed67 with fixed67|fixed67
         ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit2]
         ·rcases lt_or_ge (u) (1) with csplit1|csplit1
          ·linarith only[ii,nv,en,we,w2,w5,fixed67,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit1,csplit5]
          ·linarith only[ii,en,we,w5,au,fixed67,lit0,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit1,csplit5]
       ·rcases fixed with fixed|fixed
        ·rcases hv with hv|hv
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·rcases lt_or_ge (i) (1) with csplit4|csplit4
           ·rcases lt_or_ge (e) (1) with csplit6|csplit6
            ·linarith only[ut,ii,we,w2,au,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit6,csplit5]
            ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit4,csplit6,csplit5]
           ·linarith only[ut,nv,eu,we,w2,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit4,csplit5]
          ·rcases lt_or_ge (i) (1) with csplit4|csplit4
           ·rcases lt_or_ge (e) (1) with csplit6|csplit6
            ·linarith only[ii,hv,lit2,csplit6]
            ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit4,csplit6,csplit5]
           ·linarith only[eu,hv,lit2,csplit4]
          ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit5]
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·rcases lt_or_ge (i) (1) with csplit4|csplit4
           ·rcases lt_or_ge (e) (1) with csplit6|csplit6
            ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit6,csplit5]
            ·rcases lt_or_ge (v) (1) with csplit7|csplit7
             ·linarith only[ut,hv,we,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit4,csplit6,csplit7,csplit5]
             ·linarith only[ut,ii,hv,we,w2,au,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit6,csplit7,csplit5]
           ·linarith only[ut,hiv,hv,we,pn,fixed,lit2,lf,bad,gdiv,cdiv,isrc,zp,ma,csplit2,csplit4,csplit5]
          ·rcases lt_or_ge (i) (1) with csplit4|csplit4
           ·rcases lt_or_ge (e) (1) with csplit6|csplit6
            ·linarith only[ii,lit2,isrc,csplit6]
            ·rcases lt_or_ge (v) (1) with csplit7|csplit7
             ·linarith only[ut,hv,we,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit4,csplit6,csplit7,csplit5]
             ·linarith only[ut,ii,hv,we,w2,au,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit6,csplit7,csplit5]
           ·linarith only[hiv,eu,lit2,csplit4]
          ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit5]
        ·rcases lt_or_ge (u) (1) with csplit1|csplit1
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit2]
          ·linarith only[ii,nv,en,we,w2,w5,fixed67,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2,csplit5]
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[ut,fixed67,csplit1]
          ·linarith only[ii,we,w5,au,uv,fixed67,lit0,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit1,csplit2,csplit5]
     ·rcases lit0 with lit0|lit0|lit0
      ·rcases fixed with fixed|fixed
       ·linarith only[fixed,lit0]
       ·rcases lt_or_ge (u) (1) with csplit1|csplit1
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit2]
         ·linarith only[nb,so,ii,nv,an,en,we,w2,pn,au,lit0,lf,bad,cm,trp,zp,ma]
         ·linarith only[nb,so,ii,nv,an,en,we,pn,au,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit2]
         ·linarith only[nb,so,ii,nv,en,we,w2,pn,au,lit0,bad,cm,trp,zp,ma,csplit1]
         ·linarith only[nv,en,we,w2,w5,floor,fixed,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1,csplit0]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit2]
         ·linarith only[nb,so,ii,nv,an,en,we,w2,pn,au,lit0,lf,bad,cm,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,en,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit1,csplit2]
         ·linarith only[ut,nb,so,ii,en,we,w2,w5,pn,au,bad,cm,trp,zp,ma,csplit1]
         ·linarith only[ii,en,we,w5,au,floor,fixed,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1,csplit0]
      ·rcases fixed with fixed|fixed
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[gdiv,trp,csplit2]
        ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
        ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit2]
        ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
        ·linarith only[ut,nv,en,we,w2,w5,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
       ·rcases fixed67 with fixed67|fixed67
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit2]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit2]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
         ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit2]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit2]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
         ·rcases hv with hv|hv
          ·rcases lt_or_ge (u) (1) with csplit1|csplit1
           ·linarith only[ii,nv,en,we,w2,w5,fixed67,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit1,csplit0]
           ·linarith only[en,hv,we,w5,au,fixed67,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1,csplit0]
          ·rcases lt_or_ge (u) (1) with csplit1|csplit1
           ·linarith only[nv,en,hv,we,w2,w5,fixed67,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit1,csplit0]
           ·linarith only[nv,hv,au,csplit1]
      ·rcases fixed with fixed|fixed
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[gdiv,trp,csplit2]
        ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
        ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit2]
        ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
        ·linarith only[ut,ii,en,we,w2,w5,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
       ·rcases lt_or_ge (u) (1) with csplit1|csplit1
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit2]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit2]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
         ·linarith only[nv,en,we,w2,w5,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1,csplit0]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit2]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,en,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit1,csplit2]
         ·linarith only[ut,nb,so,ii,en,we,w2,w5,pn,au,bad,cm,trp,zp,ma,csplit1]
         ·linarith only[ii,we,w5,au,uv,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1,csplit0]
   ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,gdiv,cm,zp,ma,csplit0]
  ·linarith only[ut,nb,so,nv,an,cz,wh,we,pn,au,bad,gh,isrc,zp,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,bad,gh,zp,ma]
  ·rcases lt_or_ge (w) (71) with csplit8|csplit8
   ·linarith only[un,ut,ii,an,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit8]
   ·rcases lt_or_ge (i) (1) with csplit4|csplit4
    ·rcases lt_or_ge (u) (1) with csplit1|csplit1
     ·linarith only[ut,nb,so,nv,en,pn,lf,bad,cm,isrc,zp,ma,csplit8,csplit1]
     ·linarith only[ut,nb,so,ii,nv,en,cz,we,pn,au,lf,bad,gh,zp,ma,csplit1]
    ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,lf,bad,isrc,zp,ma,csplit8,csplit4]
  ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,bad,gh,zp,ma]
  ·rcases lt_or_ge (i) (1) with csplit4|csplit4
   ·rcases lt_or_ge (k) (42) with csplit9|csplit9
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit9,csplit4]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (u) (1) with csplit1|csplit1
      ·rcases lt_or_ge (((r-e)/2)) (23) with csplit11|csplit11
       ·linarith only[ut,ii,an,cz,stepR,hv,we,pn,au,lf,bad,gh,zp,ma,csplit9,csplit11]
       ·linarith only[ut,nb,so,ii,en,stepR,hv,pn,lf,bad,cm,zp,ma,csplit1,csplit11]
      ·rcases lt_or_ge (w) (85) with csplit12|csplit12
       ·linarith only[ut,ii,en,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit1,csplit12]
       ·linarith only[ut,nb,so,nv,en,pn,ul,lf,bad,cm,isrc,zp,ma,csplit12]
     ·linarith only[un,ut,nb,so,ii,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma]
   ·rcases lt_or_ge (k) (41) with csplit10|csplit10
    ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit10]
    ·linarith only[un,ut,hiv,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit4,csplit10]
  ·rcases fixed with fixed|fixed
   ·rcases lit0 with lit0|lit0|lit0
    ·linarith only[fixed,lit0]
    ·rcases lt_or_ge (w) (86) with csplit20|csplit20
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (p) (195) with csplit28|csplit28
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·linarith only[an,lit0,ma,csplit20,csplit28,csplit4]
        ·linarith only[un,ut,an,cz,we,au,lit0,bad,gh,isrc,zp,ma,csplit20,csplit4]
       ·rcases lt_or_ge (k) (55) with csplit22|csplit22
        ·rcases lt_or_ge (((r-e)/2)) (22) with csplit15|csplit15
         ·linarith only[un,ut,ii,an,cz,stepR,we,au,bad,gh,zp,ma,csplit20,csplit28,csplit15]
         ·linarith only[en,stepR,ma,csplit20,csplit22,csplit15]
        ·linarith only[ut,ii,an,en,hv,we,au,lit0,bad,cm,zp,ma,csplit22]
      ·linarith only[ut,ii,cz,hv,we,w2,fixed,lit0,bad,gh,isrc,zp,ma,csplit20]
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (p) (159) with csplit29|csplit29
       ·linarith only[ut,nv,hiv,eu,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit29]
       ·rcases hv with hv|hv
        ·rcases lt_or_ge (e) (1) with csplit6|csplit6
         ·rcases lit10 with lit10|lit10|lit10|lit10
          ·linarith only[fixed,lit10]
          ·linarith only[we,lit10,lit2,ma,csplit20,csplit6]
          ·linarith only[ut,ii,hv,we,fixed,lit10,lit2,bad,cm,zp,ma,csplit20,csplit6]
          ·linarith only[ut,ii,hv,we,fixed,lit10,lit2,bad,cm,zp,ma,csplit20,csplit6]
         ·rcases lt_or_ge (i) (1) with csplit4|csplit4
          ·rcases lt_or_ge (k) (54) with csplit17|csplit17
           ·linarith only[w5,ma,csplit20,csplit6,csplit4,csplit17]
           ·linarith only[ut,ii,hv,we,fixed,lit0,bad,cm,zp,ma,csplit20,csplit6,csplit17]
          ·linarith only[ut,eu,hv,we,fixed,lit2,bad,cm,zp,ma,csplit20,csplit4,csplit29]
        ·rcases lt_or_ge (v) (1) with csplit7|csplit7
         ·rcases lt_or_ge (i) (1) with csplit4|csplit4
          ·linarith only[hv,we,w5,lit2,ma,csplit20,csplit4]
          ·linarith only[ut,hv,we,fixed,lit2,bad,cm,isrc,zp,ma,csplit7,csplit29,csplit4]
         ·linarith only[hiv,hv,we,w2,ma,csplit20,csplit7]
      ·rcases lt_or_ge (e) (1) with csplit6|csplit6
       ·linarith only[ii,lit2,isrc,csplit6]
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·rcases hv with hv|hv
         ·rcases lt_or_ge (k) (54) with csplit17|csplit17
          ·linarith only[w5,ma,csplit6,csplit4,csplit20,csplit17]
          ·linarith only[ut,ii,hv,we,fixed,lit0,bad,cm,zp,ma,csplit6,csplit20,csplit17]
         ·linarith only[hv,we,w5,ma,csplit6,csplit4,csplit20]
        ·linarith only[hiv,eu,lit2,csplit4]
      ·linarith only[ut,nv,en,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
    ·rcases lit2 with lit2|lit2|lit2|lit2
     ·linarith only[fixed,lit2]
     ·rcases lt_or_ge (e) (1) with csplit6|csplit6
      ·rcases lt_or_ge (w) (86) with csplit20|csplit20
       ·rcases lt_or_ge (p) (215) with csplit30|csplit30
        ·linarith only[un,an,we,au,lit0,gh,isrc,ma,csplit6,csplit20,csplit30]
        ·linarith only[un,ut,ii,an,cz,we,au,bad,gh,isrc,zp,ma,csplit20,csplit30]
       ·linarith only[ut,ii,we,fixed,lit0,lit2,bad,cm,isrc,zp,ma,csplit6,csplit20]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (w) (86) with csplit20|csplit20
        ·linarith only[un,ut,ii,cz,hv,we,au,lit0,bad,gh,zp,ma,csplit6,csplit20]
        ·rcases lt_or_ge (i) (1) with csplit4|csplit4
         ·rcases lit10 with lit10|lit10|lit10|lit10
          ·linarith only[fixed,lit10]
          ·linarith only[we,w5,lit10,ma,csplit6,csplit4,csplit20]
          ·linarith only[ut,hv,we,w5,fixed,lit10,bad,cm,zp,ma,csplit6,csplit4,csplit20]
          ·rcases lt_or_ge (k) (54) with csplit17|csplit17
           ·linarith only[w5,ma,csplit6,csplit4,csplit20,csplit17]
           ·linarith only[ut,ii,hv,we,fixed,lit10,bad,cm,zp,ma,csplit6,csplit20,csplit17]
         ·rcases lt_or_ge (p) (159) with csplit29|csplit29
          ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit4,csplit29]
          ·linarith only[ut,eu,hv,we,fixed,lit2,bad,cm,zp,ma,csplit4,csplit20,csplit29]
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·rcases lt_or_ge (v) (1) with csplit7|csplit7
         ·rcases lt_or_ge (k) (54) with csplit17|csplit17
          ·linarith only[hv,we,w5,ma,csplit6,csplit4,csplit17]
          ·linarith only[ut,ii,cz,hv,we,fixed,lit0,bad,cm,zp,ma,csplit6,csplit7,csplit17]
         ·linarith only[ut,ii,hv,we,w2,fixed,lit0,bad,cm,zp,ma,csplit6,csplit7]
        ·rcases lt_or_ge (p) (159) with csplit29|csplit29
         ·linarith only[hiv,eu,hv,we,lit0,lit2,ma,csplit4,csplit29]
         ·linarith only[ut,hiv,hv,we,fixed,lit2,bad,cm,isrc,zp,ma,csplit4,csplit29]
     ·rcases lt_or_ge (i) (1) with csplit4|csplit4
      ·rcases lt_or_ge (e) (1) with csplit6|csplit6
       ·linarith only[ii,lit2,isrc,csplit6]
       ·rcases hv with hv|hv
        ·rcases lt_or_ge (w) (86) with csplit20|csplit20
         ·linarith only[un,ut,ii,cz,hv,we,au,lit0,bad,gh,zp,ma,csplit6,csplit20]
         ·rcases lit10 with lit10|lit10|lit10|lit10
          ·linarith only[fixed,lit10]
          ·linarith only[we,w5,lit10,ma,csplit6,csplit4,csplit20]
          ·linarith only[ut,hv,we,w5,fixed,lit10,bad,cm,zp,ma,csplit6,csplit4,csplit20]
          ·rcases lt_or_ge (k) (54) with csplit17|csplit17
           ·linarith only[w5,ma,csplit6,csplit4,csplit20,csplit17]
           ·linarith only[ut,ii,hv,we,fixed,lit10,bad,cm,zp,ma,csplit6,csplit20,csplit17]
        ·rcases lt_or_ge (v) (1) with csplit7|csplit7
         ·rcases lt_or_ge (k) (54) with csplit17|csplit17
          ·linarith only[hv,we,w5,ma,csplit6,csplit4,csplit17]
          ·linarith only[ut,ii,cz,hv,we,fixed,lit0,bad,cm,zp,ma,csplit6,csplit7,csplit17]
         ·linarith only[ut,ii,hv,we,w2,fixed,lit0,bad,cm,zp,ma,csplit6,csplit7]
      ·linarith only[hiv,eu,lit2,csplit4]
     ·linarith only[ut,nv,en,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,en,we,w2,w5,au,fixed,fixed67,bad,cm,isrc,zp,ma]
    ·rcases lt_or_ge (k) (53) with csplit24|csplit24
     ·linarith only[nv,hiv,w2,w5,isrc,ma,csplit24]
     ·rcases lt_or_ge (u) (1) with csplit1|csplit1
      ·rcases lt_or_ge (w) (86) with csplit20|csplit20
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·rcases lt_or_ge ((T/4)) (25) with csplit18|csplit18
         ·rcases hv with hv|hv
          ·rcases lt_or_ge ((T/4)) (24) with csplit21|csplit21
           ·rcases lt_or_ge (((r-e)/2)) (22) with csplit15|csplit15
            ·linarith only[un,ii,an,cz,stepR,we,au,tu,fixed67,bad,gh,zp,ma,csplit20,csplit21,csplit15]
            ·linarith only[ii,en,stepR,hv,au,tu,fixed67,bad,cm,zp,ma,csplit1,csplit20,csplit21,csplit15]
           ·rcases lt_or_ge (k) (55) with csplit22|csplit22
            ·rcases lt_or_ge (e) (1) with csplit6|csplit6
             ·rcases lt_or_ge (((r-e)/2)) (22) with csplit15|csplit15
              ·linarith only[an,stepR,we,gh,csplit20,csplit6,csplit15]
              ·linarith only[en,stepR,ma,csplit20,csplit22,csplit15]
             ·linarith only[ii,an,cz,hv,we,au,tu,floor,bad,gh,zp,ma,csplit20,csplit21,csplit6]
            ·linarith only[ii,an,en,hv,we,au,tu,fixed67,bad,cm,zp,ma,csplit18,csplit22]
          ·linarith only[ii,cz,hv,we,w2,tu,fixed67,bad,gh,isrc,zp,ma,csplit1,csplit18,csplit20]
         ·rcases hv with hv|hv
          ·rcases lt_or_ge (e) (1) with csplit6|csplit6
           ·rcases lt_or_ge (((r-e)/2)) (22) with csplit15|csplit15
            ·linarith only[nv,an,stepR,we,w2,gh,csplit4,csplit6,csplit15]
            ·rcases lt_or_ge (w) (87) with csplit16|csplit16
             ·linarith only[ii,en,stepR,we,tu,floor,bad,cm,isrc,zp,ma,csplit1,csplit18,csplit15,csplit16]
             ·rcases lt_or_ge (k) (54) with csplit17|csplit17
              ·linarith only[en,w5,ma,csplit4,csplit16,csplit17]
              ·linarith only[ii,en,hv,we,tu,floor,bad,cm,zp,ma,csplit1,csplit18,csplit16,csplit17]
           ·rcases lt_or_ge (k) (54) with csplit17|csplit17
            ·linarith only[nv,w2,w5,ma,csplit4,csplit6,csplit17]
            ·linarith only[ii,an,cz,hv,we,au,tu,floor,bad,gh,zp,ma,csplit18,csplit6,csplit17]
          ·rcases tv with tv|tv
           ·linarith only[un,tu,tv,csplit18]
           ·linarith only[ii,en,cz,hv,we,tu,tv,floor,bad,gh,zp,ma,csplit1,csplit18,csplit20]
        ·rcases lt_or_ge ((T/4)) (27) with csplit26|csplit26
         ·linarith only[un,an,cz,we,au,tu,fixed67,bad,gh,isrc,zp,ma,csplit4,csplit26,csplit20]
         ·linarith only[un,hiv,cz,we,au,tu,floor,bad,gh,isrc,zp,ma,csplit4,csplit24,csplit26]
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·rcases lt_or_ge (((r-e)/2)) (22) with csplit15|csplit15
         ·linarith only[eu,stepR,w5,ma,csplit4,csplit20,csplit15]
         ·rcases hv with hv|hv
          ·rcases lt_or_ge (w) (87) with csplit16|csplit16
           ·rcases lt_or_ge ((T/4)) (23) with csplit23|csplit23
            ·linarith only[ii,en,stepR,we,tu,fixed67,bad,cm,isrc,zp,ma,csplit1,csplit15,csplit16,csplit23]
            ·linarith only[ii,en,stepR,hv,we,tu,floor,bad,cm,zp,ma,csplit1,csplit15,csplit16,csplit23]
           ·rcases lt_or_ge (e) (1) with csplit6|csplit6
            ·rcases lt_or_ge (k) (54) with csplit17|csplit17
             ·linarith only[en,w5,ma,csplit4,csplit16,csplit17]
             ·linarith only[ii,en,hv,we,floor,fixed67,bad,cm,zp,ma,csplit1,csplit16,csplit17]
            ·linarith only[ii,stepR,hv,we,w5,floor,fixed67,bad,cm,zp,ma,csplit1,csplit15,csplit6]
          ·linarith only[en,stepR,hv,we,ma,csplit20,csplit15]
        ·linarith only[hiv,we,floor,fixed67,bad,cm,isrc,zp,ma,csplit1,csplit4,csplit24,csplit20]
      ·rcases lt_or_ge (i) (1) with csplit4|csplit4
       ·rcases lt_or_ge (w) (87) with csplit16|csplit16
        ·linarith only[ii,nv,en,cz,we,au,floor,fixed67,bad,gh,zp,ma,csplit1,csplit16]
        ·rcases lt_or_ge (e) (1) with csplit6|csplit6
         ·rcases lt_or_ge (k) (54) with csplit17|csplit17
          ·linarith only[nv,en,we,w5,au,ma,csplit1,csplit4,csplit17]
          ·rcases lt_or_ge ((T/4)) (23) with csplit23|csplit23
           ·linarith only[ii,we,uv,tu,fixed67,bad,cm,isrc,zp,ma,csplit1,csplit17,csplit23,csplit16]
           ·linarith only[ii,we,uv,tu,floor,bad,cm,isrc,zp,ma,csplit6,csplit17,csplit23,csplit16]
         ·rcases lt_or_ge ((T/4)) (23) with csplit23|csplit23
          ·linarith only[we,w5,uv,tu,fixed67,bad,cm,zp,ma,csplit1,csplit4,csplit6,csplit23,csplit16]
          ·linarith only[we,w5,au,uv,tu,floor,bad,cm,zp,ma,csplit1,csplit4,csplit6,csplit23]
       ·linarith only[cz,we,au,uv,floor,fixed67,bad,cm,isrc,zp,ma,csplit1,csplit24,csplit4]
  ·rcases fixed with fixed|fixed
   ·rcases lit0 with lit0|lit0|lit0
    ·linarith only[fixed,lit0]
    ·rcases lit2 with lit2|lit2|lit2|lit2
     ·linarith only[fixed,lit2]
     ·rcases lt_or_ge (e) (1) with csplit6|csplit6
      ·rcases lt_or_ge (w) (86) with csplit20|csplit20
       ·linarith only[ut,ii,an,en,cz,we,w2,au,lit0,lf,bad,gh,zp,ma,csplit20]
       ·linarith only[ut,ii,we,fixed,lit0,lit2,lf,bad,cm,isrc,zp,ma,csplit6,csplit20]
      ·linarith only[ut,nv,we,w2,w5,fixed,lit0,lit2,lf,bad,cm,zp,ma,csplit6]
     ·linarith only[ut,ii,we,w2,w5,au,fixed,lit0,lit2,lf,bad,cm,zp,ma]
     ·linarith only[ut,nv,en,we,w2,w5,au,lit2,lf,bad,cm,isrc,zp,ma]
    ·rcases hv with hv|hv
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·linarith only[ut,ii,nv,we,w2,w5,fixed,lit0,lit2,lf,bad,cm,zp,ma]
      ·linarith only[ut,ii,hv,we,w2,w5,fixed,lit0,lit2,lf,bad,cm,zp,ma]
      ·linarith only[ut,nv,en,we,w2,w5,au,lit2,lf,bad,cm,isrc,zp,ma]
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·linarith only[ut,ii,hv,we,w2,w5,fixed,lit0,lit2,lf,bad,cm,zp,ma]
      ·linarith only[ut,ii,hv,we,w2,w5,fixed,lit0,lit2,lf,bad,cm,zp,ma]
      ·linarith only[ut,nv,en,hv,w2,w5,au,lit2,lf,bad,cm,isrc,zp,ma]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,en,we,w2,w5,au,fixed,fixed67,lf,bad,cm,isrc,zp,ma]
    ·rcases lt_or_ge (u) (1) with csplit1|csplit1
     ·rcases lt_or_ge (e) (1) with csplit6|csplit6
      ·rcases lt_or_ge (w) (86) with csplit20|csplit20
       ·linarith only[un,ii,an,cz,we,au,floor,fixed67,lf,bad,gh,isrc,zp,ma,csplit20]
       ·rcases lt_or_ge (((r-e)/2)) (22) with csplit15|csplit15
        ·linarith only[nv,stepR,w2,isrc,csplit6,csplit20,csplit15]
        ·rcases lt_or_ge (k) (70) with csplit33|csplit33
         ·linarith only[nv,stepR,w5,isrc,ma,csplit6,csplit33,csplit15]
         ·linarith only[ii,we,floor,fixed67,lf,bad,cm,isrc,zp,ma,csplit1,csplit6,csplit20,csplit33]
      ·linarith only[nv,we,w2,w5,au,floor,fixed67,lf,bad,cm,zp,ma,csplit1,csplit6]
     ·rcases lt_or_ge (k) (70) with csplit33|csplit33
      ·rcases lt_or_ge (i) (1) with csplit4|csplit4
       ·linarith only[nv,en,we,w5,au,ma,csplit1,csplit4,csplit33]
       ·linarith only[nv,we,w5,au,floor,fixed67,lf,bad,cm,isrc,zp,ma,csplit1,csplit4]
      ·linarith only[ii,cz,we,au,uv,floor,fixed67,lf,bad,cm,isrc,zp,ma,csplit1,csplit33]
  ·rcases fixed with fixed|fixed
   ·rcases lit0 with lit0|lit0|lit0
    ·linarith only[fixed,lit0]
    ·linarith only[ut,en,we,w2,w5,au,fixed,lit0,lf,bad,cm,isrc,zp,ma]
    ·linarith only[ut,en,we,w2,w5,uv,fixed,lit0,lf,bad,cm,isrc,zp,ma]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,en,we,w2,w5,au,fixed,fixed67,lf,bad,cm,isrc,zp,ma]
    ·linarith only[nv,en,we,w2,w5,au,floor,fixed67,lf,bad,cm,isrc,zp,ma]

set_option maxHeartbeats 85000000 in
theorem quoteM640skipmidx72 {sel:FifthJet.Trial} : TriEligible72 .e sel 64 ⟨1000011000,1000011000,-1221438699,56348392,645077020,-701424331,-102212611,0,39888255,1244328960,27143334,39546787,-334586546,10,31886168,11491777,19174116⟩ 0 0:=by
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
  have hpos:(0:ℤ)<64:=by omega
  obtain ⟨ez,ezr,erz,kz,kwz,tight,_⟩:=h.noG zero
  obtain ⟨s0,hz,g0,n0,v0⟩:=zero
  have z0:=h.pay.zero rfl
  have za0:=h.pay.litZ rfl
  unfold Light54.SZ at za0
  have zeroC:=triZero72 hpos cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,firstTrial72,minusTrial72,jetSpec72,skipSpec] at zeroC
  have zero67:=h.zero67
  have zero67plus:=h.zero67plus
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have large:8*k-4*w-34-31*i≤0∨5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u):=by clear * - f2;omega
  have fZ:T≤0∨2≤T:=by clear * - pl;omega
  have zpay:1≤T∨8*k-4*w-34-31*i+a+e≤ -1∨5*(8*k-4*w+a+e)-40*r+10*a-2≤3*(p+34+31*i):=by clear * - pl z0;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000011000)*(i-b)+(1000011000)*b+(-1221438699)*v+(56348392)*k+(645077020)*(r-u)+(-701424331)*e+(-102212611)*(w-u)+(39888255)*c+(27143334)*p+(39546787)*T+(10)*z+(31886168)*L+(11491777)*xT+(19174116)*yT):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·linarith only[un,ut,ii,nv,hs,cz,pn,bad,zp,ezr,erz,zeroC]
  ·rcases fZ with fZ|fZ
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fZ,zpay]
    ·linarith only[ut,nv,en,cz,hz,tight,pn,lf,xf,bad,fZ,zpay,zp,ez,zeroC]
    ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
     ·linarith only[fZ,zero67plus]
     ·linarith only[un,ut,ii,en,lim,cz,lf,xf,bad,zpay,zero67plus,zp,ez,ezr,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fZ,zero67]
      ·linarith only[un,ut,ii,hiv,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,ii,nv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,ii,nv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fZ,za]
       ·linarith only[un,ut,hiv,en,lim,cz,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,hiv,en,cz,hz,lf,xf,bad,fZ,za,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,en,lim,cz,floor,lf,xf,bad,fZ,zero67plus,zp,erz,zeroC]
     ·linarith only[ut,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fZ,zero67]
      ·linarith only[un,ut,ii,hiv,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,hiv,en,cz,hz,lf,xf,bad,fZ,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,rn,en,cz,tight,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fZ,za]
       ·linarith only[un,ut,hiv,en,lim,cz,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,hiv,en,cz,hz,lf,xf,bad,fZ,za,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,fZ]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
     ·linarith only[nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fixed,zpay]
    ·linarith only[ut,nv,en,cz,hz,tight,pn,fixed,lf,xf,bad,zpay,zp,ez,zeroC]
    ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
     ·linarith only[fixed,zero67]
     ·linarith only[un,ut,ii,hiv,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
     ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,xf,bad,zpay,zero67,zp,erz,zeroC]
     ·linarith only[ut,hiv,rn,en,lim,cz,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,cz,tight,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
    ·linarith only[nv,rn,cz,hz,tight,pn,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases large with large|large
    ·linarith only[ut,nv,en,cz,tight,floor,fixed,lf,xf,bad,large,zp,ez,erz,zeroC]
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[ut,nv,en,cz,tight,pn,fixed,lf,xf,bad,zpay,zp,ez,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,cz,tight,lf,xf,bad,zpay,zp,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
    ·linarith only[nv,rn,cz,hz,tight,pn,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·linarith only[ut,ii,cz,pn,uk,uv,lf,xf,bad,zp,ez,kz,kwz,zeroC]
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
  have hpos:(0:ℤ)<64:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have stepD:k-r+w=16*((k-r+w)/16):=by clear * - div;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have gdiv:g=64*(g/64):=by clear * - hg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have large:8*k-4*w-34-31*i≤0∨5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u):=by clear * - f2;omega
  have f0x:2*64≤g∨4*(k-r+w)≤64-1∨64+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000011000)*(i-b)+(1000011000)*b+(-1221438699)*v+(56348392)*k+(645077020)*(r-u)+(-701424331)*e+(-102212611)*(w-u)+(39888255)*c+(1244328960)*e+(27143334)*p+(39546787)*T+(-334586546)*g+(10)*z+(31886168)*L+(11491777)*xT+(19174116)*yT):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fy with fy|fy|fy|fy|fy
   ·rcases lt_or_ge (((k-r+w)/16)) (-46) with csplit0|csplit0
    ·rcases fixed with fixed|fixed
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (((k-r+w)/16)) (-48) with csplit1|csplit1
       ·rcases large with large|large
        ·linarith only[ut,nv,hiv,ki,an,stepD,isrc,uk,floor,lf,xf,bad,large,cm,ff,zp,fy,csplit1]
        ·linarith only[un,hiv,an,stepD,hv,isrc,uk,floor,fixed,lf,xf,bad,large,cm,ff,zp,fy,csplit1]
       ·linarith only[ut,hiv,ki,an,cz,stepD,hv,isrc,uk,floor,lf,xf,bad,gh,ff,zp,fy,csplit1]
      ·rcases lt_or_ge (v) (1) with csplit2|csplit2
       ·rcases lt_or_ge (((k-r+w)/16)) (-48) with csplit1|csplit1
        ·rcases large with large|large
         ·linarith only[ut,nv,hiv,ki,an,stepD,isrc,uk,floor,lf,xf,bad,large,cm,ff,zp,fy,csplit1]
         ·linarith only[un,hiv,stepD,hv,isrc,uk,floor,fixed,lf,xf,bad,large,cm,ff,zp,fy,csplit2,csplit1]
        ·linarith only[ut,hiv,ki,cz,stepD,hv,isrc,uk,floor,lf,xf,bad,gh,ff,zp,fy,csplit2,csplit1]
       ·rcases lt_or_ge ((g/64)) (2) with csplit3|csplit3
        ·rcases lt_or_ge (((r-e)/2)) (64) with csplit7|csplit7
         ·linarith only[hiv,eu,stepR,gh,ff,csplit2,csplit7]
         ·rcases lt_or_ge (w) (-624) with csplit4|csplit4
          ·rcases large with large|large
           ·linarith only[un,nv,hiv,uk,large,csplit4]
           ·rcases lt_or_ge (((k-r+w)/16)) (-48) with csplit1|csplit1
            ·linarith only[un,ii,hiv,stepD,isrc,au,uk,floor,fixed,lf,xf,bad,large,gdiv,cm,zp,fy,csplit3,csplit1]
            ·linarith only[ut,ii,hiv,ki,stepR,stepD,isrc,au,uk,floor,lf,xf,bad,gdiv,cm,zp,fy,csplit3,csplit1,csplit7]
          ·linarith only[ut,ii,hiv,ki,stepR,isrc,au,uk,floor,lf,xf,bad,cm,ff,zp,fy,csplit4,csplit7]
        ·linarith only[ii,hiv,ki,isrc,au,uk,floor,fixed,lf,xf,bad,rb,gdiv,cm,ff,zp,fy,csplit3]
     ·linarith only[ii,hiv,ki,cz,stepD,isrc,au,uk,floor,fixed,lf,xf,bad,gh,ff,zp,fy,csplit0]
    ·linarith only[un,ut,ii,hiv,cz,stepD,isrc,au,uk,floor,lf,xf,bad,gh,ff,zp,fy,csplit0]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy]
   ·linarith only[ut,nb,so,en,cz,we,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy]
   ·linarith only[ut,ii,hiv,cz,we,isrc,au,uv,floor,lf,xf,bad,gh,ff,zp,fy]
  ·rcases fy with fy|fy|fy|fy|fy
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,xf,bad,gh,ff,zp,fy]
   ·rcases fx with fx|fx|fx
    ·rcases f0x with f0x|f0x|f0x|f0x
     ·linarith only[ut,nb,so,an,en,isrc,pn,au,floor,lf,xf,bad,cm,ff,fx,zp,f0x,fy]
     ·linarith only[ut,nb,so,ii,an,en,cz,isrc,pn,au,lf,xf,bad,gh,ff,zp,f0x,fy]
     ·linarith only[fx,f0x]
     ·linarith only[ut,nb,so,ii,an,en,cz,isrc,pn,au,lf,bad,gh,ff,fx,zp,f0x,fy]
    ·linarith only[fx,fy]
    ·linarith only[fx,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[fx,fy]
    ·linarith only[ut,nb,so,ii,an,en,cz,isrc,pn,au,xf,bad,gh,ff,fx,zp,fy]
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
  have hpos:(0:ℤ)<64:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000011000)*(i-b)+(1000011000)*b+(-1221438699)*v+(56348392)*k+(645077020)*(r-u)+(-701424331)*e+(-102212611)*(w-u)+(39888255)*c+(1244328960)*e+(27143334)*p+(39546787)*T+(-334586546)*g+(10)*z+(31886168)*L+(11491777)*xT+(19174116)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,nw,nl,zp,nm,ml,mx,my,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,mx,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[nb,so,rn,en,cz,isrc,pn,au,uv,floor,bad,rb,gh,nw,zp,nm,ml,mx,mz]
  ·rcases mg with mg|mg
   ·rcases my with my|my
    ·rcases mz with mz|mz|mz|mz|mz
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mx,mz]
     ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,mx,mz]
     ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,nw,zp,nm,ml,mx,mg,mz]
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
     ·linarith only[un,ut,nb,so,ii,rn,isrc,pn,ue,bad,cm,nw,zp,mg,my,mz]
     ·linarith only[un,ut,nb,so,ii,rn,cz,isrc,pn,ue,bad,nw,zp,nm,mg,my,mz]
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
  have hpos:(0:ℤ)<64:=by omega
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
  have dbl:g≤64∨3*64≤g∨4*(k-r+w)≤9*64∨4*(k-r+w)=10*64∧0≤L∨11*64≤4*(k-r+w):=by clear * - hb2 hg bucket;omega
  have trp:g≤2*64∨4*64≤g∨4*(k-r+w)≤15*64∨4*(k-r+w)=16*64∧0≤L∧ -64≤xT∨17*64≤4*(k-r+w):=by clear * - hb3 hg bucket;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000011000)*(i-b)+(1000011000)*b+(-1221438699)*v+(56348392)*k+(645077020)*(r-u)+(-701424331)*e+(-102212611)*(w-u)+(39888255)*c+(1244328960)*e+(27143334)*p+(39546787)*T+(-334586546)*g+(10)*z+(31886168)*L+(11491777)*xT+(19174116)*yT):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[fixed67,lit0]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (((k-r+w)/16)) (22) with csplit1|csplit1
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[dbl,ma]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[dbl,trp]
         ·linarith only[nb,so,ii,an,en,stepD,hv,we,pn,au,lit0,lf,xf,bad,cm,trp,zp,ma,csplit1]
         ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,lf,xf,bad,cm,isrc,dbl,trp,zp,ma]
         ·linarith only[nb,so,ii,nv,en,we,w2,pn,au,lit0,bad,cm,dbl,trp,zp,ma]
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·rcases lt_or_ge ((g/64)) (4) with csplit3|csplit3
           ·linarith only[nv,en,we,w2,w5,floor,fixed,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit3]
           ·linarith only[nb,so,ii,an,en,stepD,hv,we,pn,au,lit0,lf,xf,bad,gdiv,cm,zp,ma,csplit3,csplit1]
          ·rcases lt_or_ge ((g/64)) (4) with csplit3|csplit3
           ·linarith only[ii,en,we,w5,au,floor,fixed,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit3]
           ·linarith only[ut,nb,so,ii,en,stepD,hv,we,pn,au,lf,xf,bad,gdiv,cm,zp,ma,csplit0,csplit3,csplit1]
        ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,lf,xf,bad,cm,isrc,dbl,zp,ma]
        ·linarith only[nb,so,ii,an,en,hv,we,pn,au,lit0,xf,bad,cm,dbl,zp,ma]
        ·rcases lt_or_ge ((c/128)) (1) with csplit7|csplit7
         ·linarith only[cm,cdiv,ma,csplit7]
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·rcases lt_or_ge ((g/64)) (3) with csplit4|csplit4
           ·rcases lt_or_ge (i) (1) with csplit6|csplit6
            ·rcases lt_or_ge (k) (91) with csplit10|csplit10
             ·linarith only[nv,w2,w5,gdiv,isrc,dbl,csplit4,csplit6,csplit10]
             ·rcases lt_or_ge (((k-r+w)/16)) (12) with csplit11|csplit11
              ·linarith only[ii,an,en,stepD,hv,we,au,floor,fixed67,lf,xf,bad,gdiv,cdiv,zp,ma,csplit4,csplit7,csplit10,csplit11]
              ·linarith only[ii,nv,en,stepD,we,w2,w5,floor,fixed67,lf,xf,bad,gdiv,cdiv,zp,ma,csplit0,csplit4,csplit7,csplit11]
            ·linarith only[nv,we,w2,w5,pn,fixed67,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit0,csplit4,csplit6,csplit7]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit4]
            ·linarith only[nb,so,ii,an,en,stepD,hv,we,pn,au,lit0,lf,xf,bad,cm,trp,zp,ma,csplit1]
            ·linarith only[nb,so,ii,an,en,hv,we,pn,au,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit4]
            ·linarith only[nb,so,ii,nv,en,we,w2,pn,au,lit0,bad,cm,trp,zp,ma,csplit0]
            ·rcases lt_or_ge ((g/64)) (4) with csplit3|csplit3
             ·linarith only[nv,en,we,w2,w5,floor,fixed,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit3]
             ·linarith only[nb,so,ii,an,en,stepD,hv,we,pn,au,lit0,lf,xf,bad,gdiv,cm,zp,ma,csplit3,csplit1]
          ·rcases lt_or_ge ((g/64)) (3) with csplit4|csplit4
           ·rcases lt_or_ge (k) (91) with csplit10|csplit10
            ·rcases lt_or_ge ((T/4)) (10) with csplit8|csplit8
             ·linarith only[ii,en,hv,we,w5,au,tu,fixed67,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit0,csplit4,csplit7,csplit8]
             ·rcases lt_or_ge (i) (1) with csplit6|csplit6
              ·linarith only[nv,en,we,w5,au,gdiv,dbl,csplit0,csplit4,csplit6,csplit10]
              ·linarith only[nb,so,hv,we,w5,pn,au,tu,lf,xf,bad,gdiv,cdiv,isrc,zp,ma,csplit0,csplit4,csplit7,csplit8,csplit6]
            ·rcases lt_or_ge ((T/4)) (11) with csplit13|csplit13
             ·linarith only[ii,en,hv,we,w5,au,tu,fixed67,lf,xf,bad,gdiv,cdiv,zp,ma,csplit0,csplit4,csplit7,csplit13,csplit10]
             ·rcases lt_or_ge (((k-r+w)/16)) (12) with csplit11|csplit11
              ·linarith only[ii,en,stepD,hv,we,au,tu,floor,fixed67,lf,xf,bad,cdiv,zp,ma,csplit0,csplit7,csplit13,csplit11,csplit10]
              ·linarith only[ii,en,stepD,we,w5,au,floor,fixed67,lf,xf,bad,gdiv,cdiv,isrc,zp,ma,csplit0,csplit4,csplit7,csplit11]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit4]
            ·linarith only[ut,nb,so,ii,en,stepD,we,pn,au,fixed,lf,xf,bad,cm,trp,zp,ma,csplit0,csplit1]
            ·linarith only[ut,nb,so,ii,en,hv,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit4]
            ·linarith only[nb,so,ii,en,we,w5,pn,au,fixed,bad,cm,isrc,trp,zp,ma,csplit0]
            ·rcases lt_or_ge ((g/64)) (4) with csplit3|csplit3
             ·linarith only[ii,en,we,w5,au,floor,fixed,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit3]
             ·linarith only[ut,nb,so,ii,en,stepD,hv,we,pn,au,lf,xf,bad,gdiv,cm,zp,ma,csplit0,csplit3,csplit1]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases lt_or_ge ((g/64)) (5) with csplit2|csplit2
         ·linarith only[ii,nv,en,stepD,we,w2,pn,au,fixed,lf,xf,bad,gdiv,cm,zp,ma,csplit0,csplit1,csplit2]
         ·linarith only[ut,nb,so,ii,nv,en,we,w2,pn,au,lit0,lf,xf,bad,gdiv,cm,zp,ma,csplit2]
        ·linarith only[ut,nb,so,ii,en,stepD,hv,we,w5,pn,au,lf,xf,bad,cm,zp,ma,csplit0,csplit1]
      ·rcases tv with tv|tv
       ·linarith only[tv,lit0]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases dbl with dbl|dbl|dbl|dbl|dbl
         ·linarith only[dbl,ma]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[dbl,trp]
          ·linarith only[ii,en,hv,we,w2,pn,au,tv,fixed67,lf,xf,bad,cm,trp,zp,ma]
          ·linarith only[nb,so,ii,an,en,hv,we,pn,au,fixed67,lf,xf,bad,cm,dbl,trp,zp,ma]
          ·linarith only[ii,en,hv,we,w2,pn,au,tv,fixed67,bad,cm,trp,zp,ma]
          ·rcases lt_or_ge ((g/64)) (4) with csplit3|csplit3
           ·linarith only[nv,en,hv,we,w2,w5,floor,fixed67,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit3]
           ·linarith only[ii,en,hv,we,w2,pn,tv,fixed67,lf,xf,bad,gdiv,cm,zp,ma,csplit0,csplit3]
         ·linarith only[nb,so,ii,an,en,hv,we,pn,au,fixed67,lf,xf,bad,cm,dbl,zp,ma]
         ·linarith only[ii,en,hv,we,pn,au,tv,fixed67,xf,bad,cm,dbl,zp,ma]
         ·rcases lt_or_ge ((g/64)) (3) with csplit4|csplit4
          ·rcases lt_or_ge ((c/128)) (1) with csplit7|csplit7
           ·linarith only[cm,cdiv,ma,csplit7]
           ·rcases lt_or_ge (i) (1) with csplit6|csplit6
            ·rcases lt_or_ge (k) (91) with csplit10|csplit10
             ·linarith only[nv,en,w2,w5,gdiv,dbl,csplit4,csplit6,csplit10]
             ·linarith only[ii,en,hv,we,w2,w5,floor,fixed67,lf,xf,bad,gdiv,cdiv,zp,ma,csplit4,csplit0,csplit7,csplit10]
            ·linarith only[nv,we,w2,w5,pn,fixed67,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit4,csplit0,csplit7,csplit6]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit4]
           ·linarith only[ii,en,hv,we,w2,pn,au,tv,fixed67,lf,xf,bad,cm,trp,zp,ma]
           ·linarith only[ii,en,hv,we,pn,au,tv,fixed67,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit4]
           ·linarith only[ii,en,hv,we,w2,pn,au,tv,fixed67,bad,cm,trp,zp,ma]
           ·rcases lt_or_ge ((g/64)) (4) with csplit3|csplit3
            ·linarith only[nv,en,hv,we,w2,w5,floor,fixed67,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit3]
            ·linarith only[ii,en,hv,we,w2,pn,tv,fixed67,lf,xf,bad,gdiv,cm,zp,ma,csplit0,csplit3]
        ·linarith only[nv,hv,au,csplit0]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (((k-r+w)/16)) (22) with csplit1|csplit1
     ·rcases lt_or_ge ((g/64)) (4) with csplit3|csplit3
      ·rcases dbl with dbl|dbl|dbl|dbl|dbl
       ·linarith only[dbl,ma]
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[dbl,trp]
        ·linarith only[un,ut,nb,so,ii,en,stepD,hv,we,pn,au,lf,xf,bad,cm,trp,zp,ma,csplit1]
        ·linarith only[un,ut,nb,so,ii,en,hv,we,pn,au,lf,xf,bad,cm,dbl,trp,zp,ma]
        ·linarith only[ut,nb,so,ii,nv,en,we,w2,pn,au,bad,cm,dbl,trp,zp,ma]
        ·rcases fixed with fixed|fixed
         ·linarith only[ut,nv,en,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
         ·rcases fixed67 with fixed67|fixed67
          ·rcases lt_or_ge (i) (1) with csplit6|csplit6
           ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit6,csplit3]
           ·linarith only[ut,nv,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit6,csplit3]
          ·linarith only[ii,en,hv,we,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit3]
       ·linarith only[ut,nb,so,ii,an,en,we,pn,au,lf,xf,bad,cm,isrc,dbl,zp,ma]
       ·linarith only[ut,nb,so,ii,an,en,we,pn,au,xf,bad,cm,isrc,dbl,zp,ma]
       ·rcases lt_or_ge ((c/128)) (1) with csplit7|csplit7
        ·linarith only[cm,cdiv,ma,csplit7]
        ·rcases fixed with fixed|fixed
         ·rcases lt_or_ge ((g/64)) (3) with csplit4|csplit4
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases lt_or_ge (w) (171) with csplit32|csplit32
            ·linarith only[un,ut,ii,en,hv,we,au,lit0,lf,xf,bad,cdiv,dbl,zp,ma,csplit7,csplit32]
            ·linarith only[ut,ii,hv,we,w2,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit4,csplit7,csplit32]
           ·rcases lt_or_ge (e) (1) with csplit12|csplit12
            ·linarith only[ii,hv,lit2,csplit12]
            ·rcases lt_or_ge (i) (1) with csplit6|csplit6
             ·linarith only[ut,we,w2,w5,au,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit4,csplit12,csplit6,csplit7]
             ·linarith only[eu,hv,lit2,csplit6]
           ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit4,csplit7]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit4]
           ·linarith only[un,ut,nb,so,ii,en,stepD,hv,we,pn,au,lf,xf,bad,cm,trp,zp,ma,csplit1]
           ·linarith only[ut,nb,so,ii,an,en,we,pn,au,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit4]
           ·linarith only[ut,nb,so,ii,nv,en,we,w2,pn,au,fixed,bad,cm,trp,zp,ma]
           ·linarith only[ut,nv,en,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
         ·rcases fixed67 with fixed67|fixed67
          ·rcases lt_or_ge ((g/64)) (3) with csplit4|csplit4
           ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit4]
           ·rcases lt_or_ge (i) (1) with csplit6|csplit6
            ·rcases trp with trp|trp|trp|trp|trp
             ·linarith only[gdiv,trp,csplit4]
             ·linarith only[nb,so,ii,an,en,stepD,we,pn,au,fixed,fixed67,lf,xf,bad,cm,trp,zp,ma,csplit1]
             ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,fixed67,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit4]
             ·linarith only[ut,nb,so,ii,nv,en,we,w2,pn,au,fixed67,bad,cm,trp,zp,ma]
             ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit6,csplit3]
            ·rcases trp with trp|trp|trp|trp|trp
             ·linarith only[gdiv,trp,csplit4]
             ·linarith only[ut,nb,so,nv,an,we,w2,pn,au,lf,xf,bad,cm,isrc,trp,zp,ma,csplit6]
             ·linarith only[ut,nb,so,nv,an,we,pn,au,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit6,csplit4]
             ·linarith only[ut,nb,so,nv,en,we,w2,pn,au,fixed67,bad,cm,trp,zp,ma,csplit6]
             ·linarith only[ut,nv,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit6,csplit3]
          ·rcases lt_or_ge ((g/64)) (3) with csplit4|csplit4
           ·rcases lt_or_ge (u) (1) with csplit0|csplit0
            ·linarith only[ii,nv,en,we,w2,w5,fixed67,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit4,csplit0,csplit7]
            ·linarith only[en,hv,we,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit4,csplit0,csplit7]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit4]
            ·linarith only[nb,so,ii,an,en,stepD,hv,we,pn,au,fixed,lf,xf,bad,cm,trp,zp,ma,csplit1]
            ·linarith only[nb,so,ii,an,en,hv,we,pn,au,fixed,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit4]
            ·linarith only[ut,nb,so,ii,en,we,w2,w5,pn,au,fixed,bad,cm,trp,zp,ma]
            ·linarith only[ii,en,hv,we,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit3]
      ·linarith only[ut,nb,so,ii,an,en,stepD,hv,we,pn,au,lf,xf,bad,gdiv,cm,zp,ma,csplit3,csplit1]
     ·rcases lt_or_ge (i) (1) with csplit6|csplit6
      ·rcases lt_or_ge ((g/64)) (5) with csplit2|csplit2
       ·linarith only[ut,en,stepD,hv,we,w2,w5,au,lit0,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit1,csplit2]
       ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,gdiv,cm,zp,ma,csplit2]
      ·linarith only[ut,nb,so,nv,stepD,we,w2,w5,pn,au,lf,xf,bad,cm,isrc,zp,ma,csplit1,csplit6]
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge ((g/64)) (4) with csplit3|csplit3
      ·rcases dbl with dbl|dbl|dbl|dbl|dbl
       ·linarith only[dbl,ma]
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[dbl,trp]
        ·linarith only[ut,ii,hv,we,w2,pn,fixed,lit0,lf,xf,bad,cm,isrc,trp,zp,ma]
        ·linarith only[ut,nb,so,ii,an,en,we,pn,au,lf,xf,bad,cm,isrc,dbl,trp,zp,ma]
        ·linarith only[ut,ii,hv,we,w2,pn,au,bad,cm,isrc,dbl,trp,zp,ma]
        ·linarith only[ut,nv,en,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
       ·linarith only[ut,nb,so,ii,an,en,we,pn,au,lf,xf,bad,cm,isrc,dbl,zp,ma]
       ·linarith only[ut,nb,so,ii,hv,we,pn,au,xf,bad,cm,isrc,dbl,zp,ma]
       ·rcases lt_or_ge ((c/128)) (1) with csplit7|csplit7
        ·linarith only[cm,cdiv,ma,csplit7]
        ·rcases lt_or_ge (v) (1) with csplit38|csplit38
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·rcases lt_or_ge ((g/64)) (3) with csplit4|csplit4
           ·linarith only[ut,ii,en,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit38,csplit4,csplit7]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit4]
            ·linarith only[ut,ii,en,hv,we,pn,fixed,lit0,lf,xf,bad,cm,trp,zp,ma,csplit38]
            ·linarith only[ut,ii,en,hv,we,pn,fixed,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit38,csplit4]
            ·linarith only[ut,ii,en,hv,we,pn,au,lit0,bad,cm,trp,zp,ma,csplit38]
            ·linarith only[ut,ii,en,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit38,csplit3]
          ·rcases lt_or_ge (i) (1) with csplit6|csplit6
           ·rcases lt_or_ge (e) (1) with csplit12|csplit12
            ·linarith only[ii,lit2,csplit38,csplit12]
            ·rcases lt_or_ge ((g/64)) (3) with csplit4|csplit4
             ·linarith only[ut,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit38,csplit6,csplit12,csplit4,csplit7]
             ·rcases trp with trp|trp|trp|trp|trp
              ·linarith only[gdiv,trp,csplit4]
              ·linarith only[ut,ii,hv,we,pn,au,lit0,lf,xf,bad,cm,trp,zp,ma,csplit38,csplit12]
              ·linarith only[ut,ii,hv,we,pn,fixed,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit38,csplit12,csplit4]
              ·linarith only[ut,ii,hv,we,w2,pn,au,lit0,bad,cm,trp,zp,ma,csplit38,csplit12]
              ·linarith only[ut,hv,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit38,csplit6,csplit12,csplit3]
           ·linarith only[eu,lit2,csplit38,csplit6]
          ·rcases lt_or_ge ((g/64)) (3) with csplit4|csplit4
           ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit4,csplit7]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit4]
            ·linarith only[ut,ii,en,hv,we,w2,au,lit2,lf,xf,bad,cm,isrc,trp,zp,ma]
            ·linarith only[ut,ii,en,hv,we,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit4]
            ·linarith only[ut,nb,so,ii,an,en,hv,we,w2,au,lit2,bad,cm,trp,zp,ma]
            ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
         ·rcases lt_or_ge ((g/64)) (3) with csplit4|csplit4
          ·linarith only[ut,ii,hv,we,w2,au,lit0,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit38,csplit4,csplit7]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit4]
           ·linarith only[ut,ii,hv,we,w2,pn,au,lf,xf,bad,cm,isrc,trp,zp,ma,csplit38]
           ·linarith only[ut,nb,so,ii,hv,we,pn,au,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit4]
           ·linarith only[ut,ii,hv,we,w2,pn,au,bad,cm,isrc,trp,zp,ma,csplit38]
           ·linarith only[ut,ii,hv,we,w2,au,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit38,csplit3]
      ·rcases lt_or_ge (v) (1) with csplit38|csplit38
       ·linarith only[ut,ii,en,hv,we,pn,fixed,lit0,lf,xf,bad,gdiv,cm,zp,ma,csplit38,csplit3]
       ·linarith only[ut,ii,hv,we,w2,pn,au,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit38,csplit3]
     ·rcases fixed67 with fixed67|fixed67
      ·rcases dbl with dbl|dbl|dbl|dbl|dbl
       ·linarith only[dbl,ma]
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[dbl,trp]
        ·linarith only[nb,so,ii,an,en,hv,we,w2,au,fixed,fixed67,lf,xf,bad,cm,trp,zp,ma]
        ·linarith only[nb,so,ii,an,en,hv,we,au,fixed,fixed67,lf,xf,bad,cm,dbl,trp,zp,ma]
        ·linarith only[nb,so,ii,an,en,hv,we,w2,au,fixed,fixed67,bad,cm,trp,zp,ma]
        ·linarith only[ut,ii,en,hv,we,w2,fixed,fixed67,lf,xf,bad,cm,isrc,trp,zp,ma]
       ·linarith only[nb,so,ii,an,en,hv,we,au,fixed,fixed67,lf,xf,bad,cm,dbl,zp,ma]
       ·linarith only[un,nb,so,ii,hv,we,au,fixed,fixed67,xf,bad,cm,isrc,dbl,zp,ma]
       ·rcases lt_or_ge ((g/64)) (3) with csplit4|csplit4
        ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit4]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit4]
         ·linarith only[nb,so,ii,an,en,hv,we,w2,au,fixed,fixed67,lf,xf,bad,cm,trp,zp,ma]
         ·linarith only[nb,so,ii,hv,we,au,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit4]
         ·linarith only[nb,so,ii,an,en,hv,we,w2,au,fixed,fixed67,bad,cm,trp,zp,ma]
         ·linarith only[ut,ii,en,hv,we,w2,fixed,fixed67,lf,xf,bad,cm,isrc,trp,zp,ma]
      ·rcases tv with tv|tv
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[dbl,ma]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[dbl,trp]
         ·linarith only[nb,so,ii,an,en,hv,we,w2,au,tv,fixed,lf,xf,bad,cm,trp,zp,ma]
         ·linarith only[nb,so,ii,an,en,hv,we,au,tv,fixed,lf,xf,bad,cm,dbl,trp,zp,ma]
         ·linarith only[nb,so,ii,an,en,hv,we,w2,au,tv,fixed,bad,cm,trp,zp,ma]
         ·linarith only[ut,ii,en,hv,we,w2,tv,fixed,lf,xf,bad,cm,isrc,trp,zp,ma]
        ·linarith only[nb,so,ii,an,en,hv,we,au,tv,fixed,lf,xf,bad,cm,dbl,zp,ma]
        ·linarith only[un,nb,so,ii,hv,we,au,tv,fixed,xf,bad,cm,isrc,dbl,zp,ma]
        ·rcases lt_or_ge ((g/64)) (3) with csplit4|csplit4
         ·rcases lt_or_ge (i) (1) with csplit6|csplit6
          ·linarith only[ut,en,hv,w2,w5,tv,fixed,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit6,csplit4]
          ·linarith only[ut,nv,hv,w2,w5,tv,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit6,csplit4]
         ·rcases lt_or_ge (v) (1) with csplit38|csplit38
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit4]
           ·linarith only[nb,so,ii,an,en,hv,we,w2,au,tv,fixed,lf,xf,bad,cm,trp,zp,ma]
           ·linarith only[ut,ii,en,hv,we,tv,fixed,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit38,csplit4]
           ·linarith only[nb,so,ii,an,en,hv,we,w2,au,tv,fixed,bad,cm,trp,zp,ma]
           ·linarith only[ut,ii,en,hv,we,w2,tv,fixed,lf,xf,bad,cm,trp,zp,ma,csplit38]
          ·linarith only[ii,hv,we,w2,au,tv,fixed,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit38,csplit4]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases dbl with dbl|dbl|dbl|dbl|dbl
         ·linarith only[dbl,ma]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[dbl,trp]
          ·linarith only[ii,en,hv,we,w2,au,tv,fixed67,lit0,lf,xf,bad,cm,trp,zp,ma]
          ·linarith only[nb,so,ii,an,en,hv,we,pn,au,fixed67,lf,xf,bad,cm,dbl,trp,zp,ma]
          ·linarith only[ii,en,hv,we,w2,pn,au,tv,fixed67,bad,cm,trp,zp,ma]
          ·rcases lt_or_ge ((g/64)) (4) with csplit3|csplit3
           ·linarith only[ii,en,hv,we,w2,w5,fixed67,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit3]
           ·linarith only[ii,en,hv,we,w2,tv,fixed67,lit0,lf,xf,bad,gdiv,cm,zp,ma,csplit0,csplit3]
         ·linarith only[nb,so,ii,an,en,hv,we,pn,au,fixed67,lf,xf,bad,cm,dbl,zp,ma]
         ·linarith only[ii,en,hv,we,pn,au,tv,fixed67,xf,bad,cm,dbl,zp,ma]
         ·rcases lt_or_ge ((g/64)) (3) with csplit4|csplit4
          ·rcases lt_or_ge ((T/4)) (1) with csplit5|csplit5
           ·linarith only[nv,en,hv,w2,w5,tu,fixed,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit4,csplit0,csplit5]
           ·rcases lt_or_ge ((c/128)) (1) with csplit7|csplit7
            ·linarith only[cm,cdiv,ma,csplit7]
            ·linarith only[ii,en,hv,we,w2,w5,fixed67,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit4,csplit0,csplit7]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit4]
           ·linarith only[ii,en,hv,we,w2,au,tv,fixed67,lit0,lf,xf,bad,cm,trp,zp,ma]
           ·linarith only[ii,en,hv,we,pn,au,tv,fixed67,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit4]
           ·linarith only[ii,en,hv,we,w2,pn,au,tv,fixed67,bad,cm,trp,zp,ma]
           ·rcases lt_or_ge ((g/64)) (4) with csplit3|csplit3
            ·linarith only[ii,en,hv,we,w2,w5,fixed67,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit3]
            ·linarith only[ii,en,hv,we,w2,tv,fixed67,lit0,lf,xf,bad,gdiv,cm,zp,ma,csplit0,csplit3]
        ·linarith only[nv,hv,au,csplit0]
   ·rcases lt_or_ge (((k-r+w)/16)) (22) with csplit1|csplit1
    ·rcases lt_or_ge ((g/64)) (4) with csplit3|csplit3
     ·rcases dbl with dbl|dbl|dbl|dbl|dbl
      ·linarith only[dbl,ma]
      ·rcases trp with trp|trp|trp|trp|trp
       ·linarith only[dbl,trp]
       ·linarith only[ut,nb,so,ii,an,en,stepD,we,pn,au,lf,xf,bad,cm,isrc,trp,zp,ma,csplit1]
       ·linarith only[ut,nb,so,ii,an,en,we,pn,au,lit0,lf,xf,bad,cm,dbl,trp,zp,ma]
       ·linarith only[ut,nb,so,ii,nv,en,we,w2,pn,au,bad,cm,dbl,trp,zp,ma]
       ·rcases fixed with fixed|fixed
        ·linarith only[ut,ii,we,w2,w5,uv,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
        ·rcases hv with hv|hv
         ·linarith only[en,hv,we,w5,au,uv,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[ut,ii,en,hv,we,w2,fixed,fixed67,lf,xf,bad,cm,isrc,trp,zp,ma]
          ·rcases lt_or_ge (u) (1) with csplit0|csplit0
           ·linarith only[ii,en,hv,we,w2,w5,fixed67,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit3]
           ·linarith only[nv,hv,au,csplit0]
      ·linarith only[ut,nb,so,ii,an,en,we,pn,au,lit0,lf,xf,bad,cm,dbl,zp,ma]
      ·linarith only[un,ut,nb,so,ii,en,we,pn,au,xf,bad,cm,isrc,dbl,zp,ma]
      ·rcases lt_or_ge ((c/128)) (1) with csplit7|csplit7
       ·linarith only[cm,cdiv,ma,csplit7]
       ·rcases fixed with fixed|fixed
        ·rcases lt_or_ge ((g/64)) (3) with csplit4|csplit4
         ·rcases hv with hv|hv
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases lt_or_ge (e) (1) with csplit12|csplit12
            ·linarith only[ut,ii,hv,we,w2,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit4,csplit12,csplit7]
            ·rcases lt_or_ge (i) (1) with csplit6|csplit6
             ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit4,csplit12,csplit6,csplit7]
             ·linarith only[ut,eu,hv,we,w2,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit4,csplit6,csplit7]
           ·rcases lt_or_ge (e) (1) with csplit12|csplit12
            ·linarith only[ii,hv,lit2,csplit12]
            ·rcases lt_or_ge (i) (1) with csplit6|csplit6
             ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit4,csplit12,csplit6,csplit7]
             ·linarith only[eu,hv,lit2,csplit6]
           ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit4,csplit7]
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases lt_or_ge (e) (1) with csplit12|csplit12
            ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit4,csplit12,csplit7]
            ·rcases lt_or_ge (i) (1) with csplit6|csplit6
             ·rcases lt_or_ge (v) (1) with csplit38|csplit38
              ·linarith only[ut,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit4,csplit12,csplit6,csplit38,csplit7]
              ·linarith only[ut,ii,hv,we,w2,au,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit4,csplit12,csplit38,csplit7]
             ·linarith only[ut,hiv,eu,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit4,csplit6,csplit7]
           ·rcases lt_or_ge (e) (1) with csplit12|csplit12
            ·linarith only[ii,lit2,isrc,csplit12]
            ·rcases lt_or_ge (i) (1) with csplit6|csplit6
             ·rcases lt_or_ge (v) (1) with csplit38|csplit38
              ·linarith only[ut,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit4,csplit12,csplit6,csplit38,csplit7]
              ·linarith only[ut,ii,hv,we,w2,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit4,csplit12,csplit38,csplit7]
             ·linarith only[hiv,eu,lit2,csplit6]
           ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit4,csplit7]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit4]
          ·linarith only[ut,nb,so,ii,an,en,stepD,we,pn,au,lf,xf,bad,cm,isrc,trp,zp,ma,csplit1]
          ·linarith only[ut,nb,so,ii,an,en,we,pn,au,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit4]
          ·linarith only[ut,nb,so,ii,nv,en,we,w2,pn,au,fixed,bad,cm,trp,zp,ma]
          ·linarith only[ut,ii,we,w2,w5,uv,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
        ·rcases lt_or_ge (u) (1) with csplit0|csplit0
         ·rcases lt_or_ge ((g/64)) (3) with csplit4|csplit4
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit4]
           ·rcases hv with hv|hv
            ·linarith only[ii,en,hv,we,w2,w5,fixed67,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit0,csplit4,csplit7]
            ·linarith only[ii,en,hv,we,w2,w5,fixed67,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit0,csplit4,csplit7]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit4]
           ·linarith only[un,nb,so,ii,an,en,stepD,we,pn,au,fixed,lf,xf,bad,cm,trp,zp,ma,csplit1]
           ·linarith only[un,nb,so,ii,an,en,we,pn,au,fixed,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit4]
           ·linarith only[ut,nb,so,ii,nv,en,we,w2,pn,au,bad,cm,trp,zp,ma,csplit0]
           ·linarith only[ii,we,w2,w5,uv,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit3]
         ·rcases lt_or_ge ((g/64)) (3) with csplit4|csplit4
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[ut,fixed67,csplit0]
           ·linarith only[ii,we,w5,au,uv,fixed67,lit0,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit0,csplit4,csplit7]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit4]
           ·linarith only[ut,nb,so,ii,en,stepD,we,pn,au,fixed,lf,xf,bad,cm,trp,zp,ma,csplit0,csplit1]
           ·linarith only[ut,nb,so,ii,en,we,pn,au,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit4]
           ·linarith only[nb,so,ii,en,we,w5,pn,au,fixed,bad,cm,isrc,trp,zp,ma,csplit0]
           ·linarith only[ii,we,w5,au,uv,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit3]
     ·linarith only[ut,nb,so,ii,an,en,stepD,we,pn,au,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit3,csplit1]
    ·rcases lt_or_ge ((g/64)) (5) with csplit2|csplit2
     ·linarith only[ut,ii,stepD,we,w2,w5,au,uv,lit0,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit1,csplit2]
     ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,gdiv,cm,zp,ma,csplit2]
  ·linarith only[ut,nb,so,nv,an,en,cz,wh,we,pn,au,bad,gh,zp,ma]
  ·linarith only[ut,nb,so,nv,an,cz,wh,we,pn,au,lf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,ii,an,en,cz,wh,we,pn,au,xf,bad,gh,zp,ma]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (w) (71) with csplit33|csplit33
    ·linarith only[un,ut,ii,an,cz,we,pn,au,lf,xf,bad,gh,isrc,zp,ma,csplit33]
    ·rcases lt_or_ge (u) (1) with csplit0|csplit0
     ·linarith only[ut,nb,so,nv,en,pn,lf,xf,bad,cm,isrc,zp,ma,csplit33,csplit0]
     ·linarith only[ut,nb,so,ii,en,cz,hv,we,pn,au,lf,xf,bad,gh,zp,ma,csplit0]
   ·linarith only[ut,nb,so,ii,cz,hv,we,pn,au,lf,xf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,bad,gh,isrc,zp,ma]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (k) (42) with csplit17|csplit17
    ·rcases lt_or_ge (i) (1) with csplit6|csplit6
     ·linarith only[nb,so,nv,an,we,gh,ma,csplit17,csplit6]
     ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit6]
    ·rcases lt_or_ge (u) (1) with csplit0|csplit0
     ·rcases lt_or_ge (((r-e)/2)) (23) with csplit16|csplit16
      ·linarith only[ut,ii,an,cz,stepR,hv,we,pn,au,lf,bad,gh,zp,ma,csplit17,csplit16]
      ·linarith only[ut,nb,so,ii,en,stepR,pn,lf,bad,cm,isrc,zp,ma,csplit0,csplit16]
     ·rcases lt_or_ge (w) (85) with csplit34|csplit34
      ·linarith only[ut,ii,en,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit0,csplit34]
      ·linarith only[ut,nb,so,nv,en,pn,ul,lf,bad,cm,isrc,zp,ma,csplit34]
   ·rcases lt_or_ge (k) (44) with csplit39|csplit39
    ·linarith only[hv,we,gh,ma,csplit39]
    ·rcases lt_or_ge (w) (83) with csplit40|csplit40
     ·linarith only[un,ut,ii,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit40]
     ·linarith only[hv,we,ma,csplit39,csplit40]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (k) (53) with csplit29|csplit29
      ·linarith only[nv,hiv,w2,w5,isrc,ma,csplit29]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·rcases lt_or_ge (w) (86) with csplit24|csplit24
        ·rcases lt_or_ge (((r-e)/2)) (22) with csplit20|csplit20
         ·rcases lt_or_ge ((T/4)) (24) with csplit25|csplit25
          ·linarith only[un,ii,an,cz,stepR,we,au,tu,fixed67,xf,bad,gh,zp,ma,csplit24,csplit25,csplit20]
          ·rcases lt_or_ge (e) (1) with csplit12|csplit12
           ·linarith only[an,stepR,we,gh,csplit24,csplit12,csplit20]
           ·linarith only[un,ii,cz,hv,we,au,tu,floor,xf,bad,gh,zp,ma,csplit24,csplit25,csplit12]
         ·rcases lt_or_ge (k) (55) with csplit26|csplit26
          ·linarith only[en,stepR,ma,csplit24,csplit26,csplit20]
          ·linarith only[ii,an,en,hv,we,au,floor,fixed67,xf,bad,cm,zp,ma,csplit26]
        ·rcases lt_or_ge (i) (1) with csplit6|csplit6
         ·rcases lt_or_ge (k) (54) with csplit22|csplit22
          ·rcases lt_or_ge (((r-e)/2)) (22) with csplit20|csplit20
           ·linarith only[stepR,w5,ma,csplit24,csplit6,csplit22,csplit20]
           ·linarith only[nv,stepR,w5,isrc,ma,csplit6,csplit22,csplit20]
          ·rcases lt_or_ge ((T/4)) (23) with csplit27|csplit27
           ·linarith only[ii,en,hv,we,tu,fixed67,xf,bad,cm,zp,ma,csplit0,csplit24,csplit22,csplit27]
           ·linarith only[ii,en,hv,we,tu,floor,xf,bad,cm,zp,ma,csplit0,csplit24,csplit22,csplit27]
         ·linarith only[hv,we,floor,fixed67,xf,bad,cm,isrc,zp,ma,csplit0,csplit24,csplit6,csplit29]
       ·rcases lt_or_ge (i) (1) with csplit6|csplit6
        ·rcases lt_or_ge (w) (87) with csplit21|csplit21
         ·linarith only[ii,nv,en,cz,we,au,floor,fixed67,xf,bad,gh,zp,ma,csplit0,csplit21]
         ·rcases lt_or_ge (k) (54) with csplit22|csplit22
          ·linarith only[nv,en,we,w5,au,ma,csplit0,csplit6,csplit22]
          ·rcases lt_or_ge ((T/4)) (23) with csplit27|csplit27
           ·linarith only[ii,en,hv,we,uv,tu,fixed67,xf,bad,cm,zp,ma,csplit22,csplit27,csplit21]
           ·linarith only[ii,en,hv,we,uv,tu,floor,xf,bad,cm,zp,ma,csplit22,csplit27,csplit21]
        ·linarith only[hv,we,au,floor,fixed67,xf,bad,cm,isrc,zp,ma,csplit0,csplit6,csplit29]
     ·rcases tv with tv|tv
      ·linarith only[tv,lit0]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·rcases lt_or_ge (w) (86) with csplit24|csplit24
        ·linarith only[ii,en,cz,hv,we,tv,floor,fixed67,xf,bad,gh,zp,ma,csplit0,csplit24]
        ·rcases lt_or_ge (i) (1) with csplit6|csplit6
         ·rcases lt_or_ge (k) (54) with csplit22|csplit22
          ·rcases lt_or_ge (((r-e)/2)) (22) with csplit20|csplit20
           ·linarith only[stepR,hv,we,w5,ma,csplit6,csplit22,csplit20]
           ·linarith only[en,stepR,hv,we,ma,csplit22,csplit20]
          ·linarith only[hv,we,ma,csplit22,csplit24]
         ·rcases lt_or_ge ((T/4)) (25) with csplit28|csplit28
          ·rcases lt_or_ge (w) (87) with csplit21|csplit21
           ·linarith only[cz,hv,we,tu,tv,fixed67,xf,bad,gh,isrc,zp,ma,csplit0,csplit6,csplit28,csplit21]
           ·linarith only[nv,hiv,hv,we,w5,isrc,ma,csplit21]
          ·rcases lt_or_ge (k) (53) with csplit29|csplit29
           ·linarith only[nv,hiv,w2,w5,isrc,ma,csplit29]
           ·linarith only[hv,we,tv,floor,fixed67,xf,bad,cm,isrc,zp,ma,csplit0,csplit6,csplit29]
       ·linarith only[nv,hv,au,csplit0]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (w) (86) with csplit24|csplit24
      ·rcases lt_or_ge (p) (195) with csplit35|csplit35
       ·rcases lt_or_ge (i) (1) with csplit6|csplit6
        ·linarith only[an,lit0,ma,csplit24,csplit35,csplit6]
        ·linarith only[un,ut,an,cz,we,au,lit0,xf,bad,gh,isrc,zp,ma,csplit24,csplit6]
       ·rcases lt_or_ge (k) (55) with csplit26|csplit26
        ·rcases lt_or_ge (((r-e)/2)) (22) with csplit20|csplit20
         ·linarith only[un,ut,ii,an,cz,stepR,we,au,xf,bad,gh,zp,ma,csplit24,csplit35,csplit20]
         ·linarith only[en,stepR,ma,csplit24,csplit26,csplit20]
        ·linarith only[ut,ii,en,hv,we,au,fixed,lit0,xf,bad,cm,zp,ma,csplit26]
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (e) (1) with csplit12|csplit12
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·linarith only[fixed,lit10]
         ·linarith only[we,lit10,lit2,ma,csplit24,csplit12]
         ·rcases lt_or_ge (p) (190) with csplit36|csplit36
          ·linarith only[ut,nv,we,fixed,lit10,lit2,xf,bad,cm,isrc,zp,ma,csplit12,csplit36]
          ·linarith only[ut,ii,hv,we,fixed,lit2,xf,bad,cm,zp,ma,csplit24,csplit12,csplit36]
         ·linarith only[ut,ii,hv,we,fixed,lit10,lit2,xf,bad,cm,zp,ma,csplit24,csplit12]
        ·rcases lt_or_ge (i) (1) with csplit6|csplit6
         ·rcases lt_or_ge (k) (54) with csplit22|csplit22
          ·linarith only[w5,ma,csplit24,csplit12,csplit6,csplit22]
          ·linarith only[ut,ii,hv,we,fixed,lit0,xf,bad,cm,zp,ma,csplit24,csplit12,csplit22]
         ·rcases lt_or_ge (p) (159) with csplit37|csplit37
          ·linarith only[ut,nv,hiv,eu,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit37]
          ·linarith only[ut,eu,hv,we,fixed,lit2,xf,bad,cm,zp,ma,csplit24,csplit6,csplit37]
       ·rcases lt_or_ge (e) (1) with csplit12|csplit12
        ·linarith only[ii,hv,lit2,csplit12]
        ·rcases lt_or_ge (i) (1) with csplit6|csplit6
         ·rcases lt_or_ge (k) (54) with csplit22|csplit22
          ·linarith only[w5,ma,csplit12,csplit6,csplit24,csplit22]
          ·linarith only[ut,ii,hv,we,fixed,lit0,xf,bad,cm,zp,ma,csplit12,csplit24,csplit22]
         ·linarith only[eu,hv,lit2,csplit6]
       ·linarith only[ut,nv,en,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[nv,an,en,w2,w5,au,fixed,fixed67,xf,bad,cm,isrc,zp,ma]
      ·linarith only[ii,en,hv,w2,w5,au,uv,fixed67,lit0,xf,bad,cm,zp,ma]
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (v) (1) with csplit38|csplit38
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (w) (86) with csplit24|csplit24
        ·linarith only[ut,ii,cz,hv,we,fixed,lit0,xf,bad,gh,isrc,zp,ma,csplit38,csplit24]
        ·rcases lt_or_ge (p) (159) with csplit37|csplit37
         ·linarith only[nv,hiv,eu,hv,we,lit0,lit2,ma,csplit37]
         ·rcases lt_or_ge (i) (1) with csplit6|csplit6
          ·linarith only[hv,we,w5,lit2,ma,csplit24,csplit6]
          ·linarith only[ut,hv,we,fixed,lit2,xf,bad,cm,isrc,zp,ma,csplit38,csplit37,csplit6]
       ·rcases lt_or_ge (e) (1) with csplit12|csplit12
        ·linarith only[ii,lit2,isrc,csplit12]
        ·rcases lt_or_ge (i) (1) with csplit6|csplit6
         ·rcases lt_or_ge (k) (54) with csplit22|csplit22
          ·linarith only[hv,we,w5,ma,csplit12,csplit6,csplit22]
          ·linarith only[ut,ii,hv,we,fixed,lit0,xf,bad,cm,zp,ma,csplit12,csplit38,csplit22]
         ·linarith only[hiv,eu,lit2,csplit6]
       ·linarith only[ut,nv,en,hv,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
      ·linarith only[ut,ii,hv,we,w2,fixed,lit0,xf,bad,cm,isrc,zp,ma,csplit38]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[nv,an,en,w2,w5,au,fixed,fixed67,xf,bad,cm,isrc,zp,ma]
      ·linarith only[ii,en,hv,we,w2,w5,au,fixed67,lit0,xf,bad,cm,zp,ma]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (w) (86) with csplit24|csplit24
      ·linarith only[un,ut,ii,en,cz,hv,we,au,lit0,xf,bad,gh,zp,ma,csplit24]
      ·rcases lt_or_ge (i) (1) with csplit6|csplit6
       ·rcases lt_or_ge (e) (1) with csplit12|csplit12
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit12,csplit24]
         ·linarith only[ii,hv,lit2,csplit12]
         ·linarith only[ut,nv,en,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·linarith only[fixed,lit10]
         ·rcases lt_or_ge (k) (54) with csplit22|csplit22
          ·linarith only[nv,w2,w5,ma,csplit12,csplit6,csplit22]
          ·linarith only[ut,ii,hv,we,fixed,lit0,lit10,xf,bad,cm,zp,ma,csplit12,csplit22]
         ·rcases lt_or_ge (k) (54) with csplit22|csplit22
          ·linarith only[nv,w2,w5,ma,csplit6,csplit12,csplit22]
          ·linarith only[ut,ii,hv,we,au,fixed,lit10,xf,bad,cm,zp,ma,csplit12,csplit22]
         ·rcases lt_or_ge (k) (54) with csplit22|csplit22
          ·linarith only[nv,w2,w5,ma,csplit12,csplit6,csplit22]
          ·linarith only[ut,ii,hv,we,w5,fixed,lit10,xf,bad,cm,zp,ma,csplit12,csplit22]
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·linarith only[fixed,lit10]
         ·rcases lt_or_ge (p) (159) with csplit37|csplit37
          ·linarith only[hiv,eu,hv,we,lit0,lit10,lit2,ma,csplit37]
          ·linarith only[ut,eu,hv,we,fixed,lit2,xf,bad,cm,zp,ma,csplit6,csplit37,csplit24]
         ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,cm,zp,ma,csplit6,csplit24]
         ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,cm,zp,ma,csplit6,csplit24]
        ·linarith only[eu,hv,lit2,csplit6]
        ·linarith only[ut,nv,en,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[nv,an,en,w2,w5,au,fixed,fixed67,xf,bad,cm,isrc,zp,ma]
      ·linarith only[ii,en,hv,we,w2,w5,au,fixed67,lit0,xf,bad,cm,zp,ma]
    ·rcases fixed with fixed|fixed
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (e) (1) with csplit12|csplit12
       ·rcases lt_or_ge (w) (86) with csplit24|csplit24
        ·linarith only[ut,ii,cz,hv,we,fixed,lit0,xf,bad,gh,isrc,zp,ma,csplit12,csplit24]
        ·linarith only[hv,we,lit2,ma,csplit12,csplit24]
       ·rcases lt_or_ge (i) (1) with csplit6|csplit6
        ·rcases lt_or_ge (v) (1) with csplit38|csplit38
         ·rcases lt_or_ge (k) (54) with csplit22|csplit22
          ·linarith only[hv,we,w5,ma,csplit12,csplit6,csplit22]
          ·linarith only[ut,ii,hv,we,fixed,lit0,xf,bad,cm,zp,ma,csplit12,csplit38,csplit22]
         ·linarith only[ut,ii,hv,we,w2,fixed,lit0,xf,bad,cm,zp,ma,csplit12,csplit38]
        ·rcases lt_or_ge (p) (159) with csplit37|csplit37
         ·linarith only[hiv,eu,hv,we,lit0,lit2,ma,csplit6,csplit37]
         ·linarith only[ut,hiv,hv,we,fixed,lit2,xf,bad,cm,isrc,zp,ma,csplit6,csplit37]
      ·rcases lt_or_ge (e) (1) with csplit12|csplit12
       ·linarith only[ii,lit2,isrc,csplit12]
       ·rcases lt_or_ge (i) (1) with csplit6|csplit6
        ·rcases lt_or_ge (v) (1) with csplit38|csplit38
         ·rcases lt_or_ge (k) (54) with csplit22|csplit22
          ·linarith only[hv,we,w5,ma,csplit12,csplit6,csplit22]
          ·linarith only[ut,ii,hv,we,fixed,lit0,xf,bad,cm,zp,ma,csplit12,csplit38,csplit22]
         ·linarith only[ut,ii,hv,we,w2,fixed,lit0,xf,bad,cm,zp,ma,csplit12,csplit38]
        ·linarith only[hiv,eu,lit2,csplit6]
      ·linarith only[ut,nv,en,hv,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[nv,an,en,w2,w5,au,fixed,fixed67,xf,bad,cm,isrc,zp,ma]
      ·linarith only[ii,en,hv,we,w2,w5,au,fixed67,lit0,xf,bad,cm,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[nv,en,we,w2,w5,au,floor,fixed67,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,en,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,ii,en,we,w2,w5,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[nv,en,we,w2,w5,au,floor,fixed67,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,en,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,ii,en,we,w2,w5,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]

set_option maxHeartbeats 85000000 in
theorem quoteM641auxmidx72 : TriEligible72 .e .aux 64 ⟨1003001000,1003001000,-2998499500,403570732,1303319774,-1706650226,-10000000,0,545569891,3012000120,64678063,149091831,-1042140432,207291770,77079074,71193907,230369⟩ 34548625 0:=by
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
  have hpos:(0:ℤ)<64:=by omega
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
  have zlim:1≤T∨k≤a-2*w∨e≤0∨a≤2*r:=by clear * - pl za0 eu;omega
  have negx:4*(k-r+w)≤ -64-1∨1-64≤4*(k-r+w)∨ -64≤xT∨64≤z:=by clear * - wu hpos;omega
  have auxz:64≤z∨4*(k-r+w)= -64∧ -4*64≤yW∨4*(k-r+w)=64∧ -4*64≤yW∨4*(k-r+w)=0∧0≤yW∨4*(k-r+w)≤ -2*64∨2*64≤4*(k-r+w):=by clear * - wu hpos;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1003001000)*(i-b)+(1003001000)*b+(-2998499500)*v+(403570732)*k+(1303319774)*(r-u)+(-1706650226)*e+(-10000000)*(w-u)+(545569891)*c+(64678063)*p+(149091831)*T+(207291770)*z+(77079074)*L+(71193907)*xT+(230369)*yT+34548625*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·rcases auxz with auxz|auxz|auxz|auxz|auxz|auxz
    ·linarith only[un,ut,nb,so,ii,hs,cz,gap,pn,bad,ezr,zeroC,auxz]
    ·linarith only[zeroC,auxz]
    ·linarith only[zeroC,auxz]
    ·linarith only[un,ut,ii,nv,hs,cz,pn,bad,zp,ezr,erz,zeroC,auxz]
    ·linarith only[zeroC,auxz]
    ·linarith only[zeroC,auxz]
   ·rcases auxz with auxz|auxz|auxz|auxz|auxz|auxz
    ·linarith only[un,ut,ii,nv,cz,gap,pn,bad,ezr,erz,zeroC,auxz]
    ·linarith only[zeroC,auxz]
    ·linarith only[zeroC,auxz]
    ·linarith only[un,ut,ii,nv,cz,gap,pn,bad,zp,ezr,erz,zeroC,auxz]
    ·linarith only[zeroC,auxz]
    ·linarith only[zeroC,auxz]
  ·rcases auxz with auxz|auxz|auxz|auxz|auxz|auxz
   ·rcases fixed with fixed|fixed
    ·rcases large with large|large
     ·linarith only[ut,nv,en,cz,tight,floor,fixed,lf,xf,bad,large,ez,erz,zeroC,auxz]
     ·rcases zpay with zpay|zpay|zpay
      ·linarith only[fixed,zpay]
      ·linarith only[ut,nv,en,cz,tight,pn,fixed,lf,xf,bad,zpay,ez,erz,zeroC,auxz]
      ·linarith only[ut,nv,hiv,rn,cz,tight,lf,xf,bad,zpay,ez,ezr,erz,zeroC,auxz]
    ·linarith only[nv,rn,en,cz,tight,floor,fixed,lf,xf,bad,ez,ezr,erz,zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·rcases fZ with fZ|fZ
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fZ,zpay]
     ·linarith only[ut,nv,en,cz,hz,tight,pn,lf,xf,bad,fZ,zpay,zp,ez,zeroC,auxz]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fZ,zero67]
      ·linarith only[ut,nv,hiv,rn,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC,auxz]
      ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
       ·linarith only[fZ,zero67plus]
       ·rcases hv with hv|hv
        ·linarith only[ut,hiv,lim,cz,hv,uv,lf,xf,bad,zpay,zero67plus,zero67,zp,ez,zeroC,auxz]
        ·linarith only[un,ut,ii,rn,en,cz,hv,lf,xf,bad,zero67plus,zero67,zp,ezr,zeroC,auxz]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC,auxz]
       ·linarith only[ut,nv,hiv,en,lim,cz,floor,lf,xf,bad,fZ,zero67plus,zp,erz,zeroC,auxz]
       ·linarith only[ut,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC,auxz]
       ·rcases za with za|za|za
        ·linarith only[fZ,za]
        ·linarith only[un,ut,hiv,rn,en,lim,cz,lf,xf,bad,za,zero67plus,zp,ezr,zeroC,auxz]
        ·linarith only[ut,hiv,en,cz,hz,lf,xf,bad,fZ,za,zero67plus,zp,ezr,erz,zeroC,auxz]
       ·linarith only[ut,hiv,rn,en,lim,cz,hz,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC,auxz]
       ·linarith only[ut,hiv,rn,en,lim,cz,hz,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC,auxz]
      ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
       ·linarith only[fZ,zero67plus]
       ·linarith only[ut,rn,en,lim,cz,lf,xf,bad,zpay,zero67plus,zero67,zp,ez,ezr,zeroC,auxz]
       ·linarith only[un,ut,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,zeroC,auxz]
       ·linarith only[ut,nv,hiv,en,lim,cz,lf,xf,bad,fZ,zero67plus,zero67,zp,erz,zeroC,auxz]
       ·linarith only[ut,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC,auxz]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC,auxz]
       ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC,auxz]
       ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC,auxz]
      ·rcases za with za|za|za
       ·linarith only[fZ,za]
       ·linarith only[un,ut,hiv,rn,en,lim,cz,lf,xf,bad,za,zero67,zp,ezr,zeroC,auxz]
       ·linarith only[ut,hiv,en,cz,hz,lf,xf,bad,fZ,za,zero67,zp,ezr,erz,zeroC,auxz]
      ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
       ·linarith only[fZ,zero67plus]
       ·linarith only[un,ut,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,zeroC,auxz]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC,auxz]
       ·linarith only[ut,hiv,en,lim,cz,hz,lf,xf,bad,fZ,zero67plus,zero67,zp,erz,zeroC,auxz]
       ·linarith only[ut,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC,auxz]
       ·rcases za with za|za|za
        ·linarith only[fZ,za]
        ·linarith only[un,ut,hiv,rn,en,lim,cz,lf,xf,bad,za,zero67plus,zp,ezr,zeroC,auxz]
        ·linarith only[ut,nv,hiv,en,cz,lf,xf,bad,fZ,za,zero67plus,zp,ezr,erz,zeroC,auxz]
       ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC,auxz]
       ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC,auxz]
      ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
       ·linarith only[fZ,zero67plus]
       ·linarith only[un,ut,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,zeroC,auxz]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC,auxz]
       ·linarith only[ut,hiv,en,lim,cz,hz,lf,xf,bad,fZ,zero67plus,zero67,zp,erz,zeroC,auxz]
       ·linarith only[ut,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC,auxz]
       ·rcases za with za|za|za
        ·linarith only[fZ,za]
        ·linarith only[un,ut,hiv,rn,en,lim,cz,lf,xf,bad,za,zero67plus,zp,ezr,zeroC,auxz]
        ·linarith only[ut,nv,hiv,en,cz,lf,xf,bad,fZ,za,zero67plus,zp,ezr,erz,zeroC,auxz]
       ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC,auxz]
       ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC,auxz]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[fixed67,fZ]
     ·linarith only[nv,rn,en,cz,tight,pn,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
  ·rcases auxz with auxz|auxz|auxz|auxz|auxz|auxz
   ·linarith only[nv,rn,en,cz,tight,floor,lf,xf,bad,rb,ez,ezr,erz,zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·rcases fixed with fixed|fixed
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[nb,so,nv,en,hz,tight,zpay,ez,auxz]
     ·rcases za with za|za|za
      ·linarith only[fixed,za]
      ·linarith only[ut,nv,hiv,rn,lim,cz,lf,xf,bad,zpay,za,zp,ez,ezr,zeroC]
      ·linarith only[ut,nv,hiv,en,cz,fixed,lf,xf,bad,zpay,za,zp,ezr,erz,zeroC]
    ·rcases fixed67 with fixed67|fixed67
     ·rcases za with za|za|za
      ·linarith only[fixed67,za]
      ·linarith only[nv,hiv,rn,lim,cz,fixed,fixed67,lf,xf,bad,za,zp,ez,ezr,zeroC]
      ·linarith only[nv,hiv,rn,en,cz,fixed,fixed67,lf,xf,bad,za,zp,ezr,erz,zeroC]
     ·linarith only[nv,rn,en,cz,tight,pn,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·rcases auxz with auxz|auxz|auxz|auxz|auxz|auxz
   ·linarith only[ut,rn,en,cz,tight,pn,floor,lf,xf,bad,ez,ezr,erz,zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·rcases fixed with fixed|fixed
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[nb,so,nv,en,hz,tight,zpay,ez,auxz]
     ·rcases za with za|za|za
      ·linarith only[fixed,za]
      ·linarith only[ut,nv,hiv,rn,lim,cz,lf,xf,bad,zpay,za,zp,ez,ezr,zeroC]
      ·linarith only[ut,nv,hiv,en,cz,fixed,lf,xf,bad,zpay,za,zp,ezr,erz,zeroC]
    ·rcases fixed67 with fixed67|fixed67
     ·rcases za with za|za|za
      ·linarith only[fixed67,za]
      ·linarith only[nv,hiv,rn,lim,cz,fixed,fixed67,lf,xf,bad,za,zp,ez,ezr,zeroC]
      ·linarith only[nv,hiv,rn,en,cz,fixed,fixed67,lf,xf,bad,za,zp,ezr,erz,zeroC]
     ·linarith only[nv,rn,en,cz,tight,pn,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·rcases auxz with auxz|auxz|auxz|auxz|auxz|auxz
   ·linarith only[ut,ii,cz,pn,uk,uv,lf,xf,bad,ez,kz,kwz,zeroC,auxz]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases negx with negx|negx|negx|negx
      ·linarith only[negx,auxz]
      ·linarith only[negx,auxz]
      ·linarith only[ut,ii,cz,hv,pn,fixed,lf,bad,zp,ez,kz,kwz,zeroC,negx,auxz]
      ·linarith only[ut,ii,cz,pn,uv,fixed,lf,xf,bad,ez,kz,kwz,zeroC,negx,auxz]
     ·rcases fixed67 with fixed67|fixed67
      ·rcases negx with negx|negx|negx|negx
       ·linarith only[negx,auxz]
       ·linarith only[negx,auxz]
       ·linarith only[nb,so,cz,pn,au,uk,fixed,fixed67,lf,bad,zp,ez,kz,kwz,zeroC,negx,auxz]
       ·linarith only[nb,so,cz,pn,au,uk,fixed,fixed67,lf,xf,bad,ez,kz,kwz,zeroC,negx,auxz]
      ·rcases negx with negx|negx|negx|negx
       ·linarith only[negx,auxz]
       ·linarith only[negx,auxz]
       ·linarith only[ii,cz,hv,pn,au,uk,fixed,fixed67,lf,bad,zp,ez,kwz,zeroC,negx,auxz]
       ·linarith only[nb,so,ii,cz,pn,au,uk,fixed,fixed67,lf,xf,bad,ez,kwz,zeroC,negx,auxz]
    ·rcases vc with vc|vc
     ·rcases fZ with fZ|fZ
      ·rcases negx with negx|negx|negx|negx
       ·linarith only[negx,auxz]
       ·linarith only[negx,auxz]
       ·linarith only[ut,ii,cz,hv,vc,pn,lf,bad,fZ,zp,ez,kwz,zeroC,negx,auxz]
       ·linarith only[ut,ii,cz,hv,vc,pn,au,lf,xf,bad,ez,kz,kwz,zeroC,negx,auxz]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[fixed67,fZ]
       ·rcases negx with negx|negx|negx|negx
        ·linarith only[negx,auxz]
        ·linarith only[negx,auxz]
        ·linarith only[ii,cz,hv,vc,pn,au,fixed67,lf,bad,zp,ez,kwz,zeroC,negx,auxz]
        ·linarith only[nb,so,ii,cz,hv,pn,au,fixed67,lf,xf,bad,ez,kwz,zeroC,negx,auxz]
     ·rcases vc2 with vc2|vc2|vc2
      ·rcases fZ with fZ|fZ
       ·rcases negx with negx|negx|negx|negx
        ·linarith only[negx,auxz]
        ·linarith only[negx,auxz]
        ·rcases neg with neg|neg
         ·rcases za with za|za|za
          ·linarith only[fZ,za]
          ·linarith only[hv,neg,za]
          ·linarith only[hv,neg,za,auxz]
         ·linarith only[ut,ii,cz,hv,neg,vc,vc2,pn,lf,bad,fZ,zp,zeroC,negx,auxz]
        ·linarith only[ut,ii,cz,hv,vc2,pn,au,lf,xf,bad,ez,kz,kwz,zeroC,negx,auxz]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[fixed67,fZ]
        ·rcases negx with negx|negx|negx|negx
         ·linarith only[negx,auxz]
         ·linarith only[negx,auxz]
         ·linarith only[ii,cz,hv,vc,vc2,pn,au,fixed67,lf,bad,zp,kwz,zeroC,negx,auxz]
         ·linarith only[nb,so,cz,hv,vc,pn,au,fixed67,lf,xf,bad,ez,kwz,zeroC,negx,auxz]
      ·rcases za with za|za|za
       ·rcases fZ with fZ|fZ
        ·linarith only[fZ,za]
        ·rcases fixed67 with fixed67|fixed67
         ·linarith only[fixed67,fZ]
         ·rcases negx with negx|negx|negx|negx
          ·linarith only[negx,auxz]
          ·linarith only[negx,auxz]
          ·linarith only[nb,so,ii,cz,hv,vc,vc2,pn,au,fixed67,lf,bad,zp,zeroC,negx,auxz]
          ·linarith only[nb,so,ii,cz,hv,vc2,pn,au,fixed67,lf,xf,bad,ez,zeroC,negx,auxz]
       ·linarith only[hv,vc2,za]
       ·linarith only[hv,vc2,za,auxz]
      ·rcases negx with negx|negx|negx|negx
       ·linarith only[negx,auxz]
       ·linarith only[negx,auxz]
       ·linarith only[ut,ii,cz,hv,vc2,pn,au,uv,lf,bad,zp,ez,kz,zeroC,negx,auxz]
       ·linarith only[ut,ii,cz,hv,vc2,pn,au,uv,lf,xf,bad,ez,kz,zeroC,negx,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
   ·linarith only[zeroC,auxz]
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
  have hpos:(0:ℤ)<64:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fyU:-6*64≤yW:=by clear * - wu;omega
  have f0x:2*64≤g∨4*(k-r+w)≤64-1∨64+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1003001000)*(i-b)+(1003001000)*b+(-2998499500)*v+(403570732)*k+(1303319774)*(r-u)+(-1706650226)*e+(-10000000)*(w-u)+(545569891)*c+(3012000120)*e+(64678063)*p+(149091831)*T+(-1042140432)*g+(207291770)*z+(77079074)*L+(71193907)*xT+(230369)*yT+34548625*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fy with fy|fy|fy|fy|fy
   ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·linarith only[ut,ii,hiv,cz,we,isrc,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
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
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,cm,ff,fx,zp,fy,fyU]
   ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,cm,ff,zp,fy,fyU]
   ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,cm,ff,zp,fy,fyU]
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
  have hpos:(0:ℤ)<64:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have gdiv:g=64*(g/64):=by clear * - hg;omega
  have cdiv:c=128*(c/128)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1003001000)*(i-b)+(1003001000)*b+(-2998499500)*v+(403570732)*k+(1303319774)*(r-u)+(-1706650226)*e+(-10000000)*(w-u)+(545569891)*c+(3012000120)*e+(64678063)*p+(149091831)*T+(-1042140432)*g+(207291770)*z+(77079074)*L+(71193907)*xT+(230369)*yT+34548625*yW):=by clear * - contra;omega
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
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·rcases mg with mg|mg
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nk,zp,nm,ml,mx,mg,my,mz]
     ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
      ·linarith only[cm,cdiv,mz,csplit0]
      ·linarith only[un,ut,nb,so,ii,rn,isrc,pn,ue,bad,cm,cdiv,nk,zp,nm,mx,mg,my,csplit0]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nk,zp,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nk,zp,nm,mx,mz]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (u) (1) with csplit1|csplit1
     ·linarith only[ut,nb,so,en,cz,hv,isrc,pn,bad,gh,nk,zp,nm,ml,mx,mz,csplit1]
     ·rcases lt_or_ge (k) (10) with csplit2|csplit2
      ·linarith only[nb,so,nv,hiv,gh,nk,nm,mz,csplit2]
      ·rcases lt_or_ge (i) (1) with csplit3|csplit3
       ·rcases lt_or_ge (w) (22) with csplit4|csplit4
        ·rcases fixed with fixed|fixed
         ·linarith only[ut,fixed,csplit1]
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[ut,fixed67,csplit1]
          ·rcases lt_or_ge ((T/4)) (1) with csplit5|csplit5
           ·linarith only[en,cz,hv,isrc,au,tu,fixed67,bad,gh,nk,zp,nm,ml,mx,mz,csplit1,csplit4,csplit5]
           ·linarith only[en,cz,hv,isrc,pn,uv,tu,bad,gh,nk,zp,nm,ml,mx,mz,csplit4,csplit5]
        ·linarith only[ut,nb,so,nv,isrc,pn,ul,bad,cm,nw,zp,nm,ml,mx,mz,csplit3,csplit4]
       ·linarith only[ut,cz,hv,isrc,pn,uv,bad,gh,nk,zp,nm,ml,mx,mz,csplit2,csplit3]
    ·rcases lt_or_ge (w) (21) with csplit6|csplit6
     ·rcases fixed with fixed|fixed
      ·rcases lt_or_ge (v) (1) with csplit7|csplit7
       ·linarith only[ut,ii,cz,hv,isrc,pn,fixed,bad,gh,nk,zp,nm,ml,mx,mz,csplit7]
       ·rcases lt_or_ge (((r-e)/2)) (16) with csplit9|csplit9
        ·linarith only[hiv,eu,stepR,gh,nm,mz,csplit7,csplit9]
        ·rcases lt_or_ge (k) (13) with csplit8|csplit8
         ·linarith only[ii,stepR,isrc,nk,csplit6,csplit7,csplit8,csplit9]
         ·rcases lt_or_ge (w) (20) with csplit10|csplit10
          ·rcases lt_or_ge (k) (14) with csplit11|csplit11
           ·linarith only[ii,stepR,isrc,nk,csplit7,csplit10,csplit11,csplit9]
           ·linarith only[ut,ii,hiv,cz,isrc,au,uv,floor,bad,gh,nk,zp,nm,ml,mx,mz,csplit11]
          ·linarith only[ut,ii,hiv,isrc,pn,uv,bad,cm,nk,zp,nm,ml,mx,mz,csplit8,csplit10]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[nb,so,ii,cz,hv,isrc,au,fixed,fixed67,bad,gh,nk,zp,nm,ml,mx,mz]
       ·linarith only[nb,so,ii,cz,hv,isrc,pn,au,fixed67,bad,gh,nk,zp,nm,ml,mx,mz]
     ·linarith only[ut,ii,hv,isrc,pn,au,bad,cm,nk,nw,zp,nm,ml,mx,mz,csplit6]
   ·rcases mg with mg|mg
    ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nk,zp,nm,ml,mx,mg,mz]
    ·rcases my with my|my
     ·linarith only[un,ut,nb,so,ii,rn,isrc,pn,ue,bad,cm,nk,zp,mg,my,mz]
     ·rcases lt_or_ge ((g/64)) (2) with csplit12|csplit12
      ·linarith only[un,ut,nb,so,ii,rn,isrc,pn,ue,bad,gdiv,cm,nk,zp,nm,mg,my,mz,csplit12]
      ·linarith only[un,ut,nb,so,ii,rn,isrc,pn,ue,bad,gdiv,cm,nk,zp,mx,mg,my,mz,csplit12]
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
  have hpos:(0:ℤ)<64:=by omega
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
  have bad:0≤ -1-((1003001000)*(i-b)+(1003001000)*b+(-2998499500)*v+(403570732)*k+(1303319774)*(r-u)+(-1706650226)*e+(-10000000)*(w-u)+(545569891)*c+(3012000120)*e+(64678063)*p+(149091831)*T+(-1042140432)*g+(207291770)*z+(77079074)*L+(71193907)*xT+(230369)*yT+34548625*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·linarith only[ut,nb,so,an,en,we,w2,pn,au,floor,lf,xf,bad,cm,isrc,zp,ma]
  ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,lf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,xf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,lf,xf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,an,en,cz,we,pn,au,floor,bad,gh,isrc,zp,ma]
  ·rcases lt_or_ge (k) (42) with csplit9|csplit9
   ·rcases lt_or_ge (i) (1) with csplit4|csplit4
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit9,csplit4]
    ·rcases lt_or_ge (k) (41) with csplit8|csplit8
     ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit8]
     ·rcases lt_or_ge (u) (1) with csplit1|csplit1
      ·rcases lt_or_ge (w) (84) with csplit10|csplit10
       ·linarith only[an,we,gh,ma,csplit9,csplit10]
       ·linarith only[ut,hiv,pn,lf,bad,cm,isrc,zp,ma,csplit4,csplit8,csplit1,csplit10]
      ·linarith only[ut,nb,so,nv,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit4,csplit1]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (((r-e)/2)) (23) with csplit6|csplit6
     ·linarith only[un,ut,ii,cz,stepR,hv,we,pn,au,lf,bad,gh,zp,ma,csplit9,csplit6]
     ·rcases lt_or_ge (u) (1) with csplit1|csplit1
      ·linarith only[ut,nb,so,ii,en,stepR,pn,lf,bad,cm,isrc,zp,ma,csplit6,csplit1]
      ·rcases lt_or_ge (i) (1) with csplit4|csplit4
       ·rcases lt_or_ge (w) (85) with csplit2|csplit2
        ·linarith only[ut,ii,en,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit1,csplit2]
        ·linarith only[ut,nb,so,nv,pn,ul,lf,bad,cm,isrc,zp,ma,csplit4,csplit2]
       ·linarith only[ut,cz,stepR,hv,we,pn,au,lf,bad,isrc,zp,ma,csplit9,csplit6,csplit1,csplit4]
    ·rcases lt_or_ge (k) (44) with csplit11|csplit11
     ·linarith only[hv,we,gh,ma,csplit11]
     ·rcases lt_or_ge (w) (83) with csplit12|csplit12
      ·linarith only[un,ut,ii,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit12]
      ·linarith only[hv,we,ma,csplit11,csplit12]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[nv,en,we,w2,w5,au,floor,fixed67,xf,bad,cm,isrc,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases lit2 with lit2|lit2|lit2|lit2
     ·linarith only[fixed,lit2]
     ·rcases lt_or_ge (w) (86) with csplit13|csplit13
      ·linarith only[un,ut,ii,an,cz,we,au,lit0,xf,bad,gh,isrc,zp,ma,csplit13]
      ·rcases lt_or_ge (v) (1) with csplit14|csplit14
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·linarith only[ut,we,w5,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit13,csplit14,csplit4]
        ·rcases lt_or_ge (p) (159) with csplit15|csplit15
         ·linarith only[ut,nv,hiv,eu,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit15]
         ·linarith only[ut,eu,we,fixed,lit2,xf,bad,cm,zp,ma,csplit13,csplit14,csplit4,csplit15]
       ·linarith only[ut,hiv,we,w2,fixed,lit0,lit2,xf,bad,cm,isrc,zp,ma,csplit14]
     ·rcases lt_or_ge (i) (1) with csplit4|csplit4
      ·rcases hv with hv|hv
       ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit4]
       ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit4]
      ·linarith only[hiv,eu,lit2,csplit4]
     ·linarith only[ut,nv,en,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
    ·linarith only[nv,hiv,we,w2,w5,au,fixed,lit0,xf,bad,cm,isrc,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (w) (86) with csplit13|csplit13
      ·linarith only[ut,ii,an,en,cz,we,w2,au,lit0,xf,bad,gh,zp,ma,csplit13]
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·rcases lt_or_ge (e) (1) with csplit5|csplit5
         ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit5,csplit13]
         ·linarith only[ut,hv,we,w5,fixed,lit0,xf,bad,cm,zp,ma,csplit4,csplit5,csplit13]
        ·rcases lt_or_ge (p) (159) with csplit15|csplit15
         ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit4,csplit15]
         ·linarith only[ut,eu,hv,we,fixed,lit2,xf,bad,cm,zp,ma,csplit4,csplit13,csplit15]
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·rcases lt_or_ge (e) (1) with csplit5|csplit5
         ·linarith only[ii,hv,lit2,csplit5]
         ·linarith only[ut,hv,we,w5,fixed,lit0,xf,bad,cm,zp,ma,csplit4,csplit5,csplit13]
        ·linarith only[eu,hv,lit2,csplit4]
       ·linarith only[ut,nv,en,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (i) (1) with csplit4|csplit4
       ·rcases lt_or_ge (e) (1) with csplit5|csplit5
        ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,xf,bad,cm,isrc,zp,ma,csplit5]
        ·rcases lt_or_ge (v) (1) with csplit14|csplit14
         ·linarith only[ut,hv,we,w5,fixed,lit0,xf,bad,cm,zp,ma,csplit4,csplit5,csplit14]
         ·linarith only[ut,hv,we,w2,fixed,lit0,xf,bad,cm,isrc,zp,ma,csplit4,csplit14]
       ·rcases lt_or_ge (p) (159) with csplit15|csplit15
        ·linarith only[hiv,eu,hv,we,lit0,lit2,ma,csplit4,csplit15]
        ·linarith only[ut,hiv,cz,hv,we,fixed,lit2,xf,bad,cm,isrc,zp,ma,csplit4,csplit15]
      ·rcases lt_or_ge (i) (1) with csplit4|csplit4
       ·rcases lt_or_ge (e) (1) with csplit5|csplit5
        ·linarith only[ii,lit2,isrc,csplit5]
        ·rcases lt_or_ge (v) (1) with csplit14|csplit14
         ·linarith only[ut,hv,we,w5,fixed,lit0,xf,bad,cm,zp,ma,csplit4,csplit5,csplit14]
         ·linarith only[ut,hv,we,w2,fixed,lit0,xf,bad,cm,isrc,zp,ma,csplit4,csplit14]
       ·linarith only[hiv,eu,lit2,csplit4]
      ·linarith only[ut,nv,en,hv,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,hiv,an,w2,w5,au,fixed,fixed67,xf,bad,cm,isrc,zp,ma]
     ·linarith only[en,we,w2,w5,au,uv,fixed67,lit0,xf,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·linarith only[nv,hiv,we,w2,w5,au,floor,fixed,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,nv,hiv,we,w2,w5,au,lit0,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,hiv,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·linarith only[nv,hiv,we,w2,w5,au,floor,fixed,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,nv,hiv,we,w2,w5,au,lit0,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,hiv,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]

set_option maxHeartbeats 85000000 in
theorem quoteT640dtopx72 : TriEligible72 .d .psi 64 ⟨1000051000,1000051000,-1266808302,251306099,673076882,-924378701,-166768600,0,32013871,873991377,20695773,28972871,-386062940,10,35042269,0,13879863⟩ 20023756 416926:=by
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
  have hpos:(0:ℤ)<64:=by omega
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
  have bad:0≤ -1-((1000051000)*(i-b)+(1000051000)*b+(-1266808302)*v+(251306099)*k+(673076882)*(r-u)+(-924378701)*e+(-166768600)*(w-u)+(32013871)*c+(20695773)*p+(28972871)*T+(10)*z+(35042269)*L+(13879863)*yT+416926*yV+20023756*yW):=by clear * - contra;omega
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
     ·linarith only[un,ut,ii,en,lim,cz,lf,bad,zpay,zero67plus,zp,ez,ezr,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,ii,en,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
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
      ·linarith only[un,ut,ii,en,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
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
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
    ·rcases lt_or_ge (i) (1) with csplit0|csplit0
     ·linarith only[nv,rn,cz,hz,tight,floor,fixed67,lf,bad,zp,ezr,erz,zeroC,csplit0]
     ·rcases lt_or_ge ((T/4)) (35) with csplit1|csplit1
      ·linarith only[nv,rn,cz,hz,tight,tu,fixed67,lf,bad,zp,ezr,erz,zeroC,csplit0,csplit1]
      ·linarith only[nv,rn,en,cz,tight,tu,floor,lf,bad,zp,ez,ezr,erz,zeroC,csplit1]
  ·rcases fZ with fZ|fZ
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fZ,zpay]
    ·linarith only[ut,nv,en,cz,tight,pn,lf,bad,fZ,zpay,zp,ez,erz,zeroC]
    ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
     ·linarith only[fZ,zero67]
     ·linarith only[un,ut,ii,en,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
     ·linarith only[ut,nv,hiv,en,lim,cz,lf,bad,fZ,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,hiv,rn,lim,cz,lf,bad,zero67,zp,ez,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,cz,tight,lf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,fZ]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
     ·linarith only[nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·linarith only[ut,nv,en,cz,fixed,lf,bad,rb,zp,ez,ezr,erz,zeroC]
   ·linarith only[nv,rn,cz,hz,tight,floor,fixed,lf,bad,zp,ez,ezr,erz,zeroC]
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
  have hpos:(0:ℤ)<64:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  simp only[jetSpec72,skipSpec] at wv
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have gdiv:g=64*(g/64):=by clear * - hg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fyU:-6*64≤yW∨ -6*64+4*(k-r+w)≤yW:=by clear * - wu;omega
  have fyV:-2*64≤yV:=by clear * - wv;omega
  have f0x:2*64≤g∨4*(k-r+w)≤64-1∨64+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000051000)*(i-b)+(1000051000)*b+(-1266808302)*v+(251306099)*k+(673076882)*(r-u)+(-924378701)*e+(-166768600)*(w-u)+(32013871)*c+(873991377)*e+(20695773)*p+(28972871)*T+(-386062940)*g+(10)*z+(35042269)*L+(13879863)*yT+416926*yV+20023756*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[un,ut,nb,so,ii,hiv,eu,cz,au,uk,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,we,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,ii,hiv,eu,cz,we,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[un,ut,nb,so,ii,hiv,eu,cz,au,uk,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,ii,hiv,eu,cz,we,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,ii,an,eu,cz,pn,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·rcases fx with fx|fx|fx
     ·rcases lt_or_ge (k) (31) with csplit0|csplit0
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (k) (30) with csplit1|csplit1
        ·rcases lt_or_ge (w) (58) with csplit2|csplit2
         ·linarith only[an,gh,ff,fy,csplit1,csplit2]
         ·rcases lt_or_ge (i) (1) with csplit3|csplit3
          ·rcases lt_or_ge ((g/64)) (2) with csplit4|csplit4
           ·rcases fixed with fixed|fixed
            ·linarith only[ut,nb,so,nv,eu,pn,fixed,lf,bad,gdiv,cm,fx,zp,fy,fyU,fyV,csplit2,csplit3,csplit4]
            ·rcases lt_or_ge (u) (1) with csplit5|csplit5
             ·linarith only[nb,so,nv,eu,pn,au,fixed,lf,bad,gdiv,cm,fx,zp,fy,fyU,fyV,csplit2,csplit3,csplit4,csplit5]
             ·linarith only[ut,nb,so,nv,eu,cz,pn,au,lf,bad,gh,ff,fx,zp,fy,fyU,fyV,csplit1,csplit5]
           ·linarith only[ut,nb,so,ii,an,eu,pn,au,lf,bad,gdiv,cm,ff,fx,zp,fy,fyU,fyV,csplit1,csplit4]
          ·rcases lt_or_ge (k) (28) with csplit6|csplit6
           ·linarith only[nb,so,nv,hiv,an,gh,ff,fy,csplit6]
           ·linarith only[ut,an,eu,cz,hv,pn,au,lf,bad,gh,ff,fx,zp,fy,fyU,fyV,csplit3,csplit6]
        ·linarith only[un,ut,ii,eu,cz,hv,pn,au,lf,bad,gh,ff,fx,zp,fy,fyU,fyV,csplit1]
       ·linarith only[hv,gh,ff,fy,csplit0]
      ·linarith only[un,ut,ii,hiv,eu,cz,pn,au,lf,bad,gh,ff,fx,zp,fy,fyU,fyV,csplit0]
     ·linarith only[fx,fy]
     ·linarith only[fx,fy]
    ·rcases fx with fx|fx|fx
     ·linarith only[fx,fy]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (((r-e)/2)) (32) with csplit7|csplit7
       ·linarith only[an,eu,stepR,we,gh,ff,csplit7]
       ·linarith only[ut,nb,so,ii,an,cz,stepR,hv,pn,au,bad,gh,ff,fx,zp,fy,fyU,fyV,csplit7]
      ·linarith only[un,ut,nb,so,ii,eu,cz,hv,pn,au,bad,gh,ff,fx,zp,fy,fyU,fyV]
     ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
    ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,ii,an,eu,cz,pn,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·rcases fx with fx|fx|fx
     ·linarith only[un,ut,nb,so,ii,an,eu,cz,pn,au,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
     ·linarith only[fx,fy]
     ·linarith only[fx,fy]
    ·rcases fx with fx|fx|fx
     ·linarith only[fx,fy]
     ·linarith only[un,ut,nb,so,ii,an,eu,cz,pn,au,bad,gh,ff,fx,zp,fy,fyU,fyV]
     ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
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
  have hpos:(0:ℤ)<64:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have nv2:v≤0∨2≤r:=by clear * - nr nv hiv ii;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000051000)*(i-b)+(1000051000)*b+(-1266808302)*v+(251306099)*k+(673076882)*(r-u)+(-924378701)*e+(-166768600)*(w-u)+(32013871)*c+(873991377)*e+(20695773)*p+(28972871)*T+(-386062940)*g+(10)*z+(35042269)*L+(13879863)*yT+416926*yV+20023756*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,ii,an,eu,cz,pn,au,floor,bad,nw,nl,zp,nm,ml,my,mz]
   ·linarith only[ut,nb,so,ii,an,eu,cz,pn,au,floor,bad,gh,nw,zp,nm,ml,mz]
   ·linarith only[ut,nb,so,ii,an,eu,cz,pn,au,floor,bad,gh,nw,zp,nm,mz]
   ·linarith only[ut,nb,so,ii,an,eu,cz,pn,au,floor,bad,gh,nw,zp,nm,ml,mz]
   ·rcases my with my|my
    ·linarith only[nb,so,hiv,rn,pn,au,uv,ue,floor,bad,rb,cm,nw,zp,nm,ml,my,mz]
    ·linarith only[ut,nb,so,an,eu,cz,pn,au,ue,bad,rb,gh,nw,zp,nm,ml,my,mz]
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,hiv,eu,pn,au,uv,floor,bad,cm,nw,zp,nm,ml,mg,my,mz]
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[nb,so,hiv,rn,pn,au,uv,ue,floor,bad,rb,cm,nw,zp,mg,my,mz]
   ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mz]
   ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nw,zp,nm,mz]
   ·rcases mg with mg|mg
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,nw,zp,nm,ml,mg,mz]
    ·linarith only[gh,mg,mz]
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[ut,nb,so,hiv,eu,pn,au,uv,floor,bad,cm,nw,zp,nm,mg,my,mz]
     ·linarith only[ut,nb,so,hiv,eu,pn,au,uv,floor,bad,cm,nw,zp,nm,ml,mg,my,mz]
    ·rcases my with my|my
     ·rcases hv with hv|hv
      ·linarith only[ut,nb,so,ii,rn,hv,pn,ur,ue,bad,cm,nw,zp,mg,my,mz]
      ·rcases nv2 with nv2|nv2
       ·linarith only[ut,ii,hv,pn,au,ue,bad,cm,nk,nv2,zp,mg,my,mz]
       ·linarith only[un,ut,nb,so,ii,eu,pn,uv,bad,cm,nw,nv2,zp,mg,my,mz]
     ·rcases hv with hv|hv
      ·linarith only[ut,nb,so,ii,rn,cz,hv,pn,ur,ue,bad,nw,zp,nm,mg,my,mz]
      ·rcases nv2 with nv2|nv2
       ·linarith only[ut,ii,cz,hv,pn,au,ue,bad,nk,nv2,zp,mg,my,mz]
       ·linarith only[un,ut,nb,so,ii,eu,cz,pn,uv,bad,nw,nv2,zp,mg,my,mz]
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
  have hpos:(0:ℤ)<64:=by omega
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
  have dbl:g≤64∨3*64≤g∨4*(k-r+w)≤9*64∨4*(k-r+w)=10*64∧0≤L∨11*64≤4*(k-r+w):=by clear * - hb2 hg bucket;omega
  have trp:g≤2*64∨4*64≤g∨4*(k-r+w)≤15*64∨4*(k-r+w)=16*64∧0≤L∧ -64≤xT∨17*64≤4*(k-r+w):=by clear * - hb3 hg bucket;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000051000)*(i-b)+(1000051000)*b+(-1266808302)*v+(251306099)*k+(673076882)*(r-u)+(-924378701)*e+(-166768600)*(w-u)+(32013871)*c+(873991377)*e+(20695773)*p+(28972871)*T+(-386062940)*g+(10)*z+(35042269)*L+(13879863)*yT+416926*yV+20023756*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[fixed67,lit0]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge ((g/64)) (4) with csplit0|csplit0
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[dbl,ma]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[dbl,trp]
         ·linarith only[nb,so,ii,nv,an,we,w2,w5,pn,au,lit0,lf,bad,cm,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,an,eu,we,pn,au,fixed,lf,bad,cm,dbl,trp,zp,ma]
         ·linarith only[nb,so,ii,nv,an,we,w2,w5,pn,au,lit0,bad,cm,trp,zp,ma]
         ·linarith only[nv,we,w2,w5,pn,au,floor,fixed,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
        ·linarith only[ut,nb,so,ii,an,eu,we,pn,au,fixed,lf,bad,cm,dbl,zp,ma]
        ·linarith only[nb,so,ii,an,eu,we,pn,au,fixed,lit0,bad,cm,dbl,zp,ma]
        ·rcases lt_or_ge ((c/128)) (1) with csplit3|csplit3
         ·linarith only[cm,cdiv,ma,csplit3]
         ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
          ·rcases lt_or_ge (u) (1) with csplit2|csplit2
           ·linarith only[nv,en,we,w2,w5,floor,fixed67,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit1,csplit2,csplit3]
           ·linarith only[ii,en,hv,we,w5,pn,au,fixed67,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2,csplit3]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit1]
           ·linarith only[nb,so,ii,nv,an,we,w2,w5,pn,au,lit0,lf,bad,cm,trp,zp,ma]
           ·linarith only[nb,so,ii,an,eu,hv,we,pn,au,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
           ·linarith only[nb,so,ii,nv,an,we,w2,w5,pn,au,lit0,bad,cm,trp,zp,ma]
           ·linarith only[nv,we,w2,w5,pn,au,floor,fixed,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
       ·linarith only[nb,so,ii,nv,an,we,w2,w5,pn,au,lit0,lf,bad,gdiv,cm,zp,ma,csplit0]
      ·rcases tv with tv|tv
       ·linarith only[tv,lit0]
       ·rcases lt_or_ge (u) (1) with csplit2|csplit2
        ·rcases lt_or_ge ((g/64)) (4) with csplit0|csplit0
         ·rcases dbl with dbl|dbl|dbl|dbl|dbl
          ·linarith only[dbl,ma]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[dbl,trp]
           ·linarith only[nb,so,ii,an,eu,hv,we,w2,pn,au,fixed67,lf,bad,cm,trp,zp,ma]
           ·linarith only[nb,so,ii,an,eu,hv,we,pn,au,fixed67,lf,bad,cm,dbl,trp,zp,ma]
           ·linarith only[nb,so,ii,an,eu,hv,we,w2,pn,au,fixed67,bad,cm,trp,zp,ma]
           ·linarith only[ii,nv,en,hv,w2,w5,pn,fixed67,lf,bad,gdiv,cm,trp,zp,ma,csplit2,csplit0]
          ·linarith only[nb,so,ii,an,eu,hv,we,pn,au,fixed67,lf,bad,cm,dbl,zp,ma]
          ·linarith only[ii,eu,hv,we,pn,au,tv,fixed67,bad,cm,dbl,zp,ma]
          ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
           ·rcases lt_or_ge ((c/128)) (1) with csplit3|csplit3
            ·linarith only[cm,cdiv,ma,csplit3]
            ·linarith only[nv,en,we,w2,w5,floor,fixed67,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit1,csplit3]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit1]
            ·linarith only[nb,so,ii,an,eu,hv,we,w2,pn,au,fixed67,lf,bad,cm,trp,zp,ma]
            ·linarith only[ii,eu,hv,we,pn,tv,fixed67,lf,bad,gdiv,cm,trp,zp,ma,csplit2,csplit1]
            ·linarith only[nb,so,ii,an,eu,hv,we,w2,pn,au,fixed67,bad,cm,trp,zp,ma]
            ·linarith only[ii,nv,en,hv,w2,w5,pn,fixed67,lf,bad,gdiv,cm,trp,zp,ma,csplit2,csplit0]
         ·linarith only[ii,eu,hv,we,w2,pn,au,tv,fixed67,lf,bad,gdiv,cm,zp,ma,csplit0]
        ·linarith only[nv,hv,au,csplit2]
   ·rcases lt_or_ge ((g/64)) (4) with csplit0|csplit0
    ·rcases dbl with dbl|dbl|dbl|dbl|dbl
     ·linarith only[dbl,ma]
     ·rcases trp with trp|trp|trp|trp|trp
      ·linarith only[dbl,trp]
      ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
      ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,lf,bad,cm,dbl,trp,zp,ma]
      ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
      ·linarith only[ut,hiv,we,w2,w5,au,uv,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
     ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,lf,bad,cm,dbl,zp,ma]
     ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,bad,cm,dbl,zp,ma]
     ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
      ·rcases lt_or_ge ((c/128)) (1) with csplit3|csplit3
       ·linarith only[cm,cdiv,ma,csplit3]
       ·rcases fixed with fixed|fixed
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases lt_or_ge (i) (1) with csplit7|csplit7
          ·rcases lt_or_ge (e) (1) with csplit9|csplit9
           ·linarith only[ut,ii,nv,we,w2,au,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit9,csplit3]
           ·linarith only[ut,we,w2,w5,au,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit7,csplit9,csplit3]
          ·linarith only[ut,nv,eu,we,w2,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit7,csplit3]
         ·rcases lt_or_ge (i) (1) with csplit7|csplit7
          ·rcases lt_or_ge (e) (1) with csplit9|csplit9
           ·linarith only[ii,lit2,isrc,csplit9]
           ·linarith only[ut,we,w2,w5,au,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit7,csplit9,csplit3]
          ·linarith only[hiv,eu,lit2,csplit7]
         ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
        ·rcases fixed67 with fixed67|fixed67
         ·linarith only[ut,nv,hiv,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
         ·rcases lt_or_ge (u) (1) with csplit2|csplit2
          ·linarith only[ii,nv,en,we,w2,w5,fixed67,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2,csplit3]
          ·linarith only[ii,we,w5,au,uv,fixed67,lit0,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit1,csplit2,csplit3]
      ·rcases trp with trp|trp|trp|trp|trp
       ·linarith only[gdiv,trp,csplit1]
       ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
       ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
       ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
       ·linarith only[ut,hiv,we,w2,w5,au,uv,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
    ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,lf,bad,gdiv,cm,zp,ma,csplit0]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lit10 with lit10|lit10|lit10|lit10
      ·linarith only[fixed,lit10]
      ·rcases lt_or_ge ((g/64)) (4) with csplit0|csplit0
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[dbl,ma]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[dbl,trp]
         ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
         ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,lf,bad,cm,dbl,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
         ·linarith only[ut,hiv,eu,we,w2,w5,fixed,lit0,lit10,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
        ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,lf,bad,cm,dbl,zp,ma]
        ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,bad,cm,dbl,zp,ma]
        ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
         ·rcases lt_or_ge ((c/128)) (1) with csplit3|csplit3
          ·linarith only[cm,cdiv,ma,csplit3]
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases lt_or_ge (i) (1) with csplit7|csplit7
            ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit7,csplit3]
            ·linarith only[ut,nv,eu,we,w2,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit7,csplit3]
           ·rcases lt_or_ge (i) (1) with csplit7|csplit7
            ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit7,csplit3]
            ·linarith only[eu,hv,lit2,csplit7]
           ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit1]
          ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
          ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
          ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
          ·linarith only[ut,hiv,eu,we,w2,w5,fixed,lit0,lit10,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
       ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,lf,bad,gdiv,cm,zp,ma,csplit0]
      ·rcases lt_or_ge ((g/64)) (4) with csplit0|csplit0
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[dbl,ma]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[dbl,trp]
         ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
         ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,lf,bad,cm,dbl,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
         ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit10,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
        ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,lf,bad,cm,dbl,zp,ma]
        ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,bad,cm,dbl,zp,ma]
        ·rcases lt_or_ge ((c/128)) (1) with csplit3|csplit3
         ·linarith only[cm,cdiv,ma,csplit3]
         ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
          ·rcases lt_or_ge (e) (1) with csplit9|csplit9
           ·rcases lit2 with lit2|lit2|lit2|lit2
            ·linarith only[fixed,lit2]
            ·linarith only[ut,ii,we,w2,au,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit9,csplit1,csplit3]
            ·linarith only[ii,hv,lit2,csplit9]
            ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
           ·rcases lit2 with lit2|lit2|lit2|lit2
            ·linarith only[fixed,lit2]
            ·rcases lt_or_ge (i) (1) with csplit7|csplit7
             ·linarith only[ut,we,w2,w5,au,fixed,lit10,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit9,csplit1,csplit7,csplit3]
             ·linarith only[ut,nv,eu,we,w2,au,lit10,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit7,csplit3]
            ·rcases lt_or_ge (i) (1) with csplit7|csplit7
             ·linarith only[ut,we,w2,w5,au,fixed,lit10,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit9,csplit1,csplit7,csplit3]
             ·linarith only[eu,hv,lit2,csplit7]
            ·linarith only[ut,nv,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit9,csplit1]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit1]
           ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
           ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
           ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
           ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit10,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
       ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,lf,bad,gdiv,cm,zp,ma,csplit0]
      ·rcases lt_or_ge ((g/64)) (4) with csplit0|csplit0
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[dbl,ma]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[dbl,trp]
         ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
         ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,lf,bad,cm,dbl,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
         ·linarith only[ut,hiv,eu,hv,we,w2,w5,fixed,lit10,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
        ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,lf,bad,cm,dbl,zp,ma]
        ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,bad,cm,dbl,zp,ma]
        ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
         ·rcases lt_or_ge ((c/128)) (1) with csplit3|csplit3
          ·linarith only[cm,cdiv,ma,csplit3]
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases lt_or_ge (i) (1) with csplit7|csplit7
            ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit10,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit7,csplit3]
            ·linarith only[ut,nv,eu,we,w2,fixed,lit10,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit7,csplit3]
           ·rcases lt_or_ge (i) (1) with csplit7|csplit7
            ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit10,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit7,csplit3]
            ·linarith only[eu,hv,lit2,csplit7]
           ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit1]
          ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
          ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
          ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
          ·linarith only[ut,hiv,eu,hv,we,w2,w5,fixed,lit10,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
       ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,lf,bad,gdiv,cm,zp,ma,csplit0]
     ·rcases lt_or_ge ((g/64)) (4) with csplit0|csplit0
      ·rcases dbl with dbl|dbl|dbl|dbl|dbl
       ·linarith only[dbl,ma]
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[dbl,trp]
        ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
        ·linarith only[ut,nb,so,ii,an,eu,we,pn,au,fixed,lf,bad,cm,dbl,trp,zp,ma]
        ·linarith only[nb,so,ii,nv,an,we,w2,w5,pn,au,fixed,bad,cm,trp,zp,ma]
        ·linarith only[hiv,hv,we,w2,w5,au,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
       ·linarith only[ut,nb,so,ii,an,eu,we,pn,au,fixed,lf,bad,cm,dbl,zp,ma]
       ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,fixed,bad,cm,dbl,zp,ma]
       ·rcases lt_or_ge ((c/128)) (1) with csplit3|csplit3
        ·linarith only[cm,cdiv,ma,csplit3]
        ·rcases lt_or_ge (i) (1) with csplit7|csplit7
         ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[ut,nv,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit7,csplit1]
           ·rcases lt_or_ge (u) (1) with csplit2|csplit2
            ·linarith only[ii,nv,en,we,w2,w5,fixed67,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2,csplit3]
            ·linarith only[en,hv,we,w5,au,fixed67,lit0,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit1,csplit2,csplit3]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit1]
           ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
           ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
           ·linarith only[nb,so,ii,nv,an,we,w2,w5,pn,au,fixed,bad,cm,trp,zp,ma]
           ·linarith only[hv,we,w2,w5,au,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit7,csplit0]
         ·rcases fixed67 with fixed67|fixed67
          ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
           ·linarith only[ut,nv,hiv,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit1]
            ·linarith only[ut,nb,so,nv,an,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma,csplit7]
            ·linarith only[un,ut,nb,so,an,eu,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit7,csplit1]
            ·linarith only[ut,nb,so,nv,an,we,w2,w5,pn,au,bad,cm,trp,zp,ma,csplit7]
            ·linarith only[ut,nv,hiv,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
          ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
           ·rcases lt_or_ge (u) (1) with csplit2|csplit2
            ·linarith only[nv,we,w2,w5,fixed67,lit0,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit7,csplit1,csplit2,csplit3]
            ·linarith only[hv,we,w5,pn,au,fixed67,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit7,csplit1,csplit2,csplit3]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit1]
            ·linarith only[ut,nb,so,nv,an,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma,csplit7]
            ·linarith only[ut,nb,so,an,eu,hv,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit7,csplit1]
            ·linarith only[ut,nb,so,nv,an,we,w2,w5,pn,au,bad,cm,trp,zp,ma,csplit7]
            ·rcases lt_or_ge (u) (1) with csplit2|csplit2
             ·linarith only[nv,we,w2,w5,pn,fixed67,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit7,csplit2,csplit0]
             ·linarith only[hv,we,w5,pn,au,fixed67,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit7,csplit2,csplit0]
      ·linarith only[nb,so,ii,nv,an,we,w2,w5,pn,au,fixed,lf,bad,gdiv,cm,zp,ma,csplit0]
    ·rcases lt_or_ge (u) (1) with csplit2|csplit2
     ·rcases lt_or_ge ((g/64)) (4) with csplit0|csplit0
      ·rcases dbl with dbl|dbl|dbl|dbl|dbl
       ·linarith only[dbl,ma]
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[dbl,trp]
        ·linarith only[un,ut,nb,so,ii,eu,hv,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
        ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,lf,bad,cm,dbl,trp,zp,ma]
        ·linarith only[un,ut,nb,so,ii,eu,hv,we,w2,pn,au,bad,cm,trp,zp,ma]
        ·rcases fixed with fixed|fixed
         ·linarith only[ut,hiv,eu,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[nb,so,ii,hv,we,w2,au,fixed,fixed67,lf,bad,cm,isrc,trp,zp,ma]
          ·linarith only[ii,nv,en,we,w2,w5,fixed67,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit2,csplit0]
       ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,lf,bad,cm,dbl,zp,ma]
       ·linarith only[un,ut,nb,so,ii,eu,hv,we,pn,au,bad,cm,dbl,zp,ma]
       ·rcases lt_or_ge ((c/128)) (1) with csplit3|csplit3
        ·linarith only[cm,cdiv,ma,csplit3]
        ·rcases fixed with fixed|fixed
         ·rcases lt_or_ge (v) (1) with csplit30|csplit30
          ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
           ·rcases lt_or_ge (e) (1) with csplit9|csplit9
            ·rcases lit2 with lit2|lit2|lit2|lit2
             ·linarith only[fixed,lit2]
             ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit30,csplit9,csplit1,csplit3]
             ·linarith only[ii,lit2,csplit30,csplit9]
             ·linarith only[ut,nv,en,hv,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
            ·rcases lit2 with lit2|lit2|lit2|lit2
             ·linarith only[fixed,lit2]
             ·rcases lt_or_ge (i) (1) with csplit7|csplit7
              ·linarith only[ut,hv,we,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit30,csplit9,csplit1,csplit7,csplit3]
              ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit30,csplit1,csplit7,csplit3]
             ·rcases lt_or_ge (i) (1) with csplit7|csplit7
              ·linarith only[ut,hv,we,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit30,csplit9,csplit1,csplit7,csplit3]
              ·linarith only[eu,lit2,csplit30,csplit7]
             ·linarith only[ut,nv,hv,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit9,csplit1]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit1]
            ·linarith only[ut,ii,eu,hv,we,w2,pn,au,lf,bad,cm,trp,zp,ma,csplit30]
            ·linarith only[ut,ii,eu,hv,we,pn,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit30,csplit1]
            ·linarith only[ut,ii,eu,hv,we,w2,pn,au,bad,cm,trp,zp,ma,csplit30]
            ·linarith only[ut,hiv,eu,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
          ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
           ·linarith only[ut,ii,eu,hv,we,w2,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit30,csplit1,csplit3]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit1]
            ·linarith only[un,ut,nb,so,ii,eu,hv,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
            ·linarith only[un,ut,nb,so,ii,eu,hv,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
            ·linarith only[un,ut,nb,so,ii,eu,hv,we,w2,pn,au,bad,cm,trp,zp,ma]
            ·linarith only[ut,ii,eu,hv,we,w2,au,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit30,csplit0]
         ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[ut,nv,hiv,hv,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
           ·linarith only[ii,nv,en,we,w2,w5,fixed67,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit1,csplit3]
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[un,ii,hv,we,w2,au,fixed,fixed67,lf,bad,gdiv,cm,isrc,zp,ma,csplit1]
           ·rcases tv with tv|tv
            ·linarith only[nb,so,ii,hv,we,w2,au,tv,fixed,lf,bad,gdiv,cm,isrc,zp,ma,csplit1]
            ·rcases trp with trp|trp|trp|trp|trp
             ·linarith only[gdiv,trp,csplit1]
             ·linarith only[nb,so,ii,an,eu,hv,we,w2,pn,au,fixed67,lf,bad,cm,trp,zp,ma]
             ·linarith only[ii,eu,hv,we,pn,tv,fixed67,lf,bad,gdiv,cm,trp,zp,ma,csplit2,csplit1]
             ·linarith only[nb,so,ii,an,eu,hv,we,w2,pn,au,fixed67,bad,cm,trp,zp,ma]
             ·linarith only[ii,nv,en,we,w2,w5,fixed67,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit2,csplit0]
      ·linarith only[ut,nb,so,ii,eu,hv,we,w2,pn,au,lf,bad,gdiv,cm,zp,ma,csplit0]
     ·linarith only[nv,hv,au,csplit2]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[ut,nb,so,nv,an,eu,cz,wh,we,pn,au,bad,gh,zp,ma]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (w) (71) with csplit5|csplit5
    ·linarith only[un,ut,ii,eu,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit5]
    ·linarith only[ut,nb,so,nv,an,eu,cz,we,pn,au,lf,bad,gh,zp,ma,csplit5]
   ·linarith only[un,ut,nb,so,ii,eu,cz,hv,we,pn,au,lf,bad,gh,zp,ma]
  ·linarith only[un,ut,nb,so,ii,an,eu,cz,we,pn,au,bad,gh,zp,ma]
  ·rcases lt_or_ge (k) (44) with csplit25|csplit25
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (k) (42) with csplit6|csplit6
     ·rcases lt_or_ge (i) (1) with csplit7|csplit7
      ·linarith only[nb,so,nv,an,we,gh,ma,csplit6,csplit7]
      ·rcases lt_or_ge (k) (41) with csplit26|csplit26
       ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit26]
       ·linarith only[ut,an,eu,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit7,csplit26]
     ·linarith only[ut,ii,an,eu,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit6]
    ·linarith only[hv,we,gh,ma,csplit25]
   ·linarith only[un,ut,ii,hiv,eu,cz,we,pn,au,lf,bad,gh,zp,ma,csplit25]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (k) (53) with csplit18|csplit18
      ·linarith only[nv,hiv,w2,w5,isrc,ma,csplit18]
      ·rcases lt_or_ge (i) (1) with csplit7|csplit7
       ·rcases lt_or_ge (k) (54) with csplit15|csplit15
        ·rcases lt_or_ge (e) (1) with csplit9|csplit9
         ·rcases lt_or_ge (w) (86) with csplit13|csplit13
          ·linarith only[un,ii,an,cz,we,au,floor,fixed67,bad,gh,zp,ma,csplit9,csplit13]
          ·rcases lt_or_ge (((r-e)/2)) (22) with csplit11|csplit11
           ·linarith only[nv,stepR,w2,csplit7,csplit9,csplit13,csplit11]
           ·linarith only[en,stepR,w5,ma,csplit7,csplit15,csplit11]
         ·linarith only[nv,w2,w5,ma,csplit7,csplit9,csplit15]
        ·linarith only[ii,an,eu,hv,we,au,floor,fixed67,bad,cm,zp,ma,csplit15]
       ·rcases lt_or_ge (u) (1) with csplit2|csplit2
        ·rcases lt_or_ge (w) (86) with csplit13|csplit13
         ·rcases lt_or_ge ((T/4)) (27) with csplit19|csplit19
          ·linarith only[un,an,cz,we,au,tu,fixed67,bad,gh,isrc,zp,ma,csplit7,csplit19,csplit13]
          ·linarith only[un,eu,cz,hv,we,au,tu,floor,bad,gh,zp,ma,csplit7,csplit19,csplit13]
         ·linarith only[eu,hv,we,floor,fixed67,bad,cm,zp,ma,csplit2,csplit7,csplit18,csplit13]
        ·linarith only[eu,hv,we,au,floor,fixed67,bad,cm,zp,ma,csplit2,csplit7,csplit18]
     ·rcases tv with tv|tv
      ·linarith only[tv,lit0]
      ·rcases lt_or_ge (u) (1) with csplit2|csplit2
       ·rcases lt_or_ge (i) (1) with csplit7|csplit7
        ·rcases lt_or_ge (k) (54) with csplit15|csplit15
         ·rcases lt_or_ge (e) (1) with csplit9|csplit9
          ·rcases lt_or_ge (((r-e)/2)) (22) with csplit11|csplit11
           ·linarith only[nv,stepR,hv,we,w2,gh,csplit7,csplit9,csplit11]
           ·linarith only[en,stepR,hv,we,ma,csplit15,csplit11]
          ·linarith only[hv,we,w5,ma,csplit7,csplit9,csplit15]
         ·linarith only[ii,eu,hv,we,tv,floor,fixed67,bad,cm,zp,ma,csplit2,csplit15]
        ·rcases lt_or_ge ((T/4)) (25) with csplit17|csplit17
         ·rcases lt_or_ge (w) (87) with csplit14|csplit14
          ·linarith only[cz,hv,we,tu,tv,fixed67,bad,gh,isrc,zp,ma,csplit2,csplit7,csplit17,csplit14]
          ·linarith only[nv,hiv,hv,we,w5,isrc,ma,csplit14]
         ·rcases lt_or_ge (k) (53) with csplit18|csplit18
          ·linarith only[nv,hiv,w2,w5,isrc,ma,csplit18]
          ·linarith only[eu,hv,we,tv,floor,fixed67,bad,cm,zp,ma,csplit2,csplit7,csplit18]
       ·linarith only[nv,hv,au,csplit2]
   ·rcases fixed with fixed|fixed
    ·rcases lt_or_ge (w) (86) with csplit13|csplit13
     ·linarith only[un,ut,ii,eu,cz,we,w2,au,lit0,bad,gh,zp,ma,csplit13]
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (i) (1) with csplit7|csplit7
       ·rcases lt_or_ge (e) (1) with csplit9|csplit9
        ·linarith only[ut,ii,we,fixed,lit0,lit2,bad,cm,isrc,zp,ma,csplit9,csplit13]
        ·rcases hv with hv|hv
         ·rcases lt_or_ge (k) (54) with csplit15|csplit15
          ·linarith only[w5,ma,csplit7,csplit9,csplit13,csplit15]
          ·linarith only[ut,ii,eu,hv,we,fixed,lit0,bad,cm,zp,ma,csplit13,csplit15]
         ·linarith only[hv,we,w5,ma,csplit7,csplit9,csplit13]
       ·rcases lt_or_ge (p) (159) with csplit27|csplit27
        ·linarith only[ut,nv,hiv,eu,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit27]
        ·linarith only[ut,hiv,eu,we,fixed,lit2,bad,cm,zp,ma,csplit7,csplit13,csplit27]
      ·rcases lt_or_ge (i) (1) with csplit7|csplit7
       ·rcases lt_or_ge (e) (1) with csplit9|csplit9
        ·linarith only[ii,lit2,isrc,csplit9]
        ·rcases hv with hv|hv
         ·rcases lt_or_ge (k) (54) with csplit15|csplit15
          ·linarith only[w5,ma,csplit7,csplit9,csplit13,csplit15]
          ·linarith only[ut,ii,eu,hv,we,fixed,lit0,bad,cm,zp,ma,csplit13,csplit15]
         ·linarith only[hv,we,w5,ma,csplit7,csplit9,csplit13]
       ·linarith only[hiv,eu,lit2,csplit7]
      ·linarith only[ut,nv,en,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,hiv,an,w2,w5,au,fixed,fixed67,bad,cm,isrc,zp,ma]
     ·linarith only[en,we,w2,w5,au,uv,fixed67,lit0,bad,cm,isrc,zp,ma]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lit10 with lit10|lit10|lit10|lit10
      ·linarith only[fixed,lit10]
      ·rcases lt_or_ge (w) (86) with csplit13|csplit13
       ·linarith only[un,ut,ii,eu,cz,hv,we,au,lit0,bad,gh,zp,ma,csplit13]
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·rcases lt_or_ge (i) (1) with csplit7|csplit7
         ·linarith only[we,w5,lit10,lit2,ma,csplit7,csplit13]
         ·rcases lt_or_ge (p) (159) with csplit27|csplit27
          ·linarith only[hiv,eu,hv,we,lit0,lit10,lit2,ma,csplit27]
          ·linarith only[ut,eu,hv,we,fixed,lit2,bad,cm,zp,ma,csplit7,csplit13,csplit27]
        ·rcases lt_or_ge (i) (1) with csplit7|csplit7
         ·linarith only[hv,we,w5,lit10,lit2,ma,csplit7,csplit13]
         ·linarith only[eu,hv,lit2,csplit7]
        ·linarith only[ut,nv,en,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
      ·rcases lt_or_ge (w) (86) with csplit13|csplit13
       ·linarith only[ut,ii,an,eu,cz,hv,we,au,lit10,bad,gh,zp,ma,csplit13]
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·rcases lt_or_ge (e) (1) with csplit9|csplit9
         ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit9,csplit13]
         ·rcases lt_or_ge (i) (1) with csplit7|csplit7
          ·linarith only[ut,hv,we,w5,fixed,lit10,bad,cm,zp,ma,csplit9,csplit7,csplit13]
          ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,bad,cm,zp,ma,csplit7,csplit13]
        ·rcases lt_or_ge (i) (1) with csplit7|csplit7
         ·rcases lt_or_ge (e) (1) with csplit9|csplit9
          ·linarith only[ii,hv,lit2,csplit9]
          ·linarith only[ut,hv,we,w5,fixed,lit10,bad,cm,zp,ma,csplit7,csplit9,csplit13]
         ·linarith only[eu,hv,lit2,csplit7]
        ·linarith only[ut,nv,en,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
      ·rcases lt_or_ge (w) (86) with csplit13|csplit13
       ·linarith only[un,ut,ii,eu,cz,hv,we,au,lit10,bad,gh,zp,ma,csplit13]
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·rcases lt_or_ge (i) (1) with csplit7|csplit7
         ·rcases lt_or_ge (e) (1) with csplit9|csplit9
          ·linarith only[ut,ii,hv,we,fixed,lit10,lit2,bad,cm,zp,ma,csplit13,csplit9]
          ·rcases lt_or_ge (k) (54) with csplit15|csplit15
           ·linarith only[w5,ma,csplit7,csplit13,csplit9,csplit15]
           ·linarith only[ut,ii,eu,hv,we,fixed,lit10,bad,cm,zp,ma,csplit13,csplit15]
         ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,bad,cm,zp,ma,csplit7,csplit13]
        ·rcases lt_or_ge (i) (1) with csplit7|csplit7
         ·rcases lt_or_ge (e) (1) with csplit9|csplit9
          ·linarith only[ii,hv,lit2,csplit9]
          ·rcases lt_or_ge (k) (54) with csplit15|csplit15
           ·linarith only[w5,ma,csplit7,csplit13,csplit9,csplit15]
           ·linarith only[ut,ii,eu,hv,we,fixed,lit10,bad,cm,zp,ma,csplit13,csplit15]
         ·linarith only[eu,hv,lit2,csplit7]
        ·linarith only[ut,nv,en,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[nv,hiv,an,w2,w5,au,fixed,fixed67,bad,cm,isrc,zp,ma]
      ·linarith only[en,hv,we,w2,w5,au,fixed67,lit0,bad,cm,isrc,zp,ma]
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (v) (1) with csplit30|csplit30
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit7|csplit7
        ·rcases lt_or_ge (e) (1) with csplit9|csplit9
         ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit30,csplit9]
         ·rcases lt_or_ge (k) (54) with csplit15|csplit15
          ·linarith only[hv,we,w5,ma,csplit7,csplit9,csplit15]
          ·linarith only[ut,ii,eu,hv,we,fixed,lit0,bad,cm,zp,ma,csplit30,csplit15]
        ·rcases lt_or_ge (p) (159) with csplit27|csplit27
         ·linarith only[hiv,eu,hv,we,lit0,lit2,ma,csplit7,csplit27]
         ·linarith only[ut,hiv,eu,hv,we,fixed,lit2,bad,cm,zp,ma,csplit7,csplit27]
       ·rcases lt_or_ge (i) (1) with csplit7|csplit7
        ·rcases lt_or_ge (e) (1) with csplit9|csplit9
         ·linarith only[ii,lit2,csplit30,csplit9]
         ·rcases lt_or_ge (k) (54) with csplit15|csplit15
          ·linarith only[hv,we,w5,ma,csplit7,csplit9,csplit15]
          ·linarith only[ut,ii,eu,hv,we,fixed,lit0,bad,cm,zp,ma,csplit30,csplit15]
        ·linarith only[hiv,eu,lit2,csplit7]
       ·linarith only[ut,nv,en,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
      ·linarith only[ut,ii,eu,hv,we,w2,fixed,lit0,bad,cm,zp,ma,csplit30]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[nv,hiv,an,w2,w5,au,fixed,fixed67,bad,cm,isrc,zp,ma]
      ·linarith only[ii,en,hv,we,w2,w5,au,fixed67,lit0,bad,cm,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (u) (1) with csplit2|csplit2
      ·rcases lt_or_ge (e) (1) with csplit9|csplit9
       ·rcases lt_or_ge (((r-e)/2)) (22) with csplit11|csplit11
        ·rcases lt_or_ge (w) (86) with csplit13|csplit13
         ·linarith only[ii,nv,an,cz,we,w2,au,floor,fixed67,lf,bad,zp,ma,csplit9,csplit13]
         ·linarith only[nv,stepR,w2,isrc,csplit9,csplit13,csplit11]
        ·rcases lt_or_ge ((T/4)) (53) with csplit23|csplit23
         ·linarith only[ii,en,stepR,we,w5,tu,fixed67,lf,bad,cm,isrc,zp,ma,csplit2,csplit23,csplit11]
         ·linarith only[en,stepR,hv,we,w5,tu,floor,lf,bad,cm,isrc,zp,ma,csplit2,csplit23,csplit11]
       ·linarith only[nv,we,w2,w5,floor,fixed67,lf,bad,cm,isrc,zp,ma,csplit2,csplit9]
      ·linarith only[en,hv,we,w5,au,floor,fixed67,lf,bad,cm,isrc,zp,ma,csplit2]
     ·rcases tv with tv|tv
      ·linarith only[tv,lit0]
      ·rcases lt_or_ge (u) (1) with csplit2|csplit2
       ·rcases lt_or_ge (i) (1) with csplit7|csplit7
        ·rcases lt_or_ge (e) (1) with csplit9|csplit9
         ·rcases lt_or_ge (k) (70) with csplit24|csplit24
          ·rcases lt_or_ge (((r-e)/2)) (22) with csplit11|csplit11
           ·linarith only[nv,stepR,hv,we,w2,gh,csplit7,csplit9,csplit11]
           ·linarith only[en,stepR,hv,we,ma,csplit24,csplit11]
          ·linarith only[ii,hv,we,au,tv,floor,fixed67,lf,bad,cm,zp,ma,csplit9,csplit24]
         ·linarith only[hv,we,w5,tv,floor,fixed67,lf,bad,cm,zp,ma,csplit2,csplit7,csplit9]
        ·linarith only[nv,hv,w2,w5,floor,fixed67,lf,bad,cm,isrc,zp,ma,csplit2,csplit7]
       ·linarith only[nv,hv,au,csplit2]
   ·linarith only[ut,hiv,we,w2,w5,au,uv,lit0,lf,bad,cm,isrc,zp,ma]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lit10 with lit10|lit10|lit10|lit10
      ·linarith only[fixed,lit10]
      ·linarith only[ut,hiv,eu,we,w2,w5,fixed,lit0,lit10,lf,bad,cm,zp,ma]
      ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit10,lf,bad,cm,isrc,zp,ma]
      ·linarith only[ut,hiv,eu,hv,we,w2,w5,fixed,lit10,lf,bad,cm,zp,ma]
     ·linarith only[hiv,hv,we,w2,w5,au,fixed,lit0,lf,bad,cm,isrc,zp,ma]
    ·linarith only[ut,hiv,eu,hv,we,w2,w5,au,lit0,lf,bad,cm,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[nv,en,we,w2,w5,au,floor,fixed67,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,hiv,we,w2,w5,au,uv,lit0,lf,bad,cm,isrc,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases lit10 with lit10|lit10|lit10|lit10
     ·linarith only[fixed,lit10]
     ·linarith only[ut,hiv,eu,we,w2,w5,au,lit0,lit10,lf,bad,cm,zp,ma]
     ·linarith only[ut,hiv,w2,w5,au,uv,fixed,lit10,lf,bad,cm,isrc,zp,ma]
     ·linarith only[ut,hiv,eu,we,w2,w5,au,uv,lit10,lf,bad,cm,zp,ma]
    ·linarith only[hiv,eu,we,w2,w5,au,uv,fixed,lit0,lf,bad,cm,zp,ma]

set_option maxHeartbeats 85000000 in
theorem quoteT640ek8192x72 : TriEligible72 .e .psi 64 ⟨1000051000,906707936,-1021730705,204305588,626703664,-831004972,-155438973,0,35304530,815442302,18414259,25785463,-341771020,10,31121179,0,18729812⟩ 0 12179824:=by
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
  have hpos:(0:ℤ)<64:=by omega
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
  have bad:0≤ -1-((1000051000)*(i-b)+(906707936)*b+(-1021730705)*v+(204305588)*k+(626703664)*(r-u)+(-831004972)*e+(-155438973)*(w-u)+(35304530)*c+(18414259)*p+(25785463)*T+(10)*z+(31121179)*L+(18729812)*yT+12179824*yV):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,so,ii,rn,hs,cz,gap,pn,bad,zp,ezr,erz,zeroC]
   ·linarith only[un,ut,bi,ii,nv,cz,gap,pn,bad,zp,ezr,erz,zeroC]
  ·rcases gap with gap|gap
   ·rcases fixed with fixed|fixed
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[ut,bi,nv,en,cz,hz,tight,pn,fixed,lf,bad,zpay,zp,ez,zeroC]
     ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
      ·linarith only[fixed,zero67plus]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,bi,ii,lim,cz,gap,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,bi,ii,hiv,lim,cz,uv,lf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
       ·linarith only[un,ut,bi,ii,lim,cz,lf,bad,zpay,zero67plus,zero67,zp,ez,ezr,zeroC]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,bi,en,lim,cz,lf,bad,za,zero67,zp,ez,ezr,erz,zeroC]
        ·linarith only[ut,bi,hiv,en,cz,hz,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[un,ut,bi,ii,lim,cz,lf,bad,zpay,zero67plus,zero67,zp,ez,ezr,zeroC]
       ·linarith only[un,ut,bi,ii,en,lim,cz,lf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,bi,ii,lim,cz,gap,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,bi,en,lim,cz,lf,bad,za,zero67,zp,ez,ezr,erz,zeroC]
        ·linarith only[ut,bi,hiv,en,cz,hz,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,en,lim,cz,fixed,lf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,rn,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,bi,ii,lim,cz,gap,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,bi,hiv,en,cz,hz,fixed,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,bi,en,lim,cz,lf,bad,za,zero67,zp,ez,ezr,erz,zeroC]
        ·linarith only[ut,bi,hiv,en,cz,hz,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[bi,nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
     ·rcases lt_or_ge ((T/4)) (33) with csplit0|csplit0
      ·linarith only[bi,ii,nv,rn,cz,hz,tight,ur,tu,fixed67,lf,bad,zp,erz,zeroC,csplit0]
      ·rcases lt_or_ge ((T/4)) (35) with csplit1|csplit1
       ·rcases lt_or_ge (i) (1) with csplit2|csplit2
        ·linarith only[bi,nv,rn,an,cz,gap,tu,floor,lf,bad,zp,ezr,erz,zeroC,csplit0,csplit2]
        ·linarith only[bi,nv,rn,en,cz,tight,tu,fixed67,lf,bad,zp,ezr,erz,zeroC,csplit1,csplit2]
       ·linarith only[bi,nv,rn,cz,hz,tight,tu,floor,lf,bad,zp,ez,ezr,erz,zeroC,csplit1]
   ·rcases fixed with fixed|fixed
    ·rcases hv with hv|hv
     ·rcases fZ with fZ|fZ
      ·rcases zpay with zpay|zpay|zpay
       ·linarith only[fZ,zpay]
       ·linarith only[ut,bi,nv,en,cz,tight,gap,pn,lf,bad,fZ,zpay,zp,ez,zeroC]
       ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
        ·linarith only[fZ,zero67]
        ·linarith only[un,ut,bi,ii,eu,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
        ·linarith only[ut,bi,ii,lim,cz,hv,gap,lf,bad,fZ,zero67,zp,ezr,erz,zeroC]
        ·linarith only[un,ut,bi,ii,nv,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[un,ut,bi,cz,hv,tight,gap,au,lf,bad,zero67,zp,ez,erz,zeroC]
        ·linarith only[un,ut,bi,ii,nv,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[un,ut,bi,ii,nv,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[fixed,fZ]
     ·rcases large with large|large
      ·linarith only[nv,en,hv,tight,gap,large,ez,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,bi,nv,rn,cz,hv,fixed,lf,bad,large,za,zp,ez,ezr,zeroC]
       ·rcases zpay with zpay|zpay|zpay
        ·linarith only[fixed,zpay]
        ·linarith only[nv,en,hv,gap,zpay,za,ez,zeroC]
        ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
         ·linarith only[fixed,zero67]
         ·linarith only[un,ut,bi,nv,rn,lim,cz,hv,lf,bad,zpay,zero67,zp,ezr,zeroC]
         ·rcases vc with vc|vc
          ·linarith only[un,ut,bi,ii,cz,hv,gap,vc,lf,bad,zero67,zp,ezr,erz,zeroC]
          ·linarith only[ut,bi,ii,en,cz,hv,vc,lf,bad,zero67,zp,ezr,erz,zeroC]
         ·linarith only[un,ut,bi,ii,nv,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
         ·rcases vc with vc|vc
          ·linarith only[ut,bi,ii,cz,gap,vc,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
          ·linarith only[ut,bi,ii,en,cz,vc,lf,bad,za,zero67,zp,ezr,erz,zeroC]
         ·linarith only[un,ut,bi,ii,nv,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
         ·linarith only[un,ut,bi,ii,nv,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[bi,ii,nv,rn,cz,tight,gap,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
     ·linarith only[un,bi,ii,nv,an,cz,gap,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
  ·rcases gap with gap|gap
   ·rcases fixed with fixed|fixed
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[ut,bi,nv,en,cz,tight,pn,fixed,lf,bad,zpay,zp,ez,erz,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,bi,ii,lim,cz,gap,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,bi,nv,hiv,en,lim,cz,fixed,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,rn,lim,cz,lf,bad,zero67,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,en,cz,tight,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[bi,nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
     ·linarith only[bi,nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
   ·rcases fixed with fixed|fixed
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[ut,bi,nv,en,cz,tight,gap,pn,fixed,lf,bad,zpay,zp,ez,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,bi,ii,eu,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,bi,ii,en,lim,cz,gap,fixed,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,ii,nv,rn,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,hiv,an,en,cz,tight,gap,au,lf,bad,zero67,zp,erz,zeroC]
      ·linarith only[ut,bi,ii,nv,rn,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,ii,nv,rn,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[bi,ii,nv,rn,cz,tight,gap,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
     ·linarith only[bi,ii,nv,rn,cz,tight,gap,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·linarith only[ut,bi,nv,en,cz,fixed,lf,bad,rb,zp,ez,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[bi,nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
    ·linarith only[bi,nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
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
  have hpos:(0:ℤ)<64:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  simp only[jetSpec72,skipSpec] at wv
  have gdiv:g=64*(g/64):=by clear * - hg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fyV:-4*64≤yV:=by clear * - wv;omega
  have f0x:2*64≤g∨4*(k-r+w)≤64-1∨64+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000051000)*(i-b)+(906707936)*b+(-1021730705)*v+(204305588)*k+(626703664)*(r-u)+(-831004972)*e+(-155438973)*(w-u)+(35304530)*c+(815442302)*e+(18414259)*p+(25785463)*T+(-341771020)*g+(10)*z+(31121179)*L+(18729812)*yT+12179824*yV):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fy with fy|fy|fy|fy|fy
   ·linarith only[un,ut,bi,so,ii,hiv,cz,isrc,au,uk,floor,lf,bad,gh,ff,zp,fy,fyV]
   ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyV]
   ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyV]
   ·linarith only[ut,nb,so,hiv,eu,cz,we,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyV]
   ·linarith only[ut,bi,ii,hiv,cz,we,isrc,au,uv,floor,lf,bad,gh,ff,zp,fy,fyV]
  ·rcases fy with fy|fy|fy|fy|fy
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,lf,bad,gh,ff,zp,fy,fyV]
   ·rcases fx with fx|fx|fx
    ·rcases lt_or_ge (w) (58) with csplit0|csplit0
     ·linarith only[un,ut,bi,ii,hiv,eu,cz,pn,au,lf,bad,gh,ff,zp,fy,fyV,csplit0]
     ·rcases lt_or_ge ((g/64)) (2) with csplit1|csplit1
      ·rcases lt_or_ge (i) (1) with csplit2|csplit2
       ·rcases lt_or_ge (u) (1) with csplit3|csplit3
        ·linarith only[ut,nb,so,nv,eu,pn,lf,bad,gdiv,cm,fx,zp,fy,fyV,csplit0,csplit1,csplit2,csplit3]
        ·linarith only[ut,nb,so,ii,nv,eu,cz,pn,au,lf,bad,gh,ff,fx,zp,fy,fyV,csplit3]
       ·rcases lt_or_ge (k) (28) with csplit4|csplit4
        ·linarith only[nb,so,nv,hiv,csplit0,csplit4]
        ·linarith only[un,ut,so,hiv,eu,cz,pn,au,lf,bad,gh,ff,fx,zp,fy,fyV,csplit2,csplit4]
      ·linarith only[ut,nb,so,ii,nv,an,eu,pn,au,lf,bad,gdiv,cm,ff,fx,zp,fy,fyV,csplit1]
    ·linarith only[fx,fy]
    ·linarith only[fx,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[fx,fy]
    ·linarith only[ut,nb,so,ii,an,eu,cz,we,pn,au,bad,gh,ff,fx,zp,fy,fyV]
    ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,fx,zp,fy,fyV]
   ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,zp,fy,fyV]
   ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,zp,fy,fyV]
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
  have hpos:(0:ℤ)<64:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have cdiv:c=128*(c/128)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000051000)*(i-b)+(906707936)*b+(-1021730705)*v+(204305588)*k+(626703664)*(r-u)+(-831004972)*e+(-155438973)*(w-u)+(35304530)*c+(815442302)*e+(18414259)*p+(25785463)*T+(-341771020)*g+(10)*z+(31121179)*L+(18729812)*yT+12179824*yV):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,so,ii,nv,hs,an,eu,cz,pn,au,ue,bad,nw,zp,nm,ml,my,mz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,bad,gh,nw,zp,nm,ml,mz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,bad,gh,nw,zp,nm,mz]
   ·linarith only[ut,so,ii,nv,hs,an,eu,cz,pn,au,bad,gh,nw,zp,nm,ml,mz]
   ·rcases my with my|my
    ·linarith only[ut,nb,so,rn,pn,au,uv,ue,floor,bad,rb,cm,nw,zp,nm,ml,my,mz]
    ·linarith only[nb,so,ii,rn,an,cz,pn,au,ue,floor,bad,rb,gh,nw,zp,nm,my,mz]
  ·rcases mg with mg|mg
   ·rcases my with my|my
    ·rcases mz with mz|mz|mz|mz|mz
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mz]
     ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nw,zp,nm,mz]
     ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,nw,zp,nm,ml,mg,mz]
     ·linarith only[ut,nb,so,hiv,eu,pn,au,uv,floor,bad,cm,nw,zp,nm,mg,my,mz]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mg,my]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
      ·linarith only[cm,cdiv,mz,csplit0]
      ·linarith only[un,ut,nb,so,ii,isrc,pn,ue,bad,cdiv,nw,zp,nm,mg,my,mz,csplit0]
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
  have hpos:(0:ℤ)<64:=by omega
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
  have dbl:g≤64∨3*64≤g∨4*(k-r+w)≤9*64∨4*(k-r+w)=10*64∧0≤L∨11*64≤4*(k-r+w):=by clear * - hb2 hg bucket;omega
  have trp:g≤2*64∨4*64≤g∨4*(k-r+w)≤15*64∨4*(k-r+w)=16*64∧0≤L∧ -64≤xT∨17*64≤4*(k-r+w):=by clear * - hb3 hg bucket;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000051000)*(i-b)+(906707936)*b+(-1021730705)*v+(204305588)*k+(626703664)*(r-u)+(-831004972)*e+(-155438973)*(w-u)+(35304530)*c+(815442302)*e+(18414259)*p+(25785463)*T+(-341771020)*g+(10)*z+(31121179)*L+(18729812)*yT+12179824*yV):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases lt_or_ge ((g/64)) (4) with csplit0|csplit0
   ·rcases dbl with dbl|dbl|dbl|dbl|dbl
    ·linarith only[dbl,ma]
    ·rcases trp with trp|trp|trp|trp|trp
     ·linarith only[dbl,trp]
     ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
     ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,trp,zp,ma]
     ·linarith only[ut,bi,so,ii,nv,an,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
     ·linarith only[ut,bi,nv,we,w2,w5,pn,au,floor,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
    ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,zp,ma]
    ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,bad,cm,dbl,zp,ma]
    ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
     ·rcases lt_or_ge ((c/128)) (1) with csplit5|csplit5
      ·linarith only[cm,cdiv,ma,csplit5]
      ·rcases lit0 with lit0|lit0|lit0
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[fixed67,lit0]
        ·rcases hv with hv|hv
         ·rcases lt_or_ge (u) (1) with csplit2|csplit2
          ·linarith only[bi,nv,en,we,w2,w5,floor,fixed67,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit1,csplit2,csplit5]
          ·linarith only[bi,ii,hv,we,w5,pn,au,fixed67,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit1,csplit2,csplit5]
         ·rcases lt_or_ge (u) (1) with csplit2|csplit2
          ·linarith only[bi,nv,en,we,w2,w5,floor,fixed67,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit1,csplit5]
          ·linarith only[nv,hv,au,csplit2]
       ·rcases fixed with fixed|fixed
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·linarith only[ut,bi,nv,eu,we,w2,w5,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit5]
         ·rcases lt_or_ge (e) (1) with csplit6|csplit6
          ·linarith only[ii,lit2,isrc,csplit6]
          ·rcases lt_or_ge (i) (1) with csplit4|csplit4
           ·linarith only[ut,bi,we,w2,w5,au,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit4,csplit6,csplit5]
           ·linarith only[hiv,eu,lit2,csplit4]
         ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit1,csplit5]
        ·rcases fixed67 with fixed67|fixed67
         ·linarith only[ut,bi,nv,hiv,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
         ·rcases lt_or_ge (u) (1) with csplit2|csplit2
          ·linarith only[bi,ii,nv,en,we,w2,w5,fixed67,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2,csplit5]
          ·linarith only[bi,ii,we,w5,au,uv,fixed67,lit0,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit1,csplit2,csplit5]
       ·rcases fixed with fixed|fixed
        ·rcases hv with hv|hv
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·rcases lt_or_ge (i) (1) with csplit4|csplit4
           ·linarith only[ut,bi,eu,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit4,csplit5]
           ·linarith only[ut,bi,nv,eu,we,w2,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit4,csplit5]
          ·rcases lt_or_ge (i) (1) with csplit4|csplit4
           ·linarith only[ut,bi,eu,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit4,csplit5]
           ·linarith only[eu,hv,lit2,csplit4]
          ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit1,csplit5]
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·rcases lt_or_ge (i) (1) with csplit4|csplit4
           ·rcases lt_or_ge (v) (1) with csplit7|csplit7
            ·rcases lt_or_ge (e) (1) with csplit6|csplit6
             ·linarith only[ut,bi,ii,hv,we,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit7,csplit6,csplit5]
             ·linarith only[ut,bi,hv,we,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit4,csplit7,csplit6,csplit5]
            ·linarith only[ut,bi,ii,eu,hv,we,w2,au,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit7,csplit5]
           ·linarith only[ut,bi,hiv,eu,hv,we,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit4,csplit5]
          ·rcases lt_or_ge (i) (1) with csplit4|csplit4
           ·rcases lt_or_ge (v) (1) with csplit7|csplit7
            ·rcases lt_or_ge (e) (1) with csplit6|csplit6
             ·linarith only[ii,lit2,csplit7,csplit6]
             ·linarith only[ut,bi,hv,we,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit4,csplit7,csplit6,csplit5]
            ·linarith only[ut,bi,ii,eu,hv,we,w2,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit7,csplit5]
           ·linarith only[hiv,eu,lit2,csplit4]
          ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit1,csplit5]
        ·rcases lt_or_ge (i) (1) with csplit4|csplit4
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[ut,bi,nv,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit4,csplit1]
          ·rcases lt_or_ge (u) (1) with csplit2|csplit2
           ·linarith only[bi,ii,nv,en,we,w2,w5,fixed67,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2,csplit5]
           ·linarith only[bi,ii,we,w5,au,uv,fixed67,lit0,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit1,csplit2,csplit5]
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[ut,bi,nv,hiv,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
          ·rcases lt_or_ge (u) (1) with csplit2|csplit2
           ·linarith only[bi,nv,we,w2,w5,fixed67,lit0,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit4,csplit1,csplit2,csplit5]
           ·linarith only[bi,hiv,we,w5,pn,au,fixed67,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit4,csplit1,csplit2,csplit5]
     ·rcases lit0 with lit0|lit0|lit0
      ·rcases fixed with fixed|fixed
       ·linarith only[fixed,lit0]
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[gdiv,trp,csplit1]
        ·linarith only[nb,so,ii,nv,an,we,w2,w5,pn,au,lit0,lf,bad,cm,trp,zp,ma]
        ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
        ·linarith only[bi,so,ii,nv,an,we,w2,w5,pn,au,lit0,bad,cm,trp,zp,ma]
        ·linarith only[bi,nv,we,w2,w5,pn,au,floor,fixed,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
      ·rcases trp with trp|trp|trp|trp|trp
       ·linarith only[gdiv,trp,csplit1]
       ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
       ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
       ·linarith only[ut,bi,so,ii,nv,an,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
       ·linarith only[ut,bi,hiv,we,w2,w5,au,uv,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
      ·rcases fixed with fixed|fixed
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[gdiv,trp,csplit1]
        ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
        ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
        ·linarith only[ut,bi,so,ii,nv,an,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
        ·linarith only[ut,bi,eu,we,w2,w5,pn,floor,fixed,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit1]
         ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
         ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
         ·linarith only[nb,so,ii,nv,an,we,w2,w5,pn,au,fixed,bad,cm,trp,zp,ma]
         ·linarith only[bi,we,w2,w5,au,uv,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit4,csplit0]
        ·rcases fixed67 with fixed67|fixed67
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit1]
          ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
          ·linarith only[ut,nb,so,nv,an,eu,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit4,csplit1]
          ·linarith only[ut,bi,so,nv,an,we,w2,w5,pn,au,bad,cm,trp,zp,ma,csplit4]
          ·linarith only[ut,bi,nv,hiv,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit1]
          ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
          ·linarith only[ut,nb,so,nv,an,eu,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit4,csplit1]
          ·linarith only[ut,bi,so,nv,an,we,w2,w5,pn,au,bad,cm,trp,zp,ma,csplit4]
          ·linarith only[bi,nv,we,w2,w5,pn,au,fixed67,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit4,csplit0]
   ·linarith only[ut,nb,so,ii,nv,an,we,w2,w5,pn,au,lf,bad,gdiv,cm,zp,ma,csplit0]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[ut,nb,so,ii,nv,an,eu,cz,we,pn,au,bad,gh,zp,ma]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (w) (71) with csplit8|csplit8
    ·linarith only[un,ut,bi,ii,eu,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit8]
    ·linarith only[ut,nb,so,nv,an,eu,cz,we,pn,au,lf,bad,cm,zp,ma,csplit8]
   ·linarith only[ut,nb,so,ii,eu,cz,hv,we,pn,au,lf,bad,gh,zp,ma]
  ·rcases lt_or_ge (k) (39) with csplit9|csplit9
   ·rcases lt_or_ge (i) (1) with csplit4|csplit4
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit9,csplit4]
    ·rcases lt_or_ge (w) (78) with csplit10|csplit10
     ·linarith only[un,ut,bi,hiv,eu,cz,we,pn,au,bad,gh,zp,ma,csplit4,csplit10]
     ·rcases lt_or_ge (u) (1) with csplit2|csplit2
      ·linarith only[ut,nb,so,nv,hiv,eu,pn,bad,cm,zp,ma,csplit10,csplit2]
      ·linarith only[ut,nb,so,nv,eu,cz,we,pn,au,bad,gh,zp,ma,csplit4,csplit2]
   ·rcases lt_or_ge (w) (77) with csplit11|csplit11
    ·linarith only[un,ut,bi,ii,hiv,eu,cz,we,pn,au,bad,gh,zp,ma,csplit11]
    ·rcases hv with hv|hv
     ·rcases fixed with fixed|fixed
      ·rcases lt_or_ge (((r-e)/2)) (26) with csplit12|csplit12
       ·linarith only[eu,stepR,ma,csplit9,csplit11,csplit12]
       ·linarith only[ut,bi,ii,stepR,hv,pn,fixed,bad,cm,zp,ma,csplit9,csplit11,csplit12]
      ·rcases lt_or_ge (u) (1) with csplit2|csplit2
       ·linarith only[bi,ii,eu,hv,we,pn,fixed,bad,cm,zp,ma,csplit9,csplit11,csplit2]
       ·linarith only[ut,nb,so,ii,eu,cz,we,pn,au,bad,gh,zp,ma,csplit9,csplit2]
     ·linarith only[hv,we,ma,csplit11]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (k) (42) with csplit13|csplit13
    ·rcases lt_or_ge (i) (1) with csplit4|csplit4
     ·linarith only[nb,so,nv,an,we,gh,ma,csplit13,csplit4]
     ·linarith only[ut,nb,so,nv,an,eu,cz,we,pn,au,lf,bad,gh,zp,ma,csplit4]
    ·linarith only[ut,bi,ii,an,eu,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit13]
   ·linarith only[ut,nb,so,ii,eu,cz,hv,we,pn,au,lf,bad,gh,zp,ma]
  ·rcases fixed with fixed|fixed
   ·rcases lit0 with lit0|lit0|lit0
    ·linarith only[fixed,lit0]
    ·rcases lt_or_ge (w) (86) with csplit19|csplit19
     ·linarith only[un,ut,bi,ii,eu,cz,we,w2,au,lit0,bad,gh,zp,ma,csplit19]
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (i) (1) with csplit4|csplit4
       ·rcases lt_or_ge (e) (1) with csplit6|csplit6
        ·linarith only[ut,bi,ii,we,fixed,lit0,lit2,bad,cm,isrc,zp,ma,csplit6,csplit19]
        ·rcases hv with hv|hv
         ·rcases lt_or_ge (k) (54) with csplit21|csplit21
          ·linarith only[w5,ma,csplit4,csplit6,csplit19,csplit21]
          ·linarith only[ut,bi,ii,eu,hv,we,fixed,lit0,bad,cm,zp,ma,csplit19,csplit21]
         ·linarith only[hv,we,w5,ma,csplit4,csplit6,csplit19]
       ·rcases lt_or_ge (p) (159) with csplit27|csplit27
        ·linarith only[ut,bi,nv,hiv,eu,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit27]
        ·linarith only[ut,bi,hiv,eu,we,fixed,lit2,bad,cm,zp,ma,csplit4,csplit19,csplit27]
      ·rcases lt_or_ge (i) (1) with csplit4|csplit4
       ·rcases lt_or_ge (e) (1) with csplit6|csplit6
        ·linarith only[ii,lit2,isrc,csplit6]
        ·rcases hv with hv|hv
         ·rcases lt_or_ge (k) (54) with csplit21|csplit21
          ·linarith only[w5,ma,csplit4,csplit6,csplit19,csplit21]
          ·linarith only[ut,bi,ii,eu,hv,we,fixed,lit0,bad,cm,zp,ma,csplit19,csplit21]
         ·linarith only[hv,we,w5,ma,csplit4,csplit6,csplit19]
       ·linarith only[hiv,eu,lit2,csplit4]
      ·linarith only[ut,bi,nv,en,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (w) (86) with csplit19|csplit19
      ·linarith only[un,ut,bi,ii,eu,cz,hv,we,au,lit0,bad,gh,zp,ma,csplit19]
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·linarith only[fixed,lit10]
         ·linarith only[we,w5,lit10,lit2,ma,csplit4,csplit19]
         ·rcases lt_or_ge (e) (1) with csplit6|csplit6
          ·linarith only[ut,bi,ii,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit19,csplit6]
          ·linarith only[ut,bi,hv,we,w5,fixed,lit10,bad,cm,zp,ma,csplit4,csplit19,csplit6]
         ·rcases lt_or_ge (e) (1) with csplit6|csplit6
          ·linarith only[ut,bi,ii,hv,we,fixed,lit10,lit2,bad,cm,zp,ma,csplit19,csplit6]
          ·rcases lt_or_ge (k) (54) with csplit21|csplit21
           ·linarith only[w5,ma,csplit4,csplit19,csplit6,csplit21]
           ·linarith only[ut,bi,ii,eu,hv,we,fixed,lit10,bad,cm,zp,ma,csplit19,csplit21]
        ·rcases lt_or_ge (p) (159) with csplit27|csplit27
         ·linarith only[ut,bi,eu,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit4,csplit27]
         ·linarith only[ut,bi,eu,hv,we,fixed,lit2,bad,cm,zp,ma,csplit4,csplit19,csplit27]
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·rcases lt_or_ge (e) (1) with csplit6|csplit6
         ·linarith only[ii,hv,lit2,csplit6]
         ·rcases lit10 with lit10|lit10|lit10|lit10
          ·linarith only[fixed,lit10]
          ·linarith only[hv,we,w5,lit10,lit2,ma,csplit4,csplit19]
          ·linarith only[ut,bi,hv,we,w5,fixed,lit10,bad,cm,zp,ma,csplit4,csplit19,csplit6]
          ·rcases lt_or_ge (k) (54) with csplit21|csplit21
           ·linarith only[w5,ma,csplit4,csplit19,csplit6,csplit21]
           ·linarith only[ut,bi,ii,eu,hv,we,fixed,lit10,bad,cm,zp,ma,csplit19,csplit21]
        ·linarith only[eu,hv,lit2,csplit4]
       ·linarith only[ut,bi,nv,en,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
     ·rcases lt_or_ge (k) (54) with csplit21|csplit21
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·linarith only[hv,we,w5,lit2,ma,csplit4,csplit21]
        ·rcases lt_or_ge (p) (159) with csplit27|csplit27
         ·linarith only[hiv,eu,hv,we,lit0,lit2,ma,csplit4,csplit27]
         ·linarith only[ut,bi,hiv,eu,hv,we,fixed,lit2,bad,cm,zp,ma,csplit4,csplit27]
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·linarith only[hv,we,w2,w5,lit2,ma,csplit4,csplit21]
        ·linarith only[hiv,eu,lit2,csplit4]
       ·linarith only[ut,bi,nv,en,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
      ·rcases lt_or_ge (v) (1) with csplit7|csplit7
       ·linarith only[ut,bi,ii,eu,hv,we,fixed,lit0,bad,cm,zp,ma,csplit7,csplit21]
       ·linarith only[ut,bi,ii,eu,hv,we,w2,fixed,lit0,bad,cm,zp,ma,csplit7]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[bi,nv,hiv,we,w2,w5,au,fixed,fixed67,bad,cm,isrc,zp,ma]
    ·rcases lt_or_ge (k) (53) with csplit23|csplit23
     ·linarith only[nv,hiv,w2,w5,isrc,ma,csplit23]
     ·rcases lt_or_ge (u) (1) with csplit2|csplit2
      ·rcases lt_or_ge (w) (86) with csplit19|csplit19
       ·linarith only[un,bi,ii,an,cz,we,au,floor,fixed67,bad,gh,isrc,zp,ma,csplit19]
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·rcases lt_or_ge (e) (1) with csplit6|csplit6
         ·rcases lt_or_ge (k) (54) with csplit21|csplit21
          ·rcases lt_or_ge (((r-e)/2)) (22) with csplit16|csplit16
           ·linarith only[nv,stepR,w2,csplit4,csplit6,csplit19,csplit16]
           ·linarith only[en,stepR,w5,ma,csplit4,csplit21,csplit16]
          ·linarith only[bi,ii,we,floor,fixed67,bad,cm,isrc,zp,ma,csplit2,csplit6,csplit19,csplit21]
         ·rcases lt_or_ge (k) (54) with csplit21|csplit21
          ·linarith only[nv,w2,w5,ma,csplit4,csplit6,csplit21]
          ·rcases hv with hv|hv
           ·linarith only[bi,ii,an,hv,we,au,floor,fixed67,bad,cm,zp,ma,csplit6,csplit21]
           ·linarith only[hv,we,w5,ma,csplit4,csplit6,csplit19]
        ·rcases lt_or_ge ((T/4)) (25) with csplit17|csplit17
         ·linarith only[un,bi,hiv,we,au,tu,fixed67,bad,cm,isrc,zp,ma,csplit17,csplit4,csplit23]
         ·rcases hv with hv|hv
          ·linarith only[bi,hv,we,floor,fixed67,bad,cm,isrc,zp,ma,csplit2,csplit23,csplit4,csplit19]
          ·rcases tv with tv|tv
           ·linarith only[un,tu,tv,csplit17]
           ·linarith only[bi,hv,we,tv,floor,fixed67,bad,cm,isrc,zp,ma,csplit2,csplit23,csplit4]
      ·rcases lt_or_ge (i) (1) with csplit4|csplit4
       ·rcases lt_or_ge (k) (54) with csplit21|csplit21
        ·linarith only[nv,en,we,w5,au,ma,csplit2,csplit4,csplit21]
        ·linarith only[bi,ii,we,au,uv,floor,fixed67,bad,cm,isrc,zp,ma,csplit2,csplit21]
       ·linarith only[bi,we,au,uv,floor,fixed67,bad,cm,isrc,zp,ma,csplit2,csplit23,csplit4]
  ·rcases fixed with fixed|fixed
   ·rcases lit0 with lit0|lit0|lit0
    ·linarith only[fixed,lit0]
    ·linarith only[ut,bi,hiv,we,w2,w5,au,uv,lit0,lf,bad,cm,isrc,zp,ma]
    ·linarith only[ut,bi,hiv,eu,we,w2,w5,uv,fixed,lit0,lf,bad,cm,zp,ma]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[bi,nv,hiv,we,w2,w5,au,fixed,fixed67,lf,bad,cm,isrc,zp,ma]
    ·rcases lt_or_ge (u) (1) with csplit2|csplit2
     ·rcases lt_or_ge (k) (70) with csplit31|csplit31
      ·rcases lt_or_ge (((r-e)/2)) (22) with csplit16|csplit16
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·linarith only[nv,stepR,w2,w5,ma,csplit4,csplit31,csplit16]
        ·rcases lt_or_ge ((T/4)) (57) with csplit32|csplit32
         ·rcases lt_or_ge (w) (87) with csplit20|csplit20
          ·linarith only[bi,nv,we,w2,tu,fixed67,lf,bad,cm,isrc,zp,ma,csplit2,csplit4,csplit32,csplit20]
          ·linarith only[bi,hiv,we,w5,floor,fixed67,lf,bad,cm,isrc,zp,ma,csplit2,csplit4,csplit20]
         ·linarith only[bi,nv,hiv,we,w2,w5,tu,floor,lf,bad,cm,isrc,zp,ma,csplit2,csplit32]
       ·rcases lt_or_ge ((T/4)) (53) with csplit30|csplit30
        ·linarith only[bi,ii,en,stepR,we,w5,tu,fixed67,lf,bad,cm,isrc,zp,ma,csplit2,csplit30,csplit16]
        ·linarith only[bi,ii,stepR,we,w5,tu,floor,lf,bad,cm,isrc,zp,ma,csplit2,csplit30,csplit31,csplit16]
      ·rcases lt_or_ge ((T/4)) (54) with csplit28|csplit28
       ·linarith only[bi,ii,we,w2,au,tu,fixed67,lf,bad,cm,isrc,zp,ma,csplit2,csplit28,csplit31]
       ·rcases hv with hv|hv
        ·linarith only[bi,ii,en,hv,we,w2,au,floor,fixed67,lf,bad,cm,zp,ma,csplit31]
        ·rcases tv with tv|tv
         ·linarith only[un,tu,tv,csplit28]
         ·linarith only[bi,ii,en,hv,we,au,tv,floor,fixed67,lf,bad,cm,zp,ma,csplit31]
     ·rcases lt_or_ge (k) (70) with csplit31|csplit31
      ·rcases lt_or_ge (i) (1) with csplit4|csplit4
       ·linarith only[nv,en,we,w5,au,ma,csplit2,csplit4,csplit31]
       ·linarith only[bi,hiv,we,w5,au,floor,fixed67,lf,bad,cm,isrc,zp,ma,csplit2,csplit4]
      ·linarith only[bi,ii,we,au,uv,floor,fixed67,lf,bad,cm,isrc,zp,ma,csplit2,csplit31]
  ·rcases fixed with fixed|fixed
   ·rcases lit0 with lit0|lit0|lit0
    ·linarith only[fixed,lit0]
    ·linarith only[ut,bi,hiv,we,w2,w5,au,fixed,lit0,lf,bad,cm,isrc,zp,ma]
    ·linarith only[ut,bi,hiv,eu,we,w2,w5,uv,fixed,lit0,lf,bad,cm,zp,ma]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[bi,nv,hiv,we,w2,w5,au,fixed,fixed67,lf,bad,cm,isrc,zp,ma]
    ·linarith only[bi,nv,en,we,w2,w5,au,floor,fixed67,lf,bad,cm,isrc,zp,ma]

set_option maxHeartbeats 85000000 in
theorem quoteT640eresx72 : TriEligible72 .e .psi 64 ⟨1000006000,899034957,-1005056545,215737113,604092622,-819829055,-149663972,0,20189751,20120,18336094,39422914,-328442144,10,30981964,0,976376⟩ 26265285 9533895:=by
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
  have hpos:(0:ℤ)<64:=by omega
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
  have fZ:T≤0∨2≤T:=by clear * - pl;omega
  have zpay:1≤T∨8*k-4*w-34-31*i+a+e≤ -1∨5*(8*k-4*w+a+e)-40*r+10*a-2≤3*(p+34+31*i):=by clear * - pl z0;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000006000)*(i-b)+(899034957)*b+(-1005056545)*v+(215737113)*k+(604092622)*(r-u)+(-819829055)*e+(-149663972)*(w-u)+(20189751)*c+(18336094)*p+(39422914)*T+(10)*z+(30981964)*L+(976376)*yT+9533895*yV+26265285*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,so,ii,rn,hs,cz,gap,pn,bad,zp,ezr,erz,zeroC]
   ·linarith only[un,ut,bi,ii,nv,cz,gap,pn,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases gap with gap|gap
    ·rcases fZ with fZ|fZ
     ·rcases zpay with zpay|zpay|zpay
      ·linarith only[fZ,zpay]
      ·linarith only[ut,bi,nv,en,cz,hz,tight,pn,lf,bad,fZ,zpay,zp,ez,zeroC]
      ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
       ·linarith only[fZ,zero67plus]
       ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
        ·linarith only[fZ,zero67]
        ·linarith only[un,ut,bi,ii,lim,cz,gap,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
        ·linarith only[ut,bi,ii,hiv,lim,cz,uv,lf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
        ·linarith only[un,ut,bi,ii,lim,cz,lf,bad,zpay,zero67plus,zero67,zp,ez,ezr,zeroC]
        ·rcases za with za|za|za
         ·linarith only[fZ,za]
         ·linarith only[un,ut,bi,en,lim,cz,lf,bad,za,zero67,zp,ez,ezr,erz,zeroC]
         ·linarith only[ut,bi,hiv,en,cz,hz,lf,bad,fZ,za,zero67,zp,ezr,erz,zeroC]
        ·linarith only[un,ut,bi,ii,lim,cz,lf,bad,zpay,zero67plus,zero67,zp,ez,ezr,zeroC]
        ·linarith only[un,ut,bi,ii,en,lim,cz,lf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
       ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
        ·linarith only[fZ,zero67]
        ·linarith only[un,ut,bi,ii,lim,cz,gap,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
        ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,bi,nv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
        ·rcases za with za|za|za
         ·linarith only[fZ,za]
         ·linarith only[un,ut,bi,en,lim,cz,lf,bad,za,zero67,zp,ez,ezr,erz,zeroC]
         ·linarith only[ut,bi,hiv,en,cz,hz,lf,bad,fZ,za,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,hiv,en,lim,cz,lf,bad,fZ,zero67plus,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,rn,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
       ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
        ·linarith only[fZ,zero67]
        ·linarith only[un,ut,bi,ii,lim,cz,gap,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
        ·linarith only[ut,bi,hiv,en,cz,hz,lf,bad,fZ,zero67plus,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
        ·rcases za with za|za|za
         ·linarith only[fZ,za]
         ·linarith only[un,ut,bi,en,lim,cz,lf,bad,za,zero67,zp,ez,ezr,erz,zeroC]
         ·linarith only[ut,bi,hiv,en,cz,hz,lf,bad,fZ,za,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
     ·linarith only[fixed,fZ]
    ·rcases hv with hv|hv
     ·rcases fZ with fZ|fZ
      ·rcases zpay with zpay|zpay|zpay
       ·linarith only[fZ,zpay]
       ·linarith only[ut,bi,nv,en,cz,tight,gap,pn,lf,bad,fZ,zpay,zp,ez,zeroC]
       ·rcases za with za|za|za
        ·linarith only[fZ,za]
        ·linarith only[un,ut,bi,ii,eu,lim,cz,lf,bad,zpay,za,zp,ez,ezr,zeroC]
        ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
         ·linarith only[fZ,zero67]
         ·linarith only[un,ut,bi,ii,eu,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
         ·linarith only[ut,bi,ii,lim,cz,hv,gap,lf,bad,fZ,zero67,zp,ezr,erz,zeroC]
         ·linarith only[un,ut,bi,ii,nv,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
         ·linarith only[ut,bi,ii,cz,hv,gap,lf,bad,fZ,za,zero67,zp,ezr,erz,zeroC]
         ·linarith only[un,ut,bi,ii,nv,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
         ·linarith only[un,ut,bi,ii,nv,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[fixed,fZ]
     ·rcases fZ with fZ|fZ
      ·rcases zpay with zpay|zpay|zpay
       ·linarith only[fZ,zpay]
       ·linarith only[nv,en,hv,tight,gap,zpay,ez,zeroC]
       ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
        ·linarith only[fZ,zero67]
        ·linarith only[un,ut,bi,nv,rn,lim,cz,hv,lf,bad,zpay,zero67,zp,ezr,zeroC]
        ·linarith only[un,ut,bi,ii,en,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[un,ut,bi,ii,nv,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,bi,hiv,en,cz,hv,tight,gap,au,lf,bad,zero67,zp,erz,zeroC]
        ·linarith only[un,ut,bi,ii,nv,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[un,ut,bi,ii,nv,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[fixed,fZ]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[bi,nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
    ·linarith only[bi,nv,rn,cz,hz,tight,ur,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases gap with gap|gap
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[ut,bi,nv,en,cz,tight,pn,fixed,lf,bad,zpay,zp,ez,erz,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,bi,ii,lim,cz,gap,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,bi,nv,hiv,en,lim,cz,fixed,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,rn,lim,cz,lf,bad,zero67,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,en,cz,tight,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[ut,bi,nv,en,cz,tight,gap,pn,fixed,lf,bad,zpay,zp,ez,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,bi,ii,eu,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,bi,ii,en,lim,cz,gap,fixed,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,ii,nv,rn,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,hiv,an,en,cz,tight,gap,au,lf,bad,zero67,zp,erz,zeroC]
      ·linarith only[ut,bi,ii,nv,rn,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,ii,nv,rn,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[bi,nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
    ·linarith only[bi,nv,rn,cz,hz,tight,ur,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
  ·linarith only[bi,nv,rn,en,cz,tight,floor,lf,bad,rb,zp,ez,ezr,erz,zeroC]
  ·linarith only[ut,bi,so,ii,cz,pn,uk,uv,lf,bad,zp,ez,kwz,zeroC]
  ·rcases hv with hv|hv
   ·linarith only[ut,bi,ii,cz,hv,pn,uk,uv,lf,bad,zp,ez,kwz,zeroC]
   ·linarith only[ut,bi,ii,cz,hv,pn,au,lf,bad,zp,ez,kz,kwz,zeroC]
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
  have hpos:(0:ℤ)<64:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  simp only[jetSpec72,skipSpec] at wv
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fyU:-6*64≤yW∨ -6*64+4*(k-r+w)≤yW:=by clear * - wu;omega
  have fyV:-4*64≤yV:=by clear * - wv;omega
  have f0x:2*64≤g∨4*(k-r+w)≤64-1∨64+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000006000)*(i-b)+(899034957)*b+(-1005056545)*v+(215737113)*k+(604092622)*(r-u)+(-819829055)*e+(-149663972)*(w-u)+(20189751)*c+(20120)*e+(18336094)*p+(39422914)*T+(-328442144)*g+(10)*z+(30981964)*L+(976376)*yT+9533895*yV+26265285*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,so,hiv,eu,cz,we,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,bi,ii,hiv,eu,cz,we,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,bi,so,hiv,eu,cz,pn,au,uk,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,bi,ii,hiv,eu,cz,we,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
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
     ·linarith only[un,ut,bi,ii,hiv,eu,cz,we,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
     ·linarith only[un,ut,bi,ii,hiv,eu,cz,we,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
   ·rcases fyU with fyU|fyU
    ·linarith only[un,ut,bi,ii,hiv,eu,cz,we,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[un,ut,bi,ii,hiv,eu,cz,we,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
   ·rcases fyU with fyU|fyU
    ·linarith only[un,ut,bi,ii,hiv,eu,cz,we,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[un,ut,bi,ii,hiv,eu,cz,we,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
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
  have hpos:(0:ℤ)<64:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have cdiv:c=128*(c/128)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have nv2:v≤0∨2≤r:=by clear * - nr nv hiv ii;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000006000)*(i-b)+(899034957)*b+(-1005056545)*v+(215737113)*k+(604092622)*(r-u)+(-819829055)*e+(-149663972)*(w-u)+(20189751)*c+(20120)*e+(18336094)*p+(39422914)*T+(-328442144)*g+(10)*z+(30981964)*L+(976376)*yT+9533895*yV+26265285*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,ii,nv,an,eu,pn,au,bad,cm,nw,nl,zp,nm,ml,my,mz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,bad,gh,nw,zp,nm,ml,mz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,bad,gh,nw,zp,nm,mz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,bad,gh,nw,zp,nm,ml,mz]
   ·rcases my with my|my
    ·linarith only[un,ut,nb,so,hiv,eu,pn,au,ue,bad,rb,cm,nw,zp,nm,ml,my,mz]
    ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,bad,gh,nw,zp,nm,ml,my,mz]
  ·rcases mg with mg|mg
   ·rcases my with my|my
    ·rcases mz with mz|mz|mz|mz|mz
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mz]
     ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nw,zp,nm,mz]
     ·rcases lt_or_ge (((r-e)/2)) (16) with csplit0|csplit0
      ·rcases lt_or_ge (w) (22) with csplit1|csplit1
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[ut,bi,hiv,eu,cz,stepR,pn,fixed67,bad,nk,zp,nm,ml,mg,mz,csplit0,csplit1]
        ·rcases lt_or_ge (u) (1) with csplit2|csplit2
         ·linarith only[bi,hiv,eu,cz,stepR,pn,au,fixed67,bad,nk,zp,nm,ml,mg,mz,csplit0,csplit1,csplit2]
         ·rcases lt_or_ge ((T/4)) (2) with csplit3|csplit3
          ·linarith only[bi,eu,cz,stepR,au,uv,tu,fixed67,bad,nk,zp,nm,ml,mg,mz,csplit0,csplit1,csplit2,csplit3]
          ·linarith only[bi,eu,cz,stepR,pn,uv,tu,bad,nk,zp,nm,ml,mg,mz,csplit0,csplit1,csplit2,csplit3]
       ·linarith only[nv,hiv,eu,stepR,nw,csplit0,csplit1]
      ·rcases fixed with fixed|fixed
       ·rcases hv with hv|hv
        ·linarith only[ut,nb,so,ii,eu,stepR,hv,pn,fixed,bad,cm,nw,zp,my,mz,csplit0]
        ·rcases lt_or_ge (w) (21) with csplit4|csplit4
         ·linarith only[un,ut,bi,ii,stepR,isrc,pn,uv,bad,cm,nk,zp,my,mz,csplit0,csplit4]
         ·linarith only[ut,bi,ii,eu,hv,pn,au,bad,cm,nk,nw,zp,my,mz,csplit4]
       ·linarith only[ut,nb,so,ii,eu,stepR,pn,au,uv,fixed,bad,cm,nw,zp,my,mz,csplit0]
     ·linarith only[ut,nb,so,hiv,eu,pn,au,uv,floor,bad,cm,nw,zp,nm,mg,my,mz]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mg,my]
   ·rcases lt_or_ge (((r-e)/2)) (0) with csplit7|csplit7
    ·linarith only[rn,eu,stepR,csplit7]
    ·rcases mz with mz|mz|mz|mz|mz
     ·rcases my with my|my
      ·linarith only[my,mz]
      ·rcases lt_or_ge ((c/128)) (1) with csplit5|csplit5
       ·linarith only[cm,cdiv,mz,csplit5]
       ·rcases nv2 with nv2|nv2
        ·rcases lt_or_ge (w) (1) with csplit6|csplit6
         ·linarith only[un,ut,bi,so,ii,pn,ue,bad,cdiv,nk,nv2,zp,mg,my,mz,csplit5,csplit6]
         ·rcases lt_or_ge (u) (1) with csplit2|csplit2
          ·linarith only[ut,nb,so,nv,eu,stepR,pn,bad,cdiv,nw,zp,mg,my,mz,csplit5,csplit6,csplit7,csplit2]
          ·linarith only[ut,bi,ii,eu,pn,uk,ue,bad,cdiv,nk,nv2,zp,mg,my,mz,csplit5,csplit2]
        ·rcases lt_or_ge (((r-e)/2)) (1) with csplit8|csplit8
         ·linarith only[eu,stepR,nv2,csplit8]
         ·linarith only[un,ut,nb,so,ii,eu,stepR,pn,uv,bad,cdiv,nw,zp,mg,my,mz,csplit5,csplit8]
     ·linarith only[gh,mg,mz]
     ·linarith only[gh,mg,mz]
     ·linarith only[gh,mg,mz]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (i) (1) with csplit9|csplit9
       ·rcases lt_or_ge (e) (1) with csplit10|csplit10
        ·rcases my with my|my
         ·linarith only[un,ut,nb,so,ii,hv,pn,ue,bad,cm,nw,zp,mg,my,mz,csplit10]
         ·linarith only[un,ut,nb,so,ii,cz,hv,pn,ue,bad,nw,zp,mg,my,mz,csplit10]
        ·rcases lt_or_ge (k) (1) with csplit11|csplit11
         ·linarith only[un,nb,so,nv,ue,nk,csplit9,csplit10,csplit11]
         ·rcases my with my|my
          ·linarith only[un,ut,bi,ii,eu,hv,pn,ue,bad,cm,nk,zp,mg,my,mz,csplit11]
          ·linarith only[un,ut,bi,ii,eu,cz,hv,pn,ue,bad,nk,zp,mg,my,mz,csplit11]
       ·rcases lt_or_ge (k) (0) with csplit12|csplit12
        ·linarith only[nb,so,nv,hiv,stepR,isrc,nk,csplit12,csplit7]
        ·rcases my with my|my
         ·linarith only[un,ut,bi,eu,hv,pn,ue,bad,cm,nk,zp,mg,my,mz,csplit9,csplit12]
         ·linarith only[un,ut,bi,eu,cz,hv,pn,ue,bad,nk,zp,mg,my,mz,csplit9,csplit12]
      ·rcases lt_or_ge (w) (1) with csplit6|csplit6
       ·rcases lt_or_ge (v) (1) with csplit13|csplit13
        ·rcases my with my|my
         ·linarith only[un,ut,bi,ii,eu,hv,pn,ue,bad,cm,nk,zp,mg,my,mz,csplit13]
         ·linarith only[un,ut,bi,ii,eu,cz,hv,pn,ue,bad,nk,zp,mg,my,mz,csplit13]
        ·rcases nv2 with nv2|nv2
         ·linarith only[nv2,csplit13]
         ·rcases lt_or_ge (k) (3) with csplit14|csplit14
          ·rcases lt_or_ge (((r-e)/2)) (1) with csplit8|csplit8
           ·linarith only[eu,stepR,nv2,csplit8]
           ·linarith only[ii,stepR,isrc,nk,csplit6,csplit13,csplit14,csplit8]
          ·rcases my with my|my
           ·linarith only[ut,bi,ii,hiv,eu,pn,uv,bad,cm,nk,nv2,zp,mg,my,mz,csplit14]
           ·linarith only[ut,bi,ii,hiv,eu,cz,pn,uv,bad,nk,nv2,zp,mg,my,mz,csplit14]
       ·rcases my with my|my
        ·linarith only[ut,bi,ii,eu,hv,pn,au,bad,cm,nk,nw,zp,mg,my,mz,csplit6]
        ·linarith only[ut,bi,ii,eu,cz,hv,pn,au,bad,nk,nw,zp,mg,my,mz,csplit6]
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
  have hpos:(0:ℤ)<64:=by omega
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
  have dbl:g≤64∨3*64≤g∨4*(k-r+w)≤9*64∨4*(k-r+w)=10*64∧0≤L∨11*64≤4*(k-r+w):=by clear * - hb2 hg bucket;omega
  have trp:g≤2*64∨4*64≤g∨4*(k-r+w)≤15*64∨4*(k-r+w)=16*64∧0≤L∧ -64≤xT∨17*64≤4*(k-r+w):=by clear * - hb3 hg bucket;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000006000)*(i-b)+(899034957)*b+(-1005056545)*v+(215737113)*k+(604092622)*(r-u)+(-819829055)*e+(-149663972)*(w-u)+(20189751)*c+(20120)*e+(18336094)*p+(39422914)*T+(-328442144)*g+(10)*z+(30981964)*L+(976376)*yT+9533895*yV+26265285*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[fixed67,lit0]
     ·rcases lt_or_ge ((g/64)) (4) with csplit0|csplit0
      ·rcases dbl with dbl|dbl|dbl|dbl|dbl
       ·linarith only[dbl,ma]
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[dbl,trp]
        ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,lit0,lf,bad,cm,trp,zp,ma]
        ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,lit0,lf,bad,cm,dbl,trp,zp,ma]
        ·linarith only[so,ii,an,eu,we,w2,w5,pn,au,fixed,lit0,bad,cm,trp,zp,ma]
        ·linarith only[bi,an,eu,we,w2,w5,pn,au,floor,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
       ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,lit0,lf,bad,cm,dbl,zp,ma]
       ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,lit0,bad,cm,dbl,zp,ma]
       ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
        ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
         ·linarith only[cm,cdiv,ma,csplit2]
         ·linarith only[bi,nv,eu,we,w2,w5,pn,au,floor,fixed67,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit1]
         ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,lit0,lf,bad,cm,trp,zp,ma]
         ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
         ·linarith only[so,ii,an,eu,we,w2,w5,pn,au,fixed,lit0,bad,cm,trp,zp,ma]
         ·linarith only[bi,an,eu,we,w2,w5,pn,au,floor,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
      ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,lit0,lf,bad,gdiv,cm,zp,ma,csplit0]
   ·rcases lt_or_ge ((g/64)) (4) with csplit0|csplit0
    ·rcases dbl with dbl|dbl|dbl|dbl|dbl
     ·linarith only[dbl,ma]
     ·rcases trp with trp|trp|trp|trp|trp
      ·linarith only[dbl,trp]
      ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
      ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,trp,zp,ma]
      ·linarith only[ut,bi,so,ii,an,eu,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
      ·linarith only[ut,bi,hiv,eu,we,w2,w5,au,uv,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
     ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,zp,ma]
     ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,bad,cm,dbl,zp,ma]
     ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
      ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
       ·linarith only[cm,cdiv,ma,csplit2]
       ·rcases fixed with fixed|fixed
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases lt_or_ge (i) (1) with csplit7|csplit7
          ·linarith only[ut,bi,eu,we,w2,w5,au,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit7,csplit2]
          ·linarith only[ut,bi,nv,eu,we,w2,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit7,csplit2]
         ·rcases lt_or_ge (i) (1) with csplit7|csplit7
          ·linarith only[ut,bi,eu,we,w2,w5,au,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit7,csplit2]
          ·linarith only[hiv,eu,lit2,csplit7]
         ·linarith only[ut,bi,nv,hiv,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
        ·rcases fixed67 with fixed67|fixed67
         ·linarith only[ut,bi,nv,hiv,eu,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,dbl,zp,ma,csplit1]
         ·linarith only[bi,ii,eu,we,w2,w5,au,uv,fixed67,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2]
      ·rcases trp with trp|trp|trp|trp|trp
       ·linarith only[gdiv,trp,csplit1]
       ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
       ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
       ·linarith only[ut,bi,so,ii,an,eu,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
       ·linarith only[ut,bi,hiv,eu,we,w2,w5,au,uv,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
    ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,bad,gdiv,cm,zp,ma,csplit0]
   ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
    ·linarith only[cm,cdiv,ma,csplit2]
    ·rcases lt_or_ge ((g/64)) (4) with csplit0|csplit0
     ·rcases hv with hv|hv
      ·rcases fixed with fixed|fixed
       ·rcases trp with trp|trp|trp|trp|trp
        ·rcases dbl with dbl|dbl|dbl|dbl|dbl
         ·linarith only[dbl,ma]
         ·linarith only[dbl,trp]
         ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,bad,cm,dbl,zp,ma]
         ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases lt_or_ge (i) (1) with csplit7|csplit7
            ·rcases lt_or_ge (k) (91) with csplit13|csplit13
             ·linarith only[nv,we,w2,w5,lit2,gdiv,dbl,csplit1,csplit7,csplit13]
             ·linarith only[ut,bi,ii,eu,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cdiv,zp,ma,csplit1,csplit2,csplit13]
            ·linarith only[ut,bi,nv,eu,we,w2,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit7,csplit2]
           ·rcases lt_or_ge (i) (1) with csplit7|csplit7
            ·rcases lt_or_ge (k) (91) with csplit13|csplit13
             ·linarith only[nv,w2,w5,lit2,gdiv,dbl,csplit1,csplit7,csplit13]
             ·linarith only[ut,bi,ii,eu,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cdiv,zp,ma,csplit1,csplit2,csplit13]
            ·linarith only[eu,hv,lit2,csplit7]
           ·linarith only[ut,bi,nv,hiv,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
          ·linarith only[gdiv,trp,csplit1]
        ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
        ·rcases dbl with dbl|dbl|dbl|dbl|dbl
         ·linarith only[dbl,ma]
         ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,bad,cm,dbl,zp,ma]
         ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases lt_or_ge (i) (1) with csplit7|csplit7
            ·rcases lt_or_ge (k) (91) with csplit13|csplit13
             ·linarith only[nv,we,w2,w5,lit2,gdiv,dbl,csplit1,csplit7,csplit13]
             ·linarith only[ut,bi,ii,eu,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cdiv,zp,ma,csplit1,csplit2,csplit13]
            ·linarith only[ut,bi,nv,eu,we,w2,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit7,csplit2]
           ·rcases lt_or_ge (i) (1) with csplit7|csplit7
            ·rcases lt_or_ge (k) (91) with csplit13|csplit13
             ·linarith only[nv,w2,w5,lit2,gdiv,dbl,csplit1,csplit7,csplit13]
             ·linarith only[ut,bi,ii,eu,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cdiv,zp,ma,csplit1,csplit2,csplit13]
            ·linarith only[eu,hv,lit2,csplit7]
           ·linarith only[ut,bi,nv,hiv,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
          ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
        ·linarith only[ut,bi,so,ii,an,eu,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·linarith only[fixed,lit10]
         ·linarith only[ut,bi,eu,we,w2,w5,pn,fixed,lit0,lit10,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
         ·linarith only[ut,bi,nv,hiv,eu,we,w2,w5,fixed,lit10,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
         ·linarith only[ut,bi,eu,hv,we,w2,w5,pn,fixed,lit10,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[dbl,ma]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[dbl,trp]
         ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,lf,bad,cm,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,trp,zp,ma]
         ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,bad,cm,trp,zp,ma]
         ·linarith only[bi,eu,hv,we,w2,w5,pn,au,fixed,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
        ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,zp,ma]
        ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,fixed,bad,cm,dbl,zp,ma]
        ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[ut,bi,nv,hiv,eu,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,dbl,zp,ma,csplit1]
          ·linarith only[bi,ii,eu,hv,we,w2,w5,au,fixed67,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit1]
          ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,lf,bad,cm,trp,zp,ma]
          ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
          ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,bad,cm,trp,zp,ma]
          ·linarith only[bi,eu,hv,we,w2,w5,pn,au,fixed,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
      ·rcases dbl with dbl|dbl|dbl|dbl|dbl
       ·linarith only[dbl,ma]
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[dbl,trp]
        ·linarith only[ut,bi,so,ii,eu,hv,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
        ·linarith only[ut,nb,so,ii,an,eu,hv,we,pn,au,lf,bad,cm,dbl,trp,zp,ma]
        ·linarith only[ut,bi,ii,eu,hv,we,w2,pn,au,bad,cm,dbl,trp,zp,ma]
        ·rcases fixed with fixed|fixed
         ·linarith only[ut,bi,eu,hv,we,w2,w5,pn,fixed,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[bi,so,ii,eu,hv,we,w2,au,fixed,fixed67,lf,bad,cm,dbl,zp,ma]
          ·rcases tv with tv|tv
           ·linarith only[bi,so,ii,eu,hv,we,w2,au,tv,fixed,lf,bad,cm,dbl,zp,ma]
           ·linarith only[bi,ii,eu,hv,we,w5,pn,au,tv,fixed67,lf,bad,cm,trp,zp,ma]
       ·linarith only[ut,nb,so,ii,an,eu,hv,we,pn,au,lf,bad,cm,dbl,zp,ma]
       ·linarith only[ut,nb,so,ii,eu,hv,we,pn,au,bad,cm,dbl,zp,ma]
       ·rcases fixed with fixed|fixed
        ·rcases lt_or_ge (v) (1) with csplit14|csplit14
         ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases lt_or_ge (i) (1) with csplit7|csplit7
            ·linarith only[ut,bi,eu,hv,we,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit14,csplit1,csplit7,csplit2]
            ·linarith only[ut,bi,eu,hv,we,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit14,csplit1,csplit7,csplit2]
           ·rcases lt_or_ge (i) (1) with csplit7|csplit7
            ·linarith only[ut,bi,eu,hv,we,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit14,csplit1,csplit7,csplit2]
            ·linarith only[eu,lit2,csplit14,csplit7]
           ·linarith only[ut,bi,nv,hiv,hv,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit1]
           ·linarith only[ut,bi,so,ii,eu,hv,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
           ·linarith only[ut,bi,ii,eu,hv,we,pn,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit14,csplit1]
           ·linarith only[ut,bi,ii,eu,hv,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
           ·linarith only[ut,bi,eu,hv,we,w2,w5,pn,fixed,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
         ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
          ·linarith only[ut,bi,ii,eu,hv,we,w2,au,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit14,csplit1,csplit2]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit1]
           ·linarith only[ut,bi,so,ii,eu,hv,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
           ·linarith only[ut,nb,so,ii,eu,hv,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
           ·linarith only[ut,bi,ii,eu,hv,we,w2,pn,au,bad,cm,trp,zp,ma,csplit14]
           ·linarith only[ut,bi,ii,eu,hv,we,w2,fixed,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit14,csplit0]
        ·rcases lt_or_ge (u) (1) with csplit5|csplit5
         ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[ut,bi,nv,hiv,eu,hv,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,dbl,zp,ma,csplit1]
           ·rcases tv with tv|tv
            ·rcases lt_or_ge (i) (1) with csplit7|csplit7
             ·rcases lt_or_ge (v) (1) with csplit14|csplit14
              ·linarith only[ut,bi,eu,hv,we,w5,tv,fixed,lf,bad,gdiv,cm,dbl,zp,ma,csplit7,csplit14,csplit1]
              ·linarith only[ut,bi,eu,hv,we,w2,tv,fixed,lf,bad,gdiv,cm,dbl,zp,ma,csplit7,csplit14,csplit1]
             ·linarith only[ut,bi,eu,hv,we,w2,w5,tv,fixed67,lf,bad,gdiv,cm,dbl,zp,ma,csplit7,csplit1]
            ·rcases lt_or_ge (i) (1) with csplit7|csplit7
             ·linarith only[bi,eu,hv,we,w5,tv,fixed67,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit5,csplit1,csplit7,csplit2]
             ·linarith only[bi,eu,hv,we,w2,w5,fixed67,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit5,csplit1,csplit7,csplit2]
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[bi,so,ii,eu,hv,we,w2,au,fixed,fixed67,lf,bad,gdiv,cm,zp,ma,csplit1]
           ·rcases tv with tv|tv
            ·linarith only[bi,so,ii,eu,hv,we,w2,au,tv,fixed,lf,bad,gdiv,cm,zp,ma,csplit1]
            ·rcases trp with trp|trp|trp|trp|trp
             ·linarith only[gdiv,trp,csplit1]
             ·linarith only[bi,so,ii,an,eu,hv,we,w2,pn,au,fixed67,lf,bad,cm,trp,zp,ma]
             ·linarith only[bi,ii,eu,hv,we,pn,tv,fixed67,lf,bad,gdiv,cm,trp,zp,ma,csplit5,csplit1]
             ·linarith only[bi,ii,eu,hv,we,w2,w5,pn,au,fixed67,bad,cm,trp,zp,ma]
             ·linarith only[bi,ii,eu,hv,we,w5,pn,tv,fixed67,lf,bad,cm,trp,zp,ma,csplit5]
         ·linarith only[nv,hv,au,csplit5]
     ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,bad,gdiv,cm,zp,ma,csplit0]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[ut,nb,so,ii,nv,an,eu,cz,we,pn,au,bad,gh,zp,ma]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (w) (71) with csplit4|csplit4
    ·linarith only[un,ut,bi,ii,eu,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit4]
    ·linarith only[ut,nb,so,nv,an,eu,we,pn,au,lf,bad,cm,zp,ma,csplit4]
   ·linarith only[ut,nb,so,ii,eu,cz,hv,we,pn,au,lf,bad,gh,zp,ma]
  ·rcases lt_or_ge (k) (39) with csplit8|csplit8
   ·rcases lt_or_ge (i) (1) with csplit7|csplit7
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit8,csplit7]
    ·linarith only[ut,nb,so,nv,an,eu,cz,we,pn,au,bad,gh,zp,ma,csplit7]
   ·rcases hv with hv|hv
    ·linarith only[ut,bi,ii,an,eu,cz,hv,we,pn,au,bad,gh,zp,ma,csplit8]
    ·linarith only[ut,nb,so,ii,eu,cz,hv,we,pn,au,bad,gh,zp,ma]
  ·rcases lt_or_ge (k) (42) with csplit6|csplit6
   ·rcases lt_or_ge (i) (1) with csplit7|csplit7
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit6,csplit7]
    ·linarith only[ut,nb,so,nv,an,eu,cz,we,pn,au,lf,bad,gh,zp,ma,csplit7]
   ·rcases hv with hv|hv
    ·linarith only[ut,bi,ii,an,eu,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit6]
    ·linarith only[ut,nb,so,ii,eu,cz,hv,we,pn,au,lf,bad,gh,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[bi,nv,eu,we,w2,w5,pn,au,floor,fixed67,bad,cm,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases lt_or_ge (w) (86) with csplit9|csplit9
     ·linarith only[un,ut,bi,ii,eu,cz,we,w2,au,lit0,bad,gh,zp,ma,csplit9]
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (i) (1) with csplit7|csplit7
       ·rcases hv with hv|hv
        ·rcases lt_or_ge (e) (1) with csplit10|csplit10
         ·linarith only[ut,bi,ii,we,w2,fixed,lit0,lit2,bad,cm,zp,ma,csplit9,csplit10]
         ·rcases lt_or_ge (k) (54) with csplit11|csplit11
          ·linarith only[w5,ma,csplit9,csplit7,csplit10,csplit11]
          ·linarith only[ut,bi,ii,eu,hv,we,fixed,lit0,bad,cm,zp,ma,csplit9,csplit11]
        ·linarith only[hv,we,w5,lit2,ma,csplit9,csplit7]
       ·rcases lt_or_ge (p) (159) with csplit12|csplit12
        ·linarith only[ut,bi,nv,hiv,eu,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit12]
        ·linarith only[ut,bi,hiv,eu,we,fixed,lit2,bad,cm,zp,ma,csplit9,csplit7,csplit12]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (i) (1) with csplit7|csplit7
        ·rcases lt_or_ge (e) (1) with csplit10|csplit10
         ·linarith only[ii,hv,lit2,csplit10]
         ·rcases lt_or_ge (k) (54) with csplit11|csplit11
          ·linarith only[w5,ma,csplit9,csplit7,csplit10,csplit11]
          ·linarith only[ut,bi,ii,eu,hv,we,fixed,lit0,bad,cm,zp,ma,csplit9,csplit11]
        ·linarith only[eu,hv,lit2,csplit7]
       ·rcases lt_or_ge (i) (1) with csplit7|csplit7
        ·linarith only[hv,we,w2,w5,lit2,ma,csplit9,csplit7]
        ·linarith only[hiv,eu,lit2,csplit7]
      ·linarith only[ut,bi,nv,hiv,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[bi,nv,hiv,an,eu,w2,w5,au,fixed,fixed67,bad,cm,zp,ma]
     ·linarith only[bi,ii,eu,we,w2,w5,au,uv,fixed67,lit0,bad,cm,zp,ma]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (k) (54) with csplit11|csplit11
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit7|csplit7
        ·linarith only[nv,we,w2,w5,lit2,ma,csplit7,csplit11]
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·linarith only[fixed,lit10]
         ·rcases lt_or_ge (w) (86) with csplit9|csplit9
          ·linarith only[un,ut,bi,eu,cz,hv,we,au,lit0,bad,gh,zp,ma,csplit7,csplit9]
          ·rcases lt_or_ge (p) (159) with csplit12|csplit12
           ·linarith only[hiv,eu,hv,we,lit0,lit10,lit2,ma,csplit12]
           ·linarith only[ut,bi,eu,hv,we,fixed,lit2,bad,cm,zp,ma,csplit7,csplit9,csplit12]
         ·rcases lt_or_ge (w) (86) with csplit9|csplit9
          ·linarith only[un,ut,bi,ii,eu,cz,hv,we,au,lit10,bad,gh,zp,ma,csplit9]
          ·linarith only[ut,bi,eu,hv,we,fixed,lit10,lit2,bad,cm,zp,ma,csplit9,csplit7]
         ·rcases lt_or_ge (w) (86) with csplit9|csplit9
          ·linarith only[un,ut,bi,ii,eu,cz,hv,we,au,lit10,bad,gh,zp,ma,csplit9]
          ·linarith only[ut,bi,eu,hv,we,fixed,lit10,lit2,bad,cm,zp,ma,csplit7,csplit9]
       ·rcases lt_or_ge (i) (1) with csplit7|csplit7
        ·linarith only[nv,w2,w5,lit2,ma,csplit7,csplit11]
        ·linarith only[eu,hv,lit2,csplit7]
       ·linarith only[ut,bi,nv,hiv,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
      ·linarith only[ut,bi,ii,eu,hv,we,au,fixed,lit0,bad,cm,zp,ma,csplit11]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[bi,nv,hiv,an,eu,w2,w5,au,fixed,fixed67,bad,cm,zp,ma]
      ·linarith only[bi,ii,eu,hv,we,w2,w5,au,fixed67,lit0,bad,cm,zp,ma]
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (k) (54) with csplit11|csplit11
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit7|csplit7
        ·linarith only[hv,we,w5,lit2,ma,csplit7,csplit11]
        ·rcases lt_or_ge (p) (159) with csplit12|csplit12
         ·linarith only[hiv,eu,hv,we,lit0,lit2,ma,csplit7,csplit12]
         ·linarith only[ut,bi,hiv,eu,hv,we,fixed,lit2,bad,cm,zp,ma,csplit7,csplit12]
       ·rcases lt_or_ge (i) (1) with csplit7|csplit7
        ·linarith only[hv,we,w2,w5,lit2,ma,csplit7,csplit11]
        ·linarith only[hiv,eu,lit2,csplit7]
       ·linarith only[ut,bi,nv,hiv,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
      ·rcases lt_or_ge (v) (1) with csplit14|csplit14
       ·linarith only[ut,bi,ii,eu,hv,we,fixed,lit0,bad,cm,zp,ma,csplit14,csplit11]
       ·linarith only[ut,bi,ii,eu,hv,we,w2,fixed,lit0,bad,cm,zp,ma,csplit14]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[bi,nv,hiv,an,eu,w2,w5,au,fixed,fixed67,bad,cm,zp,ma]
      ·linarith only[bi,ii,eu,hv,we,w2,w5,au,fixed67,lit0,bad,cm,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[bi,nv,hiv,eu,we,w2,w5,au,floor,fixed67,lf,bad,cm,zp,ma]
   ·linarith only[ut,bi,hiv,eu,we,w2,w5,au,uv,lit0,lf,bad,cm,zp,ma]
   ·rcases fixed with fixed|fixed
    ·linarith only[ut,bi,hiv,eu,we,w2,w5,uv,fixed,lit0,lf,bad,cm,zp,ma]
    ·linarith only[bi,hiv,eu,we,w2,w5,au,uv,fixed,lit0,lf,bad,cm,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·linarith only[bi,nv,hiv,eu,we,w2,w5,au,floor,fixed,lf,bad,cm,zp,ma]
   ·linarith only[ut,bi,hiv,eu,we,w2,w5,au,uv,lit0,lf,bad,cm,zp,ma]
   ·linarith only[ut,bi,hiv,eu,we,w2,w5,au,uv,lit0,lf,bad,cm,zp,ma]

set_option maxHeartbeats 85000000 in
theorem quoteT640etallx72 : TriEligible72 .e .psi 64 ⟨1000051000,1000051000,-1059503778,173809982,680349216,-854154918,-139349136,0,28328499,200120,22156537,31013645,-365067039,10,33298579,0,19777308⟩ 1394525 11377772:=by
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
  have hpos:(0:ℤ)<64:=by omega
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
  have bad:0≤ -1-((1000051000)*(i-b)+(1000051000)*b+(-1059503778)*v+(173809982)*k+(680349216)*(r-u)+(-854154918)*e+(-139349136)*(w-u)+(28328499)*c+(22156537)*p+(31013645)*T+(10)*z+(33298579)*L+(19777308)*yT+11377772*yV+1394525*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,ii,rn,hs,cz,gap,pn,bad,zp,ezr,erz,zeroC]
   ·linarith only[un,ut,ii,nv,cz,gap,pn,bad,zp,ezr,erz,zeroC]
  ·rcases gap with gap|gap
   ·rcases fixed with fixed|fixed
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
       ·linarith only[ut,ii,nv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,ii,nv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,hiv,en,lim,cz,lf,bad,za,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,hiv,en,cz,hz,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,ii,lim,cz,gap,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,nv,rn,en,cz,tight,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,hiv,en,lim,cz,lf,bad,za,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,hiv,en,cz,hz,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
     ·rcases lt_or_ge ((T/4)) (33) with csplit0|csplit0
      ·linarith only[ii,nv,rn,cz,hz,tight,ur,tu,fixed67,lf,bad,zp,erz,zeroC,csplit0]
      ·rcases lt_or_ge ((T/4)) (35) with csplit1|csplit1
       ·rcases lt_or_ge (i) (1) with csplit2|csplit2
        ·linarith only[nv,rn,an,cz,gap,tu,floor,lf,bad,zp,ezr,erz,zeroC,csplit0,csplit2]
        ·linarith only[nv,rn,en,cz,tight,tu,fixed67,lf,bad,zp,ezr,erz,zeroC,csplit1,csplit2]
       ·linarith only[nv,rn,cz,hz,tight,tu,floor,lf,bad,zp,ez,ezr,erz,zeroC,csplit1]
   ·rcases fixed with fixed|fixed
    ·rcases hv with hv|hv
     ·rcases fZ with fZ|fZ
      ·rcases zpay with zpay|zpay|zpay
       ·linarith only[fZ,zpay]
       ·linarith only[ut,nv,en,cz,tight,gap,pn,lf,bad,fZ,zpay,zp,ez,zeroC]
       ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
        ·linarith only[fZ,zero67]
        ·linarith only[un,ut,ii,eu,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
        ·linarith only[ut,ii,lim,cz,hv,gap,lf,bad,fZ,zero67,zp,ezr,erz,zeroC]
        ·linarith only[un,ut,ii,lim,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,an,cz,hv,tight,gap,au,lf,bad,zero67,zp,ez,erz,zeroC]
        ·linarith only[un,ut,ii,lim,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[un,ut,ii,lim,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[fixed,fZ]
     ·rcases zpay with zpay|zpay|zpay
      ·linarith only[fixed,zpay]
      ·linarith only[nv,en,hv,tight,gap,zpay,ez,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,ut,nv,rn,lim,cz,hv,lf,bad,zpay,za,zp,ezr,zeroC]
       ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
        ·linarith only[fixed,zero67]
        ·linarith only[un,ut,nv,rn,lim,cz,hv,lf,bad,zpay,zero67,zp,ezr,zeroC]
        ·linarith only[un,ut,ii,en,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[un,ut,ii,en,cz,hv,gap,lf,bad,zero67,zp,ezr,zeroC]
        ·linarith only[ut,ii,en,cz,gap,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
        ·linarith only[un,ut,ii,en,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[un,ut,ii,en,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[ii,nv,rn,cz,tight,gap,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
     ·linarith only[un,ii,nv,an,cz,gap,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
  ·rcases gap with gap|gap
   ·rcases fixed with fixed|fixed
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[ut,nv,en,cz,tight,pn,fixed,lf,bad,zpay,zp,ez,erz,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,ii,lim,cz,gap,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,ii,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,hiv,rn,en,cz,hz,tight,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
     ·linarith only[nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
   ·rcases fixed with fixed|fixed
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[ut,nv,en,cz,tight,gap,pn,fixed,lf,bad,zpay,zp,ez,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,ii,eu,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,ii,en,lim,cz,gap,fixed,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,ii,rn,en,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,hiv,an,en,cz,tight,gap,au,lf,bad,zero67,zp,erz,zeroC]
      ·linarith only[ut,ii,rn,en,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,ii,rn,en,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[ii,nv,rn,cz,tight,gap,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
     ·linarith only[ii,nv,rn,cz,tight,gap,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases large with large|large
    ·linarith only[ut,nv,en,cz,tight,floor,fixed,lf,bad,large,zp,ez,erz,zeroC]
    ·linarith only[ut,nv,en,cz,fixed,lf,bad,large,zp,ez,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
    ·linarith only[nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
  ·linarith only[ut,ii,cz,pn,uk,uv,lf,bad,zp,ez,kz,kwz,zeroC]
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
  have hpos:(0:ℤ)<64:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  simp only[jetSpec72,skipSpec] at wv
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have stepD:k-r+w=16*((k-r+w)/16):=by clear * - div;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have gdiv:g=64*(g/64):=by clear * - hg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have large:8*k-4*w-34-31*i≤0∨5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u):=by clear * - f2;omega
  have fyU:-6*64≤yW∨ -6*64+4*(k-r+w)≤yW:=by clear * - wu;omega
  have fyV:-4*64≤yV:=by clear * - wv;omega
  have f0x:2*64≤g∨4*(k-r+w)≤64-1∨64+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000051000)*(i-b)+(1000051000)*b+(-1059503778)*v+(173809982)*k+(680349216)*(r-u)+(-854154918)*e+(-139349136)*(w-u)+(28328499)*c+(200120)*e+(22156537)*p+(31013645)*T+(-365067039)*g+(10)*z+(33298579)*L+(19777308)*yT+11377772*yV+1394525*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[un,ut,ii,hiv,eu,cz,au,uk,floor,lf,bad,rb,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,we,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,ii,hiv,eu,cz,we,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
   ·rcases fy with fy|fy|fy|fy|fy
    ·rcases lt_or_ge (((r-e)/2)) (64) with csplit1|csplit1
     ·rcases lt_or_ge (((k-r+w)/16)) (-48) with csplit2|csplit2
      ·rcases fixed with fixed|fixed
       ·rcases large with large|large
        ·linarith only[nv,hiv,ki,eu,stepR,stepD,large,csplit1,csplit2]
        ·linarith only[un,nv,hiv,eu,stepR,stepD,uk,fixed,lf,bad,large,cm,ff,zp,fy,fyU,fyV,csplit1,csplit2]
       ·linarith only[ii,hiv,ki,eu,cz,stepD,au,uk,floor,fixed,lf,bad,gh,ff,zp,fy,fyU,fyV,csplit2]
      ·linarith only[ut,hiv,ki,eu,cz,stepR,stepD,au,uk,floor,lf,bad,gh,ff,zp,fy,fyU,fyV,csplit1,csplit2]
     ·rcases lt_or_ge (((k-r+w)/16)) (-47) with csplit3|csplit3
      ·rcases fixed with fixed|fixed
       ·rcases lt_or_ge ((g/64)) (2) with csplit5|csplit5
        ·rcases large with large|large
         ·linarith only[ut,nv,hiv,ki,an,eu,stepD,uk,floor,lf,bad,large,cm,ff,zp,fy,fyU,fyV,csplit3]
         ·linarith only[ii,hiv,ki,eu,stepR,au,uk,floor,fixed,lf,bad,large,gdiv,cm,zp,fy,fyU,fyV,csplit1,csplit5]
        ·linarith only[ii,hiv,ki,eu,au,uk,floor,fixed,lf,bad,rb,gdiv,cm,ff,zp,fy,fyU,fyV,csplit5]
       ·linarith only[ii,hiv,ki,eu,cz,stepR,stepD,au,uk,floor,fixed,lf,bad,ff,zp,fy,fyU,fyV,csplit1,csplit3]
      ·linarith only[ut,ii,hiv,ki,eu,stepR,stepD,au,uk,floor,lf,bad,cm,ff,zp,fy,fyU,fyV,csplit1,csplit3]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,we,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,ii,hiv,eu,cz,we,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·rcases fx with fx|fx|fx
     ·rcases lt_or_ge (w) (58) with csplit6|csplit6
      ·linarith only[un,ut,nb,so,ii,hiv,eu,cz,pn,au,lf,bad,gh,ff,zp,fy,fyU,fyV,csplit6]
      ·linarith only[ut,nb,so,nv,an,eu,cz,pn,au,lf,bad,gh,ff,fx,zp,fy,fyU,fyV,csplit6]
     ·linarith only[fx,fy]
     ·linarith only[fx,fy]
    ·rcases fx with fx|fx|fx
     ·linarith only[fx,fy]
     ·linarith only[ut,nb,so,ii,an,eu,cz,we,pn,au,bad,gh,ff,fx,zp,fy,fyU,fyV]
     ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
    ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·rcases fx with fx|fx|fx
     ·rcases lt_or_ge (w) (58) with csplit6|csplit6
      ·linarith only[un,ut,nb,so,ii,eu,cz,pn,au,lf,bad,gh,ff,fx,zp,fy,fyU,fyV,csplit6]
      ·linarith only[ut,nb,so,nv,an,eu,cz,pn,au,lf,bad,gh,ff,fx,zp,fy,fyU,fyV,csplit6]
     ·linarith only[fx,fy]
     ·linarith only[fx,fy]
    ·rcases fx with fx|fx|fx
     ·linarith only[fx,fy]
     ·linarith only[ut,nb,so,ii,an,eu,cz,we,pn,au,bad,gh,ff,fx,zp,fy,fyU,fyV]
     ·linarith only[un,ut,ii,hiv,eu,cz,we,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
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
  have hpos:(0:ℤ)<64:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have cdiv:c=128*(c/128)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have nv2:v≤0∨2≤r:=by clear * - nr nv hiv ii;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000051000)*(i-b)+(1000051000)*b+(-1059503778)*v+(173809982)*k+(680349216)*(r-u)+(-854154918)*e+(-139349136)*(w-u)+(28328499)*c+(200120)*e+(22156537)*p+(31013645)*T+(-365067039)*g+(10)*z+(33298579)*L+(19777308)*yT+11377772*yV+1394525*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,ii,hs,an,eu,pn,au,ue,bad,cm,nw,zp,nm,ml,my,mz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,bad,gh,nw,zp,nm,ml,mz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,bad,gh,nw,zp,nm,mz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,bad,gh,nw,zp,nm,ml,mz]
   ·rcases my with my|my
    ·linarith only[un,nb,so,hiv,eu,pn,au,ue,floor,bad,rb,cm,nw,zp,nm,ml,my,mz]
    ·linarith only[ut,nb,so,ii,hs,an,eu,cz,pn,au,ue,bad,gh,nw,zp,nm,ml,my,mz]
  ·rcases mg with mg|mg
   ·rcases my with my|my
    ·rcases mz with mz|mz|mz|mz|mz
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mz]
     ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nw,zp,nm,mz]
     ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,nw,zp,nm,ml,mg,mz]
     ·linarith only[ut,nb,so,hiv,eu,pn,au,uv,floor,bad,cm,nw,zp,nm,mg,my,mz]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mg,my]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
      ·linarith only[cm,cdiv,mz,csplit0]
      ·rcases nv2 with nv2|nv2
       ·linarith only[un,ut,nb,so,ii,eu,pn,ue,bad,cdiv,nw,nv2,zp,mg,my,mz,csplit0]
       ·linarith only[ut,nb,so,ii,hiv,eu,pn,uv,bad,cdiv,nw,nv2,zp,mg,my,mz,csplit0]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (i) (1) with csplit1|csplit1
      ·rcases lt_or_ge (e) (1) with csplit2|csplit2
       ·rcases my with my|my
        ·linarith only[un,ut,nb,so,ii,hv,pn,ue,bad,cm,nw,zp,mg,my,mz,csplit2]
        ·linarith only[un,ut,nb,so,ii,cz,hv,pn,ue,bad,nw,zp,mg,my,mz,csplit2]
       ·rcases lt_or_ge (k) (1) with csplit3|csplit3
        ·linarith only[un,nb,so,nv,ue,nk,csplit1,csplit2,csplit3]
        ·rcases my with my|my
         ·linarith only[un,ut,ii,eu,hv,pn,ue,bad,cm,nk,zp,mg,my,mz,csplit3]
         ·linarith only[un,ut,ii,eu,cz,hv,pn,ue,bad,nk,zp,mg,my,mz,csplit3]
      ·rcases lt_or_ge (k) (0) with csplit4|csplit4
       ·rcases lt_or_ge (((r-e)/2)) (0) with csplit5|csplit5
        ·linarith only[rn,eu,stepR,csplit5]
        ·linarith only[nb,so,nv,hiv,stepR,isrc,nk,csplit4,csplit5]
       ·rcases my with my|my
        ·linarith only[un,ut,eu,hv,pn,ue,bad,cm,nk,zp,mg,my,mz,csplit1,csplit4]
        ·linarith only[un,ut,eu,cz,hv,pn,ue,bad,nk,zp,mg,my,mz,csplit1,csplit4]
     ·rcases lt_or_ge (w) (1) with csplit6|csplit6
      ·rcases lt_or_ge (v) (1) with csplit7|csplit7
       ·rcases my with my|my
        ·linarith only[un,ut,ii,eu,hv,pn,ue,bad,cm,nk,zp,mg,my,mz,csplit7]
        ·linarith only[un,ut,ii,eu,cz,hv,pn,ue,bad,nk,zp,mg,my,mz,csplit7]
       ·rcases nv2 with nv2|nv2
        ·linarith only[nv2,csplit7]
        ·rcases lt_or_ge (k) (3) with csplit8|csplit8
         ·rcases lt_or_ge (((r-e)/2)) (1) with csplit9|csplit9
          ·linarith only[eu,stepR,nv2,csplit9]
          ·linarith only[ii,stepR,isrc,nk,csplit6,csplit7,csplit8,csplit9]
         ·rcases my with my|my
          ·linarith only[ut,ii,hiv,eu,pn,uv,bad,cm,nk,nv2,zp,mg,my,mz,csplit8]
          ·linarith only[ut,ii,hiv,eu,cz,pn,uv,bad,nk,nv2,zp,mg,my,mz,csplit8]
      ·rcases my with my|my
       ·linarith only[ut,ii,eu,hv,pn,au,bad,cm,nk,nw,zp,mg,my,mz,csplit6]
       ·linarith only[ut,ii,eu,cz,hv,pn,au,bad,nk,nw,zp,mg,my,mz,csplit6]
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
  have hpos:(0:ℤ)<64:=by omega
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
  have dbl:g≤64∨3*64≤g∨4*(k-r+w)≤9*64∨4*(k-r+w)=10*64∧0≤L∨11*64≤4*(k-r+w):=by clear * - hb2 hg bucket;omega
  have trp:g≤2*64∨4*64≤g∨4*(k-r+w)≤15*64∨4*(k-r+w)=16*64∧0≤L∧ -64≤xT∨17*64≤4*(k-r+w):=by clear * - hb3 hg bucket;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000051000)*(i-b)+(1000051000)*b+(-1059503778)*v+(173809982)*k+(680349216)*(r-u)+(-854154918)*e+(-139349136)*(w-u)+(28328499)*c+(200120)*e+(22156537)*p+(31013645)*T+(-365067039)*g+(10)*z+(33298579)*L+(19777308)*yT+11377772*yV+1394525*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[fixed67,lit0]
     ·rcases lt_or_ge ((g/64)) (4) with csplit0|csplit0
      ·rcases dbl with dbl|dbl|dbl|dbl|dbl
       ·linarith only[dbl,ma]
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[dbl,trp]
        ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,lf,bad,cm,trp,zp,ma]
        ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,trp,zp,ma]
        ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,lit0,bad,cm,trp,zp,ma]
        ·linarith only[an,eu,we,w2,w5,pn,au,floor,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
       ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,zp,ma]
       ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,lit0,bad,cm,dbl,zp,ma]
       ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
        ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
         ·linarith only[cm,cdiv,ma,csplit2]
         ·linarith only[nv,eu,we,w2,w5,pn,au,floor,fixed67,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit1]
         ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,lf,bad,cm,trp,zp,ma]
         ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
         ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,lit0,bad,cm,trp,zp,ma]
         ·linarith only[an,eu,we,w2,w5,pn,au,floor,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
      ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,lit0,lf,bad,gdiv,cm,zp,ma,csplit0]
   ·rcases lt_or_ge ((g/64)) (4) with csplit0|csplit0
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
     ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
      ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
       ·linarith only[cm,cdiv,ma,csplit2]
       ·rcases fixed with fixed|fixed
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·linarith only[ut,nv,eu,we,w2,w5,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2]
         ·rcases lt_or_ge (i) (1) with csplit6|csplit6
          ·linarith only[ut,eu,we,w2,w5,au,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit6,csplit2]
          ·linarith only[hiv,eu,lit2,csplit6]
         ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
        ·rcases fixed67 with fixed67|fixed67
         ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,dbl,zp,ma,csplit1]
         ·linarith only[hiv,eu,we,w2,w5,au,uv,fixed67,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2]
      ·rcases trp with trp|trp|trp|trp|trp
       ·linarith only[gdiv,trp,csplit1]
       ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
       ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
       ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
       ·linarith only[ut,eu,we,w2,w5,pn,au,uv,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
    ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,bad,gdiv,cm,zp,ma,csplit0]
   ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
    ·linarith only[cm,cdiv,ma,csplit2]
    ·rcases lt_or_ge ((g/64)) (4) with csplit0|csplit0
     ·rcases fixed with fixed|fixed
      ·rcases hv with hv|hv
       ·rcases trp with trp|trp|trp|trp|trp
        ·rcases dbl with dbl|dbl|dbl|dbl|dbl
         ·linarith only[dbl,ma]
         ·linarith only[dbl,trp]
         ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,bad,cm,dbl,zp,ma]
         ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases lt_or_ge (i) (1) with csplit6|csplit6
            ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit6,csplit2]
            ·linarith only[ut,nv,eu,we,w2,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit6,csplit2]
           ·rcases lt_or_ge (i) (1) with csplit6|csplit6
            ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit6,csplit2]
            ·linarith only[eu,hv,lit2,csplit6]
           ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
          ·linarith only[gdiv,trp,csplit1]
        ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
        ·rcases dbl with dbl|dbl|dbl|dbl|dbl
         ·linarith only[dbl,ma]
         ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,bad,cm,dbl,zp,ma]
         ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases lt_or_ge (i) (1) with csplit6|csplit6
            ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit6,csplit2]
            ·linarith only[ut,nv,eu,we,w2,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit6,csplit2]
           ·rcases lt_or_ge (i) (1) with csplit6|csplit6
            ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit6,csplit2]
            ·linarith only[eu,hv,lit2,csplit6]
           ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
          ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
        ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·linarith only[fixed,lit10]
         ·linarith only[ut,eu,we,w2,w5,pn,fixed,lit0,lit10,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
         ·linarith only[ut,nv,eu,we,w2,w5,pn,fixed,lit10,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
         ·linarith only[ut,eu,hv,we,w2,w5,pn,fixed,lit10,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[dbl,ma]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[dbl,trp]
         ·linarith only[ut,ii,an,eu,hv,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,an,eu,hv,we,pn,au,lf,bad,cm,dbl,trp,zp,ma]
         ·linarith only[ut,ii,eu,hv,we,w2,pn,au,bad,cm,dbl,trp,zp,ma]
         ·linarith only[ut,eu,hv,we,w2,w5,pn,fixed,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
        ·linarith only[ut,nb,so,ii,an,eu,hv,we,pn,au,lf,bad,cm,dbl,zp,ma]
        ·linarith only[ut,nb,so,ii,eu,hv,we,pn,au,bad,cm,dbl,zp,ma]
        ·rcases lt_or_ge (v) (1) with csplit24|csplit24
         ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases lt_or_ge (i) (1) with csplit6|csplit6
            ·linarith only[ut,eu,hv,we,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit24,csplit1,csplit6,csplit2]
            ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit24,csplit1,csplit6,csplit2]
           ·rcases lt_or_ge (i) (1) with csplit6|csplit6
            ·linarith only[ut,eu,hv,we,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit24,csplit1,csplit6,csplit2]
            ·linarith only[eu,lit2,csplit24,csplit6]
           ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit1]
           ·linarith only[ut,ii,an,eu,hv,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
           ·linarith only[ut,ii,eu,hv,we,pn,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit24,csplit1]
           ·linarith only[ut,ii,eu,hv,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
           ·linarith only[ut,eu,hv,we,w2,w5,pn,fixed,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
         ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
          ·linarith only[ut,ii,eu,hv,we,w2,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit24,csplit1,csplit2]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit1]
           ·linarith only[ut,ii,an,eu,hv,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
           ·linarith only[ut,nb,so,ii,eu,hv,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
           ·linarith only[ut,ii,eu,hv,we,w2,pn,au,bad,cm,trp,zp,ma,csplit24]
           ·linarith only[ut,ii,eu,hv,we,w2,au,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit24,csplit0]
      ·rcases dbl with dbl|dbl|dbl|dbl|dbl
       ·linarith only[dbl,ma]
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[dbl,trp]
        ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,lf,bad,cm,trp,zp,ma]
        ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,trp,zp,ma]
        ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,bad,cm,trp,zp,ma]
        ·linarith only[eu,we,w2,w5,pn,au,uv,fixed,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
       ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,zp,ma]
       ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,fixed,bad,cm,dbl,zp,ma]
       ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
        ·rcases fixed67 with fixed67|fixed67
         ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,dbl,zp,ma,csplit1]
         ·linarith only[ii,eu,we,w2,w5,au,uv,fixed67,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit1]
         ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,lf,bad,cm,trp,zp,ma]
         ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
         ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,bad,cm,trp,zp,ma]
         ·linarith only[eu,we,w2,w5,pn,au,uv,fixed,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
     ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,bad,gdiv,cm,zp,ma,csplit0]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[ut,nb,so,ii,nv,an,eu,cz,we,pn,au,bad,gh,zp,ma]
  ·rcases lt_or_ge (w) (71) with csplit25|csplit25
   ·linarith only[un,ut,nb,so,ii,eu,cz,we,pn,au,lf,bad,gh,zp,ma,csplit25]
   ·linarith only[ut,nb,so,nv,an,eu,cz,we,pn,au,lf,bad,gh,zp,ma,csplit25]
  ·rcases lt_or_ge (k) (39) with csplit7|csplit7
   ·rcases lt_or_ge (i) (1) with csplit6|csplit6
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit7,csplit6]
    ·rcases lt_or_ge (w) (78) with csplit26|csplit26
     ·linarith only[un,ut,hiv,eu,cz,we,pn,au,bad,gh,zp,ma,csplit6,csplit26]
     ·linarith only[ut,nb,so,nv,hiv,eu,we,pn,au,bad,cm,zp,ma,csplit26]
   ·rcases hv with hv|hv
    ·linarith only[ut,ii,an,eu,cz,hv,we,pn,au,bad,gh,zp,ma,csplit7]
    ·rcases lt_or_ge (w) (77) with csplit27|csplit27
     ·linarith only[un,ut,ii,hiv,eu,cz,we,pn,au,bad,gh,zp,ma,csplit27]
     ·linarith only[hv,we,ma,csplit27]
  ·rcases lt_or_ge (k) (42) with csplit8|csplit8
   ·rcases lt_or_ge (i) (1) with csplit6|csplit6
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit8,csplit6]
    ·linarith only[ut,nb,so,nv,an,eu,cz,we,pn,au,lf,bad,gh,zp,ma,csplit6]
   ·rcases hv with hv|hv
    ·linarith only[ut,ii,an,eu,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit8]
    ·linarith only[ut,nb,so,ii,eu,cz,hv,we,pn,au,lf,bad,gh,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (k) (53) with csplit18|csplit18
      ·linarith only[nv,hiv,w2,w5,isrc,ma,csplit18]
      ·rcases lt_or_ge (u) (1) with csplit3|csplit3
       ·rcases lt_or_ge (i) (1) with csplit6|csplit6
        ·rcases lt_or_ge (k) (54) with csplit15|csplit15
         ·rcases lt_or_ge ((T/4)) (22) with csplit11|csplit11
          ·rcases lt_or_ge (w) (86) with csplit14|csplit14
           ·linarith only[un,ii,an,eu,cz,we,au,tu,fixed67,bad,gh,zp,ma,csplit11,csplit14]
           ·rcases lt_or_ge (e) (1) with csplit12|csplit12
            ·rcases lt_or_ge ((T/4)) (21) with csplit13|csplit13
             ·linarith only[ii,nv,we,w2,w5,tu,fixed67,bad,cm,zp,ma,csplit3,csplit12,csplit13]
             ·rcases lt_or_ge (((r-e)/2)) (22) with csplit16|csplit16
              ·linarith only[nv,stepR,w2,csplit6,csplit12,csplit14,csplit16]
              ·linarith only[stepR,hv,we,w5,tu,floor,bad,cm,zp,ma,csplit3,csplit6,csplit12,csplit13,csplit16]
            ·linarith only[hv,we,w5,tu,fixed67,bad,cm,zp,ma,csplit3,csplit6,csplit11,csplit12,csplit14]
          ·linarith only[nv,we,w2,w5,tu,floor,bad,cm,zp,ma,csplit3,csplit6,csplit11,csplit15]
         ·linarith only[ii,an,eu,hv,we,au,floor,fixed67,bad,cm,zp,ma,csplit15]
        ·rcases lt_or_ge ((T/4)) (27) with csplit19|csplit19
         ·rcases lt_or_ge (w) (86) with csplit14|csplit14
          ·linarith only[un,an,eu,cz,we,au,tu,fixed67,bad,gh,zp,ma,csplit6,csplit19,csplit14]
          ·linarith only[eu,hv,we,floor,fixed67,bad,cm,zp,ma,csplit3,csplit6,csplit18,csplit14]
         ·rcases lt_or_ge (w) (86) with csplit14|csplit14
          ·linarith only[un,eu,cz,hv,we,au,tu,floor,bad,gh,zp,ma,csplit6,csplit19,csplit14]
          ·linarith only[eu,hv,we,tu,floor,bad,cm,zp,ma,csplit3,csplit6,csplit18,csplit19,csplit14]
       ·rcases lt_or_ge (i) (1) with csplit6|csplit6
        ·rcases lt_or_ge (w) (87) with csplit17|csplit17
         ·linarith only[ii,nv,eu,cz,we,au,floor,fixed67,bad,gh,zp,ma,csplit3,csplit17]
         ·rcases lt_or_ge ((T/4)) (23) with csplit20|csplit20
          ·rcases lt_or_ge (e) (1) with csplit12|csplit12
           ·linarith only[hv,we,w5,au,floor,fixed67,bad,cm,zp,ma,csplit3,csplit6,csplit12]
           ·linarith only[hv,we,w5,uv,tu,fixed67,bad,cm,zp,ma,csplit6,csplit20,csplit12,csplit17]
          ·linarith only[eu,hv,we,w5,uv,tu,floor,bad,cm,zp,ma,csplit6,csplit20,csplit17]
        ·linarith only[eu,hv,we,au,floor,fixed67,bad,cm,zp,ma,csplit3,csplit18,csplit6]
     ·rcases tv with tv|tv
      ·linarith only[tv,lit0]
      ·rcases lt_or_ge (u) (1) with csplit3|csplit3
       ·rcases lt_or_ge (i) (1) with csplit6|csplit6
        ·rcases lt_or_ge (k) (54) with csplit15|csplit15
         ·rcases lt_or_ge (e) (1) with csplit12|csplit12
          ·rcases lt_or_ge (((r-e)/2)) (22) with csplit16|csplit16
           ·linarith only[nv,stepR,hv,we,w2,gh,csplit6,csplit12,csplit16]
           ·linarith only[en,stepR,hv,we,ma,csplit15,csplit16]
          ·linarith only[hv,we,w5,ma,csplit6,csplit12,csplit15]
         ·linarith only[ii,eu,hv,we,tv,floor,fixed67,bad,cm,zp,ma,csplit3,csplit15]
        ·rcases lt_or_ge (k) (53) with csplit18|csplit18
         ·linarith only[nv,hiv,w2,w5,isrc,ma,csplit18]
         ·linarith only[eu,hv,we,tv,floor,fixed67,bad,cm,zp,ma,csplit3,csplit18,csplit6]
       ·linarith only[nv,hv,au,csplit3]
   ·rcases fixed with fixed|fixed
    ·rcases lt_or_ge (w) (86) with csplit14|csplit14
     ·linarith only[un,ut,ii,eu,cz,we,w2,au,lit0,bad,gh,zp,ma,csplit14]
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (i) (1) with csplit6|csplit6
       ·rcases hv with hv|hv
        ·rcases lt_or_ge (e) (1) with csplit12|csplit12
         ·linarith only[ut,ii,we,w2,fixed,lit0,lit2,bad,cm,zp,ma,csplit14,csplit12]
         ·rcases lt_or_ge (k) (54) with csplit15|csplit15
          ·linarith only[w5,ma,csplit6,csplit14,csplit12,csplit15]
          ·linarith only[ut,ii,eu,hv,we,fixed,lit0,bad,cm,zp,ma,csplit14,csplit15]
        ·linarith only[hv,we,w5,lit2,ma,csplit6,csplit14]
       ·rcases lt_or_ge (p) (159) with csplit28|csplit28
        ·linarith only[ut,nv,hiv,eu,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit28]
        ·linarith only[ut,hiv,eu,we,fixed,lit2,bad,cm,zp,ma,csplit6,csplit14,csplit28]
      ·rcases lt_or_ge (i) (1) with csplit6|csplit6
       ·rcases hv with hv|hv
        ·rcases lt_or_ge (e) (1) with csplit12|csplit12
         ·linarith only[ii,hv,lit2,csplit12]
         ·rcases lt_or_ge (k) (54) with csplit15|csplit15
          ·linarith only[w5,ma,csplit6,csplit14,csplit12,csplit15]
          ·linarith only[ut,ii,eu,hv,we,fixed,lit0,bad,cm,zp,ma,csplit14,csplit15]
        ·linarith only[hv,we,w2,w5,lit2,ma,csplit6,csplit14]
       ·linarith only[hiv,eu,lit2,csplit6]
      ·linarith only[ut,nv,hiv,we,w2,w5,au,lit2,bad,cm,isrc,zp,ma]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,hiv,an,eu,w2,w5,au,fixed,fixed67,bad,cm,zp,ma]
     ·linarith only[hiv,eu,we,w2,w5,au,uv,fixed67,lit0,bad,cm,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (w) (86) with csplit14|csplit14
      ·linarith only[un,ut,ii,eu,cz,hv,we,au,lit0,bad,gh,zp,ma,csplit14]
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit6|csplit6
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·linarith only[fixed,lit10]
         ·linarith only[we,w5,lit10,lit2,ma,csplit6,csplit14]
         ·linarith only[ut,eu,hv,we,w5,fixed,lit10,bad,cm,zp,ma,csplit6,csplit14]
         ·rcases lt_or_ge (e) (1) with csplit12|csplit12
          ·linarith only[ut,ii,we,w2,au,fixed,lit10,lit2,bad,cm,zp,ma,csplit12]
          ·rcases lt_or_ge (k) (54) with csplit15|csplit15
           ·linarith only[w5,ma,csplit6,csplit14,csplit12,csplit15]
           ·linarith only[ut,ii,eu,hv,we,fixed,lit10,bad,cm,zp,ma,csplit14,csplit15]
        ·rcases lt_or_ge (p) (159) with csplit28|csplit28
         ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit6,csplit28]
         ·linarith only[ut,eu,hv,we,fixed,lit2,bad,cm,zp,ma,csplit6,csplit14,csplit28]
       ·rcases lt_or_ge (i) (1) with csplit6|csplit6
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·linarith only[fixed,lit10]
         ·linarith only[hv,we,w5,lit10,lit2,ma,csplit6,csplit14]
         ·linarith only[ut,eu,hv,we,w5,fixed,lit10,bad,cm,zp,ma,csplit6,csplit14]
         ·rcases lt_or_ge (e) (1) with csplit12|csplit12
          ·linarith only[ii,hv,lit2,csplit12]
          ·rcases lt_or_ge (k) (54) with csplit15|csplit15
           ·linarith only[w5,ma,csplit6,csplit14,csplit12,csplit15]
           ·linarith only[ut,ii,eu,hv,we,fixed,lit10,bad,cm,zp,ma,csplit14,csplit15]
        ·linarith only[eu,hv,lit2,csplit6]
       ·linarith only[ut,nv,hiv,we,w2,w5,au,lit2,bad,cm,isrc,zp,ma]
     ·rcases lt_or_ge (k) (54) with csplit15|csplit15
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit6|csplit6
        ·linarith only[hv,we,w5,lit2,ma,csplit6,csplit15]
        ·rcases lt_or_ge (p) (159) with csplit28|csplit28
         ·linarith only[hiv,eu,hv,we,lit0,lit2,ma,csplit6,csplit28]
         ·linarith only[ut,hiv,eu,hv,we,fixed,lit2,bad,cm,zp,ma,csplit6,csplit28]
       ·rcases lt_or_ge (i) (1) with csplit6|csplit6
        ·linarith only[hv,we,w2,w5,lit2,ma,csplit6,csplit15]
        ·linarith only[hiv,eu,lit2,csplit6]
       ·linarith only[ut,nv,hiv,hv,w2,w5,au,lit2,bad,cm,isrc,zp,ma]
      ·rcases lt_or_ge (v) (1) with csplit24|csplit24
       ·linarith only[ut,ii,eu,hv,we,fixed,lit0,bad,cm,zp,ma,csplit24,csplit15]
       ·linarith only[ut,ii,eu,hv,we,w2,fixed,lit0,bad,cm,zp,ma,csplit24]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,hiv,an,eu,w2,w5,au,fixed,fixed67,bad,cm,zp,ma]
     ·linarith only[ii,eu,we,w2,w5,au,uv,fixed67,lit0,bad,cm,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge ((T/4)) (54) with csplit21|csplit21
      ·linarith only[ii,an,eu,we,w2,w5,au,tu,fixed67,lf,bad,cm,zp,ma,csplit21]
      ·rcases lt_or_ge (u) (1) with csplit3|csplit3
       ·rcases lt_or_ge (i) (1) with csplit6|csplit6
        ·rcases lt_or_ge (k) (70) with csplit22|csplit22
         ·linarith only[nv,we,w2,w5,tu,floor,lf,bad,cm,zp,ma,csplit21,csplit3,csplit6,csplit22]
         ·linarith only[ii,an,eu,hv,we,au,floor,fixed67,lf,bad,cm,zp,ma,csplit22]
        ·rcases lt_or_ge ((T/4)) (57) with csplit23|csplit23
         ·linarith only[nv,eu,we,w2,w5,tu,fixed67,lf,bad,cm,zp,ma,csplit3,csplit6,csplit23]
         ·linarith only[nv,hiv,eu,we,w2,w5,tu,floor,lf,bad,cm,zp,ma,csplit3,csplit23]
       ·linarith only[hiv,eu,hv,we,w5,au,floor,fixed67,lf,bad,cm,zp,ma,csplit3]
     ·rcases tv with tv|tv
      ·linarith only[tv,lit0]
      ·rcases lt_or_ge (u) (1) with csplit3|csplit3
       ·rcases lt_or_ge (i) (1) with csplit6|csplit6
        ·linarith only[eu,hv,we,w5,au,tv,floor,fixed67,lf,bad,cm,zp,ma,csplit6]
        ·rcases lt_or_ge ((T/4)) (57) with csplit23|csplit23
         ·linarith only[eu,hv,we,w2,w5,tu,fixed67,lf,bad,cm,zp,ma,csplit6,csplit3,csplit23]
         ·linarith only[nv,hiv,eu,hv,w2,w5,tu,floor,lf,bad,cm,zp,ma,csplit3,csplit23]
       ·linarith only[nv,hv,au,csplit3]
   ·linarith only[ut,hiv,eu,we,w2,w5,au,uv,lit0,lf,bad,cm,zp,ma]
   ·rcases fixed with fixed|fixed
    ·linarith only[ut,hiv,eu,we,w2,w5,uv,fixed,lit0,lf,bad,cm,zp,ma]
    ·linarith only[hiv,eu,we,w2,w5,au,uv,fixed,lit0,lf,bad,cm,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[nv,hiv,eu,we,w2,w5,au,floor,fixed67,lf,bad,cm,zp,ma]
   ·linarith only[ut,hiv,eu,we,w2,w5,au,uv,lit0,lf,bad,cm,zp,ma]
   ·linarith only[ut,hiv,eu,we,w2,w5,au,uv,lit0,lf,bad,cm,zp,ma]

set_option maxHeartbeats 85000000 in
theorem quoteT641dmidx72 : TriEligible72 .d .psi 64 ⟨1000051000,1000051000,-1825071552,254365851,658185335,-912546906,-175555174,0,42358231,1395377688,20425742,44237942,-374720038,10,34858959,195677,3181585⟩ 34344032 0:=by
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
  have hpos:(0:ℤ)<64:=by omega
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
  have stepD:k-r+w=16*((k-r+w)/16):=by clear * - div;omega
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
  have bad:0≤ -1-((1000051000)*(i-b)+(1000051000)*b+(-1825071552)*v+(254365851)*k+(658185335)*(r-u)+(-912546906)*e+(-175555174)*(w-u)+(42358231)*c+(20425742)*p+(44237942)*T+(10)*z+(34858959)*L+(195677)*xT+(3181585)*yT+34344032*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,nb,so,ii,hs,cz,gap,pn,bad,zp,ezr,erz,zeroC]
   ·linarith only[un,ut,ii,nv,cz,gap,pn,bad,zp,ezr,erz,zeroC]
  ·rcases fZ with fZ|fZ
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fZ,zpay]
    ·linarith only[ut,nv,hiv,cz,hz,tight,pn,lf,xf,bad,fZ,zpay,zp,ez,zeroC]
    ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
     ·linarith only[fZ,zero67plus]
     ·linarith only[un,ut,ii,en,lim,cz,lf,xf,bad,zpay,zero67plus,zp,ez,ezr,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fZ,zero67]
      ·linarith only[un,ut,ii,hiv,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[un,ut,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fZ,za]
       ·linarith only[un,ut,ii,hiv,lim,cz,lf,xf,bad,za,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,hiv,en,cz,hz,lf,xf,bad,fZ,za,zero67,zp,ezr,erz,zeroC]
      ·linarith only[un,ut,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,hiv,rn,en,cz,hz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,en,lim,cz,lf,xf,bad,fZ,zero67plus,zp,ezr,erz,zeroC]
     ·linarith only[ut,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fZ,zero67]
      ·linarith only[un,ut,ii,hiv,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,hiv,en,cz,hz,lf,xf,bad,fZ,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[un,ut,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fZ,za]
       ·linarith only[un,ut,ii,hiv,lim,cz,lf,xf,bad,za,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,hiv,en,cz,hz,lf,xf,bad,fZ,za,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,hiv,rn,en,cz,hz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,fZ]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
     ·linarith only[rn,en,cz,hz,tight,ur,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fixed,zpay]
    ·linarith only[ut,nv,hiv,en,cz,tight,pn,fixed,lf,xf,bad,zpay,zp,erz,zeroC]
    ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
     ·linarith only[fixed,zero67]
     ·linarith only[un,ut,ii,hiv,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
     ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,hiv,rn,en,lim,cz,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,hiv,rn,an,en,cz,tight,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
    ·linarith only[rn,en,cz,hz,tight,ur,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·linarith only[hiv,rn,cz,hz,tight,floor,lf,xf,bad,rb,zp,ez,ezr,erz,zeroC]
  ·linarith only[ut,ii,cz,pn,uk,uv,lf,xf,bad,zp,ez,kz,kwz,zeroC]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (((r-e)/2)) (16) with csplit3|csplit3
    ·linarith only[nv,stepR,ez,kwz,zeroC,csplit3]
    ·rcases fZ with fZ|fZ
     ·rcases lt_or_ge (w) (1) with csplit4|csplit4
      ·rcases lt_or_ge (e) (1) with csplit5|csplit5
       ·linarith only[ut,ii,cz,hv,pn,lf,xf,bad,fZ,zp,kz,kwz,zeroC,csplit5]
       ·rcases lt_or_ge (((k-r+w)/16)) (-2) with csplit6|csplit6
        ·linarith only[ut,ii,cz,stepD,hv,pn,lf,xf,bad,fZ,zp,ez,kz,kwz,zeroC,csplit6]
        ·linarith only[ut,ii,cz,stepR,stepD,hv,pn,lf,xf,bad,fZ,zp,zeroC,csplit3,csplit4,csplit5,csplit6]
      ·linarith only[ut,nb,so,ii,nv,cz,pn,lf,xf,bad,fZ,zp,ez,zeroC,csplit4]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[fixed67,fZ]
      ·rcases lt_or_ge (u) (1) with csplit7|csplit7
       ·rcases lt_or_ge ((T/4)) (1) with csplit8|csplit8
        ·linarith only[tu,fZ,csplit7,csplit8]
        ·rcases lt_or_ge (w) (1) with csplit4|csplit4
         ·rcases lt_or_ge (((k-r+w)/16)) (-2) with csplit6|csplit6
          ·linarith only[ii,cz,stepD,pn,au,tu,fixed67,lf,xf,bad,zp,ez,kz,kwz,zeroC,csplit7,csplit8,csplit6]
          ·linarith only[nb,so,ii,cz,stepR,stepD,hv,pn,tu,lf,xf,bad,zp,zeroC,csplit3,csplit7,csplit8,csplit4,csplit6]
         ·linarith only[nb,so,ii,nv,cz,pn,tu,lf,xf,bad,zp,ez,zeroC,csplit7,csplit8,csplit4]
       ·rcases lt_or_ge ((T/4)) (3) with csplit9|csplit9
        ·linarith only[ii,cz,stepR,hv,au,uk,tu,fixed67,lf,xf,bad,zp,ez,zeroC,csplit3,csplit7,csplit9]
        ·linarith only[ii,cz,stepR,hv,pn,uk,tu,lf,xf,bad,zp,ez,zeroC,csplit3,csplit7,csplit9]
   ·rcases vc2 with vc2|vc2|vc2
    ·rcases fZ with fZ|fZ
     ·rcases lt_or_ge (w) (-1) with csplit10|csplit10
      ·rcases neg with neg|neg
       ·linarith only[neg,csplit10]
       ·rcases lt_or_ge (((r-e)/2)) (16) with csplit3|csplit3
        ·linarith only[ii,nv,stepR,neg,ez,zeroC,csplit3]
        ·linarith only[ut,ii,cz,stepR,neg,vc2,pn,lf,xf,bad,fZ,zp,ez,zeroC,csplit10,csplit3]
      ·rcases lt_or_ge (k) (2) with csplit11|csplit11
       ·linarith only[hv,csplit10,csplit11]
       ·linarith only[ut,ii,cz,vc2,pn,lf,xf,bad,fZ,zp,ez,zeroC,csplit10,csplit11]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[fixed67,fZ]
      ·linarith only[ii,cz,hv,vc2,pn,au,fixed67,lf,xf,bad,zp,ez,kwz,zeroC]
    ·linarith only[ut,nb,so,ii,cz,hv,vc2,pn,au,lf,xf,bad,zp,ez,zeroC]
    ·rcases fZ with fZ|fZ
     ·rcases vc with vc|vc
      ·linarith only[ut,ii,cz,hv,vc,vc2,pn,lf,xf,bad,fZ,zp,ez,zeroC]
      ·rcases lt_or_ge (((r-e)/2)) (17) with csplit2|csplit2
       ·linarith only[stepR,vc,vc2,zeroC,csplit2]
       ·linarith only[ut,ii,en,cz,stepR,pn,uv,lf,xf,bad,zp,ez,kz,zeroC,csplit2]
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
  have hpos:(0:ℤ)<64:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fyU:-6*64≤yW∨ -6*64+4*(k-r+w)≤yW:=by clear * - wu;omega
  have f0x:2*64≤g∨4*(k-r+w)≤64-1∨64+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000051000)*(i-b)+(1000051000)*b+(-1825071552)*v+(254365851)*k+(658185335)*(r-u)+(-912546906)*e+(-175555174)*(w-u)+(42358231)*c+(1395377688)*e+(20425742)*p+(44237942)*T+(-374720038)*g+(10)*z+(34858959)*L+(195677)*xT+(3181585)*yT+34344032*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,cz,we,isrc,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,ii,hiv,cz,we,isrc,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,au,uk,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,ii,hiv,cz,we,isrc,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
  ·rcases fy with fy|fy|fy|fy|fy
   ·rcases fyU with fyU|fyU
    ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·rcases fx with fx|fx|fx
    ·rcases fyU with fyU|fyU
     ·rcases f0x with f0x|f0x|f0x|f0x
      ·linarith only[ut,nb,so,an,en,isrc,pn,au,floor,lf,xf,bad,cm,ff,fx,zp,f0x,fy,fyU]
      ·linarith only[un,ut,nb,so,ii,an,cz,isrc,pn,au,lf,xf,bad,gh,ff,zp,f0x,fy,fyU]
      ·linarith only[fx,f0x]
      ·linarith only[un,ut,nb,so,ii,an,cz,isrc,pn,au,lf,bad,gh,ff,fx,zp,f0x,fy,fyU]
     ·rcases f0x with f0x|f0x|f0x|f0x
      ·linarith only[ut,nb,so,an,en,isrc,pn,au,floor,lf,xf,bad,cm,ff,fx,zp,f0x,fy,fyU]
      ·linarith only[un,ut,nb,so,ii,an,cz,isrc,pn,au,lf,xf,bad,gh,ff,zp,f0x,fy,fyU]
      ·linarith only[fx,f0x]
      ·linarith only[un,ut,nb,so,ii,an,cz,isrc,pn,au,lf,bad,gh,ff,fx,zp,f0x,fy,fyU]
    ·linarith only[fx,fy]
    ·linarith only[fx,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[fx,fy]
    ·rcases fyU with fyU|fyU
     ·linarith only[un,ut,nb,so,ii,an,cz,isrc,pn,au,xf,bad,gh,ff,fx,zp,fy,fyU]
     ·linarith only[un,ut,nb,so,ii,an,cz,isrc,pn,au,xf,bad,gh,ff,fx,zp,fy,fyU]
    ·rcases fyU with fyU|fyU
     ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,fx,zp,fy,fyU]
     ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,fx,zp,fy,fyU]
   ·rcases fyU with fyU|fyU
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·rcases fyU with fyU|fyU
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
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
  have hpos:(0:ℤ)<64:=by omega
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
  have bad:0≤ -1-((1000051000)*(i-b)+(1000051000)*b+(-1825071552)*v+(254365851)*k+(658185335)*(r-u)+(-912546906)*e+(-175555174)*(w-u)+(42358231)*c+(1395377688)*e+(20425742)*p+(44237942)*T+(-374720038)*g+(10)*z+(34858959)*L+(195677)*xT+(3181585)*yT+34344032*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,an,en,isrc,pn,au,floor,bad,cm,nw,nl,zp,nm,ml,mx,my,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,mx,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,ml,mx,mz]
   ·rcases my with my|my
    ·linarith only[nb,so,hiv,rn,isrc,pn,au,uv,floor,bad,rb,cm,nw,zp,nm,ml,mx,my,mz]
    ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,ml,my,mz]
  ·rcases mg with mg|mg
   ·rcases my with my|my
    ·rcases mz with mz|mz|mz|mz|mz
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mx,mz]
     ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,mx,mz]
     ·linarith only[ut,nb,so,ii,hiv,cz,isrc,pn,uv,bad,nw,zp,nm,ml,mx,mg,mz]
     ·linarith only[ut,nb,so,hiv,isrc,pn,au,uv,floor,bad,cm,nw,zp,nm,mg,my,mz]
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mx,mg,my]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[nb,so,rn,en,isrc,pn,au,uv,floor,bad,rb,cm,nw,zp,mx,mg,my,mz]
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
        ·linarith only[ut,ii,en,hv,pn,fixed,bad,cm,nk,nv2,zp,mg,my,mz]
        ·linarith only[ut,ii,en,cz,hv,pn,fixed,bad,nk,nv2,zp,mg,my,mz]
       ·rcases fixed67 with fixed67|fixed67
        ·rcases my with my|my
         ·linarith only[ii,hv,isrc,au,fixed,fixed67,bad,cm,nw,nv2,zp,mg,my,mz]
         ·linarith only[ii,cz,hv,isrc,au,fixed,fixed67,bad,nw,nv2,zp,mg,my,mz]
        ·rcases my with my|my
         ·linarith only[ii,hv,isrc,pn,au,ur,fixed67,bad,cm,nk,nv2,zp,mg,my,mz]
         ·linarith only[ii,cz,hv,isrc,pn,au,ur,fixed67,bad,nk,nv2,zp,mg,my,mz]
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
  have hpos:(0:ℤ)<64:=by omega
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
  have dbl:g≤64∨3*64≤g∨4*(k-r+w)≤9*64∨4*(k-r+w)=10*64∧0≤L∨11*64≤4*(k-r+w):=by clear * - hb2 hg bucket;omega
  have trp:g≤2*64∨4*64≤g∨4*(k-r+w)≤15*64∨4*(k-r+w)=16*64∧0≤L∧ -64≤xT∨17*64≤4*(k-r+w):=by clear * - hb3 hg bucket;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000051000)*(i-b)+(1000051000)*b+(-1825071552)*v+(254365851)*k+(658185335)*(r-u)+(-912546906)*e+(-175555174)*(w-u)+(42358231)*c+(1395377688)*e+(20425742)*p+(44237942)*T+(-374720038)*g+(10)*z+(34858959)*L+(195677)*xT+(3181585)*yT+34344032*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[fixed67,lit0]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge ((g/64)) (4) with csplit1|csplit1
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[dbl,ma]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[dbl,trp]
         ·linarith only[un,nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,cm,trp,zp,ma]
         ·linarith only[un,nb,so,ii,en,hv,we,pn,au,fixed,lf,xf,bad,cm,dbl,trp,zp,ma]
         ·linarith only[nb,so,ii,an,en,we,w2,pn,au,fixed,lit0,bad,cm,trp,zp,ma]
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·linarith only[nv,en,we,w2,w5,pn,floor,fixed,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit1]
          ·linarith only[en,hv,we,w5,au,floor,fixed,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit1]
        ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,lf,xf,bad,cm,isrc,dbl,zp,ma]
        ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,xf,bad,cm,isrc,dbl,zp,ma]
        ·rcases lt_or_ge ((c/128)) (1) with csplit3|csplit3
         ·linarith only[cm,cdiv,ma,csplit3]
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·rcases lt_or_ge ((g/64)) (3) with csplit2|csplit2
           ·linarith only[ii,nv,en,we,w2,w5,pn,fixed67,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit0,csplit2,csplit3]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit2]
            ·linarith only[un,nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,cm,trp,zp,ma]
            ·linarith only[nb,so,ii,an,hv,we,pn,au,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
            ·linarith only[nb,so,ii,an,en,we,w2,pn,au,fixed,lit0,bad,cm,trp,zp,ma]
            ·linarith only[nv,en,we,w2,w5,pn,floor,fixed,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit1]
          ·rcases lt_or_ge ((g/64)) (3) with csplit2|csplit2
           ·linarith only[ii,en,hv,we,w5,pn,au,fixed67,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit0,csplit2,csplit3]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit2]
            ·linarith only[nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,cm,trp,zp,ma,csplit0]
            ·linarith only[ut,nb,so,ii,en,hv,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit2]
            ·linarith only[ut,nb,so,ii,en,we,w2,pn,au,fixed,bad,cm,trp,zp,ma,csplit0]
            ·linarith only[en,hv,we,w5,au,floor,fixed,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit1]
       ·linarith only[nb,so,ii,an,en,hv,we,w2,pn,au,lit0,lf,xf,bad,gdiv,cm,zp,ma,csplit1]
      ·rcases tv with tv|tv
       ·linarith only[tv,lit0]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases lt_or_ge ((g/64)) (4) with csplit1|csplit1
         ·rcases dbl with dbl|dbl|dbl|dbl|dbl
          ·linarith only[dbl,ma]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[dbl,trp]
           ·linarith only[nb,so,ii,an,en,hv,we,w2,pn,au,fixed67,lf,xf,bad,cm,trp,zp,ma]
           ·linarith only[nb,so,ii,an,en,hv,we,pn,au,fixed67,lf,xf,bad,cm,dbl,trp,zp,ma]
           ·linarith only[ii,en,hv,we,w2,pn,au,tv,fixed67,bad,cm,trp,zp,ma]
           ·linarith only[ii,en,hv,we,w2,w5,pn,fixed67,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit1]
          ·linarith only[nb,so,ii,an,en,hv,we,pn,au,fixed67,lf,xf,bad,cm,dbl,zp,ma]
          ·linarith only[ii,en,hv,we,pn,au,tv,fixed67,xf,bad,cm,dbl,zp,ma]
          ·rcases lt_or_ge ((g/64)) (3) with csplit2|csplit2
           ·rcases lt_or_ge ((c/128)) (1) with csplit3|csplit3
            ·linarith only[cm,cdiv,ma,csplit3]
            ·linarith only[ii,en,hv,we,w2,w5,pn,fixed67,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit0,csplit3]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit2]
            ·linarith only[nb,so,ii,an,en,hv,we,w2,pn,au,fixed67,lf,xf,bad,cm,trp,zp,ma]
            ·linarith only[ii,en,hv,we,pn,au,tv,fixed67,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit2]
            ·linarith only[ii,en,hv,we,w2,pn,au,tv,fixed67,bad,cm,trp,zp,ma]
            ·linarith only[ii,en,hv,we,w2,w5,pn,fixed67,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit1]
         ·linarith only[ii,en,hv,we,w2,pn,au,tv,fixed67,lf,xf,bad,gdiv,cm,zp,ma,csplit1]
        ·linarith only[nv,hv,au,csplit0]
   ·rcases lt_or_ge ((g/64)) (4) with csplit1|csplit1
    ·rcases dbl with dbl|dbl|dbl|dbl|dbl
     ·linarith only[dbl,ma]
     ·rcases trp with trp|trp|trp|trp|trp
      ·linarith only[dbl,trp]
      ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,lf,xf,bad,cm,isrc,trp,zp,ma]
      ·linarith only[un,ut,nb,so,ii,an,we,pn,au,lf,xf,bad,cm,isrc,dbl,trp,zp,ma]
      ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,bad,cm,isrc,trp,zp,ma]
      ·rcases fixed with fixed|fixed
       ·linarith only[ut,ii,en,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
        ·linarith only[ii,en,we,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
     ·linarith only[un,ut,nb,so,ii,an,we,pn,au,lf,xf,bad,cm,isrc,dbl,zp,ma]
     ·linarith only[un,ut,nb,so,ii,an,we,pn,au,xf,bad,cm,isrc,dbl,zp,ma]
     ·rcases lt_or_ge ((c/128)) (1) with csplit3|csplit3
      ·linarith only[cm,cdiv,ma,csplit3]
      ·rcases fixed with fixed|fixed
       ·rcases lt_or_ge ((g/64)) (3) with csplit2|csplit2
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·linarith only[ut,ii,en,we,w2,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit3]
         ·rcases lt_or_ge (i) (1) with csplit7|csplit7
          ·rcases lt_or_ge (e) (1) with csplit8|csplit8
           ·linarith only[ii,lit2,isrc,csplit8]
           ·rcases hv with hv|hv
            ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit8,csplit7,csplit3]
            ·rcases lt_or_ge (v) (1) with csplit14|csplit14
             ·linarith only[ut,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit8,csplit7,csplit14,csplit3]
             ·linarith only[ut,hv,we,w2,au,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit8,csplit7,csplit14,csplit3]
          ·linarith only[hiv,eu,lit2,csplit7]
         ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit2]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit2]
         ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,lf,xf,bad,cm,isrc,trp,zp,ma]
         ·linarith only[un,ut,nb,so,ii,an,we,pn,au,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
         ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,bad,cm,isrc,trp,zp,ma]
         ·linarith only[ut,ii,en,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
       ·rcases fixed67 with fixed67|fixed67
        ·rcases lt_or_ge ((g/64)) (3) with csplit2|csplit2
         ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit2]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit2]
          ·linarith only[nb,so,ii,an,en,we,w2,pn,au,fixed,fixed67,lf,xf,bad,cm,trp,zp,ma]
          ·linarith only[nb,so,an,en,we,pn,au,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
          ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,fixed,bad,cm,trp,zp,ma]
          ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
        ·rcases lt_or_ge ((g/64)) (3) with csplit2|csplit2
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·linarith only[ii,en,we,w2,w5,fixed67,lit0,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit0,csplit3]
          ·linarith only[ii,we,w5,au,uv,fixed67,lit0,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit0,csplit3]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit2]
          ·linarith only[nb,so,ii,an,en,we,w2,pn,au,fixed,fixed67,lf,xf,bad,cm,trp,zp,ma]
          ·rcases hv with hv|hv
           ·linarith only[nb,so,ii,an,en,hv,we,pn,au,fixed,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit2]
           ·rcases tv with tv|tv
            ·linarith only[nb,so,ii,hv,we,w2,au,tv,fixed,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit2]
            ·linarith only[ii,en,hv,we,pn,au,tv,fixed67,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit2]
          ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,fixed,bad,cm,trp,zp,ma]
          ·rcases hv with hv|hv
           ·linarith only[ii,en,hv,we,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit1]
           ·rcases tv with tv|tv
            ·linarith only[nb,so,ii,hv,we,w2,au,tv,fixed,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit2]
            ·rcases lt_or_ge (u) (1) with csplit0|csplit0
             ·linarith only[ii,en,hv,we,w2,tv,fixed67,lit0,lf,xf,bad,cm,trp,zp,ma,csplit0]
             ·linarith only[nv,hv,au,csplit0]
    ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit1]
   ·rcases lt_or_ge ((g/64)) (4) with csplit1|csplit1
    ·rcases dbl with dbl|dbl|dbl|dbl|dbl
     ·linarith only[dbl,ma]
     ·rcases trp with trp|trp|trp|trp|trp
      ·linarith only[dbl,trp]
      ·linarith only[un,ut,nb,so,ii,en,we,w2,pn,au,lf,xf,bad,cm,isrc,trp,zp,ma]
      ·linarith only[un,ut,nb,so,an,we,pn,au,lit0,lf,xf,bad,cm,isrc,dbl,trp,zp,ma]
      ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,bad,cm,isrc,trp,zp,ma]
      ·linarith only[ut,ii,we,w2,w5,uv,floor,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
     ·linarith only[un,ut,nb,so,an,we,pn,au,lit0,lf,xf,bad,cm,isrc,dbl,zp,ma]
     ·linarith only[un,ut,nb,so,ii,an,we,pn,au,xf,bad,cm,isrc,dbl,zp,ma]
     ·rcases lt_or_ge ((g/64)) (3) with csplit2|csplit2
      ·rcases lt_or_ge ((c/128)) (1) with csplit3|csplit3
       ·linarith only[cm,cdiv,ma,csplit3]
       ·rcases hv with hv|hv
        ·rcases fixed with fixed|fixed
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·rcases lt_or_ge (e) (1) with csplit8|csplit8
           ·linarith only[ut,ii,hv,we,w2,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit8,csplit3]
           ·rcases lt_or_ge (i) (1) with csplit7|csplit7
            ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit8,csplit7,csplit3]
            ·linarith only[ut,eu,hv,we,w2,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit7,csplit3]
          ·rcases lt_or_ge (e) (1) with csplit8|csplit8
           ·linarith only[ii,hv,lit2,csplit8]
           ·rcases lt_or_ge (i) (1) with csplit7|csplit7
            ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit8,csplit7,csplit3]
            ·linarith only[eu,hv,lit2,csplit7]
          ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit2]
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit2]
          ·rcases lt_or_ge (u) (1) with csplit0|csplit0
           ·linarith only[ii,en,hv,we,w2,w5,fixed67,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit0,csplit3]
           ·linarith only[en,hv,we,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit0,csplit3]
        ·rcases fixed with fixed|fixed
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·rcases lt_or_ge (e) (1) with csplit8|csplit8
           ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit8,csplit3]
           ·rcases lt_or_ge (i) (1) with csplit7|csplit7
            ·rcases lt_or_ge (v) (1) with csplit14|csplit14
             ·linarith only[ut,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit8,csplit7,csplit14,csplit3]
             ·linarith only[ut,ii,hv,we,w2,au,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit8,csplit14,csplit3]
            ·linarith only[ut,hiv,eu,hv,pn,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit7,csplit3]
          ·rcases lt_or_ge (e) (1) with csplit8|csplit8
           ·linarith only[ii,lit2,isrc,csplit8]
           ·rcases lt_or_ge (i) (1) with csplit7|csplit7
            ·rcases lt_or_ge (v) (1) with csplit14|csplit14
             ·linarith only[ut,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit8,csplit7,csplit14,csplit3]
             ·linarith only[ut,ii,hv,we,w2,au,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit8,csplit14,csplit3]
            ·linarith only[hiv,eu,lit2,csplit7]
          ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit2]
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[ut,nv,en,hv,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit2]
          ·rcases lt_or_ge (u) (1) with csplit0|csplit0
           ·linarith only[ii,en,hv,we,w2,w5,fixed67,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit0,csplit3]
           ·linarith only[nv,hv,au,csplit0]
      ·rcases trp with trp|trp|trp|trp|trp
       ·linarith only[gdiv,trp,csplit2]
       ·linarith only[un,ut,nb,so,ii,en,we,w2,pn,au,lf,xf,bad,cm,isrc,trp,zp,ma]
       ·linarith only[un,ut,nb,so,ii,an,we,pn,au,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
       ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,bad,cm,isrc,trp,zp,ma]
       ·linarith only[ut,ii,we,w2,w5,uv,floor,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
    ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit1]
  ·linarith only[ut,nb,so,nv,an,cz,wh,we,pn,au,bad,gh,isrc,zp,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[ut,nb,so,nv,an,cz,wh,we,pn,au,xf,bad,gh,isrc,zp,ma]
  ·linarith only[un,ut,nb,so,ii,an,cz,we,pn,au,lf,xf,bad,gh,isrc,zp,ma]
  ·linarith only[un,ut,nb,so,ii,an,cz,we,pn,au,bad,gh,isrc,zp,ma]
  ·rcases lt_or_ge (k) (42) with csplit6|csplit6
   ·rcases lt_or_ge (i) (1) with csplit7|csplit7
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit6,csplit7]
    ·rcases lt_or_ge (k) (41) with csplit15|csplit15
     ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit15]
     ·linarith only[un,ut,hiv,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit7,csplit15]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (((r-e)/2)) (23) with csplit9|csplit9
     ·linarith only[ut,ii,an,cz,stepR,hv,we,pn,au,lf,bad,gh,zp,ma,csplit6,csplit9]
     ·rcases lt_or_ge (u) (1) with csplit0|csplit0
      ·linarith only[ut,nb,so,ii,en,stepR,hv,pn,lf,bad,cm,zp,ma,csplit9,csplit0]
      ·rcases lt_or_ge (w) (85) with csplit10|csplit10
       ·linarith only[ut,ii,en,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit0,csplit10]
       ·linarith only[ut,nb,so,nv,en,we,pn,au,lf,bad,cm,isrc,zp,ma,csplit10]
    ·rcases lt_or_ge (k) (44) with csplit16|csplit16
     ·linarith only[hv,we,gh,ma,csplit16]
     ·rcases lt_or_ge (w) (83) with csplit17|csplit17
      ·linarith only[un,ut,ii,hiv,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit17]
      ·linarith only[hv,we,ma,csplit16,csplit17]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (u) (1) with csplit0|csplit0
      ·rcases lt_or_ge (((r-e)/2)) (22) with csplit13|csplit13
       ·rcases lt_or_ge (e) (1) with csplit8|csplit8
        ·linarith only[nv,stepR,we,w2,au,floor,fixed67,xf,bad,cm,isrc,zp,ma,csplit8,csplit13]
        ·linarith only[ii,we,w2,w5,au,floor,fixed67,xf,bad,cm,zp,ma,csplit0,csplit8]
       ·rcases lt_or_ge ((T/4)) (21) with csplit12|csplit12
        ·linarith only[ii,en,stepR,hv,we,w5,tu,fixed67,xf,bad,cm,zp,ma,csplit0,csplit12,csplit13]
        ·linarith only[en,stepR,hv,we,w5,tu,floor,xf,bad,cm,isrc,zp,ma,csplit0,csplit12,csplit13]
      ·linarith only[en,hv,we,w5,au,floor,fixed67,xf,bad,cm,isrc,zp,ma,csplit0]
     ·rcases tv with tv|tv
      ·linarith only[tv,lit0]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·rcases lt_or_ge ((T/4)) (20) with csplit11|csplit11
        ·linarith only[ii,en,hv,we,w2,w5,tu,fixed67,xf,bad,cm,zp,ma,csplit0,csplit11]
        ·rcases lt_or_ge ((T/4)) (21) with csplit12|csplit12
         ·rcases lt_or_ge (((r-e)/2)) (22) with csplit13|csplit13
          ·linarith only[nv,stepR,hv,we,w2,w5,tu,fixed67,xf,bad,cm,zp,ma,csplit0,csplit12,csplit13]
          ·linarith only[ii,en,stepR,hv,we,tu,tv,fixed67,xf,bad,cm,zp,ma,csplit0,csplit12,csplit13]
         ·rcases lt_or_ge (((r-e)/2)) (22) with csplit13|csplit13
          ·linarith only[nv,stepR,hv,we,w2,w5,floor,fixed67,xf,bad,cm,zp,ma,csplit0,csplit13]
          ·linarith only[ii,en,stepR,hv,we,floor,fixed67,xf,bad,cm,isrc,zp,ma,csplit0,csplit13]
       ·linarith only[nv,hv,au,csplit0]
   ·rcases fixed with fixed|fixed
    ·rcases lt_or_ge (w) (85) with csplit10|csplit10
     ·linarith only[un,ut,ii,cz,we,w2,au,lit0,xf,bad,gh,isrc,zp,ma,csplit10]
     ·rcases lt_or_ge (w) (86) with csplit18|csplit18
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (p) (195) with csplit19|csplit19
        ·rcases lt_or_ge (i) (1) with csplit7|csplit7
         ·linarith only[an,lit0,ma,csplit18,csplit19,csplit7]
         ·linarith only[un,ut,cz,hv,we,au,lit0,xf,bad,gh,isrc,zp,ma,csplit18,csplit7]
        ·rcases lt_or_ge (k) (55) with csplit20|csplit20
         ·rcases lt_or_ge (((r-e)/2)) (22) with csplit13|csplit13
          ·linarith only[un,ut,ii,cz,stepR,hv,we,au,xf,bad,gh,zp,ma,csplit18,csplit19,csplit13]
          ·linarith only[en,stepR,ma,csplit18,csplit20,csplit13]
         ·linarith only[ut,ii,an,en,hv,we,au,lit0,xf,bad,cm,zp,ma,csplit20]
       ·rcases lt_or_ge (v) (1) with csplit14|csplit14
        ·linarith only[ut,ii,cz,hv,we,fixed,lit0,xf,bad,gh,isrc,zp,ma,csplit18,csplit14]
        ·linarith only[hiv,hv,we,w2,ma,csplit14,csplit10]
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (p) (159) with csplit22|csplit22
        ·linarith only[ut,nv,hiv,eu,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit22]
        ·rcases hv with hv|hv
         ·rcases lt_or_ge (e) (1) with csplit8|csplit8
          ·rcases lit10 with lit10|lit10|lit10|lit10
           ·linarith only[fixed,lit10]
           ·linarith only[we,lit10,lit2,ma,csplit18,csplit8]
           ·linarith only[ut,ii,hv,we,fixed,lit10,lit2,xf,bad,cm,zp,ma,csplit18,csplit8]
           ·linarith only[ut,ii,hv,we,fixed,lit10,lit2,xf,bad,cm,zp,ma,csplit18,csplit8]
          ·rcases lt_or_ge (i) (1) with csplit7|csplit7
           ·rcases lt_or_ge (k) (54) with csplit21|csplit21
            ·linarith only[w5,ma,csplit18,csplit8,csplit7,csplit21]
            ·linarith only[ut,ii,hv,we,fixed,lit0,xf,bad,cm,zp,ma,csplit18,csplit8,csplit21]
           ·linarith only[ut,eu,hv,we,fixed,lit2,xf,bad,cm,zp,ma,csplit18,csplit7,csplit22]
         ·rcases lt_or_ge (v) (1) with csplit14|csplit14
          ·rcases lt_or_ge (i) (1) with csplit7|csplit7
           ·linarith only[hv,we,w5,lit2,ma,csplit18,csplit7]
           ·linarith only[ut,hv,we,fixed,lit2,xf,bad,cm,isrc,zp,ma,csplit14,csplit7,csplit22]
          ·linarith only[hiv,hv,we,w2,ma,csplit18,csplit14]
       ·rcases lt_or_ge (i) (1) with csplit7|csplit7
        ·rcases lt_or_ge (e) (1) with csplit8|csplit8
         ·linarith only[ii,lit2,isrc,csplit8]
         ·rcases hv with hv|hv
          ·rcases lt_or_ge (k) (54) with csplit21|csplit21
           ·linarith only[w5,ma,csplit8,csplit7,csplit18,csplit21]
           ·linarith only[ut,ii,hv,we,fixed,lit0,xf,bad,cm,zp,ma,csplit8,csplit18,csplit21]
          ·rcases lt_or_ge (v) (1) with csplit14|csplit14
           ·rcases lt_or_ge (k) (54) with csplit21|csplit21
            ·linarith only[hv,we,w5,ma,csplit8,csplit7,csplit21]
            ·linarith only[ut,ii,hv,we,fixed,lit0,xf,bad,cm,zp,ma,csplit8,csplit14,csplit21]
           ·linarith only[hv,we,w2,ma,csplit7,csplit14,csplit10]
        ·linarith only[hiv,eu,lit2,csplit7]
       ·linarith only[ut,nv,en,w2,w5,au,fixed,lit2,xf,bad,cm,isrc,zp,ma]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,an,en,w2,w5,au,fixed,fixed67,xf,bad,cm,isrc,zp,ma]
     ·linarith only[ii,en,w2,w5,au,uv,fixed67,lit0,xf,bad,cm,isrc,zp,ma]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (w) (86) with csplit18|csplit18
      ·linarith only[un,ut,ii,en,cz,hv,we,au,lit0,xf,bad,gh,zp,ma,csplit18]
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lit10 with lit10|lit10|lit10|lit10
        ·linarith only[fixed,lit10]
        ·rcases lt_or_ge (e) (1) with csplit8|csplit8
         ·linarith only[we,lit10,lit2,ma,csplit8,csplit18]
         ·rcases lt_or_ge (i) (1) with csplit7|csplit7
          ·rcases lt_or_ge (k) (54) with csplit21|csplit21
           ·linarith only[nv,w2,w5,ma,csplit8,csplit7,csplit21]
           ·linarith only[ut,ii,hv,we,au,fixed,lit0,xf,bad,cm,zp,ma,csplit8,csplit21]
          ·rcases lt_or_ge (p) (159) with csplit22|csplit22
           ·linarith only[hiv,eu,hv,we,lit0,lit10,lit2,ma,csplit22]
           ·linarith only[ut,eu,hv,we,fixed,lit2,xf,bad,cm,zp,ma,csplit7,csplit18,csplit22]
        ·rcases lt_or_ge (i) (1) with csplit7|csplit7
         ·rcases lt_or_ge (e) (1) with csplit8|csplit8
          ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit8,csplit18]
          ·rcases lt_or_ge (k) (54) with csplit21|csplit21
           ·linarith only[nv,w2,w5,ma,csplit7,csplit8,csplit21]
           ·linarith only[ut,ii,an,hv,we,au,lit10,xf,bad,cm,zp,ma,csplit8,csplit21]
         ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,cm,zp,ma,csplit7,csplit18]
        ·rcases lt_or_ge (e) (1) with csplit8|csplit8
         ·linarith only[ut,ii,hv,we,fixed,lit10,lit2,xf,bad,cm,zp,ma,csplit8,csplit18]
         ·rcases lt_or_ge (i) (1) with csplit7|csplit7
          ·rcases lt_or_ge (k) (54) with csplit21|csplit21
           ·linarith only[w5,ma,csplit8,csplit7,csplit18,csplit21]
           ·linarith only[ut,ii,hv,we,fixed,lit10,xf,bad,cm,zp,ma,csplit8,csplit18,csplit21]
          ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,cm,zp,ma,csplit7,csplit18]
       ·rcases lt_or_ge (e) (1) with csplit8|csplit8
        ·linarith only[ii,hv,lit2,csplit8]
        ·rcases lt_or_ge (i) (1) with csplit7|csplit7
         ·rcases lt_or_ge (k) (54) with csplit21|csplit21
          ·linarith only[nv,w2,w5,ma,csplit8,csplit7,csplit21]
          ·linarith only[ut,ii,hv,we,au,fixed,lit0,xf,bad,cm,zp,ma,csplit8,csplit21]
         ·linarith only[eu,hv,lit2,csplit7]
       ·linarith only[ut,nv,en,w2,w5,au,fixed,lit2,xf,bad,cm,isrc,zp,ma]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[nv,an,en,w2,w5,au,fixed,fixed67,xf,bad,cm,isrc,zp,ma]
      ·linarith only[ii,en,hv,we,w2,w5,au,fixed67,lit0,xf,bad,cm,zp,ma]
    ·rcases fixed with fixed|fixed
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (e) (1) with csplit8|csplit8
       ·rcases lt_or_ge (w) (86) with csplit18|csplit18
        ·linarith only[ut,ii,cz,hv,we,fixed,lit0,xf,bad,gh,isrc,zp,ma,csplit8,csplit18]
        ·linarith only[hv,we,lit2,ma,csplit8,csplit18]
       ·rcases lt_or_ge (i) (1) with csplit7|csplit7
        ·rcases lt_or_ge (v) (1) with csplit14|csplit14
         ·rcases lt_or_ge (k) (54) with csplit21|csplit21
          ·linarith only[hv,we,w5,ma,csplit8,csplit7,csplit21]
          ·linarith only[ut,ii,hv,we,fixed,lit0,xf,bad,cm,zp,ma,csplit8,csplit14,csplit21]
         ·linarith only[ut,ii,hv,we,w2,fixed,lit0,xf,bad,cm,zp,ma,csplit8,csplit14]
        ·rcases lt_or_ge (p) (159) with csplit22|csplit22
         ·linarith only[hiv,eu,hv,we,lit0,lit2,ma,csplit7,csplit22]
         ·linarith only[ut,hiv,hv,we,fixed,lit2,xf,bad,cm,isrc,zp,ma,csplit7,csplit22]
      ·rcases lt_or_ge (e) (1) with csplit8|csplit8
       ·linarith only[ii,lit2,isrc,csplit8]
       ·rcases lt_or_ge (i) (1) with csplit7|csplit7
        ·rcases lt_or_ge (v) (1) with csplit14|csplit14
         ·rcases lt_or_ge (k) (54) with csplit21|csplit21
          ·linarith only[hv,we,w5,ma,csplit8,csplit7,csplit21]
          ·linarith only[ut,ii,hv,we,fixed,lit0,xf,bad,cm,zp,ma,csplit8,csplit14,csplit21]
         ·linarith only[ut,ii,hv,we,w2,fixed,lit0,xf,bad,cm,zp,ma,csplit8,csplit14]
        ·linarith only[hiv,eu,lit2,csplit7]
      ·linarith only[ut,nv,en,w2,w5,au,fixed,lit2,xf,bad,cm,isrc,zp,ma]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[nv,an,en,w2,w5,au,fixed,fixed67,xf,bad,cm,isrc,zp,ma]
      ·linarith only[ii,en,hv,we,w2,w5,au,fixed67,lit0,xf,bad,cm,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[ii,en,we,w2,w5,au,uv,floor,fixed67,lf,xf,bad,cm,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases lit2 with lit2|lit2|lit2|lit2
     ·linarith only[fixed,lit2]
     ·linarith only[ut,ii,en,we,w2,fixed,lit0,lit2,lf,xf,bad,cm,isrc,zp,ma]
     ·linarith only[ut,ii,we,w2,w5,fixed,lit0,lit2,lf,xf,bad,cm,isrc,zp,ma]
     ·linarith only[ut,nv,en,we,w2,w5,au,lit2,lf,xf,bad,cm,isrc,zp,ma]
    ·linarith only[ii,en,w2,w5,au,uv,fixed,lit0,lf,xf,bad,cm,isrc,zp,ma]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·linarith only[ut,ii,hv,we,w2,w5,fixed,lit0,lit2,lf,xf,bad,cm,zp,ma]
      ·linarith only[ut,ii,hv,we,w2,w5,fixed,lit0,lit2,lf,xf,bad,cm,zp,ma]
      ·linarith only[ut,nv,en,we,w2,w5,au,lit2,lf,xf,bad,cm,isrc,zp,ma]
     ·linarith only[ii,hv,we,w2,w5,au,fixed,lit0,lf,xf,bad,cm,isrc,zp,ma]
    ·rcases fixed with fixed|fixed
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·linarith only[ut,ii,hv,we,w2,w5,fixed,lit0,lit2,lf,xf,bad,cm,zp,ma]
      ·linarith only[ut,ii,hv,we,w2,w5,fixed,lit0,lit2,lf,xf,bad,cm,zp,ma]
      ·linarith only[ut,nv,en,hv,w2,w5,au,lit2,lf,xf,bad,cm,isrc,zp,ma]
     ·linarith only[en,hv,we,w2,w5,au,fixed,lit0,lf,xf,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·linarith only[en,we,w2,w5,au,uv,floor,fixed,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,en,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[un,ut,ii,we,w2,w5,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]

set_option maxHeartbeats 85000000 in
theorem quoteT641dtopx72 : TriEligible72 .d .psi 64 ⟨1000051000,1000051000,-1262186250,280951193,631983091,-912930004,-155398850,0,23680062,200120,20436756,43631147,-377963888,10,34972884,9932573,2758050⟩ 30575579 0:=by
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
  have hpos:(0:ℤ)<64:=by omega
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
  have stepD:k-r+w=16*((k-r+w)/16):=by clear * - div;omega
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
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000051000)*(i-b)+(1000051000)*b+(-1262186250)*v+(280951193)*k+(631983091)*(r-u)+(-912930004)*e+(-155398850)*(w-u)+(23680062)*c+(20436756)*p+(43631147)*T+(10)*z+(34972884)*L+(9932573)*xT+(2758050)*yT+30575579*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,nb,so,ii,hs,cz,gap,pn,bad,zp,ezr,erz,zeroC]
   ·linarith only[un,ut,ii,nv,cz,gap,pn,bad,zp,ezr,erz,zeroC]
  ·rcases fZ with fZ|fZ
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fZ,zpay]
    ·linarith only[ut,nv,en,cz,hz,tight,pn,lf,xf,bad,fZ,zpay,zp,ez,zeroC]
    ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
     ·linarith only[fZ,zero67plus]
     ·linarith only[un,ut,ii,en,lim,cz,lf,xf,bad,zpay,zero67plus,zp,ez,ezr,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fZ,zero67]
      ·linarith only[un,ut,ii,en,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fZ,za]
       ·linarith only[un,ut,hiv,en,lim,cz,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,hiv,en,cz,hz,lf,xf,bad,fZ,za,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,en,lim,cz,lf,xf,bad,fZ,zero67plus,zp,ezr,erz,zeroC]
     ·linarith only[ut,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fZ,zero67]
      ·linarith only[un,ut,ii,en,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,hiv,en,cz,hz,lf,xf,bad,fZ,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fZ,za]
       ·linarith only[un,ut,hiv,en,lim,cz,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,hiv,en,cz,hz,lf,xf,bad,fZ,za,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
     ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,fZ]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
     ·linarith only[nv,rn,en,cz,tight,ur,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fixed,zpay]
    ·linarith only[ut,nv,en,cz,tight,pn,fixed,lf,xf,bad,zpay,zp,ez,erz,zeroC]
    ·rcases za with za|za|za
     ·linarith only[fixed,za]
     ·linarith only[un,ut,ii,en,lim,cz,lf,xf,bad,zpay,za,zp,ez,ezr,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,ii,en,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,hiv,rn,lim,cz,lf,xf,bad,zero67,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
    ·linarith only[nv,rn,cz,hz,tight,ur,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·linarith only[nv,rn,en,cz,tight,floor,lf,xf,bad,rb,zp,ez,ezr,erz,zeroC]
  ·linarith only[ut,ii,cz,pn,uk,uv,lf,xf,bad,zp,ez,kz,kwz,zeroC]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (((r-e)/2)) (16) with csplit0|csplit0
    ·linarith only[nv,stepR,ez,kwz,zeroC,csplit0]
    ·rcases fZ with fZ|fZ
     ·rcases lt_or_ge (e) (1) with csplit1|csplit1
      ·linarith only[ut,ii,cz,hv,pn,lf,xf,bad,fZ,zp,kz,kwz,zeroC,csplit1]
      ·rcases lt_or_ge (w) (1) with csplit2|csplit2
       ·rcases lt_or_ge (((k-r+w)/16)) (-2) with csplit3|csplit3
        ·linarith only[ut,nb,so,ii,cz,stepD,pn,uk,lf,xf,bad,fZ,zp,ez,kwz,zeroC,csplit3]
        ·linarith only[ut,ii,cz,stepR,stepD,hv,pn,lf,xf,bad,fZ,zp,zeroC,csplit0,csplit1,csplit2,csplit3]
       ·linarith only[ut,nb,so,ii,nv,cz,pn,lf,xf,bad,fZ,zp,ez,zeroC,csplit2]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[fixed67,fZ]
      ·rcases lt_or_ge (u) (1) with csplit4|csplit4
       ·rcases lt_or_ge ((T/4)) (1) with csplit5|csplit5
        ·linarith only[tu,fZ,csplit4,csplit5]
        ·rcases lt_or_ge (((k-r+w)/16)) (-2) with csplit3|csplit3
         ·linarith only[ii,cz,stepD,pn,uk,tu,lf,xf,bad,zp,ez,kz,kwz,zeroC,csplit4,csplit5,csplit3]
         ·rcases lt_or_ge (w) (1) with csplit2|csplit2
          ·linarith only[nb,so,ii,cz,stepR,stepD,hv,pn,tu,lf,xf,bad,zp,zeroC,csplit0,csplit4,csplit5,csplit3,csplit2]
          ·linarith only[nb,so,ii,nv,cz,pn,tu,lf,xf,bad,zp,ez,zeroC,csplit4,csplit5,csplit2]
       ·rcases lt_or_ge ((T/4)) (3) with csplit6|csplit6
        ·linarith only[ii,cz,stepR,hv,au,uk,tu,fixed67,lf,xf,bad,zp,ez,zeroC,csplit0,csplit4,csplit6]
        ·linarith only[ii,cz,stepR,hv,pn,au,uk,tu,fixed67,lf,xf,bad,zp,ez,zeroC,csplit0,csplit4,csplit6]
   ·rcases fZ with fZ|fZ
    ·rcases neg with neg|neg
     ·linarith only[ut,nb,so,ii,cz,hv,neg,pn,au,lf,xf,bad,zp,ez,zeroC]
     ·rcases vc with vc|vc
      ·rcases lt_or_ge (w) (-1) with csplit7|csplit7
       ·rcases lt_or_ge (((r-e)/2)) (16) with csplit0|csplit0
        ·linarith only[ii,nv,stepR,neg,ez,zeroC,csplit0]
        ·linarith only[ut,ii,cz,stepR,neg,vc,pn,lf,xf,bad,fZ,zp,ez,zeroC,csplit7,csplit0]
       ·rcases lt_or_ge (k) (2) with csplit8|csplit8
        ·linarith only[hv,csplit7,csplit8]
        ·linarith only[ut,ii,cz,vc,pn,lf,xf,bad,fZ,zp,ez,zeroC,csplit7,csplit8]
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
  have hpos:(0:ℤ)<64:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fyU:-6*64≤yW∨ -6*64+4*(k-r+w)≤yW:=by clear * - wu;omega
  have f0x:2*64≤g∨4*(k-r+w)≤64-1∨64+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000051000)*(i-b)+(1000051000)*b+(-1262186250)*v+(280951193)*k+(631983091)*(r-u)+(-912930004)*e+(-155398850)*(w-u)+(23680062)*c+(200120)*e+(20436756)*p+(43631147)*T+(-377963888)*g+(10)*z+(34972884)*L+(9932573)*xT+(2758050)*yT+30575579*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,eu,cz,we,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,ii,hiv,eu,cz,we,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[un,ut,nb,so,ii,hiv,eu,cz,au,uk,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,eu,cz,we,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,ii,hiv,eu,cz,we,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
  ·rcases fy with fy|fy|fy|fy|fy
   ·rcases fyU with fyU|fyU
    ·linarith only[un,ut,nb,so,ii,an,eu,cz,pn,au,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[un,ut,nb,so,ii,an,eu,cz,pn,au,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·rcases fx with fx|fx|fx
    ·rcases fyU with fyU|fyU
     ·rcases f0x with f0x|f0x|f0x|f0x
      ·linarith only[ut,nb,so,ii,an,eu,pn,au,floor,lf,xf,bad,cm,ff,fx,zp,f0x,fy,fyU]
      ·linarith only[un,ut,nb,so,ii,an,eu,cz,pn,au,lf,xf,bad,gh,ff,zp,f0x,fy,fyU]
      ·linarith only[fx,f0x]
      ·linarith only[un,ut,nb,so,ii,an,eu,cz,pn,au,lf,bad,gh,ff,fx,zp,f0x,fy,fyU]
     ·rcases f0x with f0x|f0x|f0x|f0x
      ·linarith only[ut,nb,so,ii,an,eu,pn,au,floor,lf,xf,bad,cm,ff,fx,zp,f0x,fy,fyU]
      ·linarith only[un,ut,nb,so,ii,an,eu,cz,pn,au,lf,xf,bad,gh,ff,zp,f0x,fy,fyU]
      ·linarith only[fx,f0x]
      ·linarith only[un,ut,nb,so,ii,an,eu,cz,pn,au,lf,bad,gh,ff,fx,zp,f0x,fy,fyU]
    ·linarith only[fx,fy]
    ·linarith only[fx,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[fx,fy]
    ·rcases fyU with fyU|fyU
     ·rcases lt_or_ge (((r-e)/2)) (32) with csplit0|csplit0
      ·linarith only[an,eu,stepR,we,gh,ff,csplit0]
      ·rcases hv with hv|hv
       ·linarith only[ut,nb,so,ii,an,eu,stepR,hv,pn,au,xf,bad,cm,ff,fx,zp,fy,fyU,csplit0]
       ·rcases lt_or_ge (w) (64) with csplit1|csplit1
        ·linarith only[un,ut,ii,hiv,eu,cz,pn,au,xf,bad,gh,ff,fx,zp,fy,fyU,csplit1]
        ·linarith only[ut,nb,so,ii,eu,hv,pn,au,xf,bad,cm,ff,fx,zp,fy,fyU,csplit1]
     ·linarith only[un,ut,nb,so,ii,an,eu,cz,pn,au,xf,bad,gh,ff,fx,zp,fy,fyU]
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
  have hpos:(0:ℤ)<64:=by omega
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
  have bad:0≤ -1-((1000051000)*(i-b)+(1000051000)*b+(-1262186250)*v+(280951193)*k+(631983091)*(r-u)+(-912930004)*e+(-155398850)*(w-u)+(23680062)*c+(200120)*e+(20436756)*p+(43631147)*T+(-377963888)*g+(10)*z+(34972884)*L+(9932573)*xT+(2758050)*yT+30575579*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,ii,an,eu,pn,au,floor,bad,cm,nw,nl,zp,nm,ml,mx,my,mz]
   ·linarith only[ut,nb,so,ii,an,eu,cz,pn,au,floor,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,ii,an,eu,cz,pn,au,floor,bad,gh,nw,zp,nm,mx,mz]
   ·linarith only[ut,nb,so,ii,an,eu,cz,pn,au,floor,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[nb,so,hiv,rn,an,eu,cz,pn,au,ue,bad,rb,cm,nw,zp,nm,ml,mx,mz]
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[un,ut,nb,so,ii,hiv,eu,pn,ue,bad,cm,nw,zp,nm,ml,mx,my,mz]
   ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nw,zp,nm,mx,mz]
   ·linarith only[ut,nb,so,ii,hiv,eu,cz,pn,uv,bad,gh,nw,zp,nm,ml,mx,mz]
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[ut,nb,so,hiv,eu,pn,au,uv,floor,bad,cm,nw,zp,nm,mg,my,mz]
     ·linarith only[ut,nb,so,hiv,eu,pn,au,uv,floor,bad,cm,nw,zp,nm,ml,mg,my,mz]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (e) (1) with csplit0|csplit0
      ·rcases my with my|my
       ·linarith only[ut,nb,so,ii,rn,hv,pn,ue,bad,cm,nw,zp,mg,my,mz,csplit0]
       ·linarith only[ut,nb,so,ii,rn,cz,hv,pn,ue,bad,nw,zp,mg,my,mz,csplit0]
      ·rcases lt_or_ge (w) (1) with csplit1|csplit1
       ·rcases my with my|my
        ·linarith only[un,ut,ii,hv,pn,ue,bad,cm,nk,zp,mg,my,mz,csplit0,csplit1]
        ·linarith only[un,ut,ii,cz,hv,pn,ue,bad,nk,zp,mg,my,mz,csplit0,csplit1]
       ·rcases lt_or_ge (k) (0) with csplit2|csplit2
        ·rcases lt_or_ge ((T/4)) (2) with csplit3|csplit3
         ·rcases lt_or_ge (((r-e)/2)) (0) with csplit4|csplit4
          ·linarith only[rn,eu,stepR,csplit4]
          ·linarith only[nb,so,nv,hiv,stepR,isrc,nk,csplit2,csplit4]
         ·rcases my with my|my
          ·linarith only[un,nb,so,hiv,eu,hv,pn,ue,tu,bad,cm,zp,mg,my,mz,csplit2,csplit3]
          ·linarith only[un,nb,so,hiv,eu,cz,hv,pn,ue,tu,bad,zp,mg,my,mz,csplit2,csplit3]
        ·rcases lt_or_ge (i) (1) with csplit5|csplit5
         ·rcases fixed with fixed|fixed
          ·rcases my with my|my
           ·linarith only[ut,nb,so,nv,eu,pn,fixed,bad,cm,nw,zp,mg,my,mz,csplit1,csplit5]
           ·linarith only[ut,nb,so,nv,eu,cz,pn,fixed,bad,nw,zp,mg,my,mz,csplit1,csplit5]
          ·rcases lt_or_ge (u) (1) with csplit6|csplit6
           ·rcases my with my|my
            ·linarith only[nb,so,nv,eu,pn,au,fixed,bad,cm,nw,zp,mg,my,mz,csplit1,csplit5,csplit6]
            ·linarith only[nb,so,nv,eu,cz,pn,au,fixed,bad,nw,zp,mg,my,mz,csplit1,csplit5,csplit6]
           ·rcases fixed67 with fixed67|fixed67
            ·linarith only[ut,fixed67,csplit6]
            ·rcases my with my|my
             ·linarith only[ii,eu,hv,pn,au,uk,ue,fixed67,bad,cm,nk,zp,mg,my,mz,csplit6]
             ·linarith only[ii,eu,cz,hv,pn,au,uk,ue,fixed67,bad,nk,zp,mg,my,mz,csplit6]
         ·rcases fixed67 with fixed67|fixed67
          ·rcases my with my|my
           ·linarith only[ut,eu,hv,pn,fixed67,bad,cm,nk,zp,mg,my,mz,csplit1,csplit2,csplit5]
           ·linarith only[ut,eu,cz,hv,pn,fixed67,bad,nk,zp,mg,my,mz,csplit1,csplit2,csplit5]
          ·rcases my with my|my
           ·linarith only[eu,hv,pn,au,ue,fixed67,bad,cm,nk,zp,mg,my,mz,csplit1,csplit2,csplit5]
           ·linarith only[eu,cz,hv,pn,au,ue,fixed67,bad,nk,zp,mg,my,mz,csplit1,csplit2,csplit5]
     ·rcases lt_or_ge (w) (1) with csplit1|csplit1
      ·rcases lt_or_ge (v) (1) with csplit7|csplit7
       ·rcases my with my|my
        ·linarith only[un,ut,ii,eu,hv,pn,ue,bad,cm,nk,zp,mg,my,mz,csplit7]
        ·linarith only[un,ut,ii,eu,cz,hv,pn,ue,bad,nk,zp,mg,my,mz,csplit7]
       ·rcases nv2 with nv2|nv2
        ·linarith only[nv2,csplit7]
        ·rcases lt_or_ge (k) (3) with csplit8|csplit8
         ·rcases lt_or_ge (((r-e)/2)) (1) with csplit9|csplit9
          ·linarith only[eu,stepR,nv2,csplit9]
          ·linarith only[ii,stepR,isrc,nk,csplit1,csplit7,csplit8,csplit9]
         ·rcases my with my|my
          ·linarith only[ut,ii,hiv,eu,pn,uv,bad,cm,nk,nv2,zp,mg,my,mz,csplit8]
          ·linarith only[ut,ii,hiv,eu,cz,pn,uv,bad,nk,nv2,zp,mg,my,mz,csplit8]
      ·rcases my with my|my
       ·linarith only[ut,ii,eu,hv,pn,au,bad,cm,nk,nw,zp,mg,my,mz,csplit1]
       ·linarith only[ut,ii,eu,cz,hv,pn,au,bad,nk,nw,zp,mg,my,mz,csplit1]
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
  have hpos:(0:ℤ)<64:=by omega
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
  have dbl:g≤64∨3*64≤g∨4*(k-r+w)≤9*64∨4*(k-r+w)=10*64∧0≤L∨11*64≤4*(k-r+w):=by clear * - hb2 hg bucket;omega
  have trp:g≤2*64∨4*64≤g∨4*(k-r+w)≤15*64∨4*(k-r+w)=16*64∧0≤L∧ -64≤xT∨17*64≤4*(k-r+w):=by clear * - hb3 hg bucket;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000051000)*(i-b)+(1000051000)*b+(-1262186250)*v+(280951193)*k+(631983091)*(r-u)+(-912930004)*e+(-155398850)*(w-u)+(23680062)*c+(200120)*e+(20436756)*p+(43631147)*T+(-377963888)*g+(10)*z+(34972884)*L+(9932573)*xT+(2758050)*yT+30575579*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[fixed67,lit0]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge ((g/64)) (4) with csplit0|csplit0
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[dbl,ma]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[dbl,trp]
         ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,lf,xf,bad,cm,trp,zp,ma]
         ·linarith only[nb,so,ii,an,eu,we,pn,au,fixed,lit0,lf,xf,bad,cm,dbl,trp,zp,ma]
         ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,bad,cm,trp,zp,ma]
         ·linarith only[ii,eu,hv,we,w2,w5,pn,au,fixed,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
        ·linarith only[nb,so,ii,an,eu,we,pn,au,fixed,lit0,lf,xf,bad,cm,dbl,zp,ma]
        ·linarith only[nb,so,ii,an,eu,we,pn,au,fixed,lit0,xf,bad,cm,dbl,zp,ma]
        ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
         ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
          ·linarith only[cm,cdiv,ma,csplit2]
          ·linarith only[nv,eu,we,w2,w5,pn,au,floor,fixed67,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit1]
          ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,lf,xf,bad,cm,trp,zp,ma]
          ·linarith only[nb,so,ii,an,eu,hv,we,pn,au,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit1]
          ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,bad,cm,trp,zp,ma]
          ·linarith only[ii,eu,hv,we,w2,w5,pn,au,fixed,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
       ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,lit0,lf,xf,bad,gdiv,cm,zp,ma,csplit0]
      ·rcases tv with tv|tv
       ·linarith only[tv,lit0]
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[dbl,ma]
        ·linarith only[ii,eu,hv,we,w5,pn,au,tv,fixed67,lf,xf,bad,cm,dbl,zp,ma]
        ·linarith only[nb,so,ii,an,eu,hv,we,pn,au,fixed67,lf,xf,bad,cm,dbl,zp,ma]
        ·linarith only[ii,eu,hv,we,pn,au,tv,fixed67,xf,bad,cm,dbl,zp,ma]
        ·rcases lt_or_ge (u) (1) with csplit6|csplit6
         ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
          ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
           ·linarith only[cm,cdiv,ma,csplit2]
           ·linarith only[ii,eu,hv,we,w5,pn,tv,fixed67,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit6,csplit1,csplit2]
          ·linarith only[ii,eu,hv,we,w5,pn,tv,fixed67,lf,xf,bad,gdiv,cm,zp,ma,csplit6,csplit1]
         ·linarith only[nv,hv,au,csplit6]
   ·rcases lt_or_ge ((g/64)) (4) with csplit0|csplit0
    ·rcases dbl with dbl|dbl|dbl|dbl|dbl
     ·linarith only[dbl,ma]
     ·rcases trp with trp|trp|trp|trp|trp
      ·linarith only[dbl,trp]
      ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,cm,trp,zp,ma]
      ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,lf,xf,bad,cm,dbl,trp,zp,ma]
      ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
      ·linarith only[ut,eu,we,w2,w5,pn,au,uv,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
     ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,lf,xf,bad,cm,dbl,zp,ma]
     ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,xf,bad,cm,dbl,zp,ma]
     ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
      ·rcases fixed with fixed|fixed
       ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
        ·linarith only[cm,cdiv,ma,csplit2]
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases lt_or_ge (i) (1) with csplit3|csplit3
          ·linarith only[ut,eu,we,w2,w5,au,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit3,csplit2]
          ·linarith only[ut,nv,eu,we,w2,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit3,csplit2]
         ·rcases lt_or_ge (i) (1) with csplit3|csplit3
          ·linarith only[ut,eu,we,w2,w5,au,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit3,csplit2]
          ·linarith only[hiv,eu,lit2,csplit3]
         ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,dbl,zp,ma,csplit1]
        ·rcases hv with hv|hv
         ·linarith only[ii,eu,hv,we,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,dbl,zp,ma,csplit1]
         ·rcases tv with tv|tv
          ·linarith only[ut,eu,hv,we,w2,w5,tv,fixed,fixed67,lf,xf,bad,gdiv,cm,dbl,zp,ma,csplit1]
          ·linarith only[eu,hv,we,w2,w5,au,tv,fixed67,lit0,lf,xf,bad,gdiv,cm,dbl,zp,ma,csplit1]
      ·rcases trp with trp|trp|trp|trp|trp
       ·linarith only[gdiv,trp,csplit1]
       ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,cm,trp,zp,ma]
       ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit1]
       ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
       ·linarith only[ut,eu,we,w2,w5,pn,au,uv,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
    ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,gdiv,cm,zp,ma,csplit0]
   ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
    ·linarith only[cm,cdiv,ma,csplit2]
    ·rcases lt_or_ge ((g/64)) (4) with csplit0|csplit0
     ·rcases hv with hv|hv
      ·rcases fixed with fixed|fixed
       ·rcases trp with trp|trp|trp|trp|trp
        ·rcases dbl with dbl|dbl|dbl|dbl|dbl
         ·linarith only[dbl,ma]
         ·linarith only[dbl,trp]
         ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,lf,xf,bad,cm,dbl,zp,ma]
         ·linarith only[ut,nb,so,ii,an,eu,hv,we,pn,au,xf,bad,cm,dbl,zp,ma]
         ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases lt_or_ge (i) (1) with csplit3|csplit3
            ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit3,csplit2]
            ·linarith only[ut,nv,eu,we,w2,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit3,csplit2]
           ·rcases lt_or_ge (i) (1) with csplit3|csplit3
            ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit3,csplit2]
            ·linarith only[eu,hv,lit2,csplit3]
           ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
          ·linarith only[gdiv,trp,csplit1]
        ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,cm,trp,zp,ma]
        ·rcases dbl with dbl|dbl|dbl|dbl|dbl
         ·linarith only[dbl,ma]
         ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,lf,xf,bad,cm,dbl,trp,zp,ma]
         ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,lf,xf,bad,cm,dbl,zp,ma]
         ·linarith only[ut,nb,so,ii,an,eu,hv,we,pn,au,xf,bad,cm,dbl,zp,ma]
         ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases lt_or_ge (i) (1) with csplit3|csplit3
            ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit3,csplit2]
            ·linarith only[ut,nv,eu,we,w2,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit3,csplit2]
           ·rcases lt_or_ge (i) (1) with csplit3|csplit3
            ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit3,csplit2]
            ·linarith only[eu,hv,lit2,csplit3]
           ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
          ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit1]
        ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·linarith only[fixed,lit10]
         ·linarith only[ut,eu,we,w2,w5,pn,fixed,lit0,lit10,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
         ·linarith only[ut,nv,eu,we,w2,w5,pn,fixed,lit10,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
         ·linarith only[ut,eu,hv,we,w2,w5,pn,fixed,lit10,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[dbl,ma]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[dbl,trp]
         ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,lf,xf,bad,cm,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,an,eu,we,pn,au,fixed,lf,xf,bad,cm,dbl,trp,zp,ma]
         ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,bad,cm,trp,zp,ma]
         ·rcases lt_or_ge (i) (1) with csplit3|csplit3
          ·linarith only[eu,hv,we,w2,w5,au,fixed,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit3,csplit0]
          ·linarith only[eu,hv,we,w2,w5,pn,au,fixed,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit3,csplit0]
        ·linarith only[ut,nb,so,ii,an,eu,we,pn,au,fixed,lf,xf,bad,cm,dbl,zp,ma]
        ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,fixed,xf,bad,cm,dbl,zp,ma]
        ·rcases lt_or_ge (i) (1) with csplit3|csplit3
         ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[nv,an,eu,w2,w5,au,fixed,fixed67,lf,xf,bad,gdiv,cm,dbl,zp,ma,csplit3,csplit1]
           ·linarith only[ii,eu,hv,we,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit1]
           ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,lf,xf,bad,cm,trp,zp,ma]
           ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,fixed,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit1]
           ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,bad,cm,trp,zp,ma]
           ·linarith only[eu,hv,we,w2,w5,au,fixed,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit3,csplit0]
         ·rcases fixed67 with fixed67|fixed67
          ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
           ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,dbl,zp,ma,csplit1]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit1]
            ·linarith only[nb,so,an,eu,we,w2,w5,pn,au,fixed,lf,xf,bad,cm,trp,zp,ma,csplit3]
            ·linarith only[un,ut,nb,so,an,eu,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit3,csplit1]
            ·linarith only[nb,so,an,eu,we,w2,w5,pn,au,fixed,bad,cm,trp,zp,ma,csplit3]
            ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit0]
          ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
           ·rcases lt_or_ge (u) (1) with csplit6|csplit6
            ·linarith only[nv,eu,we,w2,w5,fixed67,lit0,lf,xf,bad,gdiv,cm,dbl,zp,ma,csplit3,csplit1,csplit6]
            ·linarith only[hiv,eu,hv,we,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,dbl,zp,ma,csplit1,csplit6]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit1]
            ·linarith only[nb,so,an,eu,we,w2,w5,pn,au,fixed,lf,xf,bad,cm,trp,zp,ma,csplit3]
            ·linarith only[ut,nb,so,an,eu,hv,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit3,csplit1]
            ·linarith only[nb,so,an,eu,we,w2,w5,pn,au,fixed,bad,cm,trp,zp,ma,csplit3]
            ·linarith only[nv,eu,we,w2,w5,pn,au,fixed67,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit3,csplit0]
      ·rcases dbl with dbl|dbl|dbl|dbl|dbl
       ·linarith only[dbl,ma]
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[dbl,trp]
        ·linarith only[ut,nb,so,ii,an,eu,hv,we,w2,pn,au,lf,xf,bad,cm,trp,zp,ma]
        ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,lf,xf,bad,cm,dbl,trp,zp,ma]
        ·linarith only[ut,nb,so,ii,an,eu,hv,we,w2,pn,au,bad,cm,trp,zp,ma]
        ·rcases fixed with fixed|fixed
         ·rcases lt_or_ge (v) (1) with csplit8|csplit8
          ·linarith only[ut,ii,eu,hv,we,w5,pn,fixed,lf,xf,bad,cm,trp,zp,ma,csplit8]
          ·linarith only[ut,ii,eu,hv,we,w2,fixed,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit8,csplit0]
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[un,nb,so,ii,eu,hv,we,w2,au,fixed,fixed67,lf,xf,bad,cm,trp,zp,ma]
          ·linarith only[nb,so,ii,eu,hv,we,w2,pn,au,fixed67,lf,xf,bad,cm,trp,zp,ma]
       ·linarith only[un,ut,nb,so,ii,an,eu,we,pn,au,lf,xf,bad,cm,dbl,zp,ma]
       ·linarith only[un,ut,nb,so,ii,eu,hv,we,pn,au,xf,bad,cm,dbl,zp,ma]
       ·rcases fixed with fixed|fixed
        ·rcases lt_or_ge (v) (1) with csplit8|csplit8
         ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases lt_or_ge (i) (1) with csplit3|csplit3
            ·linarith only[ut,eu,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit8,csplit1,csplit3,csplit2]
            ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit8,csplit1,csplit3,csplit2]
           ·rcases lt_or_ge (i) (1) with csplit3|csplit3
            ·linarith only[ut,eu,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit8,csplit1,csplit3,csplit2]
            ·linarith only[eu,lit2,csplit8,csplit3]
           ·linarith only[ut,nv,hiv,hv,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit1]
           ·linarith only[ut,nb,so,ii,an,eu,hv,we,w2,pn,au,lf,xf,bad,cm,trp,zp,ma]
           ·linarith only[ut,ii,eu,hv,we,pn,fixed,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit8,csplit1]
           ·linarith only[ut,nb,so,ii,an,eu,hv,we,w2,pn,au,bad,cm,trp,zp,ma]
           ·linarith only[ut,ii,eu,hv,we,w5,pn,fixed,lf,xf,bad,cm,trp,zp,ma,csplit8]
         ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
          ·linarith only[ut,ii,eu,hv,we,w2,au,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit8,csplit1,csplit2]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit1]
           ·linarith only[ut,nb,so,ii,an,eu,hv,we,w2,pn,au,lf,xf,bad,cm,trp,zp,ma]
           ·linarith only[un,ut,nb,so,ii,eu,hv,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit1]
           ·linarith only[ut,nb,so,ii,an,eu,hv,we,w2,pn,au,bad,cm,trp,zp,ma]
           ·linarith only[ut,ii,eu,hv,we,w2,fixed,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit8,csplit0]
        ·rcases lt_or_ge (u) (1) with csplit6|csplit6
         ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[ut,nv,hiv,eu,hv,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,dbl,zp,ma,csplit1]
           ·rcases tv with tv|tv
            ·rcases lt_or_ge (i) (1) with csplit3|csplit3
             ·rcases lt_or_ge (v) (1) with csplit8|csplit8
              ·linarith only[ut,eu,hv,we,w5,tv,fixed,lf,xf,bad,gdiv,cm,dbl,zp,ma,csplit3,csplit8,csplit1]
              ·linarith only[ut,eu,hv,we,w2,tv,fixed,lf,xf,bad,gdiv,cm,dbl,zp,ma,csplit3,csplit8,csplit1]
             ·linarith only[ut,eu,hv,we,w2,w5,tv,fixed67,lf,xf,bad,gdiv,cm,dbl,zp,ma,csplit3,csplit1]
            ·linarith only[eu,hv,we,w2,w5,tv,fixed67,lit0,lf,xf,bad,gdiv,cm,dbl,zp,ma,csplit6,csplit1]
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[un,nb,so,ii,eu,hv,we,w2,au,fixed,fixed67,lf,xf,bad,gdiv,cm,zp,ma,csplit1]
           ·rcases tv with tv|tv
            ·linarith only[nb,so,ii,eu,hv,we,w2,au,tv,fixed,lf,xf,bad,gdiv,cm,zp,ma,csplit1]
            ·linarith only[ii,eu,hv,we,w5,pn,tv,fixed67,lf,xf,bad,gdiv,cm,zp,ma,csplit6,csplit1]
         ·linarith only[nv,hv,au,csplit6]
     ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,gdiv,cm,zp,ma,csplit0]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·rcases lt_or_ge (i) (1) with csplit3|csplit3
   ·linarith only[nb,so,nv,an,wh,we,gh,ma,csplit3]
   ·rcases lt_or_ge (w) (65) with csplit9|csplit9
    ·linarith only[an,wh,we,gh,csplit9]
    ·linarith only[ut,nb,so,nv,hiv,eu,we,pn,au,xf,bad,cm,zp,ma,csplit9]
  ·rcases lt_or_ge (w) (71) with csplit5|csplit5
   ·linarith only[un,ut,nb,so,ii,eu,cz,we,pn,au,lf,xf,bad,gh,zp,ma,csplit5]
   ·linarith only[ut,nb,so,nv,an,eu,cz,we,pn,au,lf,xf,bad,gh,zp,ma,csplit5]
  ·linarith only[un,ut,nb,so,ii,an,eu,cz,we,pn,au,bad,gh,zp,ma]
  ·rcases lt_or_ge (k) (42) with csplit7|csplit7
   ·rcases lt_or_ge (i) (1) with csplit3|csplit3
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit7,csplit3]
    ·rcases lt_or_ge (k) (41) with csplit10|csplit10
     ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit10]
     ·linarith only[un,ut,hiv,eu,cz,we,pn,au,lf,bad,gh,zp,ma,csplit3,csplit10]
   ·rcases hv with hv|hv
    ·linarith only[ut,ii,an,eu,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit7]
    ·rcases lt_or_ge (k) (44) with csplit11|csplit11
     ·linarith only[hv,we,gh,ma,csplit11]
     ·linarith only[un,ut,ii,hiv,eu,cz,we,pn,au,lf,bad,gh,zp,ma,csplit11]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[nv,eu,we,w2,w5,pn,au,floor,fixed67,xf,bad,cm,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases lt_or_ge (w) (86) with csplit12|csplit12
     ·linarith only[un,ut,ii,eu,cz,we,w2,au,lit0,xf,bad,gh,zp,ma,csplit12]
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (i) (1) with csplit3|csplit3
       ·rcases hv with hv|hv
        ·rcases lt_or_ge (k) (54) with csplit13|csplit13
         ·linarith only[we,w5,lit2,ma,csplit12,csplit3,csplit13]
         ·linarith only[ut,ii,eu,hv,we,fixed,lit0,xf,bad,cm,zp,ma,csplit12,csplit13]
        ·linarith only[hv,we,w5,lit2,ma,csplit12,csplit3]
       ·rcases lt_or_ge (p) (159) with csplit14|csplit14
        ·linarith only[ut,nv,hiv,eu,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit14]
        ·linarith only[ut,hiv,eu,we,fixed,lit2,xf,bad,cm,zp,ma,csplit12,csplit3,csplit14]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (i) (1) with csplit3|csplit3
        ·rcases lt_or_ge (k) (54) with csplit13|csplit13
         ·linarith only[w2,w5,lit2,ma,csplit12,csplit3,csplit13]
         ·linarith only[ut,ii,eu,hv,we,fixed,lit0,xf,bad,cm,zp,ma,csplit12,csplit13]
        ·linarith only[eu,hv,lit2,csplit3]
       ·rcases lt_or_ge (i) (1) with csplit3|csplit3
        ·linarith only[hv,we,w2,w5,lit2,ma,csplit12,csplit3]
        ·linarith only[hiv,eu,lit2,csplit3]
      ·linarith only[ut,nv,hiv,w2,w5,au,fixed,lit2,xf,bad,cm,isrc,zp,ma]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,hiv,an,eu,w2,w5,au,fixed,fixed67,xf,bad,cm,zp,ma]
     ·linarith only[ii,eu,we,w2,w5,au,uv,fixed67,lit0,xf,bad,cm,zp,ma]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (k) (54) with csplit13|csplit13
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit3|csplit3
        ·linarith only[nv,we,w2,w5,lit2,ma,csplit3,csplit13]
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·linarith only[fixed,lit10]
         ·rcases lt_or_ge (w) (86) with csplit12|csplit12
          ·linarith only[un,ut,eu,cz,hv,we,au,lit0,xf,bad,gh,zp,ma,csplit3,csplit12]
          ·rcases lt_or_ge (p) (159) with csplit14|csplit14
           ·linarith only[hiv,eu,hv,we,lit0,lit10,lit2,ma,csplit14]
           ·linarith only[ut,eu,hv,we,fixed,lit2,xf,bad,cm,zp,ma,csplit3,csplit12,csplit14]
         ·rcases lt_or_ge (w) (86) with csplit12|csplit12
          ·linarith only[un,ut,ii,eu,cz,hv,we,au,lit10,xf,bad,gh,zp,ma,csplit12]
          ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,cm,zp,ma,csplit12,csplit3]
         ·rcases lt_or_ge (w) (86) with csplit12|csplit12
          ·linarith only[un,ut,ii,eu,cz,hv,we,au,lit10,xf,bad,gh,zp,ma,csplit12]
          ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,cm,zp,ma,csplit3,csplit12]
       ·rcases lt_or_ge (i) (1) with csplit3|csplit3
        ·linarith only[nv,w2,w5,lit2,ma,csplit3,csplit13]
        ·linarith only[eu,hv,lit2,csplit3]
       ·linarith only[ut,nv,hiv,w2,w5,au,fixed,lit2,xf,bad,cm,isrc,zp,ma]
      ·linarith only[ut,ii,eu,hv,we,au,fixed,lit0,xf,bad,cm,zp,ma,csplit13]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[nv,hiv,an,eu,w2,w5,au,fixed,fixed67,xf,bad,cm,zp,ma]
      ·linarith only[ii,eu,hv,we,w2,w5,au,fixed67,lit0,xf,bad,cm,zp,ma]
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (k) (54) with csplit13|csplit13
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit3|csplit3
        ·linarith only[hv,we,w5,lit2,ma,csplit3,csplit13]
        ·rcases lt_or_ge (p) (159) with csplit14|csplit14
         ·linarith only[hiv,eu,hv,we,lit0,lit2,ma,csplit3,csplit14]
         ·linarith only[ut,hiv,eu,hv,we,fixed,lit2,xf,bad,cm,zp,ma,csplit3,csplit14]
       ·rcases lt_or_ge (i) (1) with csplit3|csplit3
        ·linarith only[hv,we,w2,w5,lit2,ma,csplit3,csplit13]
        ·linarith only[hiv,eu,lit2,csplit3]
       ·linarith only[ut,nv,hiv,w2,w5,au,fixed,lit2,xf,bad,cm,isrc,zp,ma]
      ·rcases lt_or_ge (v) (1) with csplit8|csplit8
       ·linarith only[ut,ii,eu,hv,we,fixed,lit0,xf,bad,cm,zp,ma,csplit8,csplit13]
       ·linarith only[ut,ii,eu,hv,we,w2,fixed,lit0,xf,bad,cm,zp,ma,csplit8]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[nv,hiv,an,eu,w2,w5,au,fixed,fixed67,xf,bad,cm,zp,ma]
      ·linarith only[ii,eu,hv,we,w2,w5,au,fixed67,lit0,xf,bad,cm,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[nv,hiv,eu,we,w2,w5,au,floor,fixed67,lf,xf,bad,cm,zp,ma]
   ·linarith only[ut,hiv,eu,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,zp,ma]
   ·linarith only[ut,hiv,eu,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·linarith only[nv,hiv,eu,we,w2,w5,au,floor,fixed,lf,xf,bad,cm,zp,ma]
   ·linarith only[ut,hiv,eu,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,zp,ma]
   ·linarith only[ut,hiv,eu,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,zp,ma]

set_option maxHeartbeats 85000000 in
theorem quoteT641ea13440x72 : TriEligible72 .e .psi 64 ⟨1000051000,906348624,-1006253750,223365248,591609373,-814970341,-152971620,0,21816409,200120,17095888,24718930,-321202846,10,30233812,0,1071261⟩ 25571911 9299017:=by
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
  have hpos:(0:ℤ)<64:=by omega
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
  have fZ:T≤0∨2≤T:=by clear * - pl;omega
  have zpay:1≤T∨8*k-4*w-34-31*i+a+e≤ -1∨5*(8*k-4*w+a+e)-40*r+10*a-2≤3*(p+34+31*i):=by clear * - pl z0;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000051000)*(i-b)+(906348624)*b+(-1006253750)*v+(223365248)*k+(591609373)*(r-u)+(-814970341)*e+(-152971620)*(w-u)+(21816409)*c+(17095888)*p+(24718930)*T+(10)*z+(30233812)*L+(1071261)*yT+9299017*yV+25571911*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,so,ii,rn,hs,cz,gap,pn,bad,zp,ezr,erz,zeroC]
   ·linarith only[un,ut,bi,ii,nv,cz,gap,pn,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases gap with gap|gap
    ·rcases fZ with fZ|fZ
     ·rcases zpay with zpay|zpay|zpay
      ·linarith only[fZ,zpay]
      ·linarith only[ut,bi,nv,en,cz,hz,tight,pn,lf,bad,fZ,zpay,zp,ez,zeroC]
      ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
       ·linarith only[fZ,zero67plus]
       ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
        ·linarith only[fZ,zero67]
        ·linarith only[un,ut,bi,ii,lim,cz,gap,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
        ·linarith only[ut,bi,ii,hiv,lim,cz,uv,lf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
        ·linarith only[un,ut,bi,ii,lim,cz,lf,bad,zpay,zero67plus,zero67,zp,ez,ezr,zeroC]
        ·rcases za with za|za|za
         ·linarith only[fZ,za]
         ·linarith only[un,ut,bi,en,lim,cz,lf,bad,za,zero67,zp,ez,ezr,erz,zeroC]
         ·linarith only[ut,bi,hiv,en,cz,hz,lf,bad,fZ,za,zero67,zp,ezr,erz,zeroC]
        ·linarith only[un,ut,bi,ii,lim,cz,lf,bad,zpay,zero67plus,zero67,zp,ez,ezr,zeroC]
        ·linarith only[un,ut,bi,ii,en,lim,cz,lf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
       ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
        ·linarith only[fZ,zero67]
        ·linarith only[un,ut,bi,ii,lim,cz,gap,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
        ·linarith only[ut,bi,ii,nv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,bi,ii,nv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
        ·rcases za with za|za|za
         ·linarith only[fZ,za]
         ·linarith only[un,ut,bi,en,lim,cz,lf,bad,za,zero67,zp,ez,ezr,erz,zeroC]
         ·linarith only[ut,bi,hiv,en,cz,hz,lf,bad,fZ,za,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,hiv,en,lim,cz,lf,bad,fZ,zero67plus,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,bad,zero67plus,zp,ezr,erz,zeroC]
       ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
        ·linarith only[fZ,zero67]
        ·linarith only[un,ut,bi,ii,lim,cz,gap,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
        ·linarith only[ut,bi,hiv,en,cz,hz,lf,bad,fZ,zero67plus,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,bi,nv,rn,en,cz,tight,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
        ·rcases za with za|za|za
         ·linarith only[fZ,za]
         ·linarith only[un,ut,bi,en,lim,cz,lf,bad,za,zero67,zp,ez,ezr,erz,zeroC]
         ·linarith only[ut,bi,hiv,en,cz,hz,lf,bad,fZ,za,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
     ·linarith only[fixed,fZ]
    ·rcases hv with hv|hv
     ·rcases fZ with fZ|fZ
      ·rcases zpay with zpay|zpay|zpay
       ·linarith only[fZ,zpay]
       ·linarith only[ut,bi,nv,en,cz,tight,gap,pn,lf,bad,fZ,zpay,zp,ez,zeroC]
       ·rcases za with za|za|za
        ·linarith only[fZ,za]
        ·linarith only[un,ut,bi,ii,eu,lim,cz,lf,bad,zpay,za,zp,ez,ezr,zeroC]
        ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
         ·linarith only[fZ,zero67]
         ·linarith only[un,ut,bi,ii,eu,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
         ·linarith only[ut,bi,ii,lim,cz,hv,gap,lf,bad,fZ,zero67,zp,ezr,erz,zeroC]
         ·linarith only[un,ut,bi,ii,nv,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
         ·linarith only[ut,bi,ii,cz,hv,gap,lf,bad,fZ,za,zero67,zp,ezr,erz,zeroC]
         ·linarith only[un,ut,bi,ii,nv,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
         ·linarith only[un,ut,bi,ii,nv,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[fixed,fZ]
     ·rcases zpay with zpay|zpay|zpay
      ·linarith only[fixed,zpay]
      ·linarith only[nv,en,hv,tight,gap,zpay,ez,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,bi,ii,nv,lim,cz,hv,lf,bad,zpay,zero67,zp,ezr,zeroC]
       ·linarith only[un,ut,bi,ii,en,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[un,ut,bi,ii,nv,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,hiv,en,cz,hv,tight,gap,au,lf,bad,zero67,zp,erz,zeroC]
       ·linarith only[un,ut,bi,ii,nv,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[un,ut,bi,ii,nv,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[bi,nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
    ·linarith only[bi,nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases gap with gap|gap
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[ut,bi,nv,en,cz,tight,pn,fixed,lf,bad,zpay,zp,ez,erz,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,bi,ii,lim,cz,gap,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,bi,nv,hiv,en,lim,cz,fixed,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,ii,nv,rn,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,en,cz,tight,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[ut,bi,nv,en,cz,tight,gap,pn,fixed,lf,bad,zpay,zp,ez,zeroC]
     ·rcases za with za|za|za
      ·linarith only[fixed,za]
      ·linarith only[un,ut,bi,ii,eu,lim,cz,lf,bad,zpay,za,zp,ez,ezr,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,bi,ii,eu,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,bi,ii,en,lim,cz,gap,fixed,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,ii,nv,rn,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,rn,en,cz,tight,gap,lf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,ii,nv,rn,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,ii,nv,rn,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[bi,nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
    ·linarith only[bi,nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
  ·linarith only[bi,nv,rn,en,cz,tight,floor,lf,bad,rb,zp,ez,ezr,erz,zeroC]
  ·linarith only[ut,bi,so,ii,cz,pn,uk,uv,lf,bad,zp,ez,kwz,zeroC]
  ·rcases hv with hv|hv
   ·linarith only[ut,bi,ii,cz,hv,pn,uk,uv,lf,bad,zp,ez,kwz,zeroC]
   ·linarith only[ut,bi,ii,cz,hv,pn,au,lf,bad,zp,ez,kz,kwz,zeroC]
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
  have hpos:(0:ℤ)<64:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  simp only[jetSpec72,skipSpec] at wv
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fyU:-6*64≤yW∨ -6*64+4*(k-r+w)≤yW:=by clear * - wu;omega
  have fyV:-4*64≤yV:=by clear * - wv;omega
  have f0x:2*64≤g∨4*(k-r+w)≤64-1∨64+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000051000)*(i-b)+(906348624)*b+(-1006253750)*v+(223365248)*k+(591609373)*(r-u)+(-814970341)*e+(-152971620)*(w-u)+(21816409)*c+(200120)*e+(17095888)*p+(24718930)*T+(-321202846)*g+(10)*z+(30233812)*L+(1071261)*yT+9299017*yV+25571911*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,we,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,bi,ii,hiv,eu,cz,we,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uk,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,bi,ii,hiv,eu,cz,we,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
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
     ·linarith only[un,ut,bi,ii,hiv,eu,cz,we,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
     ·linarith only[un,ut,bi,ii,hiv,eu,cz,we,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
   ·rcases fyU with fyU|fyU
    ·linarith only[un,ut,bi,ii,hiv,eu,cz,we,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[un,ut,bi,ii,hiv,eu,cz,we,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
   ·rcases fyU with fyU|fyU
    ·linarith only[un,ut,bi,ii,hiv,eu,cz,we,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[un,ut,bi,ii,hiv,eu,cz,we,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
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
  have hpos:(0:ℤ)<64:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have cdiv:c=128*(c/128)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have nv2:v≤0∨2≤r:=by clear * - nr nv hiv ii;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000051000)*(i-b)+(906348624)*b+(-1006253750)*v+(223365248)*k+(591609373)*(r-u)+(-814970341)*e+(-152971620)*(w-u)+(21816409)*c+(200120)*e+(17095888)*p+(24718930)*T+(-321202846)*g+(10)*z+(30233812)*L+(1071261)*yT+9299017*yV+25571911*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,ii,nv,hs,an,eu,pn,au,bad,cm,nw,zp,nm,ml,my,mz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,bad,gh,nw,zp,nm,ml,mz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,bad,gh,nw,zp,nm,mz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,bad,gh,nw,zp,nm,ml,mz]
   ·rcases my with my|my
    ·linarith only[un,nb,so,hiv,eu,pn,au,ue,floor,bad,rb,cm,nw,zp,nm,ml,my,mz]
    ·linarith only[ut,nb,so,ii,nv,hs,an,eu,cz,pn,au,bad,gh,nw,zp,nm,ml,my,mz]
  ·rcases mg with mg|mg
   ·rcases my with my|my
    ·rcases mz with mz|mz|mz|mz|mz
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mz]
     ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nw,zp,nm,mz]
     ·rcases lt_or_ge (((r-e)/2)) (16) with csplit0|csplit0
      ·rcases lt_or_ge (w) (22) with csplit1|csplit1
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[ut,bi,hiv,eu,cz,stepR,pn,fixed67,bad,nk,zp,nm,ml,mg,mz,csplit0,csplit1]
        ·rcases lt_or_ge (u) (1) with csplit2|csplit2
         ·linarith only[bi,hiv,eu,cz,stepR,pn,au,fixed67,bad,nk,zp,nm,ml,mg,mz,csplit0,csplit1,csplit2]
         ·rcases lt_or_ge ((T/4)) (2) with csplit3|csplit3
          ·linarith only[bi,eu,cz,stepR,au,uv,tu,fixed67,bad,nk,zp,nm,ml,mg,mz,csplit0,csplit1,csplit2,csplit3]
          ·linarith only[bi,eu,cz,stepR,pn,uv,tu,bad,nk,zp,nm,ml,mg,mz,csplit0,csplit1,csplit2,csplit3]
       ·linarith only[nv,hiv,eu,stepR,nw,csplit0,csplit1]
      ·linarith only[un,ut,nb,so,ii,eu,stepR,pn,uv,bad,cm,nw,zp,my,mz,csplit0]
     ·linarith only[ut,nb,so,hiv,eu,pn,au,uv,floor,bad,cm,nw,zp,nm,mg,my,mz]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mg,my]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·rcases lt_or_ge ((c/128)) (1) with csplit6|csplit6
      ·linarith only[cm,cdiv,mz,csplit6]
      ·rcases hv with hv|hv
       ·linarith only[un,ut,nb,so,ii,eu,hv,pn,ue,bad,cdiv,nw,zp,mg,my,mz,csplit6]
       ·rcases nv2 with nv2|nv2
        ·linarith only[un,ut,bi,ii,eu,hv,pn,ue,bad,cdiv,nk,nv2,zp,mg,my,mz,csplit6]
        ·linarith only[un,ut,nb,so,ii,eu,pn,uv,bad,cdiv,nw,nv2,zp,mg,my,mz,csplit6]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (i) (1) with csplit4|csplit4
      ·rcases lt_or_ge (e) (1) with csplit5|csplit5
       ·rcases my with my|my
        ·linarith only[un,ut,nb,so,ii,hv,pn,ue,bad,cm,nw,zp,mg,my,mz,csplit5]
        ·linarith only[un,ut,nb,so,ii,cz,hv,pn,ue,bad,nw,zp,mg,my,mz,csplit5]
       ·rcases lt_or_ge (k) (1) with csplit7|csplit7
        ·linarith only[un,nb,so,nv,ue,nk,csplit4,csplit5,csplit7]
        ·rcases my with my|my
         ·linarith only[un,ut,bi,ii,eu,hv,pn,ue,bad,cm,nk,zp,mg,my,mz,csplit7]
         ·linarith only[un,ut,bi,ii,eu,cz,hv,pn,ue,bad,nk,zp,mg,my,mz,csplit7]
      ·rcases lt_or_ge (k) (0) with csplit8|csplit8
       ·rcases lt_or_ge (((r-e)/2)) (0) with csplit9|csplit9
        ·linarith only[rn,eu,stepR,csplit9]
        ·linarith only[nb,so,nv,hiv,stepR,isrc,nk,csplit8,csplit9]
       ·rcases my with my|my
        ·linarith only[un,ut,bi,eu,hv,pn,ue,bad,cm,nk,zp,mg,my,mz,csplit4,csplit8]
        ·linarith only[un,ut,bi,eu,cz,hv,pn,ue,bad,nk,zp,mg,my,mz,csplit4,csplit8]
     ·rcases lt_or_ge (w) (1) with csplit10|csplit10
      ·rcases lt_or_ge (v) (1) with csplit11|csplit11
       ·rcases my with my|my
        ·linarith only[un,ut,bi,ii,eu,hv,pn,ue,bad,cm,nk,zp,mg,my,mz,csplit11]
        ·linarith only[un,ut,bi,ii,eu,cz,hv,pn,ue,bad,nk,zp,mg,my,mz,csplit11]
       ·rcases nv2 with nv2|nv2
        ·linarith only[nv2,csplit11]
        ·rcases lt_or_ge (k) (3) with csplit12|csplit12
         ·rcases lt_or_ge (((r-e)/2)) (1) with csplit13|csplit13
          ·linarith only[eu,stepR,nv2,csplit13]
          ·linarith only[ii,stepR,isrc,nk,csplit10,csplit11,csplit12,csplit13]
         ·rcases my with my|my
          ·linarith only[ut,bi,ii,hiv,eu,pn,uv,bad,cm,nk,nv2,zp,mg,my,mz,csplit12]
          ·linarith only[ut,bi,ii,hiv,eu,cz,pn,uv,bad,nk,nv2,zp,mg,my,mz,csplit12]
      ·rcases my with my|my
       ·linarith only[ut,bi,ii,eu,hv,pn,au,bad,cm,nk,nw,zp,mg,my,mz,csplit10]
       ·linarith only[ut,bi,ii,eu,cz,hv,pn,au,bad,nk,nw,zp,mg,my,mz,csplit10]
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
  have hpos:(0:ℤ)<64:=by omega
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
  have dbl:g≤64∨3*64≤g∨4*(k-r+w)≤9*64∨4*(k-r+w)=10*64∧0≤L∨11*64≤4*(k-r+w):=by clear * - hb2 hg bucket;omega
  have trp:g≤2*64∨4*64≤g∨4*(k-r+w)≤15*64∨4*(k-r+w)=16*64∧0≤L∧ -64≤xT∨17*64≤4*(k-r+w):=by clear * - hb3 hg bucket;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000051000)*(i-b)+(906348624)*b+(-1006253750)*v+(223365248)*k+(591609373)*(r-u)+(-814970341)*e+(-152971620)*(w-u)+(21816409)*c+(200120)*e+(17095888)*p+(24718930)*T+(-321202846)*g+(10)*z+(30233812)*L+(1071261)*yT+9299017*yV+25571911*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[fixed67,lit0]
     ·rcases lt_or_ge ((g/64)) (4) with csplit0|csplit0
      ·rcases dbl with dbl|dbl|dbl|dbl|dbl
       ·linarith only[dbl,ma]
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[dbl,trp]
        ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,lf,bad,cm,trp,zp,ma]
        ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,lit0,lf,bad,cm,dbl,trp,zp,ma]
        ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,lit0,bad,cm,trp,zp,ma]
        ·linarith only[bi,ii,an,eu,we,w2,w5,pn,au,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
       ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,lit0,lf,bad,cm,dbl,zp,ma]
       ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,lit0,bad,cm,dbl,zp,ma]
       ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
        ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
         ·linarith only[cm,cdiv,ma,csplit2]
         ·linarith only[bi,nv,eu,we,w2,w5,pn,au,floor,fixed67,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit1]
         ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,lf,bad,cm,trp,zp,ma]
         ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
         ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,lit0,bad,cm,trp,zp,ma]
         ·linarith only[bi,ii,an,eu,we,w2,w5,pn,au,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
      ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,lit0,lf,bad,gdiv,cm,zp,ma,csplit0]
   ·rcases lt_or_ge ((g/64)) (4) with csplit0|csplit0
    ·rcases dbl with dbl|dbl|dbl|dbl|dbl
     ·linarith only[dbl,ma]
     ·rcases trp with trp|trp|trp|trp|trp
      ·linarith only[dbl,trp]
      ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
      ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,trp,zp,ma]
      ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
      ·linarith only[ut,bi,eu,we,w2,w5,pn,au,uv,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
     ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,zp,ma]
     ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,bad,cm,dbl,zp,ma]
     ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
      ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
       ·linarith only[cm,cdiv,ma,csplit2]
       ·rcases fixed with fixed|fixed
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases lt_or_ge (i) (1) with csplit11|csplit11
          ·linarith only[ut,bi,eu,we,w2,w5,au,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit11,csplit2]
          ·linarith only[ut,bi,nv,eu,we,w2,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit11,csplit2]
         ·rcases lt_or_ge (i) (1) with csplit11|csplit11
          ·linarith only[ut,bi,eu,we,w2,w5,au,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit11,csplit2]
          ·linarith only[hiv,eu,lit2,csplit11]
         ·linarith only[ut,bi,nv,hiv,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
        ·rcases fixed67 with fixed67|fixed67
         ·linarith only[ut,bi,nv,hiv,eu,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,dbl,zp,ma,csplit1]
         ·linarith only[bi,hiv,eu,we,w2,w5,au,uv,fixed67,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2]
      ·rcases trp with trp|trp|trp|trp|trp
       ·linarith only[gdiv,trp,csplit1]
       ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
       ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
       ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
       ·linarith only[ut,bi,eu,we,w2,w5,pn,au,uv,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
    ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,bad,gdiv,cm,zp,ma,csplit0]
   ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
    ·linarith only[cm,cdiv,ma,csplit2]
    ·rcases lt_or_ge ((g/64)) (4) with csplit0|csplit0
     ·rcases hv with hv|hv
      ·rcases fixed with fixed|fixed
       ·rcases trp with trp|trp|trp|trp|trp
        ·rcases dbl with dbl|dbl|dbl|dbl|dbl
         ·linarith only[dbl,ma]
         ·linarith only[dbl,trp]
         ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,bad,cm,dbl,zp,ma]
         ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases lt_or_ge (i) (1) with csplit11|csplit11
            ·linarith only[ut,bi,eu,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit11,csplit2]
            ·linarith only[ut,bi,nv,eu,we,w2,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit11,csplit2]
           ·rcases lt_or_ge (i) (1) with csplit11|csplit11
            ·linarith only[ut,bi,eu,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit11,csplit2]
            ·linarith only[eu,hv,lit2,csplit11]
           ·linarith only[ut,bi,nv,hiv,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
          ·linarith only[gdiv,trp,csplit1]
        ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,bad,cm,trp,zp,ma]
        ·rcases dbl with dbl|dbl|dbl|dbl|dbl
         ·linarith only[dbl,ma]
         ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,bad,cm,dbl,zp,ma]
         ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases lt_or_ge (i) (1) with csplit11|csplit11
            ·linarith only[ut,bi,eu,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit11,csplit2]
            ·linarith only[ut,bi,nv,eu,we,w2,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit11,csplit2]
           ·rcases lt_or_ge (i) (1) with csplit11|csplit11
            ·linarith only[ut,bi,eu,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit11,csplit2]
            ·linarith only[eu,hv,lit2,csplit11]
           ·linarith only[ut,bi,nv,hiv,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
          ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
        ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·linarith only[fixed,lit10]
         ·linarith only[ut,bi,eu,we,w2,w5,pn,fixed,lit0,lit10,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
         ·linarith only[ut,bi,nv,eu,we,w2,w5,pn,fixed,lit10,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
         ·linarith only[ut,bi,eu,hv,we,w2,w5,pn,fixed,lit10,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[dbl,ma]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[dbl,trp]
         ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,lf,bad,cm,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,trp,zp,ma]
         ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,bad,cm,trp,zp,ma]
         ·linarith only[bi,eu,hv,we,w2,w5,pn,au,fixed,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
        ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,cm,dbl,zp,ma]
        ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,fixed,bad,cm,dbl,zp,ma]
        ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[ut,bi,nv,hiv,eu,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,dbl,zp,ma,csplit1]
          ·linarith only[bi,hiv,eu,hv,we,w2,w5,au,fixed67,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit1,csplit2]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit1]
          ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,lf,bad,cm,trp,zp,ma]
          ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
          ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,bad,cm,trp,zp,ma]
          ·linarith only[bi,eu,hv,we,w2,w5,pn,au,fixed,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit0]
      ·rcases dbl with dbl|dbl|dbl|dbl|dbl
       ·linarith only[dbl,ma]
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[dbl,trp]
        ·linarith only[ut,bi,so,ii,an,eu,hv,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
        ·linarith only[ut,nb,so,ii,an,eu,hv,we,pn,au,lf,bad,cm,dbl,trp,zp,ma]
        ·linarith only[ut,bi,ii,eu,hv,we,w2,pn,au,bad,cm,dbl,trp,zp,ma]
        ·rcases fixed with fixed|fixed
         ·rcases lt_or_ge (v) (1) with csplit21|csplit21
          ·linarith only[ut,bi,ii,eu,hv,we,w5,pn,fixed,lf,bad,cm,trp,zp,ma,csplit21]
          ·linarith only[ut,bi,ii,eu,hv,we,w2,fixed,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit21,csplit0]
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[bi,so,ii,eu,hv,we,w2,au,fixed,fixed67,lf,bad,cm,dbl,zp,ma]
          ·rcases tv with tv|tv
           ·linarith only[bi,so,ii,eu,hv,we,w2,au,tv,fixed,lf,bad,cm,dbl,zp,ma]
           ·linarith only[bi,ii,eu,hv,we,w5,pn,au,tv,fixed67,lf,bad,cm,trp,zp,ma]
       ·linarith only[ut,nb,so,ii,an,eu,hv,we,pn,au,lf,bad,cm,dbl,zp,ma]
       ·linarith only[ut,nb,so,ii,eu,hv,we,pn,au,bad,cm,dbl,zp,ma]
       ·rcases fixed with fixed|fixed
        ·rcases lt_or_ge (v) (1) with csplit21|csplit21
         ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases lt_or_ge (i) (1) with csplit11|csplit11
            ·linarith only[ut,bi,eu,hv,we,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit21,csplit1,csplit11,csplit2]
            ·linarith only[ut,bi,eu,hv,we,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit21,csplit1,csplit11,csplit2]
           ·rcases lt_or_ge (i) (1) with csplit11|csplit11
            ·linarith only[ut,bi,eu,hv,we,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit21,csplit1,csplit11,csplit2]
            ·linarith only[eu,lit2,csplit21,csplit11]
           ·linarith only[ut,bi,nv,hiv,hv,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit1]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit1]
           ·linarith only[ut,bi,so,ii,an,eu,hv,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
           ·linarith only[ut,bi,ii,eu,hv,we,pn,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit21,csplit1]
           ·linarith only[ut,bi,ii,eu,hv,we,w2,w5,pn,au,bad,cm,trp,zp,ma]
           ·linarith only[ut,bi,ii,eu,hv,we,w5,pn,fixed,lf,bad,cm,trp,zp,ma,csplit21]
         ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
          ·linarith only[ut,bi,ii,eu,hv,we,w2,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit21,csplit1,csplit2]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit1]
           ·linarith only[ut,bi,so,ii,an,eu,hv,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
           ·linarith only[ut,nb,so,ii,eu,hv,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
           ·linarith only[ut,bi,ii,eu,hv,we,w2,pn,au,bad,cm,trp,zp,ma,csplit21]
           ·linarith only[ut,bi,ii,eu,hv,we,w2,fixed,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit21,csplit0]
        ·rcases lt_or_ge (u) (1) with csplit6|csplit6
         ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[ut,bi,nv,hiv,eu,hv,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,dbl,zp,ma,csplit1]
           ·rcases tv with tv|tv
            ·rcases lt_or_ge (i) (1) with csplit11|csplit11
             ·rcases lt_or_ge (v) (1) with csplit21|csplit21
              ·linarith only[ut,bi,eu,hv,we,w5,tv,fixed,lf,bad,gdiv,cm,dbl,zp,ma,csplit11,csplit21,csplit1]
              ·linarith only[ut,bi,eu,hv,we,w2,tv,fixed,lf,bad,gdiv,cm,dbl,zp,ma,csplit11,csplit21,csplit1]
             ·linarith only[ut,bi,eu,hv,we,w2,w5,tv,fixed67,lf,bad,gdiv,cm,dbl,zp,ma,csplit11,csplit1]
            ·linarith only[bi,eu,hv,we,w2,w5,tv,fixed67,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit6,csplit1,csplit2]
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[bi,so,ii,eu,hv,we,w2,au,fixed,fixed67,lf,bad,gdiv,cm,zp,ma,csplit1]
           ·rcases tv with tv|tv
            ·linarith only[bi,so,ii,eu,hv,we,w2,au,tv,fixed,lf,bad,gdiv,cm,zp,ma,csplit1]
            ·rcases trp with trp|trp|trp|trp|trp
             ·linarith only[gdiv,trp,csplit1]
             ·linarith only[bi,so,ii,an,eu,hv,we,w2,pn,au,fixed67,lf,bad,cm,trp,zp,ma]
             ·linarith only[bi,ii,eu,hv,we,pn,tv,fixed67,lf,bad,gdiv,cm,trp,zp,ma,csplit6,csplit1]
             ·linarith only[bi,ii,eu,hv,we,w2,w5,pn,au,fixed67,bad,cm,trp,zp,ma]
             ·linarith only[bi,ii,eu,hv,we,w5,pn,tv,fixed67,lf,bad,cm,trp,zp,ma,csplit6]
         ·linarith only[nv,hv,au,csplit6]
     ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,bad,gdiv,cm,zp,ma,csplit0]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[ut,nb,so,ii,nv,an,eu,cz,we,pn,au,bad,gh,zp,ma]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (w) (71) with csplit4|csplit4
    ·linarith only[un,ut,bi,ii,eu,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit4]
    ·linarith only[ut,nb,so,nv,an,eu,we,pn,au,lf,bad,cm,zp,ma,csplit4]
   ·linarith only[ut,nb,so,ii,eu,cz,hv,we,pn,au,lf,bad,gh,zp,ma]
  ·rcases lt_or_ge (k) (39) with csplit5|csplit5
   ·rcases lt_or_ge (i) (1) with csplit11|csplit11
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit5,csplit11]
    ·linarith only[ut,nb,so,nv,an,eu,cz,we,pn,au,bad,gh,zp,ma,csplit11]
   ·rcases hv with hv|hv
    ·linarith only[ut,bi,ii,an,eu,cz,hv,we,pn,au,bad,gh,zp,ma,csplit5]
    ·linarith only[ut,nb,so,ii,eu,cz,hv,we,pn,au,bad,gh,zp,ma]
  ·rcases lt_or_ge (k) (42) with csplit7|csplit7
   ·rcases lt_or_ge (i) (1) with csplit11|csplit11
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit7,csplit11]
    ·linarith only[ut,nb,so,nv,an,eu,cz,we,pn,au,lf,bad,gh,zp,ma,csplit11]
   ·rcases hv with hv|hv
    ·linarith only[ut,bi,ii,an,eu,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit7]
    ·linarith only[ut,nb,so,ii,eu,cz,hv,we,pn,au,lf,bad,gh,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases tv with tv|tv
    ·linarith only[tv,lit0]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[fixed67,lit0]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (k) (53) with csplit16|csplit16
       ·linarith only[nv,hiv,w2,w5,isrc,ma,csplit16]
       ·rcases lt_or_ge (u) (1) with csplit6|csplit6
        ·rcases lt_or_ge (i) (1) with csplit11|csplit11
         ·rcases lt_or_ge ((T/4)) (22) with csplit12|csplit12
          ·rcases lt_or_ge (e) (1) with csplit13|csplit13
           ·linarith only[bi,ii,nv,we,w2,w5,floor,fixed67,bad,cm,zp,ma,csplit6,csplit13]
           ·rcases lt_or_ge (w) (86) with csplit9|csplit9
            ·linarith only[un,bi,ii,an,eu,cz,we,au,tu,fixed67,bad,gh,zp,ma,csplit12,csplit9]
            ·linarith only[bi,hv,we,w5,tu,fixed67,bad,cm,zp,ma,csplit6,csplit11,csplit12,csplit13,csplit9]
          ·rcases lt_or_ge (k) (54) with csplit14|csplit14
           ·linarith only[bi,nv,we,w2,w5,tu,floor,bad,cm,zp,ma,csplit6,csplit11,csplit12,csplit14]
           ·linarith only[bi,ii,an,eu,hv,we,au,floor,fixed67,bad,cm,zp,ma,csplit14]
         ·rcases lt_or_ge ((T/4)) (27) with csplit17|csplit17
          ·rcases lt_or_ge (w) (86) with csplit9|csplit9
           ·linarith only[un,bi,an,eu,cz,we,au,tu,fixed67,bad,gh,zp,ma,csplit11,csplit17,csplit9]
           ·linarith only[bi,eu,hv,we,floor,fixed67,bad,cm,zp,ma,csplit6,csplit16,csplit11,csplit9]
          ·linarith only[un,bi,eu,cz,hv,we,au,tu,floor,bad,gh,zp,ma,csplit16,csplit11,csplit17]
        ·rcases lt_or_ge (w) (87) with csplit15|csplit15
         ·linarith only[bi,ii,nv,eu,cz,we,au,floor,fixed67,bad,gh,zp,ma,csplit6,csplit15]
         ·rcases lt_or_ge (i) (1) with csplit11|csplit11
          ·rcases lt_or_ge ((T/4)) (23) with csplit18|csplit18
           ·linarith only[bi,hv,we,w5,uv,tu,floor,fixed67,bad,cm,zp,ma,csplit11,csplit18,csplit15]
           ·linarith only[bi,eu,hv,we,w5,uv,tu,floor,bad,cm,zp,ma,csplit11,csplit18,csplit15]
          ·linarith only[bi,eu,hv,we,au,floor,fixed67,bad,cm,zp,ma,csplit6,csplit16,csplit11]
      ·rcases lt_or_ge (u) (1) with csplit6|csplit6
       ·rcases lt_or_ge ((T/4)) (21) with csplit19|csplit19
        ·linarith only[bi,ii,eu,hv,we,w5,tu,tv,fixed67,bad,cm,zp,ma,csplit6,csplit19]
        ·rcases lt_or_ge (i) (1) with csplit11|csplit11
         ·rcases lt_or_ge (k) (54) with csplit14|csplit14
          ·rcases lt_or_ge (e) (1) with csplit13|csplit13
           ·linarith only[bi,nv,hv,w2,w5,tu,floor,bad,cm,zp,ma,csplit6,csplit19,csplit11,csplit13]
           ·linarith only[hv,we,w5,ma,csplit11,csplit13,csplit14]
          ·linarith only[bi,ii,eu,hv,we,tv,floor,fixed67,bad,cm,zp,ma,csplit6,csplit14]
         ·rcases lt_or_ge (k) (53) with csplit16|csplit16
          ·linarith only[nv,hiv,w2,w5,isrc,ma,csplit16]
          ·linarith only[bi,eu,hv,we,tv,floor,fixed67,bad,cm,zp,ma,csplit6,csplit16,csplit11]
       ·linarith only[nv,hv,au,csplit6]
   ·rcases fixed with fixed|fixed
    ·rcases lt_or_ge (w) (86) with csplit9|csplit9
     ·linarith only[un,ut,bi,ii,eu,cz,we,w2,au,lit0,bad,gh,zp,ma,csplit9]
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (i) (1) with csplit11|csplit11
       ·rcases hv with hv|hv
        ·rcases lt_or_ge (e) (1) with csplit13|csplit13
         ·linarith only[ut,bi,ii,we,w2,fixed,lit0,lit2,bad,cm,zp,ma,csplit9,csplit13]
         ·rcases lt_or_ge (k) (54) with csplit14|csplit14
          ·linarith only[w5,ma,csplit9,csplit11,csplit13,csplit14]
          ·linarith only[ut,bi,ii,eu,hv,we,fixed,lit0,bad,cm,zp,ma,csplit9,csplit14]
        ·linarith only[hv,we,w5,lit2,ma,csplit9,csplit11]
       ·rcases lt_or_ge (p) (159) with csplit20|csplit20
        ·linarith only[ut,bi,nv,hiv,eu,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit20]
        ·linarith only[ut,bi,hiv,eu,we,fixed,lit2,bad,cm,zp,ma,csplit9,csplit11,csplit20]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (i) (1) with csplit11|csplit11
        ·rcases lt_or_ge (e) (1) with csplit13|csplit13
         ·linarith only[ii,hv,lit2,csplit13]
         ·rcases lt_or_ge (k) (54) with csplit14|csplit14
          ·linarith only[w5,ma,csplit9,csplit11,csplit13,csplit14]
          ·linarith only[ut,bi,ii,eu,hv,we,fixed,lit0,bad,cm,zp,ma,csplit9,csplit14]
        ·linarith only[eu,hv,lit2,csplit11]
       ·rcases lt_or_ge (i) (1) with csplit11|csplit11
        ·linarith only[hv,we,w2,w5,lit2,ma,csplit9,csplit11]
        ·linarith only[hiv,eu,lit2,csplit11]
      ·linarith only[ut,bi,nv,hiv,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[bi,nv,hiv,eu,we,w2,w5,au,fixed,fixed67,bad,cm,zp,ma]
     ·linarith only[bi,hiv,eu,we,w2,w5,au,uv,fixed67,lit0,bad,cm,zp,ma]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (k) (54) with csplit14|csplit14
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit11|csplit11
        ·linarith only[nv,we,w2,w5,lit2,ma,csplit11,csplit14]
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·linarith only[fixed,lit10]
         ·rcases lt_or_ge (w) (86) with csplit9|csplit9
          ·linarith only[un,ut,bi,eu,cz,hv,we,au,lit0,bad,gh,zp,ma,csplit11,csplit9]
          ·rcases lt_or_ge (p) (159) with csplit20|csplit20
           ·linarith only[hiv,eu,hv,we,lit0,lit10,lit2,ma,csplit20]
           ·linarith only[ut,bi,eu,hv,we,fixed,lit2,bad,cm,zp,ma,csplit11,csplit9,csplit20]
         ·rcases lt_or_ge (w) (86) with csplit9|csplit9
          ·linarith only[un,ut,bi,ii,eu,cz,hv,we,au,lit10,bad,gh,zp,ma,csplit9]
          ·linarith only[ut,bi,eu,hv,we,fixed,lit10,lit2,bad,cm,zp,ma,csplit9,csplit11]
         ·rcases lt_or_ge (w) (86) with csplit9|csplit9
          ·linarith only[un,ut,bi,ii,eu,cz,hv,we,au,lit10,bad,gh,zp,ma,csplit9]
          ·linarith only[ut,bi,eu,hv,we,fixed,lit10,lit2,bad,cm,zp,ma,csplit11,csplit9]
       ·rcases lt_or_ge (i) (1) with csplit11|csplit11
        ·linarith only[nv,w2,w5,lit2,ma,csplit11,csplit14]
        ·linarith only[eu,hv,lit2,csplit11]
       ·linarith only[ut,bi,nv,hiv,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
      ·linarith only[ut,bi,ii,eu,hv,we,au,fixed,lit0,bad,cm,zp,ma,csplit14]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[bi,nv,hiv,eu,we,w2,w5,au,fixed,fixed67,bad,cm,zp,ma]
      ·linarith only[bi,hiv,eu,hv,we,w2,w5,au,fixed67,lit0,bad,cm,zp,ma]
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (k) (54) with csplit14|csplit14
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit11|csplit11
        ·linarith only[hv,we,w5,lit2,ma,csplit11,csplit14]
        ·rcases lt_or_ge (p) (159) with csplit20|csplit20
         ·linarith only[hiv,eu,hv,we,lit0,lit2,ma,csplit11,csplit20]
         ·linarith only[ut,bi,hiv,eu,hv,we,fixed,lit2,bad,cm,zp,ma,csplit11,csplit20]
       ·rcases lt_or_ge (i) (1) with csplit11|csplit11
        ·linarith only[hv,we,w2,w5,lit2,ma,csplit11,csplit14]
        ·linarith only[hiv,eu,lit2,csplit11]
       ·linarith only[ut,bi,nv,hiv,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
      ·rcases lt_or_ge (v) (1) with csplit21|csplit21
       ·linarith only[ut,bi,ii,eu,hv,we,fixed,lit0,bad,cm,zp,ma,csplit21,csplit14]
       ·linarith only[ut,bi,ii,eu,hv,we,w2,fixed,lit0,bad,cm,zp,ma,csplit21]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[bi,nv,hiv,eu,we,w2,w5,au,fixed,fixed67,bad,cm,zp,ma]
      ·linarith only[bi,ii,eu,hv,we,w2,w5,au,fixed67,lit0,bad,cm,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (u) (1) with csplit6|csplit6
      ·linarith only[bi,nv,eu,we,w2,w5,au,floor,fixed67,lf,bad,cm,zp,ma,csplit6]
      ·linarith only[bi,hiv,eu,hv,we,w5,au,floor,fixed67,lf,bad,cm,zp,ma,csplit6]
     ·rcases lt_or_ge (u) (1) with csplit6|csplit6
      ·linarith only[bi,nv,hiv,eu,hv,w2,w5,floor,fixed67,lf,bad,cm,zp,ma,csplit6]
      ·linarith only[nv,hv,au,csplit6]
   ·linarith only[ut,bi,hiv,eu,we,w2,w5,au,uv,lit0,lf,bad,cm,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases hv with hv|hv
     ·linarith only[ut,bi,hiv,eu,hv,we,w2,w5,fixed,lit0,lf,bad,cm,zp,ma]
     ·linarith only[ut,bi,hiv,eu,hv,we,w2,w5,fixed,lit0,lf,bad,cm,zp,ma]
    ·linarith only[bi,hiv,eu,we,w2,w5,au,uv,fixed,lit0,lf,bad,cm,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·linarith only[bi,nv,hiv,eu,we,w2,w5,au,floor,fixed,lf,bad,cm,zp,ma]
   ·linarith only[ut,bi,hiv,eu,we,w2,w5,au,uv,lit0,lf,bad,cm,zp,ma]
   ·linarith only[ut,bi,hiv,eu,we,w2,w5,au,uv,lit0,lf,bad,cm,zp,ma]

set_option maxHeartbeats 85000000 in
theorem quoteT641ek8192x72 : TriEligible72 .e .psi 64 ⟨1000051000,899091925,-1008575647,212592741,607543842,-820132303,-155742099,0,34304551,865613008,18400309,25765973,-334343545,10,31076035,0,7862740⟩ 15352531 11790213:=by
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
  have hpos:(0:ℤ)<64:=by omega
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
  have bad:0≤ -1-((1000051000)*(i-b)+(899091925)*b+(-1008575647)*v+(212592741)*k+(607543842)*(r-u)+(-820132303)*e+(-155742099)*(w-u)+(34304551)*c+(18400309)*p+(25765973)*T+(10)*z+(31076035)*L+(7862740)*yT+11790213*yV+15352531*yW):=by clear * - contra;omega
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
       ·linarith only[un,ut,bi,ii,lim,cz,gap,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,bi,ii,hiv,lim,cz,uv,lf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
       ·linarith only[un,ut,bi,ii,lim,cz,lf,bad,zpay,zero67plus,zero67,zp,ez,ezr,zeroC]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,bi,en,lim,cz,lf,bad,za,zero67,zp,ez,ezr,erz,zeroC]
        ·linarith only[ut,bi,hiv,en,cz,hz,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[un,ut,bi,ii,lim,cz,lf,bad,zpay,zero67plus,zero67,zp,ez,ezr,zeroC]
       ·linarith only[un,ut,bi,ii,en,lim,cz,lf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,bi,ii,lim,cz,gap,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,bi,en,lim,cz,lf,bad,za,zero67,zp,ez,ezr,erz,zeroC]
        ·linarith only[ut,bi,hiv,en,cz,hz,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,en,lim,cz,fixed,lf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,rn,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,bi,ii,lim,cz,gap,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,bi,hiv,en,cz,hz,fixed,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,bi,en,lim,cz,lf,bad,za,zero67,zp,ez,ezr,erz,zeroC]
        ·linarith only[ut,bi,hiv,en,cz,hz,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
    ·rcases hv with hv|hv
     ·rcases fZ with fZ|fZ
      ·rcases zpay with zpay|zpay|zpay
       ·linarith only[fZ,zpay]
       ·linarith only[ut,bi,nv,en,cz,tight,gap,pn,lf,bad,fZ,zpay,zp,ez,zeroC]
       ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
        ·linarith only[fZ,zero67]
        ·linarith only[un,ut,bi,ii,eu,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
        ·linarith only[ut,bi,ii,lim,cz,hv,gap,lf,bad,fZ,zero67,zp,ezr,erz,zeroC]
        ·linarith only[un,ut,bi,ii,nv,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,bi,an,cz,hv,tight,gap,au,lf,bad,zero67,zp,ez,erz,zeroC]
        ·linarith only[un,ut,bi,ii,nv,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[un,ut,bi,ii,nv,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[fixed,fZ]
     ·rcases zpay with zpay|zpay|zpay
      ·linarith only[fixed,zpay]
      ·linarith only[nv,en,hv,tight,gap,zpay,ez,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,bi,nv,rn,lim,cz,hv,lf,bad,zpay,zero67,zp,ezr,zeroC]
       ·linarith only[un,ut,bi,ii,en,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[un,ut,bi,ii,nv,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,hiv,en,cz,hv,tight,gap,au,lf,bad,zero67,zp,erz,zeroC]
       ·linarith only[un,ut,bi,ii,nv,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[un,ut,bi,ii,nv,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[bi,nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
    ·rcases lt_or_ge (i) (1) with csplit0|csplit0
     ·linarith only[bi,nv,rn,cz,hz,tight,floor,fixed67,lf,bad,zp,ezr,erz,zeroC,csplit0]
     ·rcases lt_or_ge ((T/4)) (35) with csplit1|csplit1
      ·linarith only[bi,nv,rn,cz,hz,tight,tu,fixed67,lf,bad,zp,ezr,erz,zeroC,csplit0,csplit1]
      ·linarith only[bi,nv,rn,cz,hz,tight,tu,floor,lf,bad,zp,ez,ezr,erz,zeroC,csplit1]
  ·rcases fixed with fixed|fixed
   ·rcases gap with gap|gap
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[ut,bi,nv,en,cz,tight,pn,fixed,lf,bad,zpay,zp,ez,erz,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,bi,ii,lim,cz,gap,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,bi,nv,hiv,en,lim,cz,fixed,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,rn,lim,cz,lf,bad,zero67,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,en,cz,tight,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[ut,bi,nv,en,cz,tight,gap,pn,fixed,lf,bad,zpay,zp,ez,zeroC]
     ·rcases za with za|za|za
      ·linarith only[fixed,za]
      ·linarith only[un,ut,bi,ii,eu,lim,cz,lf,bad,zpay,za,zp,ez,ezr,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,bi,ii,eu,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,bi,ii,en,lim,cz,gap,fixed,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,ii,nv,rn,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,en,cz,tight,gap,uv,lf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,ii,nv,rn,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,ii,nv,rn,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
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
  have hpos:(0:ℤ)<64:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  simp only[jetSpec72,skipSpec] at wv
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fyU:-6*64≤yW∨ -6*64+4*(k-r+w)≤yW:=by clear * - wu;omega
  have fyV:-4*64≤yV:=by clear * - wv;omega
  have f0x:2*64≤g∨4*(k-r+w)≤64-1∨64+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000051000)*(i-b)+(899091925)*b+(-1008575647)*v+(212592741)*k+(607543842)*(r-u)+(-820132303)*e+(-155742099)*(w-u)+(34304551)*c+(865613008)*e+(18400309)*p+(25765973)*T+(-334343545)*g+(10)*z+(31076035)*L+(7862740)*yT+11790213*yV+15352531*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uk,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,cz,we,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,bi,ii,hiv,cz,we,isrc,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[un,ut,bi,so,ii,hiv,cz,isrc,au,uk,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,bi,so,hiv,cz,we,isrc,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·rcases fx with fx|fx|fx
     ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
     ·linarith only[fx,fy]
     ·linarith only[fx,fy]
    ·rcases fx with fx|fx|fx
     ·linarith only[fx,fy]
     ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,bad,gh,ff,fx,zp,fy,fyU,fyV]
     ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
    ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·rcases fx with fx|fx|fx
     ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
     ·linarith only[fx,fy]
     ·linarith only[fx,fy]
    ·rcases fx with fx|fx|fx
     ·linarith only[fx,fy]
     ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,bad,gh,ff,fx,zp,fy,fyU,fyV]
     ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
    ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[un,ut,bi,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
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
  have hpos:(0:ℤ)<64:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have cdiv:c=128*(c/128)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000051000)*(i-b)+(899091925)*b+(-1008575647)*v+(212592741)*k+(607543842)*(r-u)+(-820132303)*e+(-155742099)*(w-u)+(34304551)*c+(865613008)*e+(18400309)*p+(25765973)*T+(-334343545)*g+(10)*z+(31076035)*L+(7862740)*yT+11790213*yV+15352531*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,so,ii,nv,rn,hs,an,en,cz,pn,au,bad,nw,zp,nm,ml,my,mz]
   ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,bad,gh,nw,zp,nm,ml,mz]
   ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,bad,gh,nw,zp,nm,mz]
   ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,bad,gh,nw,zp,nm,ml,mz]
   ·rcases my with my|my
    ·linarith only[ut,nb,so,rn,en,pn,au,uv,floor,bad,rb,cm,nw,zp,nm,ml,my,mz]
    ·linarith only[ut,nb,so,ii,rn,an,en,cz,pn,au,bad,rb,gh,nw,zp,nm,my,mz]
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
     ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
      ·linarith only[cm,cdiv,mz,csplit0]
      ·linarith only[un,ut,nb,so,ii,isrc,pn,ue,bad,cdiv,nw,zp,nm,mg,my,mz,csplit0]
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
  have hpos:(0:ℤ)<64:=by omega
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
  have dbl:g≤64∨3*64≤g∨4*(k-r+w)≤9*64∨4*(k-r+w)=10*64∧0≤L∨11*64≤4*(k-r+w):=by clear * - hb2 hg bucket;omega
  have trp:g≤2*64∨4*64≤g∨4*(k-r+w)≤15*64∨4*(k-r+w)=16*64∧0≤L∧ -64≤xT∨17*64≤4*(k-r+w):=by clear * - hb3 hg bucket;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000051000)*(i-b)+(899091925)*b+(-1008575647)*v+(212592741)*k+(607543842)*(r-u)+(-820132303)*e+(-155742099)*(w-u)+(34304551)*c+(865613008)*e+(18400309)*p+(25765973)*T+(-334343545)*g+(10)*z+(31076035)*L+(7862740)*yT+11790213*yV+15352531*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases lt_or_ge ((g/64)) (4) with csplit1|csplit1
   ·rcases dbl with dbl|dbl|dbl|dbl|dbl
    ·linarith only[dbl,ma]
    ·rcases trp with trp|trp|trp|trp|trp
     ·linarith only[dbl,trp]
     ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
     ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,bad,cm,dbl,trp,zp,ma]
     ·linarith only[ut,bi,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
     ·rcases fixed with fixed|fixed
      ·rcases lit0 with lit0|lit0|lit0
       ·linarith only[fixed,lit0]
       ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
       ·linarith only[ut,bi,ii,eu,we,w2,w5,pn,fixed,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·linarith only[bi,nv,en,we,w2,w5,pn,floor,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit1]
       ·rcases hv with hv|hv
        ·linarith only[bi,hv,we,w5,pn,au,floor,fixed,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit1]
        ·linarith only[nv,hv,au,csplit0]
    ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,bad,cm,dbl,zp,ma]
    ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,bad,cm,dbl,zp,ma]
    ·rcases lt_or_ge ((c/128)) (1) with csplit5|csplit5
     ·linarith only[cm,cdiv,ma,csplit5]
     ·rcases lit0 with lit0|lit0|lit0
      ·rcases fixed with fixed|fixed
       ·linarith only[fixed,lit0]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[fixed67,lit0]
        ·rcases lt_or_ge (u) (1) with csplit0|csplit0
         ·rcases lt_or_ge ((g/64)) (3) with csplit3|csplit3
          ·linarith only[bi,nv,en,we,w2,w5,floor,fixed67,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit0,csplit3,csplit5]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit3]
           ·linarith only[nb,so,ii,nv,an,en,we,w2,pn,au,lit0,lf,bad,cm,trp,zp,ma]
           ·linarith only[nb,so,ii,nv,an,en,we,pn,au,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit3]
           ·linarith only[bi,so,ii,nv,en,we,w2,pn,au,lit0,bad,cm,trp,zp,ma,csplit0]
           ·linarith only[bi,nv,en,we,w2,w5,pn,floor,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit1]
         ·rcases hv with hv|hv
          ·rcases lt_or_ge ((g/64)) (3) with csplit3|csplit3
           ·linarith only[bi,ii,en,hv,we,w5,pn,au,fixed67,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit0,csplit3,csplit5]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit3]
            ·linarith only[nb,so,ii,nv,an,en,we,w2,pn,au,lit0,lf,bad,cm,trp,zp,ma]
            ·linarith only[ut,nb,so,ii,nv,en,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit3]
            ·linarith only[ut,so,ii,en,we,w2,w5,pn,au,fixed,bad,cm,trp,zp,ma,csplit0]
            ·linarith only[bi,hv,we,w5,pn,au,floor,fixed,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit1]
          ·linarith only[nv,hv,au,csplit0]
      ·rcases fixed with fixed|fixed
       ·rcases lt_or_ge ((g/64)) (3) with csplit3|csplit3
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases lt_or_ge (e) (1) with csplit6|csplit6
          ·linarith only[ut,bi,ii,nv,we,w2,au,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit3,csplit6,csplit5]
          ·rcases lt_or_ge (i) (1) with csplit2|csplit2
           ·linarith only[ut,bi,we,w2,w5,au,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit3,csplit6,csplit2,csplit5]
           ·linarith only[ut,bi,nv,eu,we,w2,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit3,csplit2,csplit5]
         ·rcases lt_or_ge (i) (1) with csplit2|csplit2
          ·rcases lt_or_ge (e) (1) with csplit6|csplit6
           ·linarith only[ii,lit2,isrc,csplit6]
           ·linarith only[ut,bi,we,w2,w5,au,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit3,csplit2,csplit6,csplit5]
          ·linarith only[hiv,eu,lit2,csplit2]
         ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit3]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit3]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit3]
         ·linarith only[ut,bi,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
         ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
       ·rcases fixed67 with fixed67|fixed67
        ·rcases lt_or_ge (i) (1) with csplit2|csplit2
         ·rcases lt_or_ge ((g/64)) (3) with csplit3|csplit3
          ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,dbl,zp,ma,csplit2,csplit3]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit3]
           ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
           ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit3]
           ·linarith only[ut,so,ii,nv,an,en,we,w2,pn,au,fixed,bad,cm,trp,zp,ma]
           ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,trp,zp,ma,csplit2,csplit1]
         ·rcases lt_or_ge ((g/64)) (3) with csplit3|csplit3
          ·linarith only[ut,bi,nv,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit2,csplit3]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit3]
           ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
           ·linarith only[ut,nb,so,nv,an,we,pn,au,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2,csplit3]
           ·linarith only[ut,bi,so,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma,csplit2]
           ·linarith only[ut,bi,nv,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2,csplit1]
        ·rcases lt_or_ge ((g/64)) (3) with csplit3|csplit3
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·linarith only[bi,ii,nv,en,we,w2,w5,fixed67,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit3,csplit0,csplit5]
          ·linarith only[bi,ii,we,w5,au,uv,fixed67,lit0,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit3,csplit0,csplit5]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit3]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit3]
          ·linarith only[ut,so,ii,nv,an,en,we,w2,pn,au,fixed,bad,cm,trp,zp,ma]
          ·rcases hv with hv|hv
           ·linarith only[bi,en,hv,we,w2,w5,au,fixed67,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
           ·rcases lt_or_ge (u) (1) with csplit0|csplit0
            ·linarith only[bi,nv,en,hv,we,w2,w5,fixed67,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit1]
            ·linarith only[nv,hv,au,csplit0]
      ·rcases fixed with fixed|fixed
       ·rcases lt_or_ge ((g/64)) (3) with csplit3|csplit3
        ·rcases hv with hv|hv
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·rcases lt_or_ge (i) (1) with csplit2|csplit2
           ·linarith only[ut,bi,eu,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit3,csplit2,csplit5]
           ·linarith only[ut,bi,nv,eu,we,w2,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit3,csplit2,csplit5]
          ·rcases lt_or_ge (i) (1) with csplit2|csplit2
           ·linarith only[ut,bi,eu,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit3,csplit2,csplit5]
           ·linarith only[eu,hv,lit2,csplit2]
          ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit3]
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·rcases lt_or_ge (i) (1) with csplit2|csplit2
           ·rcases lt_or_ge (v) (1) with csplit7|csplit7
            ·rcases lt_or_ge (e) (1) with csplit6|csplit6
             ·linarith only[ut,bi,ii,hv,we,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit3,csplit7,csplit6,csplit5]
             ·linarith only[ut,bi,hv,we,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit3,csplit2,csplit7,csplit6,csplit5]
            ·linarith only[ut,bi,ii,eu,hv,we,w2,au,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit3,csplit7,csplit5]
           ·linarith only[ut,bi,hiv,eu,hv,we,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit3,csplit2,csplit5]
          ·rcases lt_or_ge (i) (1) with csplit2|csplit2
           ·rcases lt_or_ge (v) (1) with csplit7|csplit7
            ·rcases lt_or_ge (e) (1) with csplit6|csplit6
             ·linarith only[ii,lit2,csplit7,csplit6]
             ·linarith only[ut,bi,hv,we,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit3,csplit2,csplit7,csplit6,csplit5]
            ·linarith only[ut,bi,ii,eu,hv,we,w2,au,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit3,csplit7,csplit5]
           ·linarith only[hiv,eu,lit2,csplit2]
          ·linarith only[ut,bi,nv,en,hv,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit3]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit3]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit3]
         ·linarith only[ut,bi,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
         ·linarith only[ut,bi,ii,eu,we,w2,w5,pn,fixed,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases lt_or_ge ((g/64)) (3) with csplit3|csplit3
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit3]
          ·linarith only[bi,ii,nv,en,we,w2,w5,fixed67,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit0,csplit3,csplit5]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit3]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit3]
          ·linarith only[ut,so,ii,nv,an,en,we,w2,pn,au,fixed,bad,cm,trp,zp,ma]
          ·linarith only[bi,nv,we,w2,w5,pn,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit1]
        ·rcases hv with hv|hv
         ·rcases lt_or_ge ((g/64)) (3) with csplit3|csplit3
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[ut,fixed67,csplit0]
           ·linarith only[bi,en,hv,we,w5,au,fixed67,lit0,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit0,csplit3,csplit5]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit3]
           ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
           ·linarith only[ut,nb,so,ii,nv,en,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit3]
           ·linarith only[ut,so,ii,en,we,w2,w5,pn,au,fixed,bad,cm,trp,zp,ma,csplit0]
           ·linarith only[bi,hv,we,w5,pn,au,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit1]
         ·linarith only[nv,hv,au,csplit0]
   ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,gdiv,cm,zp,ma,csplit1]
  ·linarith only[ut,nb,so,nv,an,en,cz,wh,we,pn,au,bad,gh,zp,ma]
  ·linarith only[ut,nb,so,nv,an,en,cz,wh,we,pn,au,lf,bad,gh,zp,ma]
  ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,bad,gh,zp,ma]
  ·rcases lt_or_ge (w) (71) with csplit8|csplit8
   ·linarith only[un,ut,bi,so,ii,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit8]
   ·rcases lt_or_ge (i) (1) with csplit2|csplit2
    ·rcases lt_or_ge (u) (1) with csplit0|csplit0
     ·linarith only[ut,nb,so,nv,pn,lf,bad,cm,isrc,zp,ma,csplit8,csplit2,csplit0]
     ·linarith only[ut,nb,so,ii,nv,en,cz,we,pn,au,lf,bad,gh,zp,ma,csplit0]
    ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,lf,bad,isrc,zp,ma,csplit8,csplit2]
  ·rcases lt_or_ge (w) (77) with csplit11|csplit11
   ·linarith only[un,ut,bi,ii,hiv,cz,we,pn,au,bad,gh,isrc,zp,ma,csplit11]
   ·rcases lt_or_ge (k) (39) with csplit9|csplit9
    ·rcases lt_or_ge (i) (1) with csplit2|csplit2
     ·linarith only[nb,so,nv,an,we,gh,ma,csplit9,csplit2]
     ·rcases lt_or_ge (w) (78) with csplit10|csplit10
      ·linarith only[un,ut,bi,hiv,cz,we,pn,au,bad,gh,isrc,zp,ma,csplit2,csplit10]
      ·linarith only[ut,nb,so,nv,we,pn,au,bad,cm,isrc,zp,ma,csplit2,csplit10]
    ·rcases hv with hv|hv
     ·rcases fixed with fixed|fixed
      ·linarith only[ut,bi,ii,en,hv,pn,fixed,bad,cm,zp,ma,csplit9,csplit11]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·linarith only[bi,ii,en,hv,we,pn,fixed,bad,cm,zp,ma,csplit9,csplit11,csplit0]
       ·linarith only[ut,nb,so,ii,en,cz,we,pn,au,bad,gh,zp,ma,csplit9,csplit0]
     ·linarith only[hv,we,ma,csplit11]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (k) (42) with csplit12|csplit12
    ·rcases lt_or_ge (i) (1) with csplit2|csplit2
     ·linarith only[nb,so,nv,an,we,gh,ma,csplit12,csplit2]
     ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit2]
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (((r-e)/2)) (23) with csplit13|csplit13
      ·linarith only[ut,bi,ii,an,cz,stepR,hv,we,pn,au,lf,bad,gh,zp,ma,csplit12,csplit13]
      ·linarith only[ut,nb,so,ii,en,stepR,hv,pn,fixed,lf,bad,cm,zp,ma,csplit13]
     ·rcases lt_or_ge (u) (1) with csplit0|csplit0
      ·rcases lt_or_ge ((T/4)) (1) with csplit4|csplit4
       ·linarith only[bi,ii,en,hv,we,au,tu,fixed,lf,bad,cm,zp,ma,csplit12,csplit0,csplit4]
       ·linarith only[un,bi,ii,en,cz,hv,we,pn,au,tu,lf,bad,gh,zp,ma,csplit12,csplit4]
      ·linarith only[ut,nb,so,ii,nv,en,cz,we,pn,au,lf,bad,gh,zp,ma,csplit0]
   ·linarith only[ut,nb,so,ii,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma]
  ·rcases fixed with fixed|fixed
   ·rcases lit0 with lit0|lit0|lit0
    ·linarith only[fixed,lit0]
    ·rcases lt_or_ge (w) (86) with csplit19|csplit19
     ·rcases lt_or_ge (e) (1) with csplit6|csplit6
      ·linarith only[un,ut,bi,ii,cz,we,au,lit0,bad,gh,isrc,zp,ma,csplit6,csplit19]
      ·linarith only[un,ut,bi,ii,cz,we,w2,au,lit0,bad,gh,zp,ma,csplit6,csplit19]
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (e) (1) with csplit6|csplit6
       ·linarith only[ut,bi,ii,we,fixed,lit0,lit2,bad,cm,isrc,zp,ma,csplit6,csplit19]
       ·rcases lt_or_ge (i) (1) with csplit2|csplit2
        ·rcases hv with hv|hv
         ·rcases lt_or_ge (k) (54) with csplit21|csplit21
          ·linarith only[w5,ma,csplit6,csplit2,csplit19,csplit21]
          ·linarith only[ut,bi,ii,hv,we,fixed,lit0,bad,cm,zp,ma,csplit6,csplit19,csplit21]
         ·linarith only[hv,we,w5,ma,csplit6,csplit2,csplit19]
        ·rcases lt_or_ge (p) (159) with csplit28|csplit28
         ·linarith only[ut,bi,nv,hiv,eu,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit28]
         ·linarith only[ut,bi,hiv,eu,we,fixed,lit2,bad,cm,zp,ma,csplit2,csplit19,csplit28]
      ·rcases lt_or_ge (i) (1) with csplit2|csplit2
       ·rcases lt_or_ge (e) (1) with csplit6|csplit6
        ·linarith only[ii,lit2,isrc,csplit6]
        ·rcases hv with hv|hv
         ·rcases lt_or_ge (k) (54) with csplit21|csplit21
          ·linarith only[w5,ma,csplit2,csplit6,csplit19,csplit21]
          ·linarith only[ut,bi,ii,hv,we,fixed,lit0,bad,cm,zp,ma,csplit6,csplit19,csplit21]
         ·linarith only[hv,we,w5,ma,csplit2,csplit6,csplit19]
       ·linarith only[hiv,eu,lit2,csplit2]
      ·linarith only[ut,bi,nv,en,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (w) (86) with csplit19|csplit19
      ·linarith only[un,ut,bi,ii,eu,cz,hv,we,au,lit0,bad,gh,zp,ma,csplit19]
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lit10 with lit10|lit10|lit10|lit10
        ·linarith only[fixed,lit10]
        ·rcases lt_or_ge (i) (1) with csplit2|csplit2
         ·linarith only[we,w5,lit10,lit2,ma,csplit2,csplit19]
         ·rcases lt_or_ge (p) (159) with csplit28|csplit28
          ·linarith only[hiv,eu,hv,we,lit0,lit10,lit2,ma,csplit28]
          ·linarith only[ut,bi,eu,hv,we,fixed,lit2,bad,cm,zp,ma,csplit2,csplit19,csplit28]
        ·rcases lt_or_ge (e) (1) with csplit6|csplit6
         ·linarith only[ut,bi,ii,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit6,csplit19]
         ·rcases lt_or_ge (i) (1) with csplit2|csplit2
          ·linarith only[ut,bi,hv,we,w5,fixed,lit10,bad,cm,zp,ma,csplit6,csplit2,csplit19]
          ·linarith only[ut,bi,eu,hv,we,fixed,lit10,lit2,bad,cm,zp,ma,csplit2,csplit19]
        ·rcases lt_or_ge (i) (1) with csplit2|csplit2
         ·rcases lt_or_ge (e) (1) with csplit6|csplit6
          ·linarith only[ut,bi,ii,hv,we,fixed,lit10,lit2,bad,cm,zp,ma,csplit6,csplit19]
          ·rcases lt_or_ge (k) (54) with csplit21|csplit21
           ·linarith only[w5,ma,csplit2,csplit6,csplit19,csplit21]
           ·linarith only[ut,bi,ii,eu,hv,we,fixed,lit10,bad,cm,zp,ma,csplit19,csplit21]
         ·linarith only[ut,bi,eu,hv,we,fixed,lit10,lit2,bad,cm,zp,ma,csplit2,csplit19]
       ·rcases lit10 with lit10|lit10|lit10|lit10
        ·linarith only[fixed,lit10]
        ·rcases lt_or_ge (i) (1) with csplit2|csplit2
         ·linarith only[hv,we,w5,lit10,lit2,ma,csplit2,csplit19]
         ·linarith only[eu,hv,lit2,csplit2]
        ·rcases lt_or_ge (i) (1) with csplit2|csplit2
         ·rcases lt_or_ge (e) (1) with csplit6|csplit6
          ·linarith only[ii,hv,lit2,csplit6]
          ·linarith only[ut,bi,hv,we,w5,fixed,lit10,bad,cm,zp,ma,csplit2,csplit6,csplit19]
         ·linarith only[eu,hv,lit2,csplit2]
        ·rcases lt_or_ge (i) (1) with csplit2|csplit2
         ·rcases lt_or_ge (e) (1) with csplit6|csplit6
          ·linarith only[ii,hv,lit2,csplit6]
          ·rcases lt_or_ge (k) (54) with csplit21|csplit21
           ·linarith only[w5,ma,csplit2,csplit19,csplit6,csplit21]
           ·linarith only[ut,bi,ii,eu,hv,we,fixed,lit10,bad,cm,zp,ma,csplit19,csplit21]
         ·linarith only[eu,hv,lit2,csplit2]
       ·linarith only[ut,bi,nv,en,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
     ·rcases lt_or_ge (v) (1) with csplit7|csplit7
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit2|csplit2
        ·rcases lt_or_ge (e) (1) with csplit6|csplit6
         ·linarith only[ut,bi,ii,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit7,csplit6]
         ·rcases lt_or_ge (k) (54) with csplit21|csplit21
          ·linarith only[hv,we,w5,ma,csplit2,csplit6,csplit21]
          ·linarith only[ut,bi,ii,eu,hv,we,fixed,lit0,bad,cm,zp,ma,csplit7,csplit21]
        ·rcases lt_or_ge (p) (159) with csplit28|csplit28
         ·linarith only[hiv,eu,hv,we,lit0,lit2,ma,csplit2,csplit28]
         ·linarith only[ut,bi,hiv,eu,hv,we,fixed,lit2,bad,cm,zp,ma,csplit2,csplit28]
       ·rcases lt_or_ge (i) (1) with csplit2|csplit2
        ·rcases lt_or_ge (e) (1) with csplit6|csplit6
         ·linarith only[ii,lit2,csplit7,csplit6]
         ·rcases lt_or_ge (k) (54) with csplit21|csplit21
          ·linarith only[hv,we,w5,ma,csplit2,csplit6,csplit21]
          ·linarith only[ut,bi,ii,eu,hv,we,fixed,lit0,bad,cm,zp,ma,csplit7,csplit21]
        ·linarith only[hiv,eu,lit2,csplit2]
       ·linarith only[ut,bi,nv,en,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
      ·linarith only[ut,bi,ii,eu,hv,we,w2,fixed,lit0,bad,cm,zp,ma,csplit7]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[bi,nv,an,en,w2,w5,au,fixed,fixed67,bad,cm,isrc,zp,ma]
    ·rcases lt_or_ge (k) (53) with csplit24|csplit24
     ·linarith only[nv,hiv,w2,w5,isrc,ma,csplit24]
     ·rcases lt_or_ge (u) (1) with csplit0|csplit0
      ·rcases lt_or_ge (w) (86) with csplit19|csplit19
       ·rcases lt_or_ge ((T/4)) (24) with csplit22|csplit22
        ·linarith only[un,bi,ii,an,cz,we,au,tu,fixed67,bad,gh,isrc,zp,ma,csplit19,csplit22]
        ·linarith only[un,bi,ii,an,cz,we,au,tu,floor,bad,gh,isrc,zp,ma,csplit19,csplit22]
       ·rcases lt_or_ge (i) (1) with csplit2|csplit2
        ·rcases lt_or_ge (e) (1) with csplit6|csplit6
         ·rcases lt_or_ge (k) (54) with csplit21|csplit21
          ·rcases lt_or_ge (((r-e)/2)) (22) with csplit16|csplit16
           ·linarith only[nv,stepR,w2,csplit2,csplit6,csplit19,csplit16]
           ·linarith only[nv,stepR,w5,isrc,ma,csplit2,csplit21,csplit16]
          ·linarith only[bi,ii,we,floor,fixed67,bad,cm,isrc,zp,ma,csplit0,csplit6,csplit19,csplit21]
         ·rcases lt_or_ge (k) (54) with csplit21|csplit21
          ·linarith only[nv,w2,w5,ma,csplit2,csplit6,csplit21]
          ·rcases hv with hv|hv
           ·linarith only[bi,ii,an,hv,we,au,floor,fixed67,bad,cm,zp,ma,csplit6,csplit21]
           ·linarith only[hv,we,w5,ma,csplit2,csplit6,csplit19]
        ·rcases lt_or_ge ((T/4)) (25) with csplit17|csplit17
         ·linarith only[un,bi,hiv,we,au,tu,fixed67,bad,cm,isrc,zp,ma,csplit17,csplit2,csplit24]
         ·rcases hv with hv|hv
          ·linarith only[bi,hv,we,floor,fixed67,bad,cm,isrc,zp,ma,csplit0,csplit24,csplit2,csplit19]
          ·rcases tv with tv|tv
           ·linarith only[un,tu,tv,csplit17]
           ·linarith only[bi,hv,we,tv,floor,fixed67,bad,cm,isrc,zp,ma,csplit0,csplit24,csplit2]
      ·rcases lt_or_ge (i) (1) with csplit2|csplit2
       ·rcases lt_or_ge (k) (54) with csplit21|csplit21
        ·linarith only[nv,en,we,w5,au,ma,csplit0,csplit2,csplit21]
        ·linarith only[bi,ii,we,au,uv,floor,fixed67,bad,cm,isrc,zp,ma,csplit0,csplit21]
       ·linarith only[bi,we,au,uv,floor,fixed67,bad,cm,isrc,zp,ma,csplit0,csplit2,csplit24]
  ·rcases fixed with fixed|fixed
   ·rcases lit0 with lit0|lit0|lit0
    ·linarith only[fixed,lit0]
    ·linarith only[ut,bi,ii,we,w2,w5,au,uv,lit0,lf,bad,cm,isrc,zp,ma]
    ·linarith only[ut,bi,hiv,eu,we,w2,w5,uv,fixed,lit0,lf,bad,cm,zp,ma]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[bi,nv,an,en,w2,w5,au,fixed,fixed67,lf,bad,cm,isrc,zp,ma]
    ·rcases lt_or_ge (i) (1) with csplit2|csplit2
     ·rcases lt_or_ge (u) (1) with csplit0|csplit0
      ·rcases lt_or_ge (((r-e)/2)) (22) with csplit16|csplit16
       ·rcases lt_or_ge (w) (86) with csplit19|csplit19
        ·linarith only[bi,ii,an,en,cz,we,w2,au,floor,fixed67,lf,bad,gh,zp,ma,csplit19]
        ·linarith only[eu,stepR,w5,ma,csplit2,csplit19,csplit16]
       ·rcases lt_or_ge ((T/4)) (54) with csplit29|csplit29
        ·rcases lt_or_ge ((T/4)) (53) with csplit31|csplit31
         ·linarith only[bi,ii,en,stepR,we,w5,tu,fixed67,lf,bad,cm,isrc,zp,ma,csplit0,csplit31,csplit16]
         ·rcases lt_or_ge (k) (70) with csplit32|csplit32
          ·linarith only[bi,en,stepR,we,w5,tu,floor,lf,bad,cm,isrc,zp,ma,csplit0,csplit31,csplit32,csplit16]
          ·linarith only[bi,ii,we,w2,au,tu,fixed67,lf,bad,cm,isrc,zp,ma,csplit0,csplit29,csplit32]
        ·linarith only[bi,ii,stepR,we,w2,w5,tu,floor,lf,bad,cm,isrc,zp,ma,csplit0,csplit29,csplit16]
      ·rcases lt_or_ge (e) (1) with csplit6|csplit6
       ·rcases lt_or_ge (k) (70) with csplit32|csplit32
        ·linarith only[nv,en,we,w5,au,ma,csplit0,csplit2,csplit32]
        ·linarith only[bi,ii,we,au,uv,floor,fixed67,lf,bad,cm,isrc,zp,ma,csplit0,csplit32]
       ·linarith only[bi,we,w5,au,uv,floor,fixed67,lf,bad,cm,zp,ma,csplit0,csplit2,csplit6]
     ·rcases lt_or_ge (u) (1) with csplit0|csplit0
      ·rcases lt_or_ge ((T/4)) (57) with csplit33|csplit33
       ·rcases lt_or_ge (w) (87) with csplit20|csplit20
        ·linarith only[bi,nv,we,w2,tu,fixed67,lf,bad,cm,isrc,zp,ma,csplit0,csplit2,csplit33,csplit20]
        ·linarith only[bi,hiv,we,w5,floor,fixed67,lf,bad,cm,isrc,zp,ma,csplit0,csplit2,csplit20]
       ·linarith only[bi,nv,hiv,we,w2,w5,tu,floor,lf,bad,cm,isrc,zp,ma,csplit0,csplit33]
      ·linarith only[bi,hiv,we,w5,au,floor,fixed67,lf,bad,cm,isrc,zp,ma,csplit0,csplit2]
  ·rcases fixed with fixed|fixed
   ·rcases lit0 with lit0|lit0|lit0
    ·linarith only[fixed,lit0]
    ·linarith only[ut,bi,en,we,w2,w5,au,fixed,lit0,lf,bad,cm,isrc,zp,ma]
    ·linarith only[ut,bi,hiv,we,w2,w5,au,uv,fixed,lit0,lf,bad,cm,zp,ma]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[bi,nv,an,en,w2,w5,au,fixed,fixed67,lf,bad,cm,isrc,zp,ma]
    ·linarith only[bi,nv,en,we,w2,w5,au,floor,fixed67,lf,bad,cm,isrc,zp,ma]

set_option maxHeartbeats 85000000 in
theorem quoteT641emidx72 : TriEligible72 .e .psi 64 ⟨1000051000,1000051000,-1411854160,229469013,681769868,-911234601,-181125308,0,48330094,1412079780,20364356,29265576,-368386278,10,34494751,0,9696930⟩ 16190533 11498249:=by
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
  have hpos:(0:ℤ)<64:=by omega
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
  have bad:0≤ -1-((1000051000)*(i-b)+(1000051000)*b+(-1411854160)*v+(229469013)*k+(681769868)*(r-u)+(-911234601)*e+(-181125308)*(w-u)+(48330094)*c+(20364356)*p+(29265576)*T+(10)*z+(34494751)*L+(9696930)*yT+11498249*yV+16190533*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,nb,so,ii,hs,cz,gap,pn,bad,zp,ezr,erz,zeroC]
   ·linarith only[un,ut,ii,nv,cz,gap,pn,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fixed,zpay]
    ·linarith only[ut,nv,en,cz,hz,tight,pn,fixed,lf,bad,zpay,zp,ez,zeroC]
    ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
     ·linarith only[fixed,zero67plus]
     ·linarith only[un,ut,ii,en,lim,cz,lf,bad,zpay,zero67plus,zp,ez,ezr,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,ii,en,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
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
      ·linarith only[un,ut,ii,en,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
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
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
    ·linarith only[nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fixed,zpay]
    ·linarith only[ut,nv,en,cz,tight,pn,fixed,lf,bad,zpay,zp,ez,erz,zeroC]
    ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
     ·linarith only[fixed,zero67]
     ·linarith only[un,ut,ii,en,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
     ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,cz,tight,lf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
    ·linarith only[nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·linarith only[ut,nv,en,cz,fixed,lf,bad,rb,zp,ez,ezr,erz,zeroC]
   ·linarith only[nv,rn,en,cz,tight,floor,fixed,lf,bad,zp,ez,ezr,erz,zeroC]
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
  have hpos:(0:ℤ)<64:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  simp only[jetSpec72,skipSpec] at wv
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fyU:-6*64≤yW∨ -6*64+4*(k-r+w)≤yW:=by clear * - wu;omega
  have fyV:-4*64≤yV:=by clear * - wv;omega
  have f0x:2*64≤g∨4*(k-r+w)≤64-1∨64+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000051000)*(i-b)+(1000051000)*b+(-1411854160)*v+(229469013)*k+(681769868)*(r-u)+(-911234601)*e+(-181125308)*(w-u)+(48330094)*c+(1412079780)*e+(20364356)*p+(29265576)*T+(-368386278)*g+(10)*z+(34494751)*L+(9696930)*yT+11498249*yV+16190533*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uk,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,en,cz,we,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,ii,hiv,cz,we,isrc,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,au,uk,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,ii,hiv,cz,we,isrc,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·rcases fx with fx|fx|fx
     ·linarith only[ut,nb,so,ii,an,en,cz,isrc,pn,au,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
     ·linarith only[fx,fy]
     ·linarith only[fx,fy]
    ·rcases fx with fx|fx|fx
     ·linarith only[fx,fy]
     ·linarith only[ut,nb,so,ii,an,en,cz,isrc,pn,au,bad,gh,ff,fx,zp,fy,fyU,fyV]
     ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·rcases fx with fx|fx|fx
     ·linarith only[ut,nb,so,ii,an,en,cz,isrc,pn,au,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
     ·linarith only[fx,fy]
     ·linarith only[fx,fy]
    ·rcases fx with fx|fx|fx
     ·linarith only[fx,fy]
     ·linarith only[ut,nb,so,ii,an,en,cz,isrc,pn,au,bad,gh,ff,fx,zp,fy,fyU,fyV]
     ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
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
  have hpos:(0:ℤ)<64:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have cdiv:c=128*(c/128)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000051000)*(i-b)+(1000051000)*b+(-1411854160)*v+(229469013)*k+(681769868)*(r-u)+(-911234601)*e+(-181125308)*(w-u)+(48330094)*c+(1412079780)*e+(20364356)*p+(29265576)*T+(-368386278)*g+(10)*z+(34494751)*L+(9696930)*yT+11498249*yV+16190533*yW):=by clear * - contra;omega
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
    ·linarith only[nb,so,an,en,cz,isrc,pn,au,floor,bad,rb,gh,nw,zp,nm,ml,my,mz]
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
     ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
      ·linarith only[cm,cdiv,mz,csplit0]
      ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,cdiv,nw,zp,nm,mg,my,mz,csplit0]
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
  have hpos:(0:ℤ)<64:=by omega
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
  have dbl:g≤64∨3*64≤g∨4*(k-r+w)≤9*64∨4*(k-r+w)=10*64∧0≤L∨11*64≤4*(k-r+w):=by clear * - hb2 hg bucket;omega
  have trp:g≤2*64∨4*64≤g∨4*(k-r+w)≤15*64∨4*(k-r+w)=16*64∧0≤L∧ -64≤xT∨17*64≤4*(k-r+w):=by clear * - hb3 hg bucket;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000051000)*(i-b)+(1000051000)*b+(-1411854160)*v+(229469013)*k+(681769868)*(r-u)+(-911234601)*e+(-181125308)*(w-u)+(48330094)*c+(1412079780)*e+(20364356)*p+(29265576)*T+(-368386278)*g+(10)*z+(34494751)*L+(9696930)*yT+11498249*yV+16190533*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[fixed67,lit0]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge ((g/64)) (4) with csplit1|csplit1
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[dbl,ma]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[dbl,trp]
         ·linarith only[nb,so,ii,nv,an,en,we,w2,pn,au,lit0,lf,bad,cm,trp,zp,ma]
         ·linarith only[un,nb,so,ii,an,en,we,pn,au,fixed,lf,bad,cm,dbl,trp,zp,ma]
         ·linarith only[nb,so,ii,nv,en,we,w2,pn,au,lit0,bad,cm,dbl,trp,zp,ma]
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·linarith only[nv,en,we,w2,w5,pn,floor,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit1]
          ·linarith only[en,hv,we,w5,au,floor,fixed,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit1]
        ·linarith only[un,nb,so,ii,an,en,we,pn,au,fixed,lf,bad,cm,dbl,zp,ma]
        ·linarith only[un,nb,so,ii,an,en,we,pn,au,fixed,bad,cm,dbl,zp,ma]
        ·rcases lt_or_ge ((c/128)) (1) with csplit5|csplit5
         ·linarith only[cm,cdiv,ma,csplit5]
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·rcases lt_or_ge ((g/64)) (3) with csplit2|csplit2
           ·linarith only[ii,nv,en,we,w2,w5,pn,fixed67,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit0,csplit2,csplit5]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit2]
            ·linarith only[nb,so,ii,nv,an,en,we,w2,pn,au,lit0,lf,bad,cm,trp,zp,ma]
            ·linarith only[nb,so,ii,an,en,hv,we,pn,au,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit2]
            ·linarith only[nb,so,ii,nv,en,we,w2,pn,au,lit0,bad,cm,trp,zp,ma,csplit0]
            ·linarith only[nv,en,we,w2,w5,pn,floor,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit1]
          ·rcases lt_or_ge ((g/64)) (3) with csplit2|csplit2
           ·linarith only[ii,hv,we,w5,pn,au,fixed67,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit0,csplit2,csplit5]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit2]
            ·linarith only[nb,so,ii,nv,an,en,we,w2,pn,au,lit0,lf,bad,cm,trp,zp,ma]
            ·linarith only[ut,nb,so,ii,nv,en,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit2]
            ·linarith only[ut,nb,so,ii,en,we,w2,w5,pn,au,bad,cm,trp,zp,ma,csplit0]
            ·linarith only[en,hv,we,w5,au,floor,fixed,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit1]
       ·linarith only[nb,so,ii,nv,an,en,we,w2,pn,au,lit0,lf,bad,gdiv,cm,zp,ma,csplit1]
      ·rcases tv with tv|tv
       ·linarith only[tv,lit0]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases lt_or_ge ((g/64)) (4) with csplit1|csplit1
         ·rcases dbl with dbl|dbl|dbl|dbl|dbl
          ·linarith only[dbl,ma]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[dbl,trp]
           ·linarith only[nb,so,ii,an,en,hv,we,w2,pn,au,fixed67,lf,bad,cm,trp,zp,ma]
           ·linarith only[nb,so,ii,an,en,hv,we,pn,au,fixed67,lf,bad,cm,dbl,trp,zp,ma]
           ·linarith only[nb,so,ii,an,en,hv,we,w2,pn,au,fixed67,bad,cm,trp,zp,ma]
           ·linarith only[ii,nv,en,hv,w2,w5,pn,fixed67,lf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit1]
          ·linarith only[nb,so,ii,an,en,hv,we,pn,au,fixed67,lf,bad,cm,dbl,zp,ma]
          ·linarith only[ii,en,hv,we,pn,au,tv,fixed67,bad,cm,dbl,zp,ma]
          ·rcases lt_or_ge ((c/128)) (1) with csplit5|csplit5
           ·linarith only[cm,cdiv,ma,csplit5]
           ·rcases lt_or_ge ((g/64)) (3) with csplit2|csplit2
            ·linarith only[ii,nv,en,hv,w2,w5,pn,fixed67,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit0,csplit5]
            ·rcases trp with trp|trp|trp|trp|trp
             ·linarith only[gdiv,trp,csplit2]
             ·linarith only[nb,so,ii,an,en,hv,we,w2,pn,au,fixed67,lf,bad,cm,trp,zp,ma]
             ·linarith only[ii,en,hv,we,pn,au,tv,fixed67,lf,bad,gdiv,cm,trp,zp,ma,csplit2]
             ·linarith only[nb,so,ii,an,en,hv,we,w2,pn,au,fixed67,bad,cm,trp,zp,ma]
             ·linarith only[ii,nv,en,hv,w2,w5,pn,fixed67,lf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit1]
         ·linarith only[ii,en,hv,we,w2,pn,au,tv,fixed67,lf,bad,gdiv,cm,zp,ma,csplit1]
        ·linarith only[nv,hv,au,csplit0]
   ·rcases lt_or_ge ((g/64)) (4) with csplit1|csplit1
    ·rcases dbl with dbl|dbl|dbl|dbl|dbl
     ·linarith only[dbl,ma]
     ·rcases trp with trp|trp|trp|trp|trp
      ·linarith only[dbl,trp]
      ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
      ·linarith only[ut,nb,so,ii,an,en,we,pn,au,lf,bad,cm,isrc,dbl,trp,zp,ma]
      ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
      ·rcases fixed with fixed|fixed
       ·rcases lt_or_ge (e) (1) with csplit7|csplit7
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·linarith only[ut,ii,en,we,w2,au,fixed,lit0,lit2,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
         ·linarith only[ii,lit2,isrc,csplit7]
         ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
        ·linarith only[ut,nv,we,w2,w5,pn,fixed,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit7,csplit1]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
        ·linarith only[ii,en,we,w2,w5,au,fixed67,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
     ·linarith only[ut,nb,so,ii,an,en,we,pn,au,lf,bad,cm,isrc,dbl,zp,ma]
     ·linarith only[ut,nb,so,ii,an,en,we,pn,au,bad,cm,isrc,dbl,zp,ma]
     ·rcases lt_or_ge ((c/128)) (1) with csplit5|csplit5
      ·linarith only[cm,cdiv,ma,csplit5]
      ·rcases fixed with fixed|fixed
       ·rcases lt_or_ge ((g/64)) (3) with csplit2|csplit2
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·linarith only[ut,ii,en,we,w2,au,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit5]
         ·rcases lt_or_ge (i) (1) with csplit4|csplit4
          ·rcases lt_or_ge (e) (1) with csplit7|csplit7
           ·linarith only[ii,lit2,isrc,csplit7]
           ·linarith only[ut,we,w2,w5,au,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit7,csplit4,csplit5]
          ·linarith only[hiv,eu,lit2,csplit4]
         ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit5]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit2]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,an,en,we,pn,au,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
         ·rcases lt_or_ge (e) (1) with csplit7|csplit7
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·linarith only[ut,ii,en,we,w2,au,fixed,lit0,lit2,lf,bad,gdiv,cm,trp,zp,ma,csplit1]
           ·linarith only[ii,lit2,isrc,csplit7]
           ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
          ·linarith only[ut,nv,we,w2,w5,pn,fixed,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit7,csplit1]
       ·rcases fixed67 with fixed67|fixed67
        ·rcases lt_or_ge ((g/64)) (3) with csplit2|csplit2
         ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit2]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit2]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
          ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,fixed67,lf,bad,gdiv,cm,trp,zp,ma,csplit2]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
          ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
        ·rcases lt_or_ge ((g/64)) (3) with csplit2|csplit2
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·linarith only[ii,nv,en,we,w2,w5,fixed67,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit0,csplit5]
          ·linarith only[ii,we,w5,au,uv,fixed67,lit0,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit0,csplit5]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit2]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
          ·rcases hv with hv|hv
           ·linarith only[nb,so,ii,an,en,hv,we,pn,au,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit2]
           ·linarith only[nb,so,ii,hv,we,pn,au,fixed67,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
          ·rcases hv with hv|hv
           ·linarith only[en,hv,we,w2,w5,au,fixed67,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
           ·rcases lt_or_ge (u) (1) with csplit0|csplit0
            ·linarith only[ii,en,hv,we,w2,w5,fixed67,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit1]
            ·linarith only[nv,hv,au,csplit0]
    ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,gdiv,cm,zp,ma,csplit1]
   ·rcases lt_or_ge ((g/64)) (4) with csplit1|csplit1
    ·rcases dbl with dbl|dbl|dbl|dbl|dbl
     ·linarith only[dbl,ma]
     ·rcases trp with trp|trp|trp|trp|trp
      ·linarith only[dbl,trp]
      ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
      ·linarith only[ut,nb,so,an,en,we,pn,au,lit0,lf,bad,cm,isrc,dbl,trp,zp,ma]
      ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
      ·rcases fixed with fixed|fixed
       ·rcases lt_or_ge (e) (1) with csplit7|csplit7
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·linarith only[ut,ii,we,w2,au,fixed,lit0,lit2,lf,bad,gdiv,cm,trp,zp,ma,csplit7,csplit1]
         ·linarith only[ii,lit2,isrc,csplit7]
         ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
        ·linarith only[ut,ii,we,w2,w5,pn,fixed,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit7,csplit1]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·linarith only[ii,en,we,w2,w5,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit1]
        ·linarith only[ii,we,w5,au,uv,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit1]
     ·linarith only[ut,nb,so,an,en,we,pn,au,lit0,lf,bad,cm,isrc,dbl,zp,ma]
     ·linarith only[un,ut,nb,so,ii,an,en,we,pn,au,bad,cm,dbl,zp,ma]
     ·rcases lt_or_ge ((c/128)) (1) with csplit5|csplit5
      ·linarith only[cm,cdiv,ma,csplit5]
      ·rcases fixed with fixed|fixed
       ·rcases lt_or_ge ((g/64)) (3) with csplit2|csplit2
        ·rcases hv with hv|hv
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·rcases lt_or_ge (e) (1) with csplit7|csplit7
           ·linarith only[ut,ii,we,w2,au,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit7,csplit5]
           ·rcases lt_or_ge (i) (1) with csplit4|csplit4
            ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit7,csplit4,csplit5]
            ·linarith only[ut,nv,eu,we,w2,fixed,lit0,lit2,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit4,csplit5]
          ·rcases lt_or_ge (e) (1) with csplit7|csplit7
           ·linarith only[ii,hv,lit2,csplit7]
           ·rcases lt_or_ge (i) (1) with csplit4|csplit4
            ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit7,csplit4,csplit5]
            ·linarith only[eu,hv,lit2,csplit4]
          ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit5]
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·rcases lt_or_ge (e) (1) with csplit7|csplit7
           ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit7,csplit5]
           ·rcases lt_or_ge (i) (1) with csplit4|csplit4
            ·rcases lt_or_ge (v) (1) with csplit31|csplit31
             ·linarith only[ut,hv,we,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit7,csplit4,csplit31,csplit5]
             ·linarith only[ut,ii,hv,we,w2,au,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit7,csplit31,csplit5]
            ·linarith only[ut,hiv,hv,we,pn,fixed,lit2,lf,bad,gdiv,cdiv,isrc,zp,ma,csplit2,csplit4,csplit5]
          ·rcases lt_or_ge (e) (1) with csplit7|csplit7
           ·linarith only[ii,lit2,isrc,csplit7]
           ·rcases lt_or_ge (i) (1) with csplit4|csplit4
            ·rcases lt_or_ge (v) (1) with csplit31|csplit31
             ·linarith only[ut,hv,we,w5,fixed,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit7,csplit4,csplit31,csplit5]
             ·linarith only[ut,ii,hv,we,w2,au,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit7,csplit31,csplit5]
            ·linarith only[hiv,eu,lit2,csplit4]
          ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit5]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit2]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
         ·linarith only[ut,nb,so,ii,an,en,we,pn,au,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
         ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
         ·rcases lt_or_ge (e) (1) with csplit7|csplit7
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·linarith only[ut,ii,we,w2,au,fixed,lit0,lit2,lf,bad,gdiv,cm,trp,zp,ma,csplit7,csplit1]
           ·linarith only[ii,lit2,isrc,csplit7]
           ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1]
          ·linarith only[ut,ii,we,w2,w5,pn,fixed,lit0,lf,bad,gdiv,cm,trp,zp,ma,csplit7,csplit1]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases lt_or_ge ((g/64)) (3) with csplit2|csplit2
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit2]
          ·rcases hv with hv|hv
           ·linarith only[ii,en,hv,we,w2,w5,fixed67,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit0,csplit2,csplit5]
           ·linarith only[ii,en,hv,we,w2,w5,fixed67,lit0,lf,bad,gdiv,cdiv,dbl,zp,ma,csplit0,csplit2,csplit5]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit2]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
          ·linarith only[un,nb,so,ii,an,en,we,pn,au,fixed,lf,bad,gdiv,cm,trp,zp,ma,csplit2]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
          ·linarith only[ii,en,we,w2,w5,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit1]
        ·rcases lt_or_ge ((g/64)) (3) with csplit2|csplit2
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[ut,fixed67,csplit0]
          ·linarith only[ii,we,w5,au,uv,fixed67,lit0,lf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit0,csplit2,csplit5]
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit2]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,trp,zp,ma]
          ·linarith only[ut,nb,so,ii,nv,en,we,pn,au,lf,bad,gdiv,cm,trp,zp,ma,csplit0,csplit2]
          ·linarith only[ut,nb,so,ii,en,we,w2,w5,pn,au,bad,cm,trp,zp,ma,csplit0]
          ·linarith only[ii,we,w5,au,uv,fixed,lit0,lf,bad,gdiv,cm,isrc,trp,zp,ma,csplit0,csplit1]
    ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,gdiv,cm,zp,ma,csplit1]
  ·linarith only[ut,nb,so,nv,an,cz,wh,we,pn,au,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,nv,an,en,cz,wh,we,pn,au,lf,bad,gh,zp,ma]
  ·linarith only[ut,nb,so,ii,an,en,cz,wh,we,pn,au,bad,gh,zp,ma]
  ·rcases lt_or_ge (w) (71) with csplit32|csplit32
   ·linarith only[un,ut,ii,an,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit32]
   ·rcases lt_or_ge (i) (1) with csplit4|csplit4
    ·rcases lt_or_ge (u) (1) with csplit0|csplit0
     ·linarith only[ut,nb,so,nv,en,pn,lf,bad,cm,isrc,zp,ma,csplit32,csplit0]
     ·linarith only[ut,nb,so,ii,nv,en,cz,we,pn,au,lf,bad,gh,zp,ma,csplit0]
    ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,lf,bad,isrc,zp,ma,csplit32,csplit4]
  ·rcases lt_or_ge (k) (39) with csplit8|csplit8
   ·rcases lt_or_ge (i) (1) with csplit4|csplit4
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit8,csplit4]
    ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,bad,gh,isrc,zp,ma,csplit4]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (w) (77) with csplit9|csplit9
     ·linarith only[ut,ii,an,cz,hv,we,pn,au,bad,gh,isrc,zp,ma,csplit9]
     ·rcases fixed with fixed|fixed
      ·linarith only[ut,ii,en,hv,pn,fixed,bad,cm,zp,ma,csplit8,csplit9]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·linarith only[ii,en,hv,we,pn,fixed,bad,cm,zp,ma,csplit8,csplit9,csplit0]
       ·linarith only[ut,nb,so,ii,en,cz,we,pn,au,bad,gh,zp,ma,csplit8,csplit0]
    ·rcases lt_or_ge (w) (77) with csplit9|csplit9
     ·linarith only[un,ut,ii,cz,hv,we,pn,au,bad,gh,isrc,zp,ma,csplit9]
     ·linarith only[hv,we,ma,csplit9]
  ·rcases lt_or_ge (i) (1) with csplit4|csplit4
   ·rcases lt_or_ge (k) (42) with csplit12|csplit12
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit12,csplit4]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (u) (1) with csplit0|csplit0
      ·rcases lt_or_ge (((r-e)/2)) (23) with csplit11|csplit11
       ·linarith only[ut,ii,an,cz,stepR,hv,we,pn,au,lf,bad,gh,zp,ma,csplit12,csplit11]
       ·linarith only[ut,nb,so,ii,en,stepR,hv,pn,lf,bad,cm,zp,ma,csplit0,csplit11]
      ·rcases lt_or_ge (w) (85) with csplit13|csplit13
       ·linarith only[ut,ii,en,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit0,csplit13]
       ·linarith only[ut,nb,so,nv,en,pn,ul,lf,bad,cm,isrc,zp,ma,csplit13]
     ·rcases lt_or_ge (k) (44) with csplit34|csplit34
      ·linarith only[hv,we,gh,ma,csplit34]
      ·linarith only[un,ut,ii,hiv,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit34]
   ·rcases lt_or_ge (k) (41) with csplit33|csplit33
    ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit33]
    ·linarith only[un,ut,hiv,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit4,csplit33]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (k) (53) with csplit24|csplit24
      ·linarith only[nv,hiv,w2,w5,isrc,ma,csplit24]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·rcases lt_or_ge (k) (54) with csplit18|csplit18
        ·rcases lt_or_ge (i) (1) with csplit4|csplit4
         ·rcases lt_or_ge (((r-e)/2)) (22) with csplit16|csplit16
          ·linarith only[nv,stepR,w2,w5,ma,csplit4,csplit18,csplit16]
          ·linarith only[nv,stepR,w5,isrc,ma,csplit4,csplit18,csplit16]
         ·rcases lt_or_ge ((T/4)) (27) with csplit25|csplit25
          ·rcases lt_or_ge (w) (86) with csplit21|csplit21
           ·linarith only[un,an,cz,we,au,tu,fixed67,bad,gh,isrc,zp,ma,csplit4,csplit25,csplit21]
           ·linarith only[hv,we,floor,fixed67,bad,cm,isrc,zp,ma,csplit0,csplit4,csplit24,csplit21]
          ·linarith only[un,cz,hv,we,au,tu,floor,bad,gh,isrc,zp,ma,csplit4,csplit24,csplit25]
        ·rcases lt_or_ge ((T/4)) (25) with csplit19|csplit19
         ·rcases lt_or_ge (w) (86) with csplit21|csplit21
          ·rcases lt_or_ge ((T/4)) (24) with csplit22|csplit22
           ·rcases lt_or_ge (((r-e)/2)) (22) with csplit16|csplit16
            ·linarith only[un,ii,an,cz,stepR,we,au,tu,fixed67,bad,gh,zp,ma,csplit21,csplit22,csplit16]
            ·linarith only[ii,en,stepR,hv,au,tu,fixed67,bad,cm,zp,ma,csplit0,csplit21,csplit22,csplit16]
           ·rcases lt_or_ge (((r-e)/2)) (22) with csplit16|csplit16
            ·linarith only[un,ii,an,cz,stepR,we,au,tu,floor,bad,gh,zp,ma,csplit21,csplit22,csplit16]
            ·linarith only[ii,en,stepR,hv,au,tu,fixed67,bad,cm,zp,ma,csplit0,csplit19,csplit21,csplit16]
          ·rcases lt_or_ge ((T/4)) (23) with csplit23|csplit23
           ·linarith only[ii,en,hv,we,tu,fixed67,bad,cm,zp,ma,csplit0,csplit21,csplit18,csplit23]
           ·linarith only[ii,en,hv,we,tu,floor,bad,cm,zp,ma,csplit0,csplit21,csplit18,csplit23]
         ·rcases lt_or_ge (((r-e)/2)) (22) with csplit16|csplit16
          ·linarith only[un,ii,cz,stepR,hv,we,au,tu,floor,bad,gh,zp,ma,csplit19,csplit18,csplit16]
          ·linarith only[ii,en,stepR,hv,we,tu,floor,bad,cm,zp,ma,csplit0,csplit19,csplit18,csplit16]
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·rcases lt_or_ge (w) (87) with csplit17|csplit17
         ·linarith only[ii,en,cz,hv,we,au,floor,fixed67,bad,gh,zp,ma,csplit0,csplit17]
         ·rcases lt_or_ge (k) (54) with csplit18|csplit18
          ·linarith only[nv,en,we,w5,au,ma,csplit0,csplit4,csplit18]
          ·rcases lt_or_ge ((T/4)) (23) with csplit23|csplit23
           ·linarith only[ii,en,hv,we,uv,tu,fixed67,bad,cm,zp,ma,csplit18,csplit23,csplit17]
           ·linarith only[ii,en,hv,we,uv,tu,floor,bad,cm,zp,ma,csplit18,csplit23,csplit17]
        ·linarith only[hv,we,au,floor,fixed67,bad,cm,isrc,zp,ma,csplit0,csplit4,csplit24]
     ·rcases tv with tv|tv
      ·linarith only[tv,lit0]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·rcases lt_or_ge (k) (54) with csplit18|csplit18
        ·rcases lt_or_ge (((r-e)/2)) (22) with csplit16|csplit16
         ·rcases lt_or_ge (i) (1) with csplit4|csplit4
          ·linarith only[stepR,hv,we,w5,ma,csplit4,csplit18,csplit16]
          ·rcases lt_or_ge (w) (87) with csplit17|csplit17
           ·linarith only[cz,hv,we,tv,floor,fixed67,bad,gh,isrc,zp,ma,csplit0,csplit4,csplit17]
           ·linarith only[nv,hiv,hv,we,w5,isrc,ma,csplit17]
         ·linarith only[en,stepR,hv,we,ma,csplit18,csplit16]
        ·rcases lt_or_ge ((T/4)) (25) with csplit19|csplit19
         ·rcases lt_or_ge (w) (86) with csplit21|csplit21
          ·linarith only[ii,en,cz,hv,we,tu,tv,fixed67,bad,gh,zp,ma,csplit0,csplit19,csplit21]
          ·linarith only[hv,we,ma,csplit18,csplit21]
         ·linarith only[ii,en,cz,hv,we,tu,tv,floor,bad,gh,zp,ma,csplit0,csplit19,csplit18]
       ·linarith only[nv,hv,au,csplit0]
   ·rcases fixed with fixed|fixed
    ·rcases lt_or_ge (w) (86) with csplit21|csplit21
     ·rcases lt_or_ge (p) (195) with csplit35|csplit35
      ·rcases lt_or_ge (i) (1) with csplit4|csplit4
       ·linarith only[an,lit0,ma,csplit21,csplit35,csplit4]
       ·linarith only[un,ut,an,cz,we,au,lit0,bad,gh,isrc,zp,ma,csplit21,csplit4]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (((r-e)/2)) (22) with csplit16|csplit16
        ·linarith only[un,ut,ii,an,cz,stepR,we,au,bad,gh,zp,ma,csplit21,csplit35,csplit16]
        ·linarith only[ut,ii,en,stepR,hv,fixed,bad,cm,zp,ma,csplit21,csplit35,csplit16]
       ·rcases lt_or_ge (v) (1) with csplit31|csplit31
        ·linarith only[ut,ii,en,cz,hv,we,fixed,lit0,bad,gh,zp,ma,csplit21,csplit31]
        ·linarith only[ut,ii,hv,we,w2,au,lit0,bad,cm,isrc,zp,ma,csplit31]
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (p) (159) with csplit36|csplit36
       ·linarith only[ut,nv,hiv,eu,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit36]
       ·rcases hv with hv|hv
        ·rcases lt_or_ge (e) (1) with csplit7|csplit7
         ·rcases lit10 with lit10|lit10|lit10|lit10
          ·linarith only[fixed,lit10]
          ·linarith only[we,lit10,lit2,ma,csplit21,csplit7]
          ·linarith only[ut,ii,hv,we,fixed,lit10,lit2,bad,cm,zp,ma,csplit21,csplit7]
          ·linarith only[ut,ii,hv,we,fixed,lit10,lit2,bad,cm,zp,ma,csplit21,csplit7]
         ·rcases lt_or_ge (i) (1) with csplit4|csplit4
          ·rcases lt_or_ge (k) (54) with csplit18|csplit18
           ·linarith only[w5,ma,csplit21,csplit7,csplit4,csplit18]
           ·linarith only[ut,ii,hv,we,fixed,lit0,bad,cm,zp,ma,csplit21,csplit7,csplit18]
          ·linarith only[ut,eu,hv,we,fixed,lit2,bad,cm,zp,ma,csplit21,csplit4,csplit36]
        ·rcases lt_or_ge (i) (1) with csplit4|csplit4
         ·linarith only[hv,we,w5,lit2,ma,csplit21,csplit4]
         ·linarith only[ut,hiv,hv,we,fixed,lit2,bad,cm,isrc,zp,ma,csplit4,csplit36]
      ·rcases lt_or_ge (i) (1) with csplit4|csplit4
       ·rcases lt_or_ge (e) (1) with csplit7|csplit7
        ·linarith only[ii,lit2,isrc,csplit7]
        ·rcases hv with hv|hv
         ·rcases lt_or_ge (k) (54) with csplit18|csplit18
          ·linarith only[w5,ma,csplit7,csplit4,csplit21,csplit18]
          ·linarith only[ut,ii,hv,we,fixed,lit0,bad,cm,zp,ma,csplit7,csplit21,csplit18]
         ·rcases lt_or_ge (v) (1) with csplit31|csplit31
          ·rcases lt_or_ge (k) (54) with csplit18|csplit18
           ·linarith only[hv,we,w5,ma,csplit7,csplit4,csplit18]
           ·linarith only[ut,ii,hv,we,fixed,lit0,bad,cm,zp,ma,csplit7,csplit31,csplit18]
          ·linarith only[ut,hv,we,w2,fixed,lit0,bad,cm,isrc,zp,ma,csplit7,csplit31]
       ·linarith only[hiv,eu,lit2,csplit4]
      ·linarith only[ut,nv,en,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,an,en,w2,w5,au,fixed,fixed67,bad,cm,isrc,zp,ma]
     ·linarith only[ii,en,we,w2,w5,au,fixed67,lit0,bad,cm,isrc,zp,ma]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (w) (86) with csplit21|csplit21
      ·linarith only[un,ut,ii,en,cz,hv,we,au,lit0,bad,gh,zp,ma,csplit21]
      ·rcases lt_or_ge (i) (1) with csplit4|csplit4
       ·rcases lt_or_ge (e) (1) with csplit7|csplit7
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit7,csplit21]
         ·linarith only[ii,hv,lit2,csplit7]
         ·linarith only[ut,nv,en,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·linarith only[fixed,lit10]
         ·linarith only[we,w5,lit10,ma,csplit7,csplit4,csplit21]
         ·linarith only[ut,hv,we,w5,fixed,lit10,bad,cm,zp,ma,csplit7,csplit4,csplit21]
         ·rcases lt_or_ge (k) (54) with csplit18|csplit18
          ·linarith only[w5,ma,csplit7,csplit4,csplit21,csplit18]
          ·linarith only[ut,ii,hv,we,fixed,lit10,bad,cm,zp,ma,csplit7,csplit21,csplit18]
       ·rcases lit10 with lit10|lit10|lit10|lit10
        ·linarith only[fixed,lit10]
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases lt_or_ge (p) (159) with csplit36|csplit36
          ·linarith only[hiv,eu,hv,we,lit0,lit10,lit2,ma,csplit36]
          ·linarith only[ut,eu,hv,we,fixed,lit2,bad,cm,zp,ma,csplit4,csplit21,csplit36]
         ·linarith only[eu,hv,lit2,csplit4]
         ·linarith only[ut,nv,en,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,bad,cm,zp,ma,csplit4,csplit21]
         ·linarith only[eu,hv,lit2,csplit4]
         ·linarith only[ut,nv,en,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,bad,cm,zp,ma,csplit4,csplit21]
         ·linarith only[eu,hv,lit2,csplit4]
         ·linarith only[ut,nv,en,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[nv,an,en,w2,w5,au,fixed,fixed67,bad,cm,isrc,zp,ma]
      ·linarith only[en,hv,we,w2,w5,au,fixed67,lit0,bad,cm,isrc,zp,ma]
    ·rcases fixed with fixed|fixed
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (e) (1) with csplit7|csplit7
       ·rcases lt_or_ge (w) (86) with csplit21|csplit21
        ·linarith only[ut,ii,cz,hv,we,fixed,lit0,bad,gh,isrc,zp,ma,csplit7,csplit21]
        ·linarith only[hv,we,lit2,ma,csplit7,csplit21]
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·rcases lt_or_ge (v) (1) with csplit31|csplit31
         ·rcases lt_or_ge (k) (54) with csplit18|csplit18
          ·linarith only[hv,we,w5,ma,csplit7,csplit4,csplit18]
          ·linarith only[ut,ii,hv,we,fixed,lit0,bad,cm,zp,ma,csplit7,csplit31,csplit18]
         ·linarith only[ut,ii,hv,we,w2,fixed,lit0,bad,cm,zp,ma,csplit7,csplit31]
        ·rcases lt_or_ge (p) (159) with csplit36|csplit36
         ·linarith only[hiv,eu,hv,we,lit0,lit2,ma,csplit4,csplit36]
         ·linarith only[ut,hiv,hv,we,fixed,lit2,bad,cm,isrc,zp,ma,csplit4,csplit36]
      ·rcases lt_or_ge (e) (1) with csplit7|csplit7
       ·linarith only[ii,lit2,isrc,csplit7]
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·rcases lt_or_ge (v) (1) with csplit31|csplit31
         ·rcases lt_or_ge (k) (54) with csplit18|csplit18
          ·linarith only[hv,we,w5,ma,csplit7,csplit4,csplit18]
          ·linarith only[ut,ii,hv,we,fixed,lit0,bad,cm,zp,ma,csplit7,csplit31,csplit18]
         ·linarith only[ut,ii,hv,we,w2,fixed,lit0,bad,cm,zp,ma,csplit7,csplit31]
        ·linarith only[hiv,eu,lit2,csplit4]
      ·linarith only[ut,nv,en,w2,w5,au,fixed,lit2,bad,cm,isrc,zp,ma]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[nv,an,en,w2,w5,au,fixed,fixed67,bad,cm,isrc,zp,ma]
      ·linarith only[ii,en,hv,we,w2,w5,au,fixed67,lit0,bad,cm,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (w) (86) with csplit21|csplit21
      ·linarith only[un,ii,en,cz,hv,we,au,floor,fixed67,lf,bad,gh,zp,ma,csplit21]
      ·rcases lt_or_ge (k) (70) with csplit29|csplit29
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases lt_or_ge (e) (1) with csplit7|csplit7
         ·rcases lt_or_ge (((r-e)/2)) (22) with csplit16|csplit16
          ·linarith only[nv,stepR,w2,isrc,csplit7,csplit21,csplit16]
          ·linarith only[nv,stepR,w5,isrc,ma,csplit7,csplit29,csplit16]
         ·linarith only[nv,we,w2,w5,floor,fixed67,lf,bad,cm,isrc,zp,ma,csplit0,csplit7]
        ·rcases lt_or_ge (i) (1) with csplit4|csplit4
         ·linarith only[nv,en,we,w5,au,ma,csplit0,csplit4,csplit29]
         ·linarith only[hv,we,w5,au,floor,fixed67,lf,bad,cm,isrc,zp,ma,csplit0,csplit4]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·linarith only[ii,en,hv,we,floor,fixed67,lf,bad,cm,zp,ma,csplit0,csplit21,csplit29]
        ·linarith only[ii,en,hv,we,au,floor,fixed67,lf,bad,cm,zp,ma,csplit0,csplit29]
     ·rcases tv with tv|tv
      ·linarith only[tv,lit0]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·rcases lt_or_ge (k) (70) with csplit29|csplit29
        ·rcases lt_or_ge (((r-e)/2)) (22) with csplit16|csplit16
         ·rcases lt_or_ge (i) (1) with csplit4|csplit4
          ·linarith only[stepR,hv,we,w5,ma,csplit4,csplit29,csplit16]
          ·linarith only[nv,hv,w2,w5,floor,fixed67,lf,bad,cm,isrc,zp,ma,csplit0,csplit4]
         ·linarith only[en,stepR,hv,we,ma,csplit29,csplit16]
        ·linarith only[ii,en,hv,we,tv,floor,fixed67,lf,bad,cm,zp,ma,csplit0,csplit29]
       ·linarith only[nv,hv,au,csplit0]
   ·rcases fixed with fixed|fixed
    ·rcases lit2 with lit2|lit2|lit2|lit2
     ·linarith only[fixed,lit2]
     ·rcases lt_or_ge (w) (86) with csplit21|csplit21
      ·linarith only[ut,ii,an,en,cz,we,w2,au,lit0,lf,bad,gh,zp,ma,csplit21]
      ·linarith only[ut,ii,we,w2,fixed,lit0,lit2,lf,bad,cm,isrc,zp,ma,csplit21]
     ·linarith only[ut,ii,we,w2,w5,fixed,lit0,lit2,lf,bad,cm,isrc,zp,ma]
     ·linarith only[ut,nv,en,we,w2,w5,au,lit2,lf,bad,cm,isrc,zp,ma]
    ·linarith only[ii,en,we,w2,w5,au,fixed,lit0,lf,bad,cm,isrc,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases hv with hv|hv
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·linarith only[ut,ii,hv,we,w2,w5,fixed,lit0,lit2,lf,bad,cm,zp,ma]
      ·linarith only[ut,ii,hv,we,w2,w5,fixed,lit0,lit2,lf,bad,cm,zp,ma]
      ·linarith only[ut,nv,en,we,w2,w5,au,lit2,lf,bad,cm,isrc,zp,ma]
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·linarith only[ut,ii,hv,we,w2,w5,fixed,lit0,lit2,lf,bad,cm,zp,ma]
      ·linarith only[ut,ii,hv,we,w2,w5,fixed,lit0,lit2,lf,bad,cm,zp,ma]
      ·linarith only[ut,nv,en,hv,w2,w5,au,lit2,lf,bad,cm,isrc,zp,ma]
    ·linarith only[ii,we,w2,w5,au,uv,fixed,lit0,lf,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[nv,en,we,w2,w5,au,floor,fixed67,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,en,we,w2,w5,au,uv,lit0,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,en,we,w2,w5,au,uv,lit0,lf,bad,cm,isrc,zp,ma]

set_option maxHeartbeats 85000000 in
theorem quoteT641zmidx72 : TriEligible72 .z .psi 64 ⟨1003001000,1003001000,-2998499500,477782150,1500060120,-1977601990,-10000000,0,486963571,3012000120,55847534,81601342,-1226457434,10,144660003,45005363,8815436⟩ 24033781 0:=by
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
  have hpos:(0:ℤ)<64:=by omega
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
  have bad:0≤ -1-((1003001000)*(i-b)+(1003001000)*b+(-2998499500)*v+(477782150)*k+(1500060120)*(r-u)+(-1977601990)*e+(-10000000)*(w-u)+(486963571)*c+(55847534)*p+(81601342)*T+(10)*z+(144660003)*L+(45005363)*xT+(8815436)*yT+24033781*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,ii,rn,hs,cz,gap,pn,bad,zp,ezr,zeroC]
   ·linarith only[un,ut,ii,nv,cz,gap,pn,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fixed,zpay]
    ·linarith only[ut,nv,en,cz,hz,tight,pn,fixed,lf,xf,bad,zpay,zp,ez,zeroC]
    ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
     ·linarith only[fixed,zero67plus]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,ii,hiv,lim,cz,uv,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,rn,en,lim,cz,lf,xf,bad,zpay,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,ut,hiv,rn,en,lim,cz,lf,xf,bad,za,zero67,zp,ezr,zeroC]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
      ·linarith only[un,ut,hiv,rn,lim,cz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·linarith only[un,ut,hiv,rn,lim,cz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[un,ut,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,ut,hiv,rn,en,lim,cz,lf,xf,bad,za,zero67,zp,ezr,zeroC]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,nv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,erz,zeroC]
     ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
     ·linarith only[ut,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,ut,hiv,rn,en,lim,cz,lf,xf,bad,za,zero67,zp,ezr,zeroC]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,erz,zeroC]
     ·linarith only[ut,hiv,rn,lim,cz,hz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
     ·linarith only[ut,hiv,rn,lim,cz,hz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ez,ezr,erz,zeroC]
    ·linarith only[nv,hiv,rn,en,cz,tight,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·linarith only[ut,nv,en,cz,hz,fixed,lf,xf,bad,rb,zp,ez,ezr,zeroC]
   ·linarith only[nv,rn,en,cz,tight,floor,fixed,lf,xf,bad,zp,ez,ezr,erz,zeroC]
  ·linarith only[nv,rn,en,cz,tight,floor,lf,xf,bad,rb,zp,ez,ezr,erz,zeroC]
  ·rcases hv with hv|hv
   ·linarith only[ut,ii,cz,hv,pn,uk,uv,lf,xf,bad,zp,ez,kwz,zeroC]
   ·linarith only[ut,ii,cz,hv,pn,au,lf,xf,bad,zp,ez,kz,kwz,zeroC]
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
  have hpos:(0:ℤ)<64:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fyU:-6*64≤yW∨ -6*64+4*(k-r+w)≤yW:=by clear * - wu;omega
  have f0x:2*64≤g∨4*(k-r+w)≤64-1∨64+1≤4*(k-r+w)∨0≤xT:=by clear * - fx0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1003001000)*(i-b)+(1003001000)*b+(-2998499500)*v+(477782150)*k+(1500060120)*(r-u)+(-1977601990)*e+(-10000000)*(w-u)+(486963571)*c+(3012000120)*e+(55847534)*p+(81601342)*T+(-1226457434)*g+(10)*z+(144660003)*L+(45005363)*xT+(8815436)*yT+24033781*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,nv,hiv,cz,isrc,pn,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,cz,we,isrc,pn,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,cz,we,isrc,pn,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,hiv,cz,we,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nv,hiv,cz,isrc,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,nv,hiv,cz,isrc,pn,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,cz,we,isrc,pn,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,cz,we,isrc,pn,uv,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,hiv,cz,we,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
  ·rcases fyU with fyU|fyU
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
     ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,xf,bad,gh,ff,fx,zp,fy,fyU]
     ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,fx,zp,fy,fyU]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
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
     ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,xf,bad,gh,ff,fx,zp,fy,fyU]
     ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,fx,zp,fy,fyU]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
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
  have hpos:(0:ℤ)<64:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have shift0:=shift rfl
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have gdiv:g=64*(g/64):=by clear * - hg;omega
  have cdiv:c=128*(c/128)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have nv2:v≤0∨2≤r:=by clear * - nr nv hiv ii;omega
  have lowZ:2*64≤g∨L≤ -1∨2*64≤L:=by clear * - shift0 step;omega
  have hghZ:2*64≤g∨L≤4*64-1∨6*64≤L:=by clear * - shift0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1003001000)*(i-b)+(1003001000)*b+(-2998499500)*v+(477782150)*k+(1500060120)*(r-u)+(-1977601990)*e+(-10000000)*(w-u)+(486963571)*c+(3012000120)*e+(55847534)*p+(81601342)*T+(-1226457434)*g+(10)*z+(144660003)*L+(45005363)*xT+(8815436)*yT+24033781*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,an,en,isrc,pn,au,floor,bad,cm,nw,nl,zp,nm,ml,mx,my,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,mx,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,rn,an,en,cz,isrc,pn,au,bad,rb,gh,nw,zp,nm,ml,mx,mz]
  ·rcases lowZ with lowZ|lowZ|lowZ
   ·rcases my with my|my
    ·linarith only[lowZ,my]
    ·rcases mg with mg|mg
     ·linarith only[ut,nb,so,nv,hiv,isrc,pn,uv,bad,cm,nk,zp,lowZ,nm,ml,mx,mg,my]
     ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
      ·linarith only[cm,cdiv,lowZ,csplit0]
      ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,cm,cdiv,nk,zp,nm,mx,mg,my,csplit0]
   ·linarith only[nl,lowZ]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·rcases mg with mg|mg
      ·linarith only[ut,nb,so,nv,hiv,isrc,pn,uv,bad,cm,nk,zp,nm,ml,mx,mg,my,mz]
      ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
       ·linarith only[cm,cdiv,mz,csplit0]
       ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,cm,cdiv,nk,zp,nm,mx,mg,my,csplit0]
    ·linarith only[ut,nb,so,nv,hiv,cz,isrc,pn,uv,bad,gh,nk,zp,lowZ,nm,mx,mz]
    ·linarith only[ut,nb,so,nv,hiv,cz,isrc,pn,uv,bad,gh,nk,zp,lowZ,nm,mx,mz]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (u) (1) with csplit1|csplit1
      ·linarith only[ut,nb,so,hiv,cz,hv,isrc,pn,bad,gh,nk,zp,nm,ml,mx,mz,csplit1]
      ·rcases lt_or_ge (k) (10) with csplit2|csplit2
       ·linarith only[nb,so,nv,hiv,gh,nk,nm,mz,csplit2]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[ut,fixed67,csplit1]
        ·rcases lt_or_ge (i) (1) with csplit3|csplit3
         ·rcases lt_or_ge (w) (22) with csplit4|csplit4
          ·rcases lt_or_ge ((T/4)) (1) with csplit5|csplit5
           ·linarith only[en,cz,hv,isrc,au,uv,tu,fixed67,bad,gh,nk,zp,nm,ml,mx,mz,csplit4,csplit5]
           ·linarith only[en,cz,hv,isrc,pn,uv,tu,bad,gh,nk,zp,nm,ml,mx,mz,csplit4,csplit5]
          ·linarith only[ut,nb,so,nv,isrc,pn,ul,bad,cm,nw,zp,nm,ml,mx,mz,csplit3,csplit4]
         ·linarith only[cz,hv,isrc,pn,au,uv,fixed67,bad,gh,nk,zp,nm,ml,mx,mz,csplit2,csplit3]
     ·rcases lt_or_ge (w) (21) with csplit6|csplit6
      ·rcases fixed with fixed|fixed
       ·rcases lt_or_ge (v) (1) with csplit7|csplit7
        ·linarith only[ut,ii,cz,hv,isrc,pn,fixed,bad,gh,nk,zp,nm,ml,mx,mz,csplit7]
        ·rcases lt_or_ge (k) (13) with csplit8|csplit8
         ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
          ·rcases lt_or_ge (((r-e)/2)) (16) with csplit9|csplit9
           ·linarith only[hiv,eu,stepR,gh,nm,mz,csplit7,csplit9]
           ·linarith only[ii,stepR,isrc,nk,csplit6,csplit7,csplit8,csplit9]
          ·linarith only[ut,nb,so,hiv,hv,isrc,pn,au,uv,bad,gh,cdiv,nk,zp,nm,ml,mx,mz,csplit0]
         ·linarith only[ut,ii,hiv,cz,isrc,pn,uv,bad,gh,nk,zp,nm,ml,mx,mz,csplit8]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[nb,so,hiv,cz,hv,isrc,au,fixed,fixed67,bad,gh,nk,zp,nm,ml,mx,mz]
        ·linarith only[nb,so,ii,cz,hv,isrc,pn,au,fixed67,bad,gh,nk,zp,nm,ml,mx,mz]
      ·linarith only[ut,ii,hv,isrc,pn,au,bad,cm,nk,nw,zp,nm,ml,mx,mz,csplit6]
    ·rcases mg with mg|mg
     ·linarith only[ut,nb,so,nv,hiv,isrc,pn,uv,bad,cm,nk,zp,nm,ml,mx,mg,mz]
     ·rcases hghZ with hghZ|hghZ|hghZ
      ·rcases my with my|my
       ·linarith only[hghZ,my]
       ·rcases hv with hv|hv
        ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
         ·linarith only[cm,cdiv,hghZ,csplit0]
         ·linarith only[ut,nb,so,rn,en,hv,isrc,pn,ur,bad,cm,cdiv,nk,zp,mx,mg,my,csplit0]
        ·rcases nv2 with nv2|nv2
         ·linarith only[ut,ii,en,hv,pn,au,bad,cm,nk,nv2,zp,hghZ,mx,mg,my]
         ·linarith only[ut,nb,so,ii,hv,isrc,pn,au,uv,bad,cm,nk,nv2,zp,hghZ,mx,mg,my]
      ·linarith only[hghZ,mz]
      ·rcases my with my|my
       ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,cm,nk,zp,hghZ,my,mz]
       ·rcases lt_or_ge ((g/64)) (2) with csplit11|csplit11
        ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,gdiv,cm,nk,zp,hghZ,nm,my,mz,csplit11]
        ·rcases hv with hv|hv
         ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
          ·linarith only[gdiv,cm,cdiv,csplit11,csplit0]
          ·linarith only[ut,nb,so,rn,en,hv,isrc,pn,ur,bad,cm,cdiv,nk,zp,mx,mg,my,csplit0]
         ·rcases nv2 with nv2|nv2
          ·linarith only[ut,ii,en,hv,pn,au,bad,gdiv,cm,nk,nv2,zp,mx,mg,my,csplit11]
          ·linarith only[ut,nb,so,ii,hv,isrc,pn,au,uv,bad,gdiv,cm,nk,nv2,zp,mx,mg,my,csplit11]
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
  have hpos:(0:ℤ)<64:=by omega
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
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1003001000)*(i-b)+(1003001000)*b+(-2998499500)*v+(477782150)*k+(1500060120)*(r-u)+(-1977601990)*e+(-10000000)*(w-u)+(486963571)*c+(3012000120)*e+(55847534)*p+(81601342)*T+(-1226457434)*g+(10)*z+(144660003)*L+(45005363)*xT+(8815436)*yT+24033781*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·linarith only[ut,nb,so,nv,an,en,we,w2,pn,au,lf,xf,bad,cm,isrc,zp,ma]
  ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,lf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,an,en,cz,we,pn,au,floor,xf,bad,gh,isrc,zp,ma]
  ·rcases lt_or_ge (w) (71) with csplit1|csplit1
   ·linarith only[un,ut,ii,an,cz,we,pn,au,lf,xf,bad,gh,isrc,zp,ma,csplit1]
   ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,lf,xf,bad,gh,isrc,zp,ma,csplit1]
  ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,bad,gh,isrc,zp,ma]
  ·rcases lt_or_ge (w) (83) with csplit11|csplit11
   ·linarith only[un,ut,ii,an,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit11]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (k) (41) with csplit10|csplit10
     ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit10]
     ·rcases fixed with fixed|fixed
      ·rcases lt_or_ge (k) (42) with csplit7|csplit7
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·linarith only[nb,so,nv,an,we,gh,ma,csplit7,csplit4]
        ·rcases lt_or_ge (w) (84) with csplit8|csplit8
         ·linarith only[an,we,gh,ma,csplit7,csplit8]
         ·linarith only[ut,hv,pn,fixed,lf,bad,cm,isrc,zp,ma,csplit10,csplit4,csplit8]
       ·rcases lt_or_ge (e) (1) with csplit5|csplit5
        ·rcases lt_or_ge (((r-e)/2)) (23) with csplit6|csplit6
         ·linarith only[an,stepR,we,gh,ma,csplit7,csplit5,csplit6]
         ·linarith only[ut,nb,so,ii,en,stepR,hv,pn,fixed,lf,bad,cm,zp,ma,csplit6]
        ·linarith only[ut,ii,an,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit7,csplit5]
      ·rcases fixed67 with fixed67|fixed67
       ·rcases lt_or_ge (k) (42) with csplit7|csplit7
        ·rcases lt_or_ge (i) (1) with csplit4|csplit4
         ·linarith only[nb,so,nv,an,we,gh,ma,csplit7,csplit4]
         ·rcases lt_or_ge (w) (84) with csplit8|csplit8
          ·linarith only[an,we,gh,ma,csplit7,csplit8]
          ·linarith only[ut,hv,pn,fixed67,lf,bad,cm,isrc,zp,ma,csplit4,csplit8,csplit10]
        ·linarith only[ii,an,hv,we,au,fixed,fixed67,lf,bad,cm,isrc,zp,ma,csplit7]
       ·rcases lt_or_ge (u) (1) with csplit2|csplit2
        ·rcases lt_or_ge (i) (1) with csplit4|csplit4
         ·rcases lt_or_ge (k) (42) with csplit7|csplit7
          ·linarith only[nb,so,nv,an,we,gh,ma,csplit4,csplit7]
          ·rcases lt_or_ge ((T/4)) (1) with csplit0|csplit0
           ·linarith only[ii,hv,we,au,tu,fixed,lf,bad,cm,isrc,zp,ma,csplit2,csplit0,csplit7]
           ·rcases lt_or_ge (e) (1) with csplit5|csplit5
            ·rcases lt_or_ge (((r-e)/2)) (23) with csplit6|csplit6
             ·linarith only[nb,so,nv,an,stepR,we,gh,ma,csplit4,csplit5,csplit6]
             ·linarith only[nb,so,ii,en,stepR,pn,tu,lf,bad,cm,isrc,zp,ma,csplit2,csplit0,csplit6]
            ·linarith only[ii,an,cz,hv,we,pn,au,tu,lf,bad,gh,zp,ma,csplit0,csplit5,csplit7]
         ·rcases lt_or_ge (w) (84) with csplit8|csplit8
          ·linarith only[an,cz,hv,we,pn,au,fixed67,lf,bad,gh,isrc,zp,ma,csplit4,csplit8]
          ·linarith only[ut,hv,pn,lf,bad,cm,isrc,zp,ma,csplit2,csplit4,csplit8,csplit10]
        ·linarith only[ut,nb,so,nv,en,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit2]
    ·linarith only[hv,we,ma,csplit11]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·linarith only[nv,hiv,we,w2,w5,au,floor,fixed,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,nv,hiv,we,w2,w5,au,lit0,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,hiv,we,w2,w5,au,uv,lit0,xf,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·linarith only[nv,hiv,we,w2,w5,au,floor,fixed,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,nv,hiv,we,w2,w5,au,lit0,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,hiv,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·linarith only[nv,hiv,we,w2,w5,au,floor,fixed,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,nv,hiv,we,w2,w5,au,lit0,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,hiv,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 42000000
private theorem motion64x72 {z y j c x:ℚ} (b:Band53 64 z y j c x) :
 (y≤2304∧2*j≤y+8) ∨ (768≤y∧y≤2304∧256*j≤8768+129*y) ∨
 32768≤y ∨ (20*j≤11*y∧2432≤y∧256*j≤9258+132*y):=by
 rcases b.price64 rfl with lo|hi|⟨a,_,u,v⟩
 ·rcases b.low6471 rfl with bad|a|⟨u,v⟩
  ·linarith only[lo,bad]
  ·exact .inl ⟨lo,a⟩
  exact .inr (.inl ⟨u,lo,v⟩)
 ·exact .inr (.inr (.inl hi))
 exact .inr (.inr (.inr ⟨a,u,v⟩))


theorem activeG64y60 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (gd:Guard53 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6))
 (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:TriGrid72 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨mode,sel,joint,cr,xr,sr,sw,sv,grid,band,fee,prices,mfee,duo,jet,_,trio⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only [Fee53] at fee
  constructor
  ·right
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have rateG12:=prices ⟨12372237934,9092008016,-23132837122,4989721157,6601094385,-6200375407,-3198952252,69220564,230261166,2136008746,0,960,-3365748337,2120,337998729,21642852,216536332⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG64y60p3⟩
    norm_num[Line53.total,Line53.offset] at rateG12
    have rateG5:=prices ⟨313270656,195836407,-445689955,94608616,128457651,-223066227,-62026632,0,3773191,0,0,5000000000,-62549610,20,5932836,234907,4312376⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x2x60⟩
    norm_num[Line53.total,Line53.offset] at rateG5
    have rateG8:=prices ⟨31351801,15676026,-24569925,5207325,7078238,-4487915,-3465380,0,266636,50,0,5000000000,-3502015,20,327461,0,243580⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG64high0x64⟩
    norm_num[Line53.total,Line53.offset] at rateG8
    linarith only[band.cc,rateG12,fee,band.xx,b.un,b.sn,gate.crossFour68,band.cap,b.n3,b.ha,b.p15,b.p8,b.r6,rateG8,b.p16,b.n1,b.hm,gate.short41b,b.p11,mn,b.n0,rateG5,b.r3]
   ·rw[max_eq_right cut] at fee
    have rateG12:=prices ⟨12372237934,9092008016,-23132837122,4989721157,6601094385,-6200375407,-3198952252,69220564,230261166,2136008746,0,960,-3365748337,2120,337998729,21642852,216536332⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG64y60p3⟩
    norm_num[Line53.total,Line53.offset] at rateG12
    have rateG5:=prices ⟨313270656,195836407,-445689955,94608616,128457651,-223066227,-62026632,0,3773191,0,0,5000000000,-62549610,20,5932836,234907,4312376⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x2x60⟩
    norm_num[Line53.total,Line53.offset] at rateG5
    have rateG8:=prices ⟨31351801,15676026,-24569925,5207325,7078238,-4487915,-3465380,0,266636,50,0,5000000000,-3502015,20,327461,0,243580⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG64high0x64⟩
    norm_num[Line53.total,Line53.offset] at rateG8
    linarith only[band.cc,fee,band.xx,b.sn,b.n0,mn,b.n3,b.un,band.cap,b.ha,b.p15,b.p8,cut,b.r3,b.p11,rateG8,rateG5,rateG12,b.r0,b.n1,gate.short41b,gate.crossFour68]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have rateG12:=prices ⟨12372237934,9092008016,-23132837122,4989721157,6601094385,-6200375407,-3198952252,69220564,230261166,2136008746,0,960,-3365748337,2120,337998729,21642852,216536332⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG64y60p3⟩
    norm_num[Line53.total,Line53.offset] at rateG12
    have rateG13:=prices ⟨8757433,15626886,-24569925,5229199,7056364,-12284962,-3527985,0,412951,14078670,0,5000000000,-3516629,20,328781,0,244617⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certG64new8732⟩
    norm_num[Line53.total,Line53.offset] at rateG13
    have rateG5:=prices ⟨313270656,195836407,-445689955,94608616,128457651,-223066227,-62026632,0,3773191,0,0,5000000000,-62549610,20,5932836,234907,4312376⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x2x60⟩
    norm_num[Line53.total,Line53.offset] at rateG5
    linarith only[band.cc,fee,band.xx,b.un,b.n1,b.dn,gate.cross15,band.cap,b.n3,b.p15,b.p8,b.p9,rateG5,b.p16,rateG12,b.p10,gate.short41b,b.p11,mn,rateG13,mv.core.plain53.r0]
   ·rw[max_eq_right cut] at fee
    have rateG12:=prices ⟨12372237934,9092008016,-23132837122,4989721157,6601094385,-6200375407,-3198952252,69220564,230261166,2136008746,0,960,-3365748337,2120,337998729,21642852,216536332⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG64y60p3⟩
    norm_num[Line53.total,Line53.offset] at rateG12
    have rateG13:=prices ⟨8757433,15626886,-24569925,5229199,7056364,-12284962,-3527985,0,412951,14078670,0,5000000000,-3516629,20,328781,0,244617⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certG64new8732⟩
    norm_num[Line53.total,Line53.offset] at rateG13
    have rateG5:=prices ⟨313270656,195836407,-445689955,94608616,128457651,-223066227,-62026632,0,3773191,0,0,5000000000,-62549610,20,5932836,234907,4312376⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x2x60⟩
    norm_num[Line53.total,Line53.offset] at rateG5
    linarith only[band.cc,rateG5,fee,band.xx,b.p11,mn,b.n3,b.un,band.cap,b.p15,gate.short41b,b.p8,b.p9,b.dn,gate.cross15,rateG13,b.p10,cut,b.n1,rateG12]
  ·intro eqdb eqdt eqdu eqix
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    cases sel with
    | aux =>
      simp only[MixFee62] at mfee
      have rateG20:=prices ⟨8757433,15626886,-24569925,5229199,7056364,-12284962,-3527985,0,412951,14078670,0,5000000000,-3516629,20,328781,0,244617⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certG64new8732⟩
      norm_num[Line53.total,Line53.offset] at rateG20
      have rateG9:=prices ⟨313270656,195836407,-445689955,94608616,128457651,-223066227,-62026632,0,3773191,0,0,5000000000,-62549610,20,5932836,234907,4312376⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x2x60⟩
      norm_num[Line53.total,Line53.offset] at rateG9
      have rateaux14:=duo ⟨65139364,63775727,-61212909,19400996,30615004,-50000000,-2735759,0,11492279,77876244,909591,63941622,-27353068,6092428,1744910,1032263,227980⟩ 1015388 ⟨by decide,by decide,by decide,pay71PriceCaseG64y60x745q0⟩
      norm_num[Line53.total,Line53.offset] at rateaux14
      have rateaux3:=duo ⟨1688995814,1190708336,-1717758743,538204924,822619383,-1360808307,-71309976,0,273585126,1409424417,27677275,68382929,-740551390,149144080,49597733,38608008,5942498⟩ 24857330 ⟨by decide,by decide,by decide,cashG64x68p81fa6ae574⟩
      norm_num[Line53.total,Line53.offset] at rateaux3
      have rateaux5:=duo ⟨17490687,17867660,-16783686,5818182,8049029,-13866611,-1005653,0,2926915,50,252285,1835159,-7053165,1591914,372559,276335,83804⟩ 265316 ⟨by decide,by decide,by decide,mixG64_aux_1_63⟩
      norm_num[Line53.total,Line53.offset] at rateaux5
      have rgM64_0_skip_mid:=duo _ _ (TriEligible72.toMix quoteM640skipmidx72)
      norm_num[Line53.total,Line53.offset] at rgM64_0_skip_mid
      rcases motion64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
      ·linarith only[band.cc,w5x1,fee,mfee,band.xx,b.un,b.sn,b.dn,b.n1,rgM64_0_skip_mid,b.ixn,b.p15,b.p11,b.p9,rateaux14,mn,w5x0,b.hb,b.p8,b.p16,b.n0,mv.core.plain53.r0,eqdt,rateG20]
      ·linarith only[band.cc,b.p16,fee,mfee,band.xx,b.un,b.dn,b.p10,rgM64_0_skip_mid,b.p15,b.p11,b.p9,rateaux14,mn,w5x1,w5x2,b.p8,b.n0,mv.core.plain53.r0,eqdt,b.n1,rateG20]
      ·linarith only[mn,w5x0,fee,mfee,band.xx,b.un,band.cc,b.sn,b.dn,band.cap,b.p11,b.ixn,b.p15,b.ha,rateaux5,b.tn,rateG9,b.p8,b.n3,b.hb,b.p17,b.n0,gate.short41b]
      ·linarith only[band.cc,b.p10,rateaux14,rateG9,b.n0,b.un,b.dn,rateaux5,rateaux3,b.p15,b.p11,b.p9,mn,band.xx,b.p17,w5x2,fee,b.p8,eqdt,b.n1,mfee]
    | skip =>
      simp only[MixFee62] at mfee
      have rateG18:=prices ⟨8757433,15626886,-24569925,5229199,7056364,-12284962,-3527985,0,412951,14078670,0,5000000000,-3516629,20,328781,0,244617⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certG64new8732⟩
      norm_num[Line53.total,Line53.offset] at rateG18
      have rateG5:=prices ⟨313270656,195836407,-445689955,94608616,128457651,-223066227,-62026632,0,3773191,0,0,5000000000,-62549610,20,5932836,234907,4312376⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x2x60⟩
      norm_num[Line53.total,Line53.offset] at rateG5
      have rateskip16:=duo ⟨1747436726,1171217687,-1699319872,334145618,1011505502,-1345635119,-421231938,0,132257242,1157177304,27401399,39453846,-381251092,100,0,38859892,29408602⟩ 0 ⟨by decide,by decide,by decide,cashG64x68p1667fda45c⟩
      norm_num[Line53.total,Line53.offset] at rateskip16
      have rateskip17:=duo ⟨65139364,63775727,-61212909,13077904,36938096,-50000000,-16088039,0,5399506,66301602,909591,60427028,-13928056,100,0,1513831,1043618⟩ 0 ⟨by decide,by decide,by decide,pay71PriceCaseG64y60x746q0⟩
      norm_num[Line53.total,Line53.offset] at rateskip17
      have rateskip8:=duo ⟨17947153,17715423,-16639665,3726858,10021839,-13748097,-4268827,0,1024605,50,250130,1592923,-3740979,0,0,193186,351274⟩ 0 ⟨by decide,by decide,by decide,mixG64_skip_1_63⟩
      norm_num[Line53.total,Line53.offset] at rateskip8
      have rgM64_0_skip_mid:=duo _ _ (TriEligible72.toMix quoteM640skipmidx72)
      norm_num[Line53.total,Line53.offset] at rgM64_0_skip_mid
      rcases motion64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
      ·linarith only[band.cc,rateskip17,fee,band.xx,b.un,b.sn,b.dn,rgM64_0_skip_mid,rateG18,b.ixn,b.p15,b.p11,b.p9,mn,b.hb,mv.core.plain53.r0,b.p16,w5x0,b.n0,b.n1,w5x1,eqdt,b.p17]
      ·linarith only[band.cc,rateskip17,fee,band.xx,b.un,b.p10,b.dn,rateG18,b.p15,b.p11,b.p9,mn,w5x1,mv.core.plain53.r0,b.p16,b.p17,b.n0,b.n1,w5x2,eqdt,rgM64_0_skip_mid]
      ·linarith only[band.cc,rateskip8,fee,band.xx,b.un,b.sn,b.dn,b.n0,b.p11,b.ixn,b.p8,b.p9,mn,rateG5,band.cap,b.p16,mv.core.plain53.r0,b.hb,b.tn,b.p15,w5x0,b.n3,gate.short41b]
      ·linarith only[band.cc,b.n1,fee,band.xx,b.un,b.p10,rateG18,rateskip16,b.p15,b.p11,b.p9,rateskip17,b.p17,b.p16,b.dn,rateG5,mn,w5x2,rateskip8,mv.core.plain53.r0,eqdt]
    | psi =>
      simp only[MixFee62] at mfee
      rw[max_eq_left cut] at mfee
      have rateG11:=prices ⟨313270656,195836407,-445689955,94608616,128457651,-223066227,-62026632,0,3773191,0,0,5000000000,-62549610,20,5932836,234907,4312376⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x2x60⟩
      norm_num[Line53.total,Line53.offset] at rateG11
      have rateG29:=prices ⟨8757433,15626886,-24569925,5229199,7056364,-12284962,-3527985,0,412951,14078670,0,5000000000,-3516629,20,328781,0,244617⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certG64new8732⟩
      norm_num[Line53.total,Line53.offset] at rateG29
      have ratepsi1:=duo ⟨1812241900,1841757060,-1730424397,383637104,1045885143,-1429506248,-300024697,0,50413631,1392910039,26007331,58637867,-547787791,100,49678752,0,31500109⟩ 10929634 ⟨by decide,by decide,by decide,cLocalG64At64x65_2⟩
      norm_num[Line53.total,Line53.offset] at ratepsi1
      have ratepsi20:=duo ⟨1590495906,1139752228,-1594252406,338254307,962192043,-1300430350,-245641305,0,27642504,5000,29088953,63060361,-510404977,100,49213526,0,1872617⟩ 49450554 ⟨by decide,by decide,by decide,cost700x130q3⟩
      norm_num[Line53.total,Line53.offset] at ratepsi20
      have ratepsi28:=duo ⟨1565644215,1434191433,-1602093439,302491824,1004406845,-1306882668,-251488494,0,44983099,1259321427,29206268,40808175,-528897930,100,48926654,0,27782618⟩ 13858958 ⟨by decide,by decide,by decide,pay71PriceCaseG64y60x114q3⟩
      norm_num[Line53.total,Line53.offset] at ratepsi28
      have ratepsi8:=duo ⟨8200989720,7668656405,-8181173787,1695929472,4983229839,-6679143311,-1327955414,0,246197170,8080828429,149831501,209329420,-2663031107,100,253448289,0,11200867⟩ 258072692 ⟨by decide,by decide,by decide,pay71Shared64x74163⟩
      norm_num[Line53.total,Line53.offset] at ratepsi8
      have rgM64_0_psi_mid:=duo _ _ (TriEligible72.toMix quoteM640psimidx72)
      norm_num[Line53.total,Line53.offset] at rgM64_0_psi_mid
      rcases motion64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
      ·linarith only[band.cc,mn,fee,mfee,b.un,b.p10,b.dn,mv.core.plain53.r0,b.n3,b.p15,b.p11,b.p9,b.n1,w5x0,b.p17,b.p16,rateG29,b.n0,rgM64_0_psi_mid,w5x1,eqdt]
      ·linarith only[band.cc,fee,mfee,b.p17,b.dn,b.p10,eqdt,b.n3,b.p15,b.p11,b.p9,b.n1,w5x1,mv.core.plain53.r0,b.p16,rateG29,b.n0,rgM64_0_psi_mid,w5x2,mn,eqdu]
      ·linarith only[band.cc,rateG11,mfee,band.xx,b.un,b.dn,b.n0,b.p11,b.p15,b.p9,ratepsi20,mv.core.plain53.r0,b.p16,b.p10,band.cap,b.n1,b.p8,w5x0,fee,b.n3,eqdt,gate.short41b]
      ·linarith only[band.cc,mfee,ratepsi1,b.un,b.sn,b.dn,ratepsi28,rateG29,b.ixn,b.p15,b.p11,b.p9,fee,ratepsi8,b.p16,mv.core.plain53.r0,b.hb,eqdt,b.n0,rgM64_0_psi_mid,w5x2,mn,b.p17]
   ·rw[max_eq_right cut] at fee
    cases sel with
    | aux =>
      simp only[MixFee62] at mfee
      have rateG20:=prices ⟨8757433,15626886,-24569925,5229199,7056364,-12284962,-3527985,0,412951,14078670,0,5000000000,-3516629,20,328781,0,244617⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certG64new8732⟩
      norm_num[Line53.total,Line53.offset] at rateG20
      have rateG9:=prices ⟨313270656,195836407,-445689955,94608616,128457651,-223066227,-62026632,0,3773191,0,0,5000000000,-62549610,20,5932836,234907,4312376⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x2x60⟩
      norm_num[Line53.total,Line53.offset] at rateG9
      have rateaux14:=duo ⟨65139364,63775727,-61212909,19400996,30615004,-50000000,-2735759,0,11492279,77876244,909591,63941622,-27353068,6092428,1744910,1032263,227980⟩ 1015388 ⟨by decide,by decide,by decide,pay71PriceCaseG64y60x745q0⟩
      norm_num[Line53.total,Line53.offset] at rateaux14
      have rateaux3:=duo ⟨1688995814,1190708336,-1717758743,538204924,822619383,-1360808307,-71309976,0,273585126,1409424417,27677275,68382929,-740551390,149144080,49597733,38608008,5942498⟩ 24857330 ⟨by decide,by decide,by decide,cashG64x68p81fa6ae574⟩
      norm_num[Line53.total,Line53.offset] at rateaux3
      have rateaux5:=duo ⟨17490687,17867660,-16783686,5818182,8049029,-13866611,-1005653,0,2926915,50,252285,1835159,-7053165,1591914,372559,276335,83804⟩ 265316 ⟨by decide,by decide,by decide,mixG64_aux_1_63⟩
      norm_num[Line53.total,Line53.offset] at rateaux5
      have rgM64_0_skip_mid:=duo _ _ (TriEligible72.toMix quoteM640skipmidx72)
      norm_num[Line53.total,Line53.offset] at rgM64_0_skip_mid
      have rgM64_1_aux_mid:=duo _ _ (TriEligible72.toMix quoteM641auxmidx72)
      norm_num[Line53.total,Line53.offset] at rgM64_1_aux_mid
      rcases motion64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
      ·linarith only[band.cc,b.hb,fee,mfee,band.xx,b.p8,b.ixn,rateG20,b.n0,eqdt,rgM64_0_skip_mid,rgM64_1_aux_mid,w5x1,b.p15,rateaux14,b.un,b.p9,b.p11,b.dn,b.n1,w5x0,mn,b.sn]
      ·linarith only[band.cc,b.p15,fee,mfee,band.xx,b.p8,rateaux14,b.dn,b.p11,b.un,rgM64_0_skip_mid,w5x2,mn,b.n1,rgM64_1_aux_mid,eqdt,b.p9,b.p10,rateG20,w5x1,b.n0]
      ·linarith only[band.cc,mfee,fee,band.xx,b.p8,band.cap,b.un,rateG9,b.dn,rateaux5,mn,b.tn,b.p10,gate.short41b,b.n0,b.p9,w5x0,b.n3,b.p15,b.p11,cut]
      ·linarith only[band.cc,b.tn,rateG9,mfee,rateaux5,rateaux3,band.xx,mn,b.p8,b.un,b.hb,b.ixn,w5x2,b.p15,rateaux14,cut,b.n1,b.dn,b.p9,b.sn,fee,b.p11,b.n0]
    | skip =>
      simp only[MixFee62] at mfee
      have rateG18:=prices ⟨8757433,15626886,-24569925,5229199,7056364,-12284962,-3527985,0,412951,14078670,0,5000000000,-3516629,20,328781,0,244617⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certG64new8732⟩
      norm_num[Line53.total,Line53.offset] at rateG18
      have rateG5:=prices ⟨313270656,195836407,-445689955,94608616,128457651,-223066227,-62026632,0,3773191,0,0,5000000000,-62549610,20,5932836,234907,4312376⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x2x60⟩
      norm_num[Line53.total,Line53.offset] at rateG5
      have rateskip16:=duo ⟨1747436726,1171217687,-1699319872,334145618,1011505502,-1345635119,-421231938,0,132257242,1157177304,27401399,39453846,-381251092,100,0,38859892,29408602⟩ 0 ⟨by decide,by decide,by decide,cashG64x68p1667fda45c⟩
      norm_num[Line53.total,Line53.offset] at rateskip16
      have rateskip17:=duo ⟨65139364,63775727,-61212909,13077904,36938096,-50000000,-16088039,0,5399506,66301602,909591,60427028,-13928056,100,0,1513831,1043618⟩ 0 ⟨by decide,by decide,by decide,pay71PriceCaseG64y60x746q0⟩
      norm_num[Line53.total,Line53.offset] at rateskip17
      have rateskip8:=duo ⟨17947153,17715423,-16639665,3726858,10021839,-13748097,-4268827,0,1024605,50,250130,1592923,-3740979,0,0,193186,351274⟩ 0 ⟨by decide,by decide,by decide,mixG64_skip_1_63⟩
      norm_num[Line53.total,Line53.offset] at rateskip8
      have rgM64_0_skip_mid:=duo _ _ (TriEligible72.toMix quoteM640skipmidx72)
      norm_num[Line53.total,Line53.offset] at rgM64_0_skip_mid
      rcases motion64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
      ·linarith only[band.cc,eqdt,fee,band.xx,b.un,b.dn,rgM64_0_skip_mid,rateG18,b.p8,b.p11,b.p15,b.n0,b.n1,b.p9,b.p10,w5x0,rateskip17,mn,w5x1,cut]
      ·linarith only[band.cc,fee,band.xx,cut,b.p10,eqdt,u0,b.n0,mn,b.p15,w5x1,b.p8,b.n1,b.p9,b.p11,rateG18,rateskip17,rgM64_0_skip_mid,w5x2,b.un]
      ·linarith only[b.p15,cut,fee,band.xx,b.tn,w5x0,b.p8,b.n0,b.p11,b.un,band.cap,band.cc,b.p10,b.p9,rateG5,b.n3,mn,b.dn,gate.short41b,rateskip8]
      ·linarith only[band.cc,rateskip17,fee,band.xx,b.hb,rateG5,b.sn,eqdt,w5x2,b.n1,b.dn,b.p15,b.p8,cut,b.p9,b.ixn,rateskip16,rateskip8,rateG18,b.p11,mn,b.un]
    | psi =>
      simp only[MixFee62] at mfee
      rw[max_eq_right cut] at mfee
      have rateG11:=prices ⟨313270656,195836407,-445689955,94608616,128457651,-223066227,-62026632,0,3773191,0,0,5000000000,-62549610,20,5932836,234907,4312376⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x2x60⟩
      norm_num[Line53.total,Line53.offset] at rateG11
      have rateG29:=prices ⟨8757433,15626886,-24569925,5229199,7056364,-12284962,-3527985,0,412951,14078670,0,5000000000,-3516629,20,328781,0,244617⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certG64new8732⟩
      norm_num[Line53.total,Line53.offset] at rateG29
      have ratepsi2:=duo ⟨1833714479,1834595732,-1723649518,404422863,1019524395,-1423931258,-305086617,0,51982806,1600690970,25905967,36705412,-539410729,100,49930576,0,13103945⟩ 36959820 ⟨by decide,by decide,by decide,cLocalG64At64x65_3⟩
      norm_num[Line53.total,Line53.offset] at ratepsi2
      have ratepsi20:=duo ⟨1590495906,1139752228,-1594252406,338254307,962192043,-1300430350,-245641305,0,27642504,5000,29088953,63060361,-510404977,100,49213526,0,1872617⟩ 49450554 ⟨by decide,by decide,by decide,cost700x130q3⟩
      norm_num[Line53.total,Line53.offset] at ratepsi20
      have ratepsi22:=duo ⟨1564585041,1434544679,-1602427622,319345296,987828369,-1307157665,-267812325,0,59839437,2027170709,29211267,41920142,-518598570,100,49452745,0,8991655⟩ 39978116 ⟨by decide,by decide,by decide,pay71PriceCaseG64y60x148q3⟩
      norm_num[Line53.total,Line53.offset] at ratepsi22
      have ratepsi28:=duo ⟨1565644215,1434191433,-1602093439,302491824,1004406845,-1306882668,-251488494,0,44983099,1259321427,29206268,40808175,-528897930,100,48926654,0,27782618⟩ 13858958 ⟨by decide,by decide,by decide,pay71PriceCaseG64y60x114q3⟩
      norm_num[Line53.total,Line53.offset] at ratepsi28
      have ratepsi8:=duo ⟨8200989720,7668656405,-8181173787,1695929472,4983229839,-6679143311,-1327955414,0,246197170,8080828429,149831501,209329420,-2663031107,100,253448289,0,11200867⟩ 258072692 ⟨by decide,by decide,by decide,pay71Shared64x74163⟩
      norm_num[Line53.total,Line53.offset] at ratepsi8
      have rgM64_0_psi_mid:=duo _ _ (TriEligible72.toMix quoteM640psimidx72)
      norm_num[Line53.total,Line53.offset] at rgM64_0_psi_mid
      rcases motion64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
      ·linarith only[band.cc,ratepsi22,fee,mfee,b.p8,b.n0,b.dn,w5x1,b.n3,w5x0,b.ixn,b.p15,b.un,eqdt,mn,b.p9,b.sn,b.p11,b.hb,b.n1,rgM64_0_psi_mid,rateG29]
      ·linarith only[band.cc,fee,mfee,eqdt,w5x2,b.un,b.dn,b.n0,b.p8,ratepsi22,w5x1,b.p15,b.n3,mn,b.p9,rateG29,b.p10,rgM64_0_psi_mid,b.n1,b.p11]
      ·linarith only[band.cc,cut,mfee,band.cap,band.xx,mn,b.n1,w5x0,b.n0,b.un,fee,b.p11,b.dn,b.p8,eqdt,b.sn,b.p15,b.hb,b.p9,ratepsi20,b.ixn,b.n3,rateG11]
      ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p11,b.p15,b.dn,b.un,b.sn,b.hb,b.ixn,band.cc,mn,ratepsi2,ratepsi8,ratepsi28,rateG29,fee,mfee,eqdt,rgM64_0_psi_mid,w5x2]
  intro j l g jn hn jn1 ln l1 gn gd0 hbad
  constructor
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have guard:=(gd.2.1 rfl).1 cut
    cases sel with
    | aux =>
      simp only[MixFee62] at mfee
      have rateaux12:=duo ⟨330168777,260222239,-358433305,97791434,196400381,193252401,-3139980,0,88171513,5000,5968736,8419306,-175756607,45640935,10229961,0,2304520⟩ 7606806 ⟨by decide,by decide,by decide,cashG64x68p998037d103⟩
      norm_num[Line53.total,Line53.offset] at rateaux12
      have rateaux14:=duo ⟨65139364,63775727,-61212909,19400996,30615004,-50000000,-2735759,0,11492279,77876244,909591,63941622,-27353068,6092428,1744910,1032263,227980⟩ 1015388 ⟨by decide,by decide,by decide,pay71PriceCaseG64y60x745q0⟩
      norm_num[Line53.total,Line53.offset] at rateaux14
      have rateaux3:=duo ⟨1688995814,1190708336,-1717758743,538204924,822619383,-1360808307,-71309976,0,273585126,1409424417,27677275,68382929,-740551390,149144080,49597733,38608008,5942498⟩ 24857330 ⟨by decide,by decide,by decide,cashG64x68p81fa6ae574⟩
      norm_num[Line53.total,Line53.offset] at rateaux3
      have rateaux5:=duo ⟨17490687,17867660,-16783686,5818182,8049029,-13866611,-1005653,0,2926915,50,252285,1835159,-7053165,1591914,372559,276335,83804⟩ 265316 ⟨by decide,by decide,by decide,mixG64_aux_1_63⟩
      norm_num[Line53.total,Line53.offset] at rateaux5
      have rgM64_0_aux_mid:=duo _ _ (TriEligible72.toMix quoteM640auxmidx72)
      norm_num[Line53.total,Line53.offset] at rgM64_0_aux_mid
      have rgM64_0_skip_mid:=duo _ _ (TriEligible72.toMix quoteM640skipmidx72)
      norm_num[Line53.total,Line53.offset] at rgM64_0_skip_mid
      rcases motion64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
      ·linarith only[band.cc,w5x1,fee,mfee,band.xx,mn,jn,rateaux12,bad4,u0,b.r3,b.n3,rgM64_0_skip_mid,b.p15,b.r0,b.p9,b.r4,w5x0,gn,b.dn,b.p8,b.p16,hbad,b.r6,bad3,l1,rateaux14]
      ·linarith only[band.cc,gn,band.xx,u0,mn,b.r4,rateaux12,mfee,fee,jn,b.r3,b.n3,rgM64_0_skip_mid,b.p15,b.r0,b.p9,b.dn,w5x1,w5x2,b.p8,b.p16,hbad,b.r6,bad3,l1,bad4,rateaux14]
      ·linarith only[band.cc,fee,mfee,band.xx,band.cap,guard,b.dn,u0,fit65.variation,l1,b.r3,bad0,jn,b.p8,b.p15,mn,b.p9,b.p10,b.n0,rateaux5,bad5,b.r6,b.p16,w5x0,b.r0,gd0,hbad]
      ·linarith only[band.cc,rgM64_0_aux_mid,l1,band.xx,u0,b.r6,b.dn,gn,jn,bad3,b.r3,b.n0,b.n3,b.r0,b.p15,fee,b.p9,b.r4,b.p10,rateaux3,w5x2,rateaux5,b.p16,hbad,mn,mfee,b.n1]
    | skip =>
      simp only[MixFee62] at mfee
      have rateskip16:=duo ⟨1747436726,1171217687,-1699319872,334145618,1011505502,-1345635119,-421231938,0,132257242,1157177304,27401399,39453846,-381251092,100,0,38859892,29408602⟩ 0 ⟨by decide,by decide,by decide,cashG64x68p1667fda45c⟩
      norm_num[Line53.total,Line53.offset] at rateskip16
      have rateskip17:=duo ⟨65139364,63775727,-61212909,13077904,36938096,-50000000,-16088039,0,5399506,66301602,909591,60427028,-13928056,100,0,1513831,1043618⟩ 0 ⟨by decide,by decide,by decide,pay71PriceCaseG64y60x746q0⟩
      norm_num[Line53.total,Line53.offset] at rateskip17
      have rateskip6:=duo ⟨370039852,246924823,-345853460,70113437,213726532,122675712,-91042821,0,31800315,5000,5780521,8327236,-80117186,100,0,8209830,6165966⟩ 0 ⟨by decide,by decide,by decide,cashG64x68pa10a60593a⟩
      norm_num[Line53.total,Line53.offset] at rateskip6
      have rateskip8:=duo ⟨17947153,17715423,-16639665,3726858,10021839,-13748097,-4268827,0,1024605,50,250130,1592923,-3740979,0,0,193186,351274⟩ 0 ⟨by decide,by decide,by decide,mixG64_skip_1_63⟩
      norm_num[Line53.total,Line53.offset] at rateskip8
      have rgM64_0_skip_mid:=duo _ _ (TriEligible72.toMix quoteM640skipmidx72)
      norm_num[Line53.total,Line53.offset] at rgM64_0_skip_mid
      rcases motion64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
      ·linarith only[band.cc,b.r3,fee,band.xx,b.r6,b.dn,w5x0,b.n3,rateskip17,gd0,hbad,u0,jn,b.p15,b.p10,b.p9,b.p16,rateskip6,b.r0,l1,mn,w5x1,bad3,rgM64_0_skip_mid,bad4,b.p8]
      ·linarith only[band.cc,b.r3,fee,band.xx,rateskip17,b.r6,b.dn,w5x1,b.n3,gd0,hbad,u0,jn,b.p15,b.r4,b.p9,rateskip6,b.p16,b.r0,l1,mn,w5x2,bad3,rgM64_0_skip_mid,bad4,b.p10]
      ·linarith only[band.cc,b.p10,band.xx,u0,bad0,b.dn,mn,b.p8,b.r3,rateskip8,bad5,fee,b.p15,band.cap,b.p9,hbad,guard,fit65.variation,b.p16,b.r0,b.r6,bad2,w5x0,jn,gd0,b.n0]
      ·linarith only[rateskip8,mn,band.xx,b.p15,jn,b.p10,b.n1,b.n3,b.dn,rateskip16,hbad,gd0,bad3,b.r0,b.p9,fee,b.r6,band.cc,b.p16,u0,b.p8,l1,b.r3,w5x2,rgM64_0_skip_mid,b.tn]
    | psi =>
      simp only[MixFee62] at mfee
      rw[max_eq_left cut] at mfee
      cases mode with
      | e =>
        simp only[jetFee72] at jet
        have rateG11:=prices ⟨313270656,195836407,-445689955,94608616,128457651,-223066227,-62026632,0,3773191,0,0,5000000000,-62549610,20,5932836,234907,4312376⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x2x60⟩
        norm_num[Line53.total,Line53.offset] at rateG11
        have ratepsi13:=duo ⟨354766984,252018483,-350672249,77211979,210593330,-287789309,-61236274,0,12613706,437143365,5852618,8181753,-111007259,100,10637448,0,2598994⟩ 7512087 ⟨by decide,by decide,by decide,cashG64x68pb2b4915753⟩
        norm_num[Line53.total,Line53.offset] at ratepsi13
        have ratepsi14:=duo ⟨1660117325,1200339612,-1726870284,349815745,1018506370,-1368306115,-275252656,0,43492825,1248135780,27813599,38862536,-536790404,100,50050568,0,30000815⟩ 11097800 ⟨by decide,by decide,by decide,cashG64x68pc00a6ed276⟩
        norm_num[Line53.total,Line53.offset] at ratepsi14
        have ratepsi20:=duo ⟨1590495906,1139752228,-1594252406,338254307,962192043,-1300430350,-245641305,0,27642504,5000,29088953,63060361,-510404977,100,49213526,0,1872617⟩ 49450554 ⟨by decide,by decide,by decide,cost700x130q3⟩
        norm_num[Line53.total,Line53.offset] at ratepsi20
        have ratepsi23:=duo ⟨1196884479,1146399999,-1600541442,329279545,976341998,-1305605544,-269169194,0,57932704,2012775348,29183047,40775735,-514948210,100,49585736,0,9682503⟩ 38244791 ⟨by decide,by decide,by decide,cost700x120q3⟩
        norm_num[Line53.total,Line53.offset] at ratepsi23
        have rgM64_0_psi_mid:=duo _ _ (TriEligible72.toMix quoteM640psimidx72)
        norm_num[Line53.total,Line53.offset] at rgM64_0_psi_mid
        have rgM64_0_skip_mid:=duo _ _ (TriEligible72.toMix quoteM640skipmidx72)
        norm_num[Line53.total,Line53.offset] at rgM64_0_skip_mid
        have rgT64_0_e_k8192:=trio _ _ _ quoteT640ek8192x72
        norm_num[Line53.total,Line53.offset] at rgT64_0_e_k8192
        have rgT64_0_e_res:=trio _ _ _ quoteT640eresx72
        norm_num[Line53.total,Line53.offset] at rgT64_0_e_res
        have rgT64_0_e_tall:=trio _ _ _ quoteT640etallx72
        norm_num[Line53.total,Line53.offset] at rgT64_0_e_tall
        have rgT64_1_e_a13440:=trio _ _ _ quoteT641ea13440x72
        norm_num[Line53.total,Line53.offset] at rgT64_1_e_a13440
        have rgT64_1_e_k8192:=trio _ _ _ quoteT641ek8192x72
        norm_num[Line53.total,Line53.offset] at rgT64_1_e_k8192
        have rgT64_1_e_mid:=trio _ _ _ quoteT641emidx72
        norm_num[Line53.total,Line53.offset] at rgT64_1_e_mid
        rcases grid rfl with gq0|gq0|gq0|gq0|⟨gq0,gq1,gq2,gq3⟩|⟨gq0,gq1,gq2,gq3⟩|⟨gq0,gq1,gq2⟩|⟨gq0,gq1,gq2,gq3⟩|⟨gq0,gq1,gq2,gq3⟩|⟨gq0,gq1,gq2,gq3⟩|⟨gq0,gq1,gq2,gq3⟩|⟨gq0,gq1,gq2,gq3⟩|⟨gq0,gq1,gq2,gq3⟩|⟨gq0,gq1,gq2,gq3⟩
        ·rcases motion64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
         ·linarith only[band.cc,b.r6,fee,jet,mfee,b.r3,b.r0,b.r4,mn,rgM64_0_psi_mid,b.dn,hbad,u0,jn,b.p15,b.ha,b.p9,b.sn,w5x0,b.p16,rgT64_1_e_mid,w5x1,ratepsi13,gn,l1,b.n0,bad5,bad3]
         ·linarith only[band.cc,b.r6,fee,jet,mfee,b.r3,b.r0,b.r4,mn,b.dn,hbad,u0,jn,b.p15,b.ha,b.p9,b.sn,w5x1,b.p16,rgT64_1_e_mid,w5x2,b.n0,ratepsi13,gn,l1,rgM64_0_psi_mid,bad5,bad3]
         ·linarith only[gq0,w5x0]
         ·linarith only[band.cc,w5x2,fee,gq0,mn,mfee,b.r3,b.r4,rgM64_0_psi_mid,rgT64_1_e_mid,b.dn,hbad,u0,b.p15,b.ha,b.p9,b.sn,ratepsi23,b.r6,b.p16,jet,b.r0,ratepsi13,gn,l1,bad3,b.n0,jn]
        ·linarith only[band.cc,ratepsi20,b.n3,jet,band.xx,b.r3,gn,b.p8,band.cap,u0,b.r6,guard,l1,jn,hbad,b.r0,b.r4,b.p15,b.p9,b.dn,b.p16,rgT64_0_e_tall,fee,gq0,rgT64_1_e_a13440,bad3,rateG11,mfee]
        ·rcases motion64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
         ·linarith only[gq0,w5x0,b.p14]
         ·linarith only[w5x1,gq0,b.p14]
         ·linarith only[band.cc,l1,rgT64_1_e_a13440,jet,fee,band.xx,bad5,jn,b.r6,b.dn,bad3,b.r3,b.r0,b.p15,hbad,b.p9,w5x0,rateG11,b.r4,b.p16,b.p8,mfee,rgT64_0_e_tall,gn,band.zn,band.cap,rgT64_0_e_res,u0]
         ·linarith only[band.cc,w5x2,fee,rgT64_0_e_tall,gq0,band.xx,b.n3,b.r4,l1,bad4,b.p8,hbad,jn,b.p15,jet,b.p9,u0,gn,b.p16,b.r0,b.dn,b.r3,bad3,mfee,rateG11,b.r6,rgT64_0_e_k8192,ratepsi14]
        ·linarith only[band.cc,b.r4,bad3,jet,ratepsi13,b.tn,b.r3,rgT64_1_e_mid,b.r0,b.r6,fee,b.dn,hbad,u0,jn,b.p15,b.p8,b.p9,b.p16,b.n3,mfee,mn,bad4,gq0,l1,gn,rgT64_1_e_k8192]
        ·linarith only[band.cc,b.dn,fee,gq2,jet,b.r3,l1,mfee,b.n0,u0,gq3,rgM64_0_psi_mid,ratepsi13,b.r4,hbad,b.p15,b.sn,b.p9,jn,gn,b.r0,b.p16,b.r6,gq0,b.ha,bad3,ratepsi23,rgT64_1_e_mid]
        ·linarith only[band.cc,gq3,fee,gq2,bad4,band.xx,b.r3,b.n3,u0,b.p10,gn,b.tn,b.r0,hbad,b.dn,b.p15,b.p9,jn,rgM64_0_skip_mid,b.p16,l1,bad3,rgT64_0_e_k8192,b.r4,b.r6,gq0,jet]
        ·linarith only[band.cc,b.r0,fee,jet,rgT64_0_e_k8192,b.r3,rgT64_0_e_tall,u0,l1,gn,mfee,b.r4,hbad,b.dn,b.p15,b.p9,jn,rgT64_1_e_a13440,b.p16,gq2,b.n3,b.p8,gq0,bad3,b.r6,bad4,b.tn]
        ·linarith only[band.cc,gq3,fee,jet,gq2,mn,b.p8,b.r3,b.n3,u0,bad3,b.r6,b.r0,hbad,b.r4,b.p15,b.p9,rgT64_1_e_mid,b.dn,l1,b.p16,jn,mfee,b.n0,ratepsi23,ratepsi13,gn]
        ·linarith only[band.cc,b.r0,jet,fee,ratepsi23,b.p8,b.r3,b.n3,u0,ratepsi13,l1,hbad,b.r4,b.p15,b.p9,gq2,b.dn,b.p16,mn,jn,bad3,mfee,rgT64_1_e_mid,gq3,b.r6,b.n0,gn]
        ·linarith only[b.n3,bad3,mfee,fee,b.p8,u0,b.p15,gn,b.r3,bad4,jn,l1,hbad,b.r6,b.p9,jet,b.dn,gq2,b.p16,rgT64_1_e_mid,b.r4,band.cc,b.r0,gq3,mn,rgT64_0_e_k8192,rgT64_1_e_k8192]
        ·linarith only[jet,b.dn,bad3,rgT64_1_e_k8192,b.r6,gq3,u0,b.r3,b.tn,jn,l1,bad4,b.r0,fee,hbad,mfee,b.p15,b.p9,b.n3,rgT64_0_e_k8192,b.p16,b.r4,b.p8,gq1,band.cc,mn,gn]
        ·linarith only[band.cc,bad4,bad3,mfee,rgT64_1_e_k8192,u0,b.r3,jn,l1,b.n3,rgT64_0_e_k8192,hbad,b.r6,b.p9,b.p15,gq3,b.dn,fee,b.p16,b.r4,b.r0,gq1,jet,mn,gn,b.tn,b.p10]
        ·linarith only[mfee,rgT64_1_e_a13440,bad3,rgT64_1_e_mid,u0,b.p15,gq3,jn,l1,b.p8,hbad,b.r6,b.p9,jet,band.cc,b.dn,fee,b.p16,b.r4,b.r0,gq1,ratepsi20,b.r3,gq0,rgT64_0_e_res,b.n0,gn]
        ·linarith only[mfee,rgT64_1_e_a13440,bad3,ratepsi20,b.r4,u0,b.r3,gq3,jn,l1,gn,gq0,hbad,b.r6,b.p15,b.p9,band.cc,b.dn,fee,b.p16,rgT64_1_e_mid,b.r0,gq1,jet,rgT64_0_e_res,b.n0,b.p8]
      | d =>
        simp only[jetFee72] at jet
        have ratepsi23:=duo ⟨1196884479,1146399999,-1600541442,329279545,976341998,-1305605544,-269169194,0,57932704,2012775348,29183047,40775735,-514948210,100,49585736,0,9682503⟩ 38244791 ⟨by decide,by decide,by decide,cost700x120q3⟩
        norm_num[Line53.total,Line53.offset] at ratepsi23
        have rgM64_0_psi_mid:=duo _ _ (TriEligible72.toMix quoteM640psimidx72)
        norm_num[Line53.total,Line53.offset] at rgM64_0_psi_mid
        have rgM64_0_skip_mid:=duo _ _ (TriEligible72.toMix quoteM640skipmidx72)
        norm_num[Line53.total,Line53.offset] at rgM64_0_skip_mid
        have rgT64_0_d_top:=trio _ _ _ quoteT640dtopx72
        norm_num[Line53.total,Line53.offset] at rgT64_0_d_top
        have rgT64_1_d_mid:=trio _ _ _ quoteT641dmidx72
        norm_num[Line53.total,Line53.offset] at rgT64_1_d_mid
        have rgT64_1_d_top:=trio _ _ _ quoteT641dtopx72
        norm_num[Line53.total,Line53.offset] at rgT64_1_d_top
        rcases motion64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
        ·linarith only[b.n0,b.n3,b.p15,b.p16,b.dn,b.tn,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,u0,band.cc,mn,ratepsi23,fee,cut,mfee,jn,l1,hbad,bad3,bad5,rgM64_0_psi_mid,w5x0,w5x1]
        ·linarith only[b.n0,b.n3,b.p15,b.p16,b.dn,b.tn,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,u0,band.cc,band.xx,ratepsi23,fee,cut,mfee,jn,l1,hbad,bad3,bad5,rgM64_0_psi_mid,rgT64_1_d_mid,w5x1,w5x2]
        ·linarith only[band.cc,b.r3,b.n1,mfee,band.xx,u0,band.cap,rgT64_1_d_top,b.n3,w5x0,bad1,b.r0,b.dn,b.n0,b.p15,hbad,b.p9,b.r4,l1,b.p16,b.p8,bad3,band.zn,b.r6,jn,gd0,fee]
        ·linarith only[band.cc,b.r3,fee,jet,rgM64_0_psi_mid,band.xx,rgM64_0_skip_mid,bad3,bad4,l1,b.dn,hbad,u0,jn,b.p15,b.p8,b.p9,gn,b.r6,b.p16,b.n3,b.r0,rgT64_1_d_mid,b.r4,w5x2,mfee,b.n0,rgT64_0_d_top]
      | z =>
        have rateG10:=prices ⟨1032020498,780518103,-943063343,240108907,545087536,-271794316,-264720081,-137844468,17637834,0,0,5000000000,-171887762,20,21392695,407122,9455071⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x1x60⟩
        norm_num[Line53.total,Line53.offset] at rateG10
        have rateG11:=prices ⟨313270656,195836407,-445689955,94608616,128457651,-223066227,-62026632,0,3773191,0,0,5000000000,-62549610,20,5932836,234907,4312376⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x2x60⟩
        norm_num[Line53.total,Line53.offset] at rateG11
        have rateG26:=prices ⟨12372237934,9092008016,-23132837122,4989721157,6601094385,-6200375407,-3198952252,69220564,230261166,2136008746,0,960,-3365748337,2120,337998729,21642852,216536332⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG64y60p3⟩
        norm_num[Line53.total,Line53.offset] at rateG26
        have rateG9:=prices ⟨246214661,109817879,-415363707,89907591,117774312,-74978513,-58835977,0,4202724,0,0,5000000000,-58425858,20,5303352,39673,4121495⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x0x60⟩
        norm_num[Line53.total,Line53.offset] at rateG9
        have ratepsi20:=duo ⟨1590495906,1139752228,-1594252406,338254307,962192043,-1300430350,-245641305,0,27642504,5000,29088953,63060361,-510404977,100,49213526,0,1872617⟩ 49450554 ⟨by decide,by decide,by decide,cost700x130q3⟩
        norm_num[Line53.total,Line53.offset] at ratepsi20
        have ratepsi27:=duo ⟨18158463,17644949,-16572994,4170276,9523559,-13693234,-3174463,0,297784,50,249133,2077499,-4724355,20,377374,0,171865⟩ 278021 ⟨by decide,by decide,by decide,mixG64_psi_2_63⟩
        norm_num[Line53.total,Line53.offset] at ratepsi27
        have rgT64_1_z_mid:=trio _ _ _ quoteT641zmidx72
        norm_num[Line53.total,Line53.offset] at rgT64_1_z_mid
        rcases motion64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
        ·linarith only[w5x0,w5x1,fee,mfee,band.xx,b.n0,b.r3,u0,rateG26,b.r0,bad4,l1,hbad,b.n3,b.r4,b.p15,b.p9,band.zn,rateG9,b.n1,b.p16,rgT64_1_z_mid,jn,rateG10,b.r6,b.dn,b.p10,band.cc]
        ·linarith only[w5x1,rateG10,fee,mfee,band.xx,bad4,b.r3,u0,b.r0,b.n0,jn,l1,hbad,rateG26,b.r4,b.p15,b.p9,b.p10,rateG9,b.n1,b.p16,rgT64_1_z_mid,w5x2,b.n3,b.r6,b.dn,b.p14,band.cc]
        ·linarith only[band.cc,b.p14,ratepsi20,bad3,band.xx,u0,band.cap,b.dn,b.r4,w5x0,bad1,b.r0,b.n1,rateG11,b.p15,hbad,b.p9,b.p8,b.n0,l1,b.p16,fee,mfee,b.r6,jn,b.r3,ratepsi27]
        ·linarith only[band.cc,jn,ratepsi20,fee,band.xx,b.n0,b.n1,mfee,guard,u0,b.r4,gn,bad3,hbad,b.n3,b.p8,b.p15,b.p9,b.p14,b.dn,b.r3,b.p16,w5x2,b.r6,b.r0,l1,rgT64_1_z_mid]
   ·rw[max_eq_right cut] at fee
    have guard:=(gd.2.1 rfl).2 cut
    cases sel with
    | aux =>
      simp only[MixFee62] at mfee
      have rateaux10:=duo ⟨347354212,254490719,-353011075,110831589,178898320,162534111,-16356209,0,61022267,5000,5887610,8230639,-158323865,32978046,10515359,7185469,1363017⟩ 5496324 ⟨by decide,by decide,by decide,cashG64x68p3d3930c75f⟩
      norm_num[Line53.total,Line53.offset] at rateaux10
      have rateaux12:=duo ⟨330168777,260222239,-358433305,97791434,196400381,193252401,-3139980,0,88171513,5000,5968736,8419306,-175756607,45640935,10229961,0,2304520⟩ 7606806 ⟨by decide,by decide,by decide,cashG64x68p998037d103⟩
      norm_num[Line53.total,Line53.offset] at rateaux12
      have rateaux14:=duo ⟨65139364,63775727,-61212909,19400996,30615004,-50000000,-2735759,0,11492279,77876244,909591,63941622,-27353068,6092428,1744910,1032263,227980⟩ 1015388 ⟨by decide,by decide,by decide,pay71PriceCaseG64y60x745q0⟩
      norm_num[Line53.total,Line53.offset] at rateaux14
      have rateaux3:=duo ⟨1688995814,1190708336,-1717758743,538204924,822619383,-1360808307,-71309976,0,273585126,1409424417,27677275,68382929,-740551390,149144080,49597733,38608008,5942498⟩ 24857330 ⟨by decide,by decide,by decide,cashG64x68p81fa6ae574⟩
      norm_num[Line53.total,Line53.offset] at rateaux3
      have rateaux5:=duo ⟨17490687,17867660,-16783686,5818182,8049029,-13866611,-1005653,0,2926915,50,252285,1835159,-7053165,1591914,372559,276335,83804⟩ 265316 ⟨by decide,by decide,by decide,mixG64_aux_1_63⟩
      norm_num[Line53.total,Line53.offset] at rateaux5
      have rateaux6:=duo ⟨17828283,17755068,-16677171,5355542,8424017,-13778960,-916887,0,3717934,18778975,250692,2365049,-7322535,1924587,362263,124817,76407⟩ 320761 ⟨by decide,by decide,by decide,mixG64_aux_2_63⟩
      norm_num[Line53.total,Line53.offset] at rateaux6
      have rgM64_0_aux_mid:=duo _ _ (TriEligible72.toMix quoteM640auxmidx72)
      norm_num[Line53.total,Line53.offset] at rgM64_0_aux_mid
      have rgM64_1_aux_mid:=duo _ _ (TriEligible72.toMix quoteM641auxmidx72)
      norm_num[Line53.total,Line53.offset] at rgM64_1_aux_mid
      rcases motion64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
      ·linarith only[band.cc,gd0,rateaux6,b.n3,band.xx,b.n0,b.r0,u0,rgM64_1_aux_mid,w5x1,b.p8,ln,mn,b.r3,mfee,b.p15,jn,fee,w5x0,b.p10,rateaux10,b.p9,hbad,rateaux12,rateaux14,bad4]
      ·linarith only[band.cc,b.n3,mfee,band.xx,fee,rgM64_1_aux_mid,b.p8,b.r0,w5x2,b.p10,rateaux14,rateaux12,u0,rateaux10,b.p15,mn,b.n0,gd0,rateaux6,b.p9,hbad,jn,ln,b.r4,bad4,w5x1]
      ·linarith only[band.cc,b.p10,mfee,fit65.high,bad0,b.r3,b.r0,b.n0,b.dn,gate.short63,band.cap,b.p8,band.xx,fee,jn,l1,b.p15,bad5,rateaux5,fit65.variation,u0,b.p9,w5x0,mn,gd0,hbad]
      ·linarith only[bad3,b.n0,rateaux3,rgM64_1_aux_mid,jn,b.p10,band.cc,u0,rgM64_0_aux_mid,w5x2,bad1,mfee,b.r4,l1,b.p15,mn,b.r3,band.xx,b.n3,b.p9,hbad,b.n1,b.dn,gn,fee]
    | skip =>
      simp only[MixFee62] at mfee
      have rateskip16:=duo ⟨1747436726,1171217687,-1699319872,334145618,1011505502,-1345635119,-421231938,0,132257242,1157177304,27401399,39453846,-381251092,100,0,38859892,29408602⟩ 0 ⟨by decide,by decide,by decide,cashG64x68p1667fda45c⟩
      norm_num[Line53.total,Line53.offset] at rateskip16
      have rateskip17:=duo ⟨65139364,63775727,-61212909,13077904,36938096,-50000000,-16088039,0,5399506,66301602,909591,60427028,-13928056,100,0,1513831,1043618⟩ 0 ⟨by decide,by decide,by decide,pay71PriceCaseG64y60x746q0⟩
      norm_num[Line53.total,Line53.offset] at rateskip17
      have rateskip6:=duo ⟨370039852,246924823,-345853460,70113437,213726532,122675712,-91042821,0,31800315,5000,5780521,8327236,-80117186,100,0,8209830,6165966⟩ 0 ⟨by decide,by decide,by decide,cashG64x68pa10a60593a⟩
      norm_num[Line53.total,Line53.offset] at rateskip6
      have rateskip8:=duo ⟨17947153,17715423,-16639665,3726858,10021839,-13748097,-4268827,0,1024605,50,250130,1592923,-3740979,0,0,193186,351274⟩ 0 ⟨by decide,by decide,by decide,mixG64_skip_1_63⟩
      norm_num[Line53.total,Line53.offset] at rateskip8
      have rgM64_0_skip_mid:=duo _ _ (TriEligible72.toMix quoteM640skipmidx72)
      norm_num[Line53.total,Line53.offset] at rgM64_0_skip_mid
      rcases motion64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
      ·linarith only[band.cc,b.r6,fee,band.xx,jn,b.n3,rgM64_0_skip_mid,b.p8,b.dn,w5x1,gd0,b.r3,u0,mn,l1,bad3,b.p15,rateskip17,b.p9,bad4,b.r0,w5x0,b.p10,rateskip6,b.p16,hbad]
      ·linarith only[b.dn,band.cc,fee,gd0,b.p10,b.n3,b.r3,b.r6,rateskip6,jn,l1,mn,bad4,u0,b.p15,b.r0,b.p8,rateskip17,b.p9,b.p16,w5x1,band.xx,bad3,w5x2,rgM64_0_skip_mid,hbad]
      ·linarith only[bad0,bad5,fee,band.xx,b.p8,band.cc,rateskip8,b.r3,b.dn,w5x0,b.n0,mn,b.p16,guard,fit65.variation,u0,b.p15,b.p10,b.p9,bad2,b.r0,jn,b.r6,band.cap,gd0,hbad]
      ·linarith only[band.cc,fee,band.xx,gd0,w5x2,b.r0,b.dn,jn,mn,rateskip8,b.n1,bad3,u0,b.p15,b.tn,b.p8,rateskip16,b.p9,b.r3,b.p10,b.n3,rgM64_0_skip_mid,cut,l1,hbad]
    | psi =>
      simp only[MixFee62] at mfee
      rw[max_eq_right cut] at mfee
      cases mode with
      | e =>
        simp only[jetFee72] at jet
        have rateG11:=prices ⟨313270656,195836407,-445689955,94608616,128457651,-223066227,-62026632,0,3773191,0,0,5000000000,-62549610,20,5932836,234907,4312376⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x2x60⟩
        norm_num[Line53.total,Line53.offset] at rateG11
        have rateG29:=prices ⟨8757433,15626886,-24569925,5229199,7056364,-12284962,-3527985,0,412951,14078670,0,5000000000,-3516629,20,328781,0,244617⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact certG64new8732⟩
        norm_num[Line53.total,Line53.offset] at rateG29
        have ratepsi13:=duo ⟨354766984,252018483,-350672249,77211979,210593330,-287789309,-61236274,0,12613706,437143365,5852618,8181753,-111007259,100,10637448,0,2598994⟩ 7512087 ⟨by decide,by decide,by decide,cashG64x68pb2b4915753⟩
        norm_num[Line53.total,Line53.offset] at ratepsi13
        have ratepsi20:=duo ⟨1590495906,1139752228,-1594252406,338254307,962192043,-1300430350,-245641305,0,27642504,5000,29088953,63060361,-510404977,100,49213526,0,1872617⟩ 49450554 ⟨by decide,by decide,by decide,cost700x130q3⟩
        norm_num[Line53.total,Line53.offset] at ratepsi20
        have ratepsi23:=duo ⟨1196884479,1146399999,-1600541442,329279545,976341998,-1305605544,-269169194,0,57932704,2012775348,29183047,40775735,-514948210,100,49585736,0,9682503⟩ 38244791 ⟨by decide,by decide,by decide,cost700x120q3⟩
        norm_num[Line53.total,Line53.offset] at ratepsi23
        have ratepsi24:=duo ⟨1679267813,1193952726,-1720828055,373218967,990131050,-1363334017,-280940196,0,44767992,1458679026,27723197,38736239,-527873361,100,50365977,0,10554982⟩ 38570102 ⟨by decide,by decide,by decide,cashG64x68p078beaa947⟩
        norm_num[Line53.total,Line53.offset] at ratepsi24
        have ratepsi8:=duo ⟨8200989720,7668656405,-8181173787,1695929472,4983229839,-6679143311,-1327955414,0,246197170,8080828429,149831501,209329420,-2663031107,100,253448289,0,11200867⟩ 258072692 ⟨by decide,by decide,by decide,pay71Shared64x74163⟩
        norm_num[Line53.total,Line53.offset] at ratepsi8
        have rgM64_0_psi_mid:=duo _ _ (TriEligible72.toMix quoteM640psimidx72)
        norm_num[Line53.total,Line53.offset] at rgM64_0_psi_mid
        have rgT64_0_e_k8192:=trio _ _ _ quoteT640ek8192x72
        norm_num[Line53.total,Line53.offset] at rgT64_0_e_k8192
        have rgT64_0_e_res:=trio _ _ _ quoteT640eresx72
        norm_num[Line53.total,Line53.offset] at rgT64_0_e_res
        have rgT64_0_e_tall:=trio _ _ _ quoteT640etallx72
        norm_num[Line53.total,Line53.offset] at rgT64_0_e_tall
        have rgT64_1_e_a13440:=trio _ _ _ quoteT641ea13440x72
        norm_num[Line53.total,Line53.offset] at rgT64_1_e_a13440
        have rgT64_1_e_k8192:=trio _ _ _ quoteT641ek8192x72
        norm_num[Line53.total,Line53.offset] at rgT64_1_e_k8192
        have rgT64_1_e_mid:=trio _ _ _ quoteT641emidx72
        norm_num[Line53.total,Line53.offset] at rgT64_1_e_mid
        rcases grid rfl with gq0|gq0|gq0|gq0|⟨gq0,gq1,gq2,gq3⟩|⟨gq0,gq1,gq2,gq3⟩|⟨gq0,gq1,gq2⟩|⟨gq0,gq1,gq2,gq3⟩|⟨gq0,gq1,gq2,gq3⟩|⟨gq0,gq1,gq2,gq3⟩|⟨gq0,gq1,gq2,gq3⟩|⟨gq0,gq1,gq2,gq3⟩|⟨gq0,gq1,gq2,gq3⟩|⟨gq0,gq1,gq2,gq3⟩
        ·rcases motion64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
         ·linarith only[band.cc,fee,jet,mfee,rgT64_1_e_mid,l1,b.p9,jn,gn,b.p8,u0,ratepsi23,ratepsi13,w5x1,b.dn,b.p15,mn,rgM64_0_psi_mid,b.n0,b.r0,bad3,hbad,b.r4,b.n3,w5x0,b.r3]
         ·linarith only[band.cc,b.n3,fee,jet,rgT64_1_e_mid,jn,mn,b.p8,b.r4,b.r3,ratepsi23,u0,w5x1,gn,w5x2,mfee,b.p15,l1,ratepsi13,b.p9,bad3,b.dn,hbad,rgM64_0_psi_mid,b.n0,b.r0]
         ·linarith only[w5x0,gq0]
         ·linarith only[band.cc,ratepsi13,fee,ratepsi23,gq0,jn,bad3,w5x2,rgT64_1_e_mid,b.n3,b.p8,u0,b.r3,b.r4,b.p15,mfee,b.p9,gn,jet,b.r0,b.dn,hbad,mn,rgM64_0_psi_mid,b.n0,l1]
        ·linarith only[b.p8,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,u0,band.cc,mn,band.cap,band.xx,rateG11,ratepsi20,fee,mfee,jn,l1,gn,hbad,bad3,jet,rgT64_0_e_res,rgT64_0_e_tall,rgT64_1_e_a13440,gq0]
        ·rcases band.envelope64 rfl with w3x0|⟨w3x0,w3x1⟩|⟨w3x0,w3x1⟩|w3x0
         ·linarith only[gq0,band.zn,w3x0]
         ·linarith only[band.cc,hbad,fee,jet,mfee,bad3,ratepsi13,rgT64_1_e_mid,b.r0,b.dn,b.n3,gq0,b.p8,gn,b.r3,l1,b.p15,jn,b.p9,rgM64_0_psi_mid,u0,w3x1,b.r4,w3x0,b.n0,ratepsi23]
         ·linarith only[ratepsi13,fee,jet,rateG11,gq0,rgT64_0_e_k8192,w3x1,b.r0,b.p8,rgT64_1_e_mid,l1,b.dn,bad4,u0,b.p15,b.r4,band.xx,mfee,b.p9,rgT64_1_e_k8192,gn,jn,band.cc,hbad,b.n3,bad3,b.r3]
         ·linarith only[band.cc,b.p10,rgT64_1_e_a13440,gn,ratepsi20,band.xx,jet,l1,b.r3,b.r4,band.cap,mfee,jn,bad3,w3x0,u0,b.p15,b.n3,rgT64_0_e_tall,rateG11,b.p9,b.dn,hbad,gq0,fee,cut]
        ·linarith only[band.cc,l1,fee,jet,mfee,rgT64_1_e_mid,ratepsi8,b.p8,gq0,gn,b.r0,b.p15,b.n3,u0,b.r4,ratepsi13,b.r3,rateG29,b.p9,bad3,b.dn,bad4,hbad,mn,rgT64_1_e_k8192,jn]
        ·linarith only[band.cc,gn,gq0,gq2,b.n3,fee,b.r0,b.r4,b.p8,b.n0,l1,b.r3,b.dn,rgM64_0_psi_mid,u0,b.p15,ratepsi23,b.p9,jet,rgT64_1_e_mid,jn,ratepsi13,hbad,gq3,mfee,bad3]
        ·linarith only[band.cc,b.n0,gq0,bad3,ratepsi23,rgT64_0_e_k8192,l1,jn,b.r4,jet,gn,gq2,b.p8,gq3,b.r0,b.p15,u0,mfee,b.p9,b.dn,fee,b.r3,hbad,b.n3,ratepsi13,rgT64_1_e_mid]
        ·linarith only[band.cc,gn,rateG11,b.r0,rgT64_1_e_k8192,b.r3,b.n3,gq0,rgT64_0_e_k8192,b.p8,ratepsi13,u0,rgT64_1_e_mid,l1,b.p15,mfee,gq2,b.p9,band.xx,b.r4,b.dn,fee,hbad,bad4,jet,bad3,jn]
        ·linarith only[band.cc,gq3,b.p8,rgT64_1_e_mid,mfee,mn,b.n3,b.r3,b.dn,b.r0,ratepsi13,l1,jn,b.p9,jet,b.r6,gn,b.p16,b.p15,u0,gq2,ratepsi23,hbad,b.r4,fee,b.n0,bad3]
        ·linarith only[band.cc,l1,gn,u0,ratepsi13,b.r6,b.dn,b.r3,gq2,b.p8,b.p16,bad3,mfee,rgT64_1_e_mid,b.r0,b.p15,gq3,b.p9,jet,b.r4,b.n0,fee,hbad,mn,ratepsi23,b.n3,jn]
        ·linarith only[band.cc,gq2,ratepsi13,u0,bad4,rgT64_1_e_mid,l1,b.r3,ratepsi8,b.n3,b.dn,gn,gq3,mn,b.p15,jet,mfee,bad3,b.r4,b.p9,fee,hbad,b.p10,rgT64_1_e_k8192,jn]
        ·linarith only[gn,b.dn,ratepsi8,u0,fee,mfee,l1,b.r3,gq1,b.p8,b.n3,bad4,rateG29,gq3,b.p15,b.r0,b.p9,rgT64_1_e_k8192,b.r4,ratepsi24,band.cc,hbad,mn,bad3,jet,jn]
        ·linarith only[band.cc,rgT64_1_e_a13440,jet,u0,b.dn,b.n3,gq3,b.r3,fee,l1,ratepsi24,gq1,gn,b.p15,b.p10,b.tn,b.p9,b.r4,jn,bad3,hbad,mn,rgT64_1_e_k8192,bad4,mfee]
        ·linarith only[b.r4,b.n0,u0,b.p15,rgT64_0_e_res,band.cc,fee,l1,b.p8,b.r0,rgT64_1_e_a13440,gq1,ratepsi20,mfee,gn,b.dn,jet,cut,b.r3,jn,bad3,hbad,mn,rgT64_1_e_mid,b.p9,gq3]
        ·linarith only[b.r4,jet,u0,ratepsi20,b.p9,rgT64_0_e_res,gq3,b.p8,l1,cut,fee,rgT64_1_e_a13440,gq1,b.n0,b.p15,gn,band.cc,b.dn,mfee,b.r0,b.r3,jn,bad3,hbad,mn,rgT64_1_e_mid]
      | d =>
        have ratepsi13:=duo ⟨354766984,252018483,-350672249,77211979,210593330,-287789309,-61236274,0,12613706,437143365,5852618,8181753,-111007259,100,10637448,0,2598994⟩ 7512087 ⟨by decide,by decide,by decide,cashG64x68pb2b4915753⟩
        norm_num[Line53.total,Line53.offset] at ratepsi13
        have ratepsi23:=duo ⟨1196884479,1146399999,-1600541442,329279545,976341998,-1305605544,-269169194,0,57932704,2012775348,29183047,40775735,-514948210,100,49585736,0,9682503⟩ 38244791 ⟨by decide,by decide,by decide,cost700x120q3⟩
        norm_num[Line53.total,Line53.offset] at ratepsi23
        have rgM64_0_psi_mid:=duo _ _ (TriEligible72.toMix quoteM640psimidx72)
        norm_num[Line53.total,Line53.offset] at rgM64_0_psi_mid
        have rgM64_0_skip_mid:=duo _ _ (TriEligible72.toMix quoteM640skipmidx72)
        norm_num[Line53.total,Line53.offset] at rgM64_0_skip_mid
        have rgT64_1_d_mid:=trio _ _ _ quoteT641dmidx72
        norm_num[Line53.total,Line53.offset] at rgT64_1_d_mid
        have rgT64_1_d_top:=trio _ _ _ quoteT641dtopx72
        norm_num[Line53.total,Line53.offset] at rgT64_1_d_top
        rcases motion64x72 band with ⟨w5x0,w5x1⟩|⟨w5x0,w5x1,w5x2⟩|w5x0|⟨w5x0,w5x1,w5x2⟩
        ·linarith only[band.cc,fee,mfee,band.xx,w5x0,ratepsi13,b.r4,b.n0,w5x1,ratepsi23,u0,mn,l1,b.dn,bad3,jn,b.p15,b.n3,rgT64_1_d_mid,b.p9,gd0,b.r3,hbad,b.p10,rgM64_0_psi_mid]
        ·linarith only[band.cc,b.n3,fee,mfee,band.xx,jn,b.p10,b.r3,rgM64_0_psi_mid,u0,mn,w5x2,w5x1,b.p8,b.p15,l1,rgT64_1_d_mid,b.p9,bad3,b.dn,ratepsi23,hbad,gd0,ratepsi13,b.n0,b.r0]
        ·linarith only[band.cc,jn,bad1,mfee,band.xx,w5x0,b.r0,b.n0,mn,b.dn,fee,b.cor,b.p8,l1,b.p15,bad3,rgT64_1_d_top,b.p10,b.p9,b.r3,b.n3,b.n1,hbad,band.cap,gd0,u0]
        ·linarith only[band.cc,bad3,fee,gd0,band.xx,jn,mn,rgT64_1_d_top,b.p10,rgT64_1_d_mid,u0,b.dn,b.n3,b.r3,b.p8,b.p15,mfee,b.p9,w5x2,b.n0,b.r0,rgM64_0_skip_mid,hbad,b.n1,bad1,l1]
      | z =>
        have rateG10:=prices ⟨1032020498,780518103,-943063343,240108907,545087536,-271794316,-264720081,-137844468,17637834,0,0,5000000000,-171887762,20,21392695,407122,9455071⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x1x60⟩
        norm_num[Line53.total,Line53.offset] at rateG10
        have rateG26:=prices ⟨12372237934,9092008016,-23132837122,4989721157,6601094385,-6200375407,-3198952252,69220564,230261166,2136008746,0,960,-3365748337,2120,337998729,21642852,216536332⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG64y60p3⟩
        norm_num[Line53.total,Line53.offset] at rateG26
        have ratepsi20:=duo ⟨1590495906,1139752228,-1594252406,338254307,962192043,-1300430350,-245641305,0,27642504,5000,29088953,63060361,-510404977,100,49213526,0,1872617⟩ 49450554 ⟨by decide,by decide,by decide,cost700x130q3⟩
        norm_num[Line53.total,Line53.offset] at ratepsi20
        have ratepsi8:=duo ⟨8200989720,7668656405,-8181173787,1695929472,4983229839,-6679143311,-1327955414,0,246197170,8080828429,149831501,209329420,-2663031107,100,253448289,0,11200867⟩ 258072692 ⟨by decide,by decide,by decide,pay71Shared64x74163⟩
        norm_num[Line53.total,Line53.offset] at ratepsi8
        have rgT64_1_z_mid:=trio _ _ _ quoteT641zmidx72
        norm_num[Line53.total,Line53.offset] at rgT64_1_z_mid
        rcases band.envelope64 rfl with w3x0|⟨w3x0,w3x1⟩|⟨w3x0,w3x1⟩|w3x0
        ·linarith only[band.cc,gd0,le,mfee,band.xx,b.p10,b.ht,band.cap,b.n0,bad3,w3x0,b.n1,gate.crossFour68,u0,jn,b.n3,fee,b.p15,b.r3,bad4,b.p9,hbad,b.r4,b.p14,l1,rgT64_1_z_mid]
        ·linarith only[bad3,b.n0,le,mfee,band.xx,bad4,rgT64_1_z_mid,jn,w3x1,gd0,u0,b.n3,fee,b.p15,b.r3,b.p10,b.p9,l1,hbad,w3x0,b.ht,b.r4,b.n1,b.p14,gate.crossFour68,band.cc]
        ·linarith only[band.cc,b.n0,fee,mfee,band.xx,bad4,ratepsi20,b.n1,ratepsi8,b.n3,b.r3,rgT64_1_z_mid,band.zn,l1,b.p15,b.p10,b.p9,le,gd0,u0,b.r4,bad3,w3x1,jn,hbad]
        ·linarith only[w3x0,b.p15,fee,b.p10,band.xx,mfee,u0,band.cc,ratepsi20,l1,gn,b.n1,cut,b.r3,b.p9,jn,rateG10,bad3,b.r4,b.dn,bad4,band.cap,rgT64_1_z_mid,rateG26,b.n0,hbad]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have rateG10:=prices ⟨7251321926,3000,-13145841479,2617707940,4121636399,-2778498355,-1750205960,306264229,136827515,120,52107883,200,-2060912279,10,173522635,0,152575820⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceCaseG64y60x300r2⟩
    norm_num[Line53.total,Line53.offset] at rateG10
    have rateG12:=prices ⟨12372237934,9092008016,-23132837122,4989721157,6601094385,-6200375407,-3198952252,69220564,230261166,2136008746,0,960,-3365748337,2120,337998729,21642852,216536332⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG64y60p3⟩
    norm_num[Line53.total,Line53.offset] at rateG12
    linarith only[b.p15,b.p16,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.ixn,b.r0,b.r4,b.r6,gate.short41b,gate.cross15,fit65.range,fit65.variation,band.cc,mn,band.cap,band.xx,rateG10,rateG12,fee,hn,l1,gn,hbad]
   ·rw[max_eq_right cut] at fee
    have rateG10:=prices ⟨7251321926,3000,-13145841479,2617707940,4121636399,-2778498355,-1750205960,306264229,136827515,120,52107883,200,-2060912279,10,173522635,0,152575820⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact wide71PriceCaseG64y60x300r2⟩
    norm_num[Line53.total,Line53.offset] at rateG10
    linarith only[band.cc,l1,fee,b.un,b.ha,b.ht,le,b.dn,b.n0,b.p11,hbad,b.sn,b.p15,gate.short41b,mn,b.r4,hn,b.p8,ri,gate.cross15,b.p14,b.p10,band.cap,rateG10,gn]

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

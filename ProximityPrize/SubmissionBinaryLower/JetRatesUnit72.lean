import ProximityPrize.SubmissionBinaryLower.JetRatesHigh72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace
set_option maxRecDepth 8200
set_option maxHeartbeats 85000000 in
theorem payG256dUnit72 : TriEligible72 .d .psi 256 ⟨1005001000,1005001000,-2997499500,509642891,1080450419,-1589693030,-308937927,0,290539128,3020000120,26486812,77849011,-631009558,10,59015239,0,7595329⟩ 54448489 0:=by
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
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(509642891)*k+(1080450419)*(r-u)+(-1589693030)*e+(-308937927)*(w-u)+(290539128)*c+(26486812)*p+(77849011)*T+(10)*z+(59015239)*L+(7595329)*yT+54448489*yW):=by clear * - contra;omega
  rcases gap with gap|gap
  ·rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
   ·linarith only[un,ut,nb,so,ii,hs,cz,gap,pn,bad,zp,ezr,erz,zeroC]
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
       ·linarith only[un,ut,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,ii,hiv,lim,cz,lf,bad,za,zero67,zp,ez,ezr,zeroC]
        ·linarith only[ut,hiv,rn,en,cz,hz,lf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[ut,rn,en,lim,cz,lf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,ii,hiv,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,hiv,rn,en,cz,hz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,ii,hiv,lim,cz,lf,bad,za,zero67,zp,ez,ezr,zeroC]
        ·linarith only[ut,hiv,rn,en,cz,hz,lf,bad,za,zero67,zp,ezr,erz,zeroC]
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
     ·linarith only[ut,nv,hiv,en,cz,tight,pn,fixed,lf,bad,zpay,zp,erz,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,ii,hiv,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,hiv,rn,lim,cz,lf,bad,zero67,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,cz,hz,tight,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
     ·linarith only[nv,hiv,rn,cz,hz,tight,pn,fixed67,lf,bad,zp,ezr,erz,zeroC]
   ·linarith only[nv,hiv,rn,en,cz,tight,floor,lf,bad,rb,zp,ezr,erz,zeroC]
   ·linarith only[ut,nb,so,ii,cz,pn,uk,uv,lf,bad,zp,ez,kwz,zeroC]
   ·rcases vc2 with vc2|vc2|vc2
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (i) (1) with csplit0|csplit0
      ·linarith only[ut,cz,gap,vc2,pn,fixed,lf,bad,zp,kz,kwz,zeroC,csplit0]
      ·rcases neg with neg|neg
       ·rcases lt_or_ge (((r-e)/2)) (64) with csplit1|csplit1
        ·linarith only[un,nv,stepR,neg,uk,ez,zeroC,csplit1]
        ·linarith only[ut,cz,stepR,gap,vc2,pn,fixed,lf,bad,zp,kz,zeroC,csplit0,csplit1]
       ·linarith only[ut,cz,gap,neg,vc2,pn,fixed,lf,bad,zp,kz,zeroC,csplit0]
     ·rcases neg with neg|neg
      ·rcases fixed67 with fixed67|fixed67
       ·rcases lt_or_ge (i) (1) with csplit0|csplit0
        ·linarith only[ut,cz,gap,pn,au,fixed,fixed67,lf,bad,zp,kz,kwz,zeroC,csplit0]
        ·rcases lt_or_ge (k) (0) with csplit2|csplit2
         ·rcases lt_or_ge (((r-e)/2)) (64) with csplit1|csplit1
          ·linarith only[nv,stepR,neg,ez,kz,zeroC,csplit1]
          ·linarith only[ut,cz,stepR,gap,pn,fixed67,lf,bad,zp,ez,kz,zeroC,csplit2,csplit1]
         ·linarith only[ut,cz,gap,neg,vc2,au,fixed,fixed67,lf,bad,zp,zeroC,csplit0,csplit2]
       ·rcases fZ with fZ|fZ
        ·rcases lt_or_ge (i) (1) with csplit0|csplit0
         ·linarith only[ut,cz,gap,neg,pn,uk,lf,bad,fZ,zp,kz,zeroC,csplit0]
         ·rcases lt_or_ge (((r-e)/2)) (64) with csplit1|csplit1
          ·linarith only[nv,stepR,neg,ez,kz,zeroC,csplit1]
          ·linarith only[ut,cz,stepR,gap,vc2,pn,lf,bad,fZ,zp,kz,zeroC,csplit0,csplit1]
        ·rcases lt_or_ge (i) (1) with csplit0|csplit0
         ·linarith only[cz,gap,neg,vc2,pn,uk,lf,bad,fZ,zp,kz,zeroC,csplit0]
         ·rcases lt_or_ge (u) (1) with csplit3|csplit3
          ·rcases lt_or_ge ((T/4)) (1) with csplit4|csplit4
           ·linarith only[tu,fZ,csplit3,csplit4]
           ·rcases lt_or_ge (k) (0) with csplit2|csplit2
            ·rcases lt_or_ge (((r-e)/2)) (64) with csplit1|csplit1
             ·linarith only[nv,stepR,neg,ez,kz,zeroC,csplit1]
             ·linarith only[cz,stepR,gap,pn,tu,lf,bad,zp,ez,kz,zeroC,csplit3,csplit4,csplit2,csplit1]
            ·linarith only[cz,gap,neg,vc2,pn,au,fixed67,lf,bad,zp,zeroC,csplit0,csplit3,csplit2]
          ·linarith only[cz,gap,neg,vc2,pn,au,uk,fixed67,lf,bad,zp,ez,zeroC,csplit3]
      ·rcases fZ with fZ|fZ
       ·linarith only[ut,cz,gap,neg,vc2,pn,au,fixed,lf,bad,fZ,zp,kz,zeroC]
       ·linarith only[ii,cz,gap,neg,vc2,pn,uk,lf,bad,fZ,zp,kz,zeroC]
    ·rcases lt_or_ge (((r-e)/2)) (64) with csplit1|csplit1
     ·linarith only[un,nv,stepR,vc2,uk,ez,zeroC,csplit1]
     ·rcases hv with hv|hv
      ·linarith only[ut,cz,stepR,hv,gap,vc2,pn,uk,lf,bad,zp,kz,zeroC,csplit1]
      ·linarith only[ut,nb,so,ii,cz,hv,vc2,pn,au,lf,bad,zp,ez,zeroC]
    ·rcases hv with hv|hv
     ·linarith only[ut,nb,so,ii,cz,hv,gap,vc2,pn,uk,lf,bad,zp,zeroC]
     ·rcases lt_or_ge (w) (-1) with csplit5|csplit5
      ·linarith only[ut,ii,en,cz,vc2,pn,uv,lf,bad,zp,ez,zeroC,csplit5]
      ·rcases lt_or_ge (k) (3) with csplit6|csplit6
       ·rcases lt_or_ge (((r-e)/2)) (65) with csplit7|csplit7
        ·linarith only[stepR,gap,vc2,zeroC,csplit7]
        ·linarith only[ut,ii,cz,stepR,hv,pn,au,uv,lf,bad,zp,ez,kz,zeroC,csplit7]
       ·linarith only[ut,ii,en,cz,pn,uv,lf,bad,zp,ez,zeroC,csplit5,csplit6]
  ·rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
   ·linarith only[un,ut,ii,nv,cz,gap,pn,bad,zp,ezr,erz,zeroC]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases zpay with zpay|zpay|zpay
      ·linarith only[fixed,zpay]
      ·linarith only[ut,nv,hiv,cz,tight,gap,pn,fixed,lf,bad,zpay,zp,ez,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,ii,lim,cz,hv,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,ii,lim,cz,hv,gap,fixed,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[un,ut,lim,cz,hv,gap,lf,bad,zero67,zp,ez,ezr,erz,zeroC]
       ·linarith only[ut,an,cz,hv,tight,gap,au,lf,bad,zero67,zp,ez,erz,zeroC]
       ·linarith only[un,ut,lim,cz,hv,gap,lf,bad,zero67,zp,ez,ezr,erz,zeroC]
       ·linarith only[un,ut,lim,cz,hv,gap,lf,bad,zero67,zp,ez,ezr,erz,zeroC]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[hiv,an,cz,gap,au,fixed,fixed67,lf,bad,zp,ez,ezr,erz,zeroC]
      ·linarith only[ii,rn,en,cz,tight,gap,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
    ·rcases fixed with fixed|fixed
     ·rcases large with large|large
      ·linarith only[nv,hiv,hv,tight,gap,large,zeroC]
      ·rcases zpay with zpay|zpay|zpay
       ·linarith only[fixed,zpay]
       ·linarith only[nv,hiv,en,hv,tight,gap,zpay,zeroC]
       ·rcases vc with vc|vc
        ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
         ·linarith only[fixed,zero67]
         ·linarith only[un,ut,nv,rn,cz,hv,lf,bad,large,zpay,zero67,zp,ezr,zeroC]
         ·linarith only[un,ut,ii,cz,hv,gap,vc,lf,bad,zero67,zp,ezr,erz,zeroC]
         ·linarith only[un,ut,ii,cz,hv,gap,vc,lf,bad,zero67,zp,ezr,erz,zeroC]
         ·linarith only[ut,cz,hv,tight,gap,vc,au,lf,bad,zero67,zp,ez,erz,zeroC]
         ·linarith only[un,ut,cz,hv,gap,vc,lf,bad,zero67,zp,ez,ezr,erz,zeroC]
         ·linarith only[un,ut,cz,hv,gap,vc,lf,bad,zero67,zp,ez,ezr,erz,zeroC]
        ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
         ·linarith only[fixed,zero67]
         ·linarith only[un,ut,nv,rn,cz,hv,lf,bad,large,zpay,zero67,zp,ezr,zeroC]
         ·linarith only[ut,hiv,en,cz,hv,vc,lf,bad,zero67,zp,ezr,erz,zeroC]
         ·linarith only[un,ut,hiv,en,cz,hv,vc,lf,bad,zero67,zp,ezr,erz,zeroC]
         ·linarith only[un,ut,hiv,en,cz,hv,vc,lf,bad,zero67,zp,ezr,erz,zeroC]
         ·linarith only[ut,hiv,en,cz,hv,vc,lf,bad,zero67,zp,ezr,erz,zeroC]
         ·linarith only[ut,hiv,en,cz,hv,vc,lf,bad,zero67,zp,ezr,erz,zeroC]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[hiv,an,cz,gap,au,fixed,fixed67,lf,bad,zp,ez,ezr,erz,zeroC]
      ·linarith only[ii,rn,en,cz,tight,gap,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases zpay with zpay|zpay|zpay
      ·linarith only[fixed,zpay]
      ·linarith only[ut,nv,hiv,cz,tight,gap,pn,fixed,lf,bad,zpay,zp,ez,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,ii,lim,cz,hv,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,hiv,en,lim,cz,gap,uv,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,hiv,rn,en,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,hiv,an,en,cz,tight,gap,au,lf,bad,zero67,zp,erz,zeroC]
       ·linarith only[ut,hiv,rn,en,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,hiv,rn,en,lim,cz,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[hiv,an,cz,gap,au,fixed,fixed67,lf,bad,zp,ez,ezr,erz,zeroC]
      ·linarith only[ii,rn,en,cz,tight,gap,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
    ·rcases fixed with fixed|fixed
     ·rcases large with large|large
      ·linarith only[nv,hiv,hv,tight,gap,large,zeroC]
      ·rcases zpay with zpay|zpay|zpay
       ·linarith only[fixed,zpay]
       ·linarith only[nv,hiv,en,hv,tight,gap,zpay,zeroC]
       ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
        ·linarith only[fixed,zero67]
        ·linarith only[un,nv,rn,cz,hv,lf,bad,large,zpay,zero67,zp,ez,ezr,zeroC]
        ·linarith only[ut,hiv,rn,en,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[un,ut,hiv,rn,en,cz,hv,lf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,hiv,an,en,cz,tight,gap,au,lf,bad,zero67,zp,erz,zeroC]
        ·linarith only[ut,hiv,rn,en,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,hiv,rn,en,cz,hv,gap,lf,bad,zero67,zp,ezr,erz,zeroC]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[hiv,an,cz,gap,au,fixed,fixed67,lf,bad,zp,ez,ezr,erz,zeroC]
      ·linarith only[ii,rn,en,cz,tight,gap,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
   ·linarith only[rn,an,en,cz,gap,floor,lf,bad,rb,zp,ez,ezr,erz,zeroC]
   ·linarith only[ut,nb,so,ii,cz,pn,uk,uv,lf,bad,zp,ez,kwz,zeroC]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (((r-e)/2)) (64) with csplit1|csplit1
     ·linarith only[nv,stepR,ez,kwz,zeroC,csplit1]
     ·rcases fixed with fixed|fixed
      ·rcases lt_or_ge (w) (1) with csplit9|csplit9
       ·rcases lt_or_ge (((k-r+w)/64)) (-2) with csplit10|csplit10
        ·linarith only[ut,nb,so,ii,cz,stepD,pn,fixed,lf,bad,zp,ez,kz,kwz,zeroC,csplit10]
        ·linarith only[ut,nb,so,ii,cz,stepR,stepD,hv,pn,fixed,lf,bad,zp,zeroC,csplit1,csplit9,csplit10]
       ·rcases lt_or_ge (k) (1) with csplit11|csplit11
        ·linarith only[ut,nb,so,nv,cz,pn,fixed,lf,bad,zp,ez,zeroC,csplit9,csplit11]
        ·linarith only[ut,ii,cz,hv,pn,fixed,lf,bad,zp,ez,zeroC,csplit9,csplit11]
      ·rcases fixed67 with fixed67|fixed67
       ·rcases source with source|source
        ·rcases lt_or_ge (e) (1) with csplit12|csplit12
         ·linarith only[ut,cz,source,pn,au,fixed,fixed67,lf,bad,zp,kz,kwz,zeroC,csplit12]
         ·rcases lt_or_ge (((k-r+w)/64)) (-2) with csplit10|csplit10
          ·linarith only[nb,so,ii,cz,stepD,pn,au,uk,fixed,fixed67,lf,bad,zp,ez,kwz,zeroC,csplit10]
          ·rcases za with za|za|za
           ·linarith only[fixed67,za]
           ·rcases lt_or_ge (w) (1) with csplit9|csplit9
            ·linarith only[ut,ii,cz,stepR,stepD,hv,fixed,fixed67,lf,bad,za,zp,zeroC,csplit12,csplit1,csplit10,csplit9]
            ·linarith only[ut,nb,so,nv,cz,source,fixed,fixed67,lf,bad,za,zp,ez,zeroC,csplit9]
           ·linarith only[un,cz,source,uk,fixed,fixed67,lf,bad,za,zp,ez,kz,kwz,zeroC]
        ·rcases lt_or_ge (i) (1) with csplit0|csplit0
         ·linarith only[ut,cz,source,pn,au,fixed,fixed67,lf,bad,zp,kz,kwz,zeroC,csplit0]
         ·rcases neg with neg|neg
          ·rcases lt_or_ge (k) (0) with csplit2|csplit2
           ·linarith only[ut,cz,stepR,source,pn,fixed67,lf,bad,zp,ez,kz,zeroC,csplit2,csplit1]
           ·linarith only[ut,cz,hv,source,neg,au,fixed,fixed67,lf,bad,zp,zeroC,csplit0,csplit2]
          ·linarith only[ut,cz,hv,source,neg,pn,fixed67,lf,bad,zp,kz,zeroC,csplit0]
       ·rcases lt_or_ge (u) (1) with csplit3|csplit3
        ·rcases lt_or_ge (((k-r+w)/64)) (-2) with csplit10|csplit10
         ·rcases neg with neg|neg
          ·linarith only[ut,nb,so,ii,nv,cz,stepD,neg,pn,uk,lf,bad,zp,ez,zeroC,csplit10]
          ·linarith only[nb,so,ii,cz,stepD,neg,pn,au,uk,fixed,fixed67,lf,bad,zp,ez,zeroC,csplit10]
         ·rcases lt_or_ge ((T/4)) (1) with csplit4|csplit4
          ·rcases za with za|za|za
           ·linarith only[tu,za,csplit3,csplit4]
           ·rcases neg with neg|neg
            ·rcases source with source|source
             ·rcases lt_or_ge (e) (1) with csplit12|csplit12
              ·linarith only[ut,nb,so,cz,source,neg,pn,uk,lf,bad,zp,zeroC,csplit3,csplit12]
              ·rcases lt_or_ge (w) (1) with csplit9|csplit9
               ·linarith only[ii,cz,stepR,stepD,hv,tu,fixed,lf,bad,za,zp,zeroC,csplit3,csplit4,csplit12,csplit1,csplit10,csplit9]
               ·linarith only[nb,so,nv,cz,source,tu,fixed,lf,bad,za,zp,ez,zeroC,csplit3,csplit4,csplit9]
             ·rcases lt_or_ge (i) (1) with csplit0|csplit0
              ·linarith only[ut,nb,so,cz,source,neg,pn,uk,lf,bad,zp,zeroC,csplit3,csplit0]
              ·linarith only[ut,cz,stepR,hv,source,pn,lf,bad,zp,kz,zeroC,csplit3,csplit0,csplit1]
            ·rcases source with source|source
             ·rcases lt_or_ge (e) (1) with csplit12|csplit12
              ·linarith only[cz,hv,source,neg,pn,au,fixed,lf,bad,zp,kz,zeroC,csplit3,csplit12]
              ·rcases lt_or_ge (w) (1) with csplit9|csplit9
               ·linarith only[ii,cz,stepR,stepD,hv,tu,fixed,lf,bad,za,zp,zeroC,csplit3,csplit4,csplit12,csplit1,csplit10,csplit9]
               ·linarith only[nb,so,nv,cz,source,tu,fixed,lf,bad,za,zp,ez,zeroC,csplit3,csplit4,csplit9]
             ·linarith only[ut,cz,hv,source,neg,pn,au,fixed,lf,bad,zp,kz,zeroC,csplit3]
           ·rcases neg with neg|neg
            ·linarith only[un,nb,so,nv,cz,neg,uk,tu,fixed67,lf,bad,za,zp,ez,zeroC,csplit4]
            ·linarith only[nb,so,ii,eu,cz,neg,uk,tu,fixed67,lf,bad,za,zp,ez,zeroC,csplit4]
          ·rcases lt_or_ge (w) (0) with csplit13|csplit13
           ·linarith only[ii,cz,stepR,hv,pn,au,fixed67,lf,bad,zp,ez,kwz,zeroC,csplit3,csplit13,csplit1]
           ·rcases lt_or_ge (w) (1) with csplit9|csplit9
            ·rcases lt_or_ge (e) (1) with csplit12|csplit12
             ·linarith only[cz,stepR,hv,pn,tu,lf,bad,zp,kz,zeroC,csplit3,csplit4,csplit13,csplit1,csplit12]
             ·linarith only[ii,cz,stepR,stepD,hv,pn,tu,lf,bad,zp,zeroC,csplit3,csplit4,csplit1,csplit9,csplit12,csplit10]
            ·linarith only[nb,so,ii,nv,cz,pn,tu,lf,bad,zp,ez,zeroC,csplit3,csplit4,csplit9]
        ·rcases lt_or_ge (w) (0) with csplit13|csplit13
         ·linarith only[ii,cz,stepR,hv,pn,au,uk,fixed67,lf,bad,zp,ez,kwz,zeroC,csplit13,csplit1]
         ·rcases lt_or_ge ((T/4)) (3) with csplit14|csplit14
          ·linarith only[ii,cz,hv,au,uk,tu,fixed67,lf,bad,zp,ez,zeroC,csplit3,csplit14,csplit13]
          ·linarith only[ii,cz,hv,pn,uk,tu,lf,bad,zp,ez,zeroC,csplit3,csplit14,csplit13]
    ·rcases vc2 with vc2|vc2|vc2
     ·rcases fZ with fZ|fZ
      ·rcases lt_or_ge (w) (-1) with csplit5|csplit5
       ·linarith only[ut,ii,cz,vc2,pn,lf,bad,fZ,zp,ez,kwz,zeroC,csplit5]
       ·linarith only[ut,ii,cz,hv,vc2,pn,lf,bad,fZ,zp,ez,zeroC,csplit5]
      ·rcases fixed with fixed|fixed
       ·linarith only[fixed,fZ]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[fixed67,fZ]
        ·linarith only[ii,cz,hv,vc2,pn,au,fixed67,lf,bad,zp,ez,kwz,zeroC]
     ·linarith only[ut,nb,so,ii,cz,hv,vc2,pn,au,lf,bad,zp,ez,zeroC]
     ·rcases lt_or_ge (w) (-1) with csplit5|csplit5
      ·linarith only[ut,ii,en,cz,vc2,pn,uv,lf,bad,zp,ez,zeroC,csplit5]
      ·rcases lt_or_ge (k) (3) with csplit6|csplit6
       ·rcases lt_or_ge (((r-e)/2)) (65) with csplit7|csplit7
        ·linarith only[ut,ii,cz,stepR,hv,vc2,pn,au,lf,bad,zp,ez,zeroC,csplit7]
        ·linarith only[ut,ii,cz,stepR,hv,pn,au,uv,lf,bad,zp,ez,kz,zeroC,csplit7]
       ·linarith only[ut,ii,en,cz,pn,uv,lf,bad,zp,ez,zeroC,csplit5,csplit6]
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
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(509642891)*k+(1080450419)*(r-u)+(-1589693030)*e+(-308937927)*(w-u)+(290539128)*c+(3020000120)*e+(26486812)*p+(77849011)*T+(-631009558)*g+(10)*z+(59015239)*L+(7595329)*yT+54448489*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uk,uv,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,hiv,cz,we,isrc,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,ii,hiv,cz,we,isrc,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,au,uk,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,ii,hiv,cz,we,isrc,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU]
  ·rcases fy with fy|fy|fy|fy|fy
   ·rcases fyU with fyU|fyU
    ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,bad,gh,ff,zp,fy,fyU]
   ·rcases fx with fx|fx|fx
    ·rcases fyU with fyU|fyU
     ·linarith only[ut,nb,so,ii,an,en,cz,isrc,pn,au,lf,bad,gh,ff,fx,zp,fy,fyU]
     ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU]
    ·linarith only[fx,fy]
    ·linarith only[fx,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[fx,fy]
    ·rcases fyU with fyU|fyU
     ·linarith only[ut,nb,so,ii,an,en,cz,isrc,pn,au,bad,gh,ff,fx,zp,fy,fyU]
     ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,ff,fx,zp,fy,fyU]
    ·rcases fyU with fyU|fyU
     ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU]
     ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU]
   ·rcases fyU with fyU|fyU
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,zp,fy,fyU]
   ·rcases fyU with fyU|fyU
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,bad,rb,ff,zp,fy,fyU]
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
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(509642891)*k+(1080450419)*(r-u)+(-1589693030)*e+(-308937927)*(w-u)+(290539128)*c+(3020000120)*e+(26486812)*p+(77849011)*T+(-631009558)*g+(10)*z+(59015239)*L+(7595329)*yT+54448489*yW):=by clear * - contra;omega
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
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(509642891)*k+(1080450419)*(r-u)+(-1589693030)*e+(-308937927)*(w-u)+(290539128)*c+(3020000120)*e+(26486812)*p+(77849011)*T+(-631009558)*g+(10)*z+(59015239)*L+(7595329)*yT+54448489*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·linarith only[ut,nb,so,an,en,we,w2,pn,au,floor,lf,bad,cm,isrc,zp,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[ut,nb,so,nv,an,cz,wh,we,pn,au,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,lf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,bad,gh,isrc,zp,ma]
  ·rcases lt_or_ge (w) (333) with csplit2|csplit2
   ·linarith only[un,ut,ii,an,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit2]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (k) (167) with csplit3|csplit3
     ·rcases lt_or_ge (u) (1) with csplit0|csplit0
      ·rcases lt_or_ge (i) (1) with csplit5|csplit5
       ·linarith only[nb,so,nv,csplit2,csplit5,csplit3]
       ·rcases lt_or_ge (w) (334) with csplit7|csplit7
        ·linarith only[ut,an,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit5,csplit7]
        ·linarith only[ut,nb,so,nv,pn,lf,bad,cm,isrc,zp,ma,csplit0,csplit5,csplit7]
      ·linarith only[ut,nb,so,en,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit0]
     ·rcases fixed with fixed|fixed
      ·linarith only[ut,ii,en,hv,pn,fixed,lf,bad,cm,zp,ma,csplit2,csplit3]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·rcases lt_or_ge ((T/4)) (1) with csplit1|csplit1
        ·linarith only[ii,hv,we,tu,fixed,lf,bad,cm,isrc,zp,ma,csplit2,csplit0,csplit1,csplit3]
        ·linarith only[ii,en,hv,pn,tu,lf,bad,cm,zp,ma,csplit2,csplit0,csplit1,csplit3]
       ·linarith only[ut,nb,so,en,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit0]
    ·linarith only[hv,we,ma,csplit2]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[en,we,w2,w5,au,uv,floor,fixed67,bad,cm,isrc,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases lt_or_ge (w) (342) with csplit8|csplit8
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (p) (835) with csplit9|csplit9
       ·rcases lt_or_ge (i) (1) with csplit5|csplit5
        ·linarith only[an,lit0,ma,csplit8,csplit9,csplit5]
        ·linarith only[un,ut,an,cz,we,au,lit0,bad,gh,isrc,zp,ma,csplit8,csplit5]
       ·rcases lt_or_ge (((r-e)/2)) (86) with csplit10|csplit10
        ·linarith only[un,ut,ii,an,cz,stepR,we,au,bad,gh,zp,ma,csplit8,csplit9,csplit10]
        ·linarith only[ut,ii,en,stepR,hv,fixed,bad,cm,zp,ma,csplit8,csplit9,csplit10]
      ·rcases lt_or_ge (v) (1) with csplit11|csplit11
       ·linarith only[ut,ii,cz,hv,we,fixed,lit0,bad,gh,isrc,zp,ma,csplit8,csplit11]
       ·linarith only[ut,ii,hv,we,w2,au,lit0,bad,cm,isrc,zp,ma,csplit11]
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (e) (1) with csplit4|csplit4
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·linarith only[fixed,lit10]
         ·linarith only[we,lit10,lit2,ma,csplit8,csplit4]
         ·linarith only[ut,ii,hv,we,fixed,lit10,lit2,bad,cm,zp,ma,csplit8,csplit4]
         ·linarith only[ut,ii,hv,we,fixed,lit10,lit2,bad,cm,zp,ma,csplit8,csplit4]
        ·rcases lt_or_ge (i) (1) with csplit5|csplit5
         ·linarith only[ut,hv,we,w5,fixed,lit0,bad,cm,zp,ma,csplit8,csplit4,csplit5]
         ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit8,csplit5]
       ·rcases lt_or_ge (v) (1) with csplit11|csplit11
        ·rcases lt_or_ge (i) (1) with csplit5|csplit5
         ·linarith only[hv,we,w5,lit2,ma,csplit8,csplit5]
         ·linarith only[ut,hv,we,fixed,lit0,lit2,bad,cm,isrc,zp,ma,csplit11,csplit5]
        ·linarith only[hiv,hv,we,w2,ma,csplit8,csplit11]
      ·rcases lt_or_ge (i) (1) with csplit5|csplit5
       ·rcases lt_or_ge (e) (1) with csplit4|csplit4
        ·linarith only[ii,lit2,isrc,csplit4]
        ·rcases hv with hv|hv
         ·linarith only[ut,hv,we,w5,fixed,lit0,bad,cm,zp,ma,csplit4,csplit5,csplit8]
         ·rcases lt_or_ge (v) (1) with csplit11|csplit11
          ·linarith only[ut,hv,we,w5,fixed,lit0,bad,cm,zp,ma,csplit4,csplit5,csplit11]
          ·linarith only[ut,hv,we,w2,fixed,lit0,bad,cm,isrc,zp,ma,csplit4,csplit11]
       ·linarith only[hiv,eu,lit2,csplit5]
      ·linarith only[ut,nv,en,we,w2,w5,au,lit2,bad,cm,isrc,zp,ma]
    ·linarith only[en,we,w2,w5,au,uv,fixed,lit0,bad,cm,isrc,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases lt_or_ge (w) (342) with csplit8|csplit8
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (p) (855) with csplit12|csplit12
       ·rcases lt_or_ge (e) (1) with csplit4|csplit4
        ·linarith only[un,an,we,au,lit0,gh,isrc,ma,csplit8,csplit12,csplit4]
        ·linarith only[un,ut,ii,cz,hv,we,au,lit0,bad,gh,zp,ma,csplit8,csplit4]
       ·rcases lt_or_ge (((r-e)/2)) (86) with csplit10|csplit10
        ·linarith only[un,ut,ii,an,cz,stepR,we,au,bad,gh,zp,ma,csplit8,csplit12,csplit10]
        ·linarith only[ut,ii,en,stepR,hv,we,fixed,lit0,bad,cm,zp,ma,csplit8,csplit10]
      ·linarith only[ut,ii,cz,hv,we,w2,fixed,lit0,bad,gh,isrc,zp,ma,csplit8]
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (e) (1) with csplit4|csplit4
        ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit8,csplit4]
        ·rcases lt_or_ge (i) (1) with csplit5|csplit5
         ·rcases lit10 with lit10|lit10|lit10|lit10
          ·linarith only[fixed,lit10]
          ·linarith only[we,w5,lit10,lit2,ma,csplit8,csplit5]
          ·linarith only[ut,hv,we,w5,fixed,lit10,bad,cm,zp,ma,csplit8,csplit4,csplit5]
          ·linarith only[ut,hv,we,w5,fixed,lit10,bad,cm,zp,ma,csplit8,csplit4,csplit5]
         ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit8,csplit5]
       ·rcases lt_or_ge (v) (1) with csplit11|csplit11
        ·rcases lt_or_ge (i) (1) with csplit5|csplit5
         ·linarith only[hv,we,w5,lit2,ma,csplit8,csplit5]
         ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit11,csplit5]
        ·linarith only[hiv,hv,we,w2,ma,csplit8,csplit11]
      ·rcases lt_or_ge (i) (1) with csplit5|csplit5
       ·rcases lt_or_ge (e) (1) with csplit4|csplit4
        ·linarith only[ii,lit2,isrc,csplit4]
        ·rcases hv with hv|hv
         ·linarith only[ut,hv,we,w5,fixed,lit0,bad,cm,zp,ma,csplit4,csplit5,csplit8]
         ·rcases lt_or_ge (v) (1) with csplit11|csplit11
          ·rcases lt_or_ge (k) (214) with csplit13|csplit13
           ·linarith only[hv,we,w5,ma,csplit4,csplit5,csplit13]
           ·linarith only[ut,ii,cz,hv,we,fixed,lit0,bad,cm,zp,ma,csplit4,csplit11,csplit13]
          ·linarith only[ut,hv,we,w2,fixed,lit0,bad,cm,isrc,zp,ma,csplit4,csplit11]
       ·linarith only[hiv,eu,lit2,csplit5]
      ·linarith only[ut,nv,en,we,w2,w5,au,lit2,bad,cm,isrc,zp,ma]
    ·linarith only[ii,we,w2,w5,au,uv,fixed,lit0,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[en,we,w2,w5,au,uv,floor,fixed67,lf,bad,cm,isrc,zp,ma]
   ·rcases fixed with fixed|fixed
    ·linarith only[ut,nv,en,we,w2,w5,fixed,lit0,lf,bad,cm,isrc,zp,ma]
    ·linarith only[en,we,w2,w5,au,uv,fixed,lit0,lf,bad,cm,isrc,zp,ma]
   ·rcases fixed with fixed|fixed
    ·linarith only[ut,ii,en,we,w2,w5,fixed,lit0,lf,bad,cm,isrc,zp,ma]
    ·linarith only[en,we,w2,w5,au,uv,fixed,lit0,lf,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·linarith only[nv,en,we,w2,w5,au,floor,fixed,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,en,we,w2,w5,au,uv,lit0,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,en,we,w2,w5,au,uv,lit0,lf,bad,cm,isrc,zp,ma]
set_option maxHeartbeats 85000000 in
theorem payG256eUnit72 : TriEligible72 .e .psi 256 ⟨1005001000,1005001000,-2997499500,438101133,1122432714,-1560133568,-303094161,0,299518877,3020000120,28393874,48227233,-621730520,10,58744722,0,16055528⟩ 27606951 19177615:=by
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
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have large:8*k-4*w-34-31*i≤0∨5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u):=by clear * - f2;omega
  have zpay:1≤T∨8*k-4*w-34-31*i+a+e≤ -1∨5*(8*k-4*w+a+e)-40*r+10*a-2≤3*(p+34+31*i):=by clear * - pl z0;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(438101133)*k+(1122432714)*(r-u)+(-1560133568)*e+(-303094161)*(w-u)+(299518877)*c+(28393874)*p+(48227233)*T+(10)*z+(58744722)*L+(16055528)*yT+19177615*yV+27606951*yW):=by clear * - contra;omega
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
      ·linarith only[un,ut,hiv,rn,en,cz,lf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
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
    ·linarith only[ut,nv,hiv,en,cz,tight,pn,fixed,lf,bad,zpay,zp,erz,zeroC]
    ·rcases za with za|za|za
     ·linarith only[fixed,za]
     ·linarith only[un,ut,ii,hiv,lim,cz,lf,bad,zpay,za,zp,ez,ezr,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,ii,hiv,lim,cz,lf,bad,zpay,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,en,cz,fixed,lf,bad,za,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,zero67,zp,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,zp,ezr,erz,zeroC]
    ·linarith only[nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,bad,zp,ezr,erz,zeroC]
  ·linarith only[nv,hiv,rn,cz,tight,floor,lf,bad,rb,zp,ez,ezr,erz,zeroC]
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
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(438101133)*k+(1122432714)*(r-u)+(-1560133568)*e+(-303094161)*(w-u)+(299518877)*c+(3020000120)*e+(28393874)*p+(48227233)*T+(-621730520)*g+(10)*z+(58744722)*L+(16055528)*yT+19177615*yV+27606951*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uk,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,en,cz,we,isrc,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,ii,hiv,cz,we,isrc,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,au,uk,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,nb,so,en,cz,we,isrc,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·linarith only[ut,ii,hiv,cz,we,isrc,au,uv,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,bad,gh,ff,zp,fy,fyU,fyV]
    ·rcases fx with fx|fx|fx
     ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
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
     ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,bad,gh,ff,fx,zp,fy,fyU,fyV]
     ·linarith only[fx,fy]
     ·linarith only[fx,fy]
    ·rcases fx with fx|fx|fx
     ·linarith only[fx,fy]
     ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,ff,fx,zp,fy,fyU,fyV]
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
  have hpos:(0:ℤ)<256:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(438101133)*k+(1122432714)*(r-u)+(-1560133568)*e+(-303094161)*(w-u)+(299518877)*c+(3020000120)*e+(28393874)*p+(48227233)*T+(-621730520)*g+(10)*z+(58744722)*L+(16055528)*yT+19177615*yV+27606951*yW):=by clear * - contra;omega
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
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(438101133)*k+(1122432714)*(r-u)+(-1560133568)*e+(-303094161)*(w-u)+(299518877)*c+(3020000120)*e+(28393874)*p+(48227233)*T+(-621730520)*g+(10)*z+(58744722)*L+(16055528)*yT+19177615*yV+27606951*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·linarith only[ut,nb,so,an,en,we,w2,pn,au,floor,lf,bad,cm,isrc,zp,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[ut,nb,so,an,en,cz,we,pn,au,floor,bad,gh,isrc,zp,ma]
  ·rcases lt_or_ge (w) (282) with csplit4|csplit4
   ·rcases lt_or_ge (((r-e)/2)) (116) with csplit6|csplit6
    ·linarith only[un,ut,ii,an,cz,stepR,we,pn,au,lf,bad,gh,zp,ma,csplit4,csplit6]
    ·linarith only[ut,ii,en,cz,stepR,we,pn,au,lf,bad,cm,isrc,zp,ma,csplit4,csplit6]
   ·rcases lt_or_ge (i) (1) with csplit3|csplit3
    ·rcases lt_or_ge (u) (1) with csplit0|csplit0
     ·rcases lt_or_ge (((r-e)/2)) (116) with csplit6|csplit6
      ·linarith only[ut,nb,so,nv,stepR,pn,lf,bad,cm,zp,ma,csplit4,csplit3,csplit0,csplit6]
      ·rcases lt_or_ge (w) (283) with csplit10|csplit10
       ·linarith only[ut,ii,en,stepR,pn,lf,bad,cm,isrc,zp,ma,csplit0,csplit6,csplit10]
       ·linarith only[ut,nb,so,nv,en,pn,lf,bad,cm,isrc,zp,ma,csplit0,csplit10]
     ·rcases lt_or_ge (k) (142) with csplit2|csplit2
      ·linarith only[nb,so,nv,we,au,gh,ma,csplit3,csplit0,csplit2]
      ·rcases fixed with fixed|fixed
       ·linarith only[ut,fixed,csplit0]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[ut,fixed67,csplit0]
        ·linarith only[ii,cz,we,pn,au,uv,fixed67,lf,bad,cm,isrc,zp,ma,csplit0,csplit2]
    ·rcases lt_or_ge (k) (140) with csplit23|csplit23
     ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit23]
     ·rcases lt_or_ge (u) (1) with csplit0|csplit0
      ·rcases lt_or_ge (((r-e)/2)) (115) with csplit12|csplit12
       ·linarith only[an,eu,stepR,we,gh,ma,csplit23,csplit12]
       ·linarith only[ut,nb,so,nv,stepR,pn,lf,bad,cm,isrc,zp,ma,csplit3,csplit0,csplit12]
      ·linarith only[ut,nb,so,nv,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit3,csplit0]
  ·rcases lt_or_ge (k) (154) with csplit24|csplit24
   ·rcases lt_or_ge (i) (1) with csplit3|csplit3
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit24,csplit3]
    ·rcases lt_or_ge (k) (153) with csplit25|csplit25
     ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit25]
     ·linarith only[un,ut,hiv,cz,we,pn,au,bad,gh,isrc,zp,ma,csplit3,csplit25]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (u) (1) with csplit0|csplit0
     ·rcases lt_or_ge (((r-e)/2)) (103) with csplit14|csplit14
      ·linarith only[ut,ii,an,cz,stepR,hv,we,pn,au,bad,gh,zp,ma,csplit24,csplit14]
      ·linarith only[ut,nb,so,ii,en,stepR,pn,bad,cm,isrc,zp,ma,csplit0,csplit14]
     ·rcases lt_or_ge (w) (309) with csplit15|csplit15
      ·linarith only[ut,ii,en,cz,we,pn,au,bad,gh,isrc,zp,ma,csplit0,csplit15]
      ·linarith only[ut,nb,so,nv,en,pn,ul,bad,cm,isrc,zp,ma,csplit15]
    ·rcases lt_or_ge (k) (156) with csplit26|csplit26
     ·linarith only[hv,we,gh,ma,csplit26]
     ·linarith only[un,ut,ii,hiv,cz,we,pn,au,bad,gh,isrc,zp,ma,csplit26]
  ·rcases lt_or_ge (w) (333) with csplit16|csplit16
   ·linarith only[un,ut,ii,an,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit16]
   ·rcases lt_or_ge (k) (167) with csplit17|csplit17
    ·rcases lt_or_ge (i) (1) with csplit3|csplit3
     ·linarith only[nb,so,nv,csplit16,csplit3,csplit17]
     ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit3]
    ·rcases hv with hv|hv
     ·rcases fixed with fixed|fixed
      ·linarith only[ut,ii,en,hv,pn,fixed,lf,bad,cm,zp,ma,csplit16,csplit17]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·rcases lt_or_ge ((T/4)) (1) with csplit1|csplit1
        ·linarith only[ii,hv,we,tu,fixed,lf,bad,cm,isrc,zp,ma,csplit16,csplit0,csplit1,csplit17]
        ·linarith only[ii,en,hv,pn,tu,lf,bad,cm,zp,ma,csplit16,csplit0,csplit1,csplit17]
       ·linarith only[ut,nb,so,en,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit0]
     ·linarith only[hv,we,ma,csplit16]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (u) (1) with csplit0|csplit0
      ·rcases lt_or_ge (e) (1) with csplit5|csplit5
       ·rcases lt_or_ge ((T/4)) (85) with csplit18|csplit18
        ·linarith only[ii,nv,en,we,w2,w5,tu,fixed67,bad,cm,zp,ma,csplit0,csplit18]
        ·rcases lt_or_ge (w) (342) with csplit19|csplit19
         ·linarith only[ii,nv,an,en,cz,we,w2,au,floor,fixed67,bad,zp,ma,csplit19]
         ·rcases lt_or_ge (k) (214) with csplit20|csplit20
          ·rcases lt_or_ge ((c/512)) (1) with csplit8|csplit8
           ·rcases lt_or_ge ((T/4)) (86) with csplit21|csplit21
            ·rcases lt_or_ge (((r-e)/2)) (86) with csplit22|csplit22
             ·linarith only[nv,stepR,w2,isrc,csplit5,csplit19,csplit22]
             ·linarith only[en,stepR,hv,we,w5,tu,floor,bad,cm,isrc,zp,ma,csplit0,csplit18,csplit22]
            ·linarith only[nv,en,we,w2,w5,tu,floor,bad,cm,isrc,zp,ma,csplit0,csplit21]
           ·linarith only[nv,en,w2,w5,au,tu,floor,bad,cdiv,isrc,zp,ma,csplit0,csplit18,csplit8]
          ·linarith only[ii,hv,we,au,floor,fixed67,bad,cm,isrc,zp,ma,csplit19,csplit20]
       ·linarith only[nv,we,w2,w5,floor,fixed67,bad,cm,isrc,zp,ma,csplit0,csplit5]
      ·linarith only[en,hv,we,w5,au,floor,fixed67,bad,cm,isrc,zp,ma,csplit0]
     ·rcases tv with tv|tv
      ·linarith only[tv,lit0]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·rcases lt_or_ge ((T/4)) (85) with csplit18|csplit18
        ·linarith only[ii,en,hv,we,w2,w5,tu,fixed67,bad,cm,zp,ma,csplit0,csplit18]
        ·rcases lt_or_ge (i) (1) with csplit3|csplit3
         ·rcases lt_or_ge (((r-e)/2)) (86) with csplit22|csplit22
          ·linarith only[nv,cz,stepR,hv,we,w2,w5,floor,fixed67,bad,zp,ma,csplit0,csplit3,csplit22]
          ·linarith only[ii,en,stepR,hv,we,tv,floor,fixed67,bad,cm,zp,ma,csplit0,csplit22]
         ·linarith only[nv,hv,w2,w5,floor,fixed67,bad,cm,isrc,zp,ma,csplit0,csplit3]
       ·linarith only[nv,hv,au,csplit0]
   ·rcases fixed with fixed|fixed
    ·rcases lt_or_ge (w) (342) with csplit19|csplit19
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (p) (835) with csplit27|csplit27
       ·rcases lt_or_ge (i) (1) with csplit3|csplit3
        ·linarith only[an,lit0,ma,csplit19,csplit27,csplit3]
        ·linarith only[un,ut,an,cz,we,au,lit0,bad,gh,isrc,zp,ma,csplit19,csplit3]
       ·rcases lt_or_ge (k) (215) with csplit28|csplit28
        ·rcases lt_or_ge (((r-e)/2)) (86) with csplit22|csplit22
         ·linarith only[un,ut,ii,an,cz,stepR,we,au,bad,gh,zp,ma,csplit19,csplit27,csplit22]
         ·linarith only[en,stepR,ma,csplit19,csplit28,csplit22]
        ·linarith only[ut,ii,an,en,hv,we,au,lit0,bad,cm,zp,ma,csplit28]
      ·rcases lt_or_ge (v) (1) with csplit29|csplit29
       ·linarith only[ut,ii,cz,hv,we,fixed,lit0,bad,gh,isrc,zp,ma,csplit19,csplit29]
       ·linarith only[ut,ii,hv,we,w2,au,lit0,bad,cm,isrc,zp,ma,csplit29]
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (e) (1) with csplit5|csplit5
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·linarith only[fixed,lit10]
         ·linarith only[we,lit10,lit2,ma,csplit19,csplit5]
         ·linarith only[ut,ii,hv,we,fixed,lit10,lit2,bad,cm,zp,ma,csplit19,csplit5]
         ·linarith only[ut,ii,hv,we,fixed,lit10,lit2,bad,cm,zp,ma,csplit19,csplit5]
        ·rcases lt_or_ge (i) (1) with csplit3|csplit3
         ·linarith only[ut,hv,we,w5,fixed,lit0,bad,cm,zp,ma,csplit19,csplit5,csplit3]
         ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit19,csplit3]
       ·rcases lt_or_ge (v) (1) with csplit29|csplit29
        ·rcases lt_or_ge (i) (1) with csplit3|csplit3
         ·linarith only[hv,we,w5,lit2,ma,csplit19,csplit3]
         ·linarith only[ut,hv,we,fixed,lit0,lit2,bad,cm,isrc,zp,ma,csplit29,csplit3]
        ·linarith only[hiv,hv,we,w2,ma,csplit19,csplit29]
      ·rcases lt_or_ge (i) (1) with csplit3|csplit3
       ·rcases lt_or_ge (e) (1) with csplit5|csplit5
        ·linarith only[ii,lit2,isrc,csplit5]
        ·rcases hv with hv|hv
         ·linarith only[ut,hv,we,w5,fixed,lit0,bad,cm,zp,ma,csplit5,csplit3,csplit19]
         ·rcases lt_or_ge (v) (1) with csplit29|csplit29
          ·linarith only[ut,hv,we,w5,fixed,lit0,bad,cm,zp,ma,csplit5,csplit3,csplit29]
          ·linarith only[ut,hv,we,w2,fixed,lit0,bad,cm,isrc,zp,ma,csplit5,csplit29]
       ·linarith only[hiv,eu,lit2,csplit3]
      ·linarith only[ut,nv,en,we,w2,w5,au,lit2,bad,cm,isrc,zp,ma]
    ·linarith only[ii,en,we,w2,w5,au,fixed,lit0,bad,cm,isrc,zp,ma]
   ·rcases fixed with fixed|fixed
    ·rcases lt_or_ge (w) (342) with csplit19|csplit19
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (p) (855) with csplit34|csplit34
       ·rcases lt_or_ge (e) (1) with csplit5|csplit5
        ·linarith only[un,an,we,au,lit0,gh,isrc,ma,csplit19,csplit34,csplit5]
        ·linarith only[un,ut,ii,cz,hv,we,au,lit0,bad,gh,zp,ma,csplit19,csplit5]
       ·rcases lt_or_ge (k) (215) with csplit28|csplit28
        ·rcases lt_or_ge (((r-e)/2)) (86) with csplit22|csplit22
         ·linarith only[un,ut,ii,an,cz,stepR,we,au,bad,gh,zp,ma,csplit19,csplit34,csplit22]
         ·linarith only[en,stepR,ma,csplit19,csplit28,csplit22]
        ·linarith only[ut,ii,en,cz,hv,we,au,fixed,lit0,bad,cm,zp,ma,csplit28]
      ·linarith only[ut,ii,cz,hv,we,w2,fixed,lit0,bad,gh,isrc,zp,ma,csplit19]
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (e) (1) with csplit5|csplit5
        ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit19,csplit5]
        ·rcases lt_or_ge (i) (1) with csplit3|csplit3
         ·rcases lit10 with lit10|lit10|lit10|lit10
          ·linarith only[fixed,lit10]
          ·linarith only[we,w5,lit10,lit2,ma,csplit19,csplit3]
          ·linarith only[ut,hv,we,w5,fixed,lit10,lit2,bad,cm,zp,ma,csplit19,csplit5]
          ·linarith only[ut,hv,we,w5,fixed,lit10,bad,cm,zp,ma,csplit19,csplit5,csplit3]
         ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit19,csplit3]
       ·rcases lt_or_ge (v) (1) with csplit29|csplit29
        ·rcases lt_or_ge (i) (1) with csplit3|csplit3
         ·linarith only[hv,we,w5,lit2,ma,csplit19,csplit3]
         ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,bad,cm,zp,ma,csplit29,csplit3]
        ·linarith only[hiv,hv,we,w2,ma,csplit19,csplit29]
      ·rcases lt_or_ge (i) (1) with csplit3|csplit3
       ·rcases lt_or_ge (e) (1) with csplit5|csplit5
        ·linarith only[ii,lit2,isrc,csplit5]
        ·rcases hv with hv|hv
         ·linarith only[ut,hv,we,w5,fixed,lit0,bad,cm,zp,ma,csplit5,csplit3,csplit19]
         ·rcases lt_or_ge (v) (1) with csplit29|csplit29
          ·rcases lt_or_ge (k) (214) with csplit20|csplit20
           ·linarith only[hv,we,w5,ma,csplit5,csplit3,csplit20]
           ·linarith only[ut,ii,cz,hv,we,fixed,lit0,bad,cm,zp,ma,csplit5,csplit29,csplit20]
          ·linarith only[ut,hv,we,w2,fixed,lit0,bad,cm,isrc,zp,ma,csplit5,csplit29]
       ·linarith only[hiv,eu,lit2,csplit3]
      ·linarith only[ut,nv,en,we,w2,w5,au,lit2,bad,cm,isrc,zp,ma]
    ·linarith only[ii,we,w2,w5,au,uv,fixed,lit0,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·linarith only[en,we,w2,w5,au,uv,floor,fixed67,lf,bad,cm,isrc,zp,ma]
   ·rcases fixed with fixed|fixed
    ·linarith only[ut,nv,en,we,w2,w5,fixed,lit0,lf,bad,cm,isrc,zp,ma]
    ·linarith only[en,we,w2,w5,au,uv,fixed,lit0,lf,bad,cm,isrc,zp,ma]
   ·rcases fixed with fixed|fixed
    ·linarith only[ut,ii,en,we,w2,w5,fixed,lit0,lf,bad,cm,isrc,zp,ma]
    ·linarith only[en,we,w2,w5,au,uv,fixed,lit0,lf,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·linarith only[nv,en,we,w2,w5,au,floor,fixed,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,en,we,w2,w5,au,uv,lit0,lf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,en,we,w2,w5,au,uv,lit0,lf,bad,cm,isrc,zp,ma]
set_option maxHeartbeats 85000000 in
theorem payG256aux72 {mode:FifthJet.Branch} : TriEligible72 mode .aux 256 ⟨1005001000,1005001000,-2997499500,678721003,1500100120,-1821278917,-29554438,0,532373847,3020000120,73547358,114304091,-1296223573,199220795,105502222,148740702,0⟩ 28539524 0:=by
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
  simp only[Zero,TSpec62,psiSpec,auxSpec] at wu
  have zero67:=h.zero67
  have zero67plus:=h.zero67plus
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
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
  have negx:4*(k-r+w)≤ -256-1∨1-256≤4*(k-r+w)∨ -256≤xT∨256≤z:=by clear * - wu hpos;omega
  have auxz:256≤z∨4*(k-r+w)= -256∧ -4*256≤yW∨4*(k-r+w)=256∧ -4*256≤yW∨4*(k-r+w)=0∧0≤yW∨4*(k-r+w)≤ -2*256∨2*256≤4*(k-r+w):=by clear * - wu hpos;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(678721003)*k+(1500100120)*(r-u)+(-1821278917)*e+(-29554438)*(w-u)+(532373847)*c+(73547358)*p+(114304091)*T+(199220795)*z+(105502222)*L+(148740702)*xT+28539524*yW):=by clear * - contra;omega
  rcases auxz with auxz|auxz|auxz|auxz|auxz|auxz
  ·rcases gap with gap|gap
   ·rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
    ·linarith only[un,ut,ii,nv,hs,cz,gap,pn,bad,ezr,zeroC,auxz]
    ·rcases fixed with fixed|fixed
     ·linarith only[ut,nv,en,cz,tight,floor,fixed,lf,xf,bad,rb,ez,erz,zeroC,auxz]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[nv,rn,en,cz,hz,tight,fixed,fixed67,lf,xf,bad,ez,ezr,zeroC,auxz]
      ·linarith only[nv,hiv,rn,en,cz,tight,floor,fixed67,lf,xf,bad,ezr,erz,zeroC,auxz]
    ·linarith only[nv,rn,en,cz,tight,floor,lf,xf,bad,rb,ez,ezr,erz,zeroC,auxz]
    ·linarith only[nv,rn,en,cz,tight,floor,lf,xf,bad,rb,ez,ezr,erz,zeroC,auxz]
    ·rcases lt_or_ge (((r-e)/2)) (32) with csplit0|csplit0
     ·linarith only[nv,stepR,ez,kwz,zeroC,csplit0]
     ·rcases fZ with fZ|fZ
      ·rcases hv with hv|hv
       ·linarith only[ut,cz,stepR,hv,gap,pn,lf,xf,bad,fZ,kz,kwz,zeroC,auxz,csplit0]
       ·rcases vc2 with vc2|vc2|vc2
        ·linarith only[ut,cz,stepR,hv,gap,vc2,pn,lf,xf,bad,fZ,kwz,zeroC,auxz,csplit0]
        ·linarith only[ut,nb,so,ii,cz,hv,vc2,pn,au,lf,xf,bad,ez,zeroC,auxz]
        ·rcases lt_or_ge (((r-e)/2)) (33) with csplit2|csplit2
         ·linarith only[stepR,gap,vc2,zeroC,csplit2]
         ·linarith only[ut,ii,cz,stepR,hv,pn,au,uv,lf,xf,bad,ez,kz,zeroC,auxz,csplit2]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[fixed67,fZ]
       ·rcases hv with hv|hv
        ·rcases neg with neg|neg
         ·rcases lt_or_ge (u) (1) with csplit3|csplit3
          ·rcases lt_or_ge ((T/4)) (1) with csplit4|csplit4
           ·linarith only[tu,fZ,csplit3,csplit4]
           ·rcases lt_or_ge (k) (0) with csplit5|csplit5
            ·linarith only[cz,stepR,gap,pn,tu,lf,xf,bad,ez,kz,zeroC,auxz,csplit3,csplit4,csplit5,csplit0]
            ·linarith only[nb,so,cz,hv,gap,neg,pn,tu,lf,xf,bad,zeroC,auxz,csplit3,csplit4,csplit5]
          ·linarith only[cz,hv,gap,neg,pn,au,uk,fixed67,lf,xf,bad,ez,zeroC,auxz,csplit3]
         ·rcases lt_or_ge (u) (1) with csplit3|csplit3
          ·linarith only[ii,cz,hv,gap,neg,pn,lf,xf,bad,fZ,kz,zeroC,auxz,csplit3]
          ·linarith only[cz,hv,gap,neg,pn,au,uk,fixed67,lf,xf,bad,ez,zeroC,auxz,csplit3]
        ·linarith only[cz,hv,gap,pn,au,fixed67,lf,xf,bad,ez,kz,kwz,zeroC,auxz]
    ·linarith only[ut,nb,so,cz,pn,au,uk,uv,floor,lf,xf,bad,ez,kwz,zeroC,auxz]
   ·rcases hv with hv|hv
    ·rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
     ·linarith only[un,ut,ii,nv,hs,eu,cz,pn,bad,ezr,zeroC,auxz]
     ·rcases fixed with fixed|fixed
      ·linarith only[ut,en,cz,hv,tight,gap,floor,fixed,lf,xf,bad,rb,ez,zeroC,auxz]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[an,en,cz,tight,gap,au,fixed,fixed67,lf,xf,bad,ez,erz,zeroC,auxz]
       ·linarith only[nv,rn,an,cz,gap,floor,fixed67,lf,xf,bad,ez,ezr,erz,zeroC,auxz]
     ·linarith only[rn,an,en,cz,gap,au,floor,lf,xf,bad,rb,ez,ezr,zeroC,auxz]
     ·linarith only[rn,an,en,cz,gap,au,floor,lf,xf,bad,rb,ez,ezr,zeroC,auxz]
     ·rcases lt_or_ge (((r-e)/2)) (32) with csplit0|csplit0
      ·linarith only[nv,stepR,ez,kwz,zeroC,csplit0]
      ·rcases fZ with fZ|fZ
       ·rcases lt_or_ge (e) (1) with csplit6|csplit6
        ·linarith only[ut,cz,stepR,hv,pn,lf,xf,bad,fZ,kz,kwz,zeroC,auxz,csplit0,csplit6]
        ·rcases lt_or_ge (w) (1) with csplit7|csplit7
         ·linarith only[ut,ii,cz,stepR,hv,pn,lf,xf,bad,fZ,zeroC,auxz,csplit0,csplit6,csplit7]
         ·linarith only[ut,nb,so,nv,cz,pn,lf,xf,bad,fZ,ez,zeroC,auxz,csplit6,csplit7]
       ·rcases fixed with fixed|fixed
        ·linarith only[fixed,fZ]
        ·rcases lt_or_ge (u) (1) with csplit3|csplit3
         ·linarith only[nb,so,ii,cz,stepR,hv,pn,lf,xf,bad,fZ,ez,zeroC,auxz,csplit0,csplit3]
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[fixed67,fZ]
          ·linarith only[ii,cz,stepR,hv,pn,au,uk,fixed67,lf,xf,bad,ez,zeroC,auxz,csplit0,csplit3]
     ·linarith only[ut,nb,so,cz,pn,au,uk,uv,floor,lf,xf,bad,ez,kwz,zeroC,auxz]
    ·rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
     ·linarith only[un,ut,ii,nv,eu,cz,hv,pn,bad,ezr,zeroC,auxz]
     ·rcases fixed with fixed|fixed
      ·linarith only[ut,en,cz,hv,tight,gap,au,fixed,lf,xf,bad,rb,ez,zeroC,auxz]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[an,en,cz,tight,gap,au,fixed,fixed67,lf,xf,bad,ez,erz,zeroC,auxz]
       ·linarith only[nv,rn,an,cz,gap,floor,fixed67,lf,xf,bad,ez,ezr,erz,zeroC,auxz]
     ·linarith only[rn,an,en,cz,gap,au,floor,lf,xf,bad,rb,ez,ezr,zeroC,auxz]
     ·linarith only[rn,an,en,cz,gap,au,floor,lf,xf,bad,rb,ez,ezr,zeroC,auxz]
     ·rcases vc with vc|vc
      ·rcases fZ with fZ|fZ
       ·rcases lt_or_ge (w) (-1) with csplit8|csplit8
        ·rcases neg with neg|neg
         ·linarith only[neg,csplit8]
         ·rcases lt_or_ge (((r-e)/2)) (32) with csplit0|csplit0
          ·linarith only[ii,nv,stepR,neg,ez,zeroC,csplit0]
          ·linarith only[ut,ii,cz,stepR,neg,vc,pn,lf,xf,bad,fZ,zeroC,auxz,csplit8,csplit0]
        ·rcases lt_or_ge (k) (2) with csplit9|csplit9
         ·linarith only[hv,csplit8,csplit9]
         ·linarith only[ut,ii,cz,vc,pn,lf,xf,bad,fZ,ez,zeroC,auxz,csplit8,csplit9]
       ·rcases fixed with fixed|fixed
        ·linarith only[fixed,fZ]
        ·rcases fixed67 with fixed67|fixed67
         ·linarith only[fixed67,fZ]
         ·linarith only[ii,cz,hv,vc,pn,au,fixed67,lf,xf,bad,ez,kwz,zeroC,auxz]
      ·rcases fZ with fZ|fZ
       ·rcases neg with neg|neg
        ·linarith only[ut,nb,so,ii,cz,hv,neg,pn,au,lf,xf,bad,ez,zeroC,auxz]
        ·rcases vc2 with vc2|vc2|vc2
         ·linarith only[ut,ii,cz,hv,neg,vc,vc2,pn,lf,xf,bad,fZ,zeroC,auxz]
         ·linarith only[ut,nb,so,ii,cz,hv,vc2,pn,au,lf,xf,bad,ez,zeroC,auxz]
         ·rcases lt_or_ge (((r-e)/2)) (33) with csplit2|csplit2
          ·linarith only[stepR,vc,vc2,zeroC,csplit2]
          ·linarith only[ut,ii,cz,stepR,hv,pn,au,uv,lf,xf,bad,ez,kz,zeroC,auxz,csplit2]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[fixed67,fZ]
        ·rcases tv with tv|tv
         ·linarith only[tv,fZ]
         ·linarith only[ii,cz,hv,vc,pn,au,tv,fixed67,lf,xf,bad,kwz,zeroC,auxz]
     ·linarith only[ut,nb,so,ii,cz,hv,pn,au,uk,lf,xf,bad,ez,kwz,zeroC,auxz]
  ·rcases hv with hv|hv
   ·rcases negx with negx|negx|negx|negx
    ·linarith only[negx,auxz]
    ·linarith only[negx,auxz]
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (((r-e)/2)) (32) with csplit0|csplit0
      ·linarith only[nv,stepR,ez,kwz,auxz,csplit0]
      ·linarith only[ut,nb,so,ii,cz,stepR,hv,pn,fixed,lf,bad,zp,ez,negx,auxz,csplit0]
     ·rcases fZ with fZ|fZ
      ·rcases source with source|source
       ·linarith only[un,nb,so,an,cz,source,uk,fixed,lf,bad,fZ,zp,ez,kz,negx,auxz]
       ·linarith only[ut,cz,hv,source,pn,lf,bad,fZ,zp,ez,kz,kwz,negx,auxz]
      ·rcases lt_or_ge (u) (1) with csplit3|csplit3
       ·linarith only[nb,so,ii,cz,pn,lf,bad,fZ,zp,ez,kz,kwz,negx,auxz,csplit3]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[fixed67,fZ]
        ·linarith only[ii,cz,hv,pn,au,uk,fixed67,lf,bad,zp,ez,kwz,negx,auxz,csplit3]
    ·linarith only[ut,nb,so,ii,cz,pn,uk,uv,lf,xf,bad,ez,kwz,negx,auxz]
   ·rcases negx with negx|negx|negx|negx
    ·linarith only[negx,auxz]
    ·linarith only[negx,auxz]
    ·rcases fZ with fZ|fZ
     ·rcases vc with vc|vc
      ·linarith only[ut,ii,cz,hv,vc,pn,lf,bad,fZ,zp,ez,kwz,negx,auxz]
      ·rcases neg with neg|neg
       ·rcases za with za|za|za
        ·linarith only[fZ,za]
        ·linarith only[hv,neg,za]
        ·linarith only[hv,neg,za,auxz]
       ·rcases vc2 with vc2|vc2|vc2
        ·linarith only[ut,ii,cz,hv,neg,vc,vc2,pn,lf,bad,fZ,zp,negx,auxz]
        ·rcases za with za|za|za
         ·linarith only[fZ,za]
         ·linarith only[hv,vc2,za]
         ·linarith only[hv,vc2,za,auxz]
        ·linarith only[ut,ii,cz,hv,vc,vc2,pn,au,lf,bad,zp,ez,kz,negx,auxz]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[fixed67,fZ]
      ·rcases tv with tv|tv
       ·linarith only[tv,fZ]
       ·linarith only[ii,cz,hv,pn,au,tv,fixed67,lf,bad,zp,ez,kwz,negx,auxz]
    ·linarith only[ut,nb,so,ii,cz,hv,pn,au,lf,xf,bad,ez,kwz,negx,auxz]
  ·rcases fixed with fixed|fixed
   ·rcases zpay with zpay|zpay|zpay
    ·linarith only[fixed,zpay]
    ·linarith only[ut,nv,en,cz,hz,tight,pn,fixed,lf,xf,bad,zpay,zp,ez,auxz]
    ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
     ·linarith only[fixed,zero67plus]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[ut,nv,hiv,rn,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,auxz]
      ·linarith only[ut,ii,hiv,en,lim,cz,uv,lf,xf,bad,zpay,zero67plus,zero67,zp,auxz]
      ·linarith only[ut,nv,hiv,rn,lim,cz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,auxz]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,za,zero67,zp,ezr,auxz]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,auxz]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,auxz]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,auxz]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[ut,nv,hiv,rn,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,auxz]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,auxz]
      ·linarith only[un,ut,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,auxz]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,za,zero67,zp,ezr,auxz]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,auxz]
      ·linarith only[ut,nv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,erz,auxz]
      ·linarith only[ut,nv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,erz,auxz]
     ·linarith only[ut,nv,hiv,en,lim,cz,floor,fixed,lf,xf,bad,zero67plus,zp,erz,auxz]
     ·linarith only[ut,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,auxz]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[ut,nv,hiv,rn,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,auxz]
      ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,auxz]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,auxz]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,za,zero67,zp,ezr,auxz]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,auxz]
      ·linarith only[ut,nv,hiv,rn,en,cz,hz,lf,xf,bad,zero67plus,zero67,zp,ezr,auxz]
      ·linarith only[ut,nv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,erz,auxz]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,hz,lf,xf,bad,zero67plus,zp,ezr,auxz]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,hz,lf,xf,bad,zero67plus,zp,ezr,auxz]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ez,ezr,erz,auxz]
    ·linarith only[nv,hiv,rn,en,cz,tight,floor,fixed67,lf,xf,bad,zp,ezr,erz,auxz]
  ·rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
   ·linarith only[un,ut,ii,nv,hs,cz,pn,bad,zp,ezr,erz,zeroC,auxz]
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
   ·linarith only[ut,nb,so,ii,cz,pn,uk,uv,lf,xf,bad,zp,ez,kwz,zeroC]
  ·rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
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
     ·linarith only[nv,hiv,rn,en,cz,tight,pn,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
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
     ·linarith only[nv,hiv,rn,en,cz,tight,pn,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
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
  have hpos:(0:ℤ)<256:=by omega
  obtain ⟨fy,fx0⟩:=cost
  unfold Far45 at fy
  have step:=h.step gh
  have bucket:=h.bucket gh
  simp only[TSpec62,psiSpec,auxSpec] at wu
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fyU:-6*256≤yW:=by clear * - wu;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(678721003)*k+(1500100120)*(r-u)+(-1821278917)*e+(-29554438)*(w-u)+(532373847)*c+(3020000120)*e+(73547358)*p+(114304091)*T+(-1296223573)*g+(199220795)*z+(105502222)*L+(148740702)*xT+28539524*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,zp,fyU]
  ·rcases fx with fx|fx|fx
   ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,lf,xf,bad,gh,ff,fx,zp,fyU]
   ·linarith only[ut,nb,so,an,en,cz,we,isrc,pn,au,xf,bad,gh,ff,fx,zp,fyU]
   ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,floor,lf,xf,bad,cm,ff,fx,zp,fyU]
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
  have gdiv:g=256*(g/256):=by clear * - hg;omega
  have cdiv:c=512*(c/512)∧c≤g:=by clear * - hg cg;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(678721003)*k+(1500100120)*(r-u)+(-1821278917)*e+(-29554438)*(w-u)+(532373847)*c+(3020000120)*e+(73547358)*p+(114304091)*T+(-1296223573)*g+(199220795)*z+(105502222)*L+(148740702)*xT+28539524*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,nv,an,en,isrc,pn,au,bad,cm,nw,nl,zp,nm,ml,mx,my,mz]
   ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,bad,gh,nw,zp,nm,mx,mz]
   ·linarith only[ut,nb,so,nv,an,en,cz,isrc,pn,au,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,rn,an,en,cz,isrc,pn,au,bad,gh,nw,zp,nm,ml,mx,mz]
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,nv,hiv,isrc,pn,uv,bad,cm,nk,zp,nm,ml,mx,mg,my,mz]
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,cm,nk,zp,nm,mx,mg,my,mz]
   ·linarith only[ut,nb,so,nv,hiv,cz,isrc,pn,uv,bad,gh,nk,zp,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,nv,hiv,cz,isrc,pn,uv,bad,gh,nk,zp,nm,mx,mz]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (u) (1) with csplit0|csplit0
     ·linarith only[ut,nb,so,hiv,cz,hv,isrc,pn,bad,gh,nk,zp,nm,ml,mx,mz,csplit0]
     ·rcases lt_or_ge (k) (42) with csplit1|csplit1
      ·linarith only[nb,so,nv,hiv,gh,nk,nm,mz,csplit1]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[ut,fixed67,csplit0]
       ·rcases lt_or_ge (i) (1) with csplit2|csplit2
        ·rcases lt_or_ge (w) (86) with csplit3|csplit3
         ·rcases lt_or_ge ((T/4)) (1) with csplit4|csplit4
          ·linarith only[en,cz,hv,isrc,au,tu,fixed67,bad,gh,nk,zp,nm,ml,mx,mz,csplit0,csplit3,csplit4]
          ·linarith only[en,cz,hv,isrc,pn,uv,tu,bad,gh,nk,zp,nm,ml,mx,mz,csplit3,csplit4]
         ·linarith only[ut,nb,so,nv,isrc,pn,ul,bad,cm,nw,zp,nm,ml,mx,mz,csplit2,csplit3]
        ·linarith only[cz,hv,isrc,pn,au,uv,fixed67,bad,gh,nk,zp,nm,ml,mx,mz,csplit1,csplit2]
    ·rcases lt_or_ge (w) (85) with csplit5|csplit5
     ·rcases fixed with fixed|fixed
      ·rcases lt_or_ge (v) (1) with csplit6|csplit6
       ·linarith only[ut,ii,cz,hv,isrc,pn,fixed,bad,gh,nk,zp,nm,ml,mx,mz,csplit6]
       ·rcases lt_or_ge (k) (45) with csplit7|csplit7
        ·rcases lt_or_ge ((c/512)) (1) with csplit8|csplit8
         ·rcases lt_or_ge (((r-e)/2)) (64) with csplit9|csplit9
          ·linarith only[hiv,eu,stepR,gh,nm,mz,csplit6,csplit9]
          ·linarith only[ut,ii,stepR,hv,isrc,pn,au,bad,cm,nk,zp,nm,ml,mx,mz,csplit5,csplit6,csplit9]
         ·linarith only[ut,nb,so,hiv,hv,isrc,pn,au,uv,bad,gh,cdiv,nk,zp,nm,ml,mx,mz,csplit8]
        ·linarith only[ut,ii,hiv,cz,isrc,pn,uv,bad,gh,nk,zp,nm,ml,mx,mz,csplit7]
      ·linarith only[nb,so,hiv,cz,hv,isrc,pn,au,fixed,bad,gh,nk,zp,nm,ml,mx,mz]
     ·linarith only[ut,ii,hv,isrc,pn,au,bad,cm,nk,nw,zp,nm,ml,mx,mz,csplit5]
   ·rcases mg with mg|mg
    ·linarith only[ut,nb,so,nv,hiv,isrc,pn,uv,bad,cm,nk,zp,nm,ml,mx,mg,mz]
    ·rcases my with my|my
     ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,cm,nk,zp,mg,my,mz]
     ·rcases lt_or_ge ((g/256)) (2) with csplit10|csplit10
      ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,gdiv,cm,nk,zp,mg,mz,csplit10]
      ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,gdiv,cm,nk,zp,mx,mg,mz,csplit10]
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
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(678721003)*k+(1500100120)*(r-u)+(-1821278917)*e+(-29554438)*(w-u)+(532373847)*c+(3020000120)*e+(73547358)*p+(114304091)*T+(-1296223573)*g+(199220795)*z+(105502222)*L+(148740702)*xT+28539524*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·linarith only[ut,nb,so,nv,an,en,we,w2,pn,au,lf,xf,bad,cm,isrc,zp,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[ut,nb,so,nv,an,en,cz,we,pn,au,lf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,nv,an,en,cz,we,pn,au,xf,bad,gh,isrc,zp,ma]
  ·rcases lt_or_ge (((r-e)/2)) (116) with csplit1|csplit1
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (u) (1) with csplit6|csplit6
     ·rcases lt_or_ge (i) (1) with csplit2|csplit2
      ·rcases lt_or_ge (e) (1) with csplit3|csplit3
       ·linarith only[nb,so,nv,an,stepR,we,gh,ma,csplit1,csplit2,csplit3]
       ·rcases lt_or_ge (k) (142) with csplit4|csplit4
        ·rcases lt_or_ge (w) (282) with csplit5|csplit5
         ·linarith only[an,we,gh,ma,csplit4,csplit5]
         ·rcases fixed with fixed|fixed
          ·linarith only[ut,nb,so,nv,pn,fixed,lf,xf,bad,cm,zp,ma,csplit2,csplit3,csplit5]
          ·linarith only[nb,so,nv,we,pn,fixed,lf,xf,bad,cm,zp,ma,csplit2,csplit3,csplit5,csplit6]
        ·linarith only[un,ut,ii,cz,hv,we,pn,au,lf,xf,bad,gh,zp,ma,csplit3,csplit4]
      ·rcases lt_or_ge (((r-e)/2)) (115) with csplit9|csplit9
       ·linarith only[nb,so,nv,hiv,an,eu,stepR,we,gh,ma,csplit9]
       ·linarith only[ut,nb,so,nv,stepR,pn,lf,xf,bad,cm,isrc,zp,ma,csplit2,csplit6,csplit9]
     ·linarith only[nb,so,nv,hiv,eu,stepR,we,au,gh,ma,csplit1,csplit6]
    ·linarith only[eu,stepR,hv,we,gh,ma,csplit1]
   ·rcases fixed with fixed|fixed
    ·linarith only[ut,nb,so,ii,en,stepR,pn,fixed,lf,xf,bad,cm,isrc,zp,ma,csplit1]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (u) (1) with csplit6|csplit6
      ·linarith only[nb,so,ii,en,stepR,we,pn,fixed,lf,xf,bad,cm,isrc,zp,ma,csplit1,csplit6]
      ·rcases lt_or_ge (k) (142) with csplit4|csplit4
       ·linarith only[ut,nb,so,nv,stepR,pn,ul,lf,xf,bad,cm,isrc,zp,ma,csplit1,csplit4]
       ·linarith only[ii,cz,hv,we,pn,au,fixed,lf,xf,bad,gh,isrc,zp,ma,csplit6,csplit4]
     ·linarith only[ii,stepR,hv,we,pn,au,fixed,lf,xf,bad,cm,isrc,zp,ma,csplit1]
  ·linarith only[ut,nb,so,nv,an,en,cz,we,pn,au,bad,gh,isrc,zp,ma]
  ·rcases lt_or_ge (k) (167) with csplit10|csplit10
   ·rcases lt_or_ge (i) (1) with csplit2|csplit2
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit10,csplit2]
    ·rcases lt_or_ge (w) (334) with csplit11|csplit11
     ·linarith only[un,ut,an,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit2,csplit11]
     ·rcases lt_or_ge (u) (1) with csplit6|csplit6
      ·linarith only[ut,nb,so,nv,hiv,pn,lf,bad,cm,isrc,zp,ma,csplit11,csplit6]
      ·linarith only[ut,nb,so,nv,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit2,csplit6]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (w) (333) with csplit12|csplit12
      ·linarith only[ut,ii,an,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit12]
      ·linarith only[ut,ii,hv,pn,fixed,lf,bad,cm,isrc,zp,ma,csplit10,csplit12]
     ·rcases lt_or_ge (u) (1) with csplit6|csplit6
      ·rcases lt_or_ge ((T/4)) (1) with csplit13|csplit13
       ·linarith only[ii,hv,we,au,tu,fixed,lf,bad,cm,isrc,zp,ma,csplit10,csplit6,csplit13]
       ·rcases lt_or_ge (w) (333) with csplit12|csplit12
        ·linarith only[un,ii,an,cz,we,pn,au,tu,lf,bad,gh,isrc,zp,ma,csplit13,csplit12]
        ·linarith only[ii,hv,pn,tu,lf,bad,cm,isrc,zp,ma,csplit10,csplit6,csplit13,csplit12]
      ·linarith only[ut,nb,so,en,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit10,csplit6]
    ·linarith only[un,ut,nb,so,ii,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma]
  ·rcases fixed with fixed|fixed
   ·rcases lit0 with lit0|lit0|lit0
    ·linarith only[fixed,lit0]
    ·rcases lit2 with lit2|lit2|lit2|lit2
     ·linarith only[fixed,lit2]
     ·rcases lt_or_ge (w) (342) with csplit14|csplit14
      ·linarith only[ut,an,en,cz,we,w2,au,lit0,xf,bad,gh,isrc,zp,ma,csplit14]
      ·rcases lt_or_ge (v) (1) with csplit15|csplit15
       ·linarith only[ut,hiv,eu,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit14,csplit15]
       ·linarith only[ut,hiv,we,w2,fixed,lit0,lit2,xf,bad,cm,isrc,zp,ma,csplit15]
     ·rcases lt_or_ge (i) (1) with csplit2|csplit2
      ·linarith only[ut,nv,we,w2,w5,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit2]
      ·linarith only[hiv,eu,lit2,csplit2]
     ·linarith only[ut,nv,en,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
    ·rcases lit2 with lit2|lit2|lit2|lit2
     ·linarith only[fixed,lit2]
     ·rcases lt_or_ge (i) (1) with csplit2|csplit2
      ·rcases lt_or_ge (e) (1) with csplit3|csplit3
       ·linarith only[ut,ii,we,w2,au,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit3]
       ·rcases hv with hv|hv
        ·linarith only[ut,hv,we,w2,w5,fixed,lit0,xf,bad,cm,zp,ma,csplit2,csplit3]
        ·rcases lt_or_ge (v) (1) with csplit15|csplit15
         ·linarith only[ut,cz,hv,we,w5,fixed,lit0,xf,bad,zp,ma,csplit2,csplit3,csplit15]
         ·linarith only[ut,eu,cz,hv,we,w2,fixed,lit0,xf,bad,zp,ma,csplit2,csplit15]
      ·rcases lt_or_ge (w) (342) with csplit14|csplit14
       ·linarith only[un,ut,eu,cz,we,w2,au,lit0,xf,bad,gh,zp,ma,csplit2,csplit14]
       ·linarith only[ut,hiv,eu,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit2,csplit14]
     ·rcases lt_or_ge (e) (1) with csplit3|csplit3
      ·linarith only[ii,lit2,isrc,csplit3]
      ·rcases lt_or_ge (i) (1) with csplit2|csplit2
       ·rcases hv with hv|hv
        ·linarith only[ut,hv,we,w2,w5,fixed,lit0,xf,bad,cm,zp,ma,csplit2,csplit3]
        ·rcases lt_or_ge (v) (1) with csplit15|csplit15
         ·linarith only[ut,cz,hv,we,w5,fixed,lit0,xf,bad,zp,ma,csplit2,csplit3,csplit15]
         ·linarith only[ut,eu,cz,hv,we,w2,fixed,lit0,xf,bad,zp,ma,csplit2,csplit15]
       ·linarith only[hiv,eu,lit2,csplit2]
     ·linarith only[ut,nv,en,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,an,w2,w5,au,fixed,fixed67,xf,bad,cm,isrc,zp,ma]
    ·rcases lt_or_ge (u) (1) with csplit6|csplit6
     ·linarith only[nv,en,we,w2,w5,floor,fixed67,xf,bad,cm,isrc,zp,ma,csplit6]
     ·linarith only[nv,en,we,w5,au,floor,fixed67,xf,bad,cm,isrc,zp,ma,csplit6]
  ·linarith only[ut,nv,hiv,we,w2,w5,au,floor,lf,xf,bad,cm,isrc,zp,ma]
  ·linarith only[ut,nv,hiv,we,w2,w5,au,floor,lf,xf,bad,cm,isrc,zp,ma]
set_option maxHeartbeats 85000000 in
theorem payG256z72 : TriEligible72 .z .psi 256 ⟨1005001000,1005001000,-2997499500,528579471,1500100120,-2028279311,-10000000,0,611597076,3020000120,53280281,84771841,-1236558304,10,143820505,109427930,1219947⟩ 5745374 0:=by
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
  have negx:4*(k-r+w)≤ -256-1∨1-256≤4*(k-r+w)∨ -256≤xT∨0≤yW:=by clear * - wu hpos;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(528579471)*k+(1500100120)*(r-u)+(-2028279311)*e+(-10000000)*(w-u)+(611597076)*c+(53280281)*p+(84771841)*T+(10)*z+(143820505)*L+(109427930)*xT+(1219947)*yT+5745374*yW):=by clear * - contra;omega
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
      ·linarith only[ut,hiv,rn,lim,cz,hz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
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
      ·linarith only[un,ut,hiv,rn,en,lim,cz,lf,xf,bad,za,zero67,zp,ezr,zeroC]
      ·linarith only[ut,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ez,ezr,erz,zeroC]
     ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
      ·linarith only[fixed,zero67plus]
      ·linarith only[un,ut,hiv,rn,lim,cz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·linarith only[ut,nv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,hiv,en,lim,cz,hz,fixed,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[ut,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,rn,en,cz,hz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,hiv,rn,lim,cz,hz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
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
       ·linarith only[ut,nb,so,ii,cz,hv,neg,pn,au,lf,xf,bad,zp,ez,zeroC]
       ·rcases vc2 with vc2|vc2|vc2
        ·linarith only[ut,ii,cz,hv,neg,vc,vc2,pn,lf,xf,bad,fZ,zp,zeroC]
        ·linarith only[ut,nb,so,ii,cz,hv,vc2,pn,au,lf,xf,bad,zp,ez,zeroC]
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
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(528579471)*k+(1500100120)*(r-u)+(-2028279311)*e+(-10000000)*(w-u)+(611597076)*c+(3020000120)*e+(53280281)*p+(84771841)*T+(-1236558304)*g+(10)*z+(143820505)*L+(109427930)*xT+(1219947)*yT+5745374*yW):=by clear * - contra;omega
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
  have hpos:(0:ℤ)<256:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have shift0:=shift rfl
  have gdiv:g=256*(g/256):=by clear * - hg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have lowZ:2*256≤g∨L≤ -1∨2*256≤L:=by clear * - shift0 step;omega
  have hghZ:2*256≤g∨L≤4*256-1∨6*256≤L:=by clear * - shift0 step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(528579471)*k+(1500100120)*(r-u)+(-2028279311)*e+(-10000000)*(w-u)+(611597076)*c+(3020000120)*e+(53280281)*p+(84771841)*T+(-1236558304)*g+(10)*z+(143820505)*L+(109427930)*xT+(1219947)*yT+5745374*yW):=by clear * - contra;omega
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
       ·rcases lt_or_ge ((g/256)) (2) with csplit0|csplit0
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
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1005001000)*(i-b)+(1005001000)*b+(-2997499500)*v+(528579471)*k+(1500100120)*(r-u)+(-2028279311)*e+(-10000000)*(w-u)+(611597076)*c+(3020000120)*e+(53280281)*p+(84771841)*T+(-1236558304)*g+(10)*z+(143820505)*L+(109427930)*xT+(1219947)*yT+5745374*yW):=by clear * - contra;omega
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

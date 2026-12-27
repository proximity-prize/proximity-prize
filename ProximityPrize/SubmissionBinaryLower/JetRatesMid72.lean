import ProximityPrize.SubmissionBinaryLower.JetRatesFirst72
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace
set_option maxRecDepth 8200
set_option maxHeartbeats 85000000 in
theorem payG128d372 : TriEligible72 .d .psi 128 ⟨1000041000,794877973,-1040140889,237214915,600678010,-837889645,-127183383,0,23620250,1040201509,21476902,43058186,-375705486,10,37376062,15564485,1251841⟩ 28040318 0:=by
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
  have bad:0≤ -1-((1000041000)*(i-b)+(794877973)*b+(-1040140889)*v+(237214915)*k+(600678010)*(r-u)+(-837889645)*e+(-127183383)*(w-u)+(23620250)*c+(21476902)*p+(43058186)*T+(10)*z+(37376062)*L+(15564485)*xT+(1251841)*yT+28040318*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,bi,so,ii,nv,cz,gap,pn,bad,zp,ezr,erz,zeroC]
   ·linarith only[un,ut,bi,ii,nv,cz,gap,pn,bad,zp,ezr,erz,zeroC]
  ·rcases gap with gap|gap
   ·rcases fixed with fixed|fixed
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[ut,bi,nv,en,cz,hz,tight,pn,fixed,lf,xf,bad,zpay,zp,ez,zeroC]
     ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
      ·linarith only[fixed,zero67plus]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,bi,rn,lim,cz,gap,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,bi,ii,hiv,lim,cz,uv,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
       ·linarith only[un,ut,bi,hiv,lim,cz,lf,xf,bad,zpay,zero67plus,zero67,zp,ez,ezr,zeroC]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,bi,hiv,en,lim,cz,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,bi,hiv,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[un,ut,bi,hiv,lim,cz,lf,xf,bad,zpay,zero67plus,zero67,zp,ez,ezr,zeroC]
       ·linarith only[un,ut,bi,ii,hiv,lim,cz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,bi,rn,lim,cz,gap,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,bi,hiv,en,lim,cz,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,bi,hiv,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,en,lim,cz,fixed,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,bi,rn,lim,cz,gap,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,bi,hiv,en,cz,hz,fixed,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,bi,hiv,en,lim,cz,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
        ·linarith only[ut,bi,hiv,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[bi,nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
     ·linarith only[bi,nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases zpay with zpay|zpay|zpay
      ·linarith only[fixed,zpay]
      ·linarith only[ut,bi,nv,en,cz,tight,gap,pn,fixed,lf,xf,bad,zpay,zp,ez,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,ut,bi,nv,rn,lim,cz,lf,xf,bad,zpay,za,zp,ez,ezr,zeroC]
       ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
        ·linarith only[fixed,zero67]
        ·linarith only[un,ut,bi,nv,rn,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
        ·linarith only[ut,bi,ii,lim,cz,hv,gap,fixed,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[un,ut,bi,lim,cz,hv,gap,lf,xf,bad,zero67,zp,ez,ezr,erz,zeroC]
        ·linarith only[ut,bi,ii,cz,hv,gap,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
        ·linarith only[un,ut,bi,ii,lim,cz,hv,gap,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[un,ut,bi,ii,lim,cz,hv,gap,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[bi,nv,rn,an,cz,tight,gap,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
      ·linarith only[bi,ii,nv,rn,cz,tight,gap,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
    ·rcases fixed with fixed|fixed
     ·rcases large with large|large
      ·linarith only[nv,en,hv,tight,gap,large,ez,zeroC]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,bi,nv,rn,cz,hv,fixed,lf,xf,bad,large,za,zp,ez,ezr,zeroC]
       ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
        ·linarith only[fixed,zero67]
        ·rcases zpay with zpay|zpay|zpay
         ·linarith only[fixed,zpay]
         ·linarith only[nv,en,hv,gap,zpay,za,ez,zeroC]
         ·linarith only[un,bi,ii,nv,rn,cz,hv,lf,xf,bad,large,zpay,zero67,zp,ezr,zeroC]
        ·rcases vc with vc|vc
         ·linarith only[un,ut,bi,ii,cz,hv,gap,vc,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
         ·linarith only[ut,bi,ii,en,cz,hv,vc,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
        ·rcases vc with vc|vc
         ·linarith only[un,ut,bi,ii,cz,hv,gap,vc,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
         ·linarith only[ut,bi,ii,en,cz,hv,vc,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
        ·rcases vc with vc|vc
         ·linarith only[ut,bi,ii,cz,gap,vc,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
         ·linarith only[ut,bi,en,cz,hv,vc,au,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
        ·rcases vc with vc|vc
         ·linarith only[un,ut,bi,ii,cz,hv,gap,vc,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
         ·linarith only[ut,bi,hiv,en,cz,hv,vc,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
        ·linarith only[un,ut,bi,ii,en,cz,hv,gap,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[bi,nv,rn,an,cz,tight,gap,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
      ·linarith only[bi,ii,nv,rn,cz,tight,gap,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases large with large|large
    ·linarith only[ut,bi,nv,en,cz,tight,floor,fixed,lf,xf,bad,large,zp,ez,erz,zeroC]
    ·linarith only[ut,bi,nv,en,cz,fixed,lf,xf,bad,large,zp,ez,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[bi,nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
    ·linarith only[bi,nv,rn,cz,hz,tight,pn,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·linarith only[bi,nv,rn,en,cz,tight,floor,lf,xf,bad,rb,zp,ez,ezr,erz,zeroC]
  ·linarith only[ut,bi,so,ii,cz,pn,uk,uv,lf,xf,bad,zp,ez,kwz,zeroC]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (((r-e)/2)) (32) with csplit0|csplit0
    ·linarith only[nv,stepR,ez,kwz,zeroC,csplit0]
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (e) (1) with csplit1|csplit1
      ·linarith only[ut,bi,so,cz,stepR,hv,pn,fixed,lf,xf,bad,zp,kwz,zeroC,csplit0,csplit1]
      ·rcases lt_or_ge (w) (1) with csplit2|csplit2
       ·rcases lt_or_ge (((k-r+w)/32)) (-2) with csplit3|csplit3
        ·linarith only[ut,bi,so,ii,cz,stepD,pn,uk,fixed,lf,xf,bad,zp,ez,kwz,zeroC,csplit3]
        ·linarith only[ut,bi,ii,cz,stepR,stepD,hv,pn,fixed,lf,xf,bad,zp,zeroC,csplit0,csplit1,csplit2,csplit3]
       ·linarith only[ut,nb,so,ii,nv,cz,pn,fixed,lf,xf,bad,zp,ez,zeroC,csplit2]
     ·rcases fixed67 with fixed67|fixed67
      ·rcases source with source|source
       ·rcases lt_or_ge (e) (1) with csplit1|csplit1
        ·linarith only[ut,so,cz,source,pn,au,fixed,fixed67,lf,xf,bad,zp,kz,kwz,zeroC,csplit1]
        ·rcases lt_or_ge (((k-r+w)/32)) (-2) with csplit3|csplit3
         ·linarith only[so,ii,nv,cz,stepD,pn,au,uk,fixed,fixed67,lf,xf,bad,zp,ez,kwz,zeroC,csplit3]
         ·linarith only[ut,nb,so,nv,cz,stepR,stepD,tight,source,fixed,fixed67,lf,xf,bad,zp,zeroC,csplit1,csplit0,csplit3]
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·linarith only[ut,so,cz,source,pn,au,fixed,fixed67,lf,xf,bad,zp,kz,kwz,zeroC,csplit4]
        ·rcases neg with neg|neg
         ·rcases lt_or_ge (k) (0) with csplit5|csplit5
          ·linarith only[ut,so,cz,stepR,source,neg,pn,uk,fixed67,lf,xf,bad,zp,kz,zeroC,csplit5,csplit0]
          ·linarith only[bi,cz,hv,source,neg,pn,au,fixed,fixed67,lf,xf,bad,zp,zeroC,csplit4,csplit5]
         ·linarith only[ut,bi,so,cz,hv,source,neg,pn,fixed67,lf,xf,bad,zp,zeroC,csplit4]
      ·rcases lt_or_ge (u) (1) with csplit6|csplit6
       ·rcases lt_or_ge (((k-r+w)/32)) (-2) with csplit3|csplit3
        ·rcases neg with neg|neg
         ·linarith only[ut,nb,so,ii,nv,cz,stepD,neg,pn,uk,lf,xf,bad,zp,ez,zeroC,csplit3]
         ·linarith only[bi,so,ii,cz,stepD,neg,pn,au,uk,fixed,fixed67,lf,xf,bad,zp,ez,zeroC,csplit3]
        ·rcases lt_or_ge ((T/4)) (1) with csplit7|csplit7
         ·rcases neg with neg|neg
          ·rcases source with source|source
           ·rcases lt_or_ge (e) (1) with csplit1|csplit1
            ·linarith only[ut,nb,so,cz,source,neg,pn,uk,lf,xf,bad,zp,zeroC,csplit6,csplit1]
            ·linarith only[nb,so,nv,cz,stepR,stepD,tight,source,tu,fixed,lf,xf,bad,zp,zeroC,csplit6,csplit7,csplit1,csplit0,csplit3]
           ·rcases lt_or_ge (i) (1) with csplit4|csplit4
            ·linarith only[ut,nb,so,cz,source,neg,pn,uk,lf,xf,bad,zp,zeroC,csplit6,csplit4]
            ·rcases lt_or_ge (k) (0) with csplit5|csplit5
             ·linarith only[ut,so,cz,stepR,source,neg,pn,uk,lf,xf,bad,zp,kz,zeroC,csplit6,csplit5,csplit0]
             ·linarith only[bi,cz,hv,source,neg,au,tu,fixed67,lf,xf,bad,zp,zeroC,csplit6,csplit7,csplit4,csplit5]
          ·rcases source with source|source
           ·rcases lt_or_ge (e) (1) with csplit1|csplit1
            ·linarith only[bi,so,ii,cz,hv,neg,pn,au,fixed,lf,xf,bad,zp,zeroC,csplit6,csplit1]
            ·linarith only[nb,so,nv,cz,stepR,stepD,tight,source,tu,fixed,lf,xf,bad,zp,zeroC,csplit6,csplit7,csplit1,csplit0,csplit3]
           ·linarith only[bi,so,ii,cz,hv,source,neg,pn,au,fixed,lf,xf,bad,zp,zeroC,csplit6]
         ·rcases lt_or_ge (w) (0) with csplit8|csplit8
          ·linarith only[bi,ii,cz,stepR,hv,pn,au,fixed67,lf,xf,bad,zp,ez,kwz,zeroC,csplit6,csplit8,csplit0]
          ·rcases lt_or_ge (k) (1) with csplit10|csplit10
           ·rcases source with source|source
            ·rcases lt_or_ge (e) (1) with csplit1|csplit1
             ·linarith only[nb,so,cz,source,pn,uk,tu,lf,xf,bad,zp,zeroC,csplit6,csplit7,csplit8,csplit1]
             ·linarith only[nb,so,nv,stepR,stepD,source,csplit10,csplit0,csplit1,csplit3]
            ·linarith only[so,cz,stepR,source,pn,uk,tu,lf,xf,bad,zp,kz,zeroC,csplit6,csplit7,csplit8,csplit0]
           ·linarith only[bi,ii,cz,hv,pn,au,fixed67,lf,xf,bad,zp,ez,zeroC,csplit6,csplit8,csplit10]
       ·rcases lt_or_ge (w) (0) with csplit8|csplit8
        ·linarith only[bi,ii,cz,stepR,hv,pn,au,uk,fixed67,lf,xf,bad,zp,ez,kwz,zeroC,csplit8,csplit0]
        ·rcases lt_or_ge ((T/4)) (3) with csplit9|csplit9
         ·linarith only[bi,ii,cz,hv,au,uk,tu,fixed67,lf,xf,bad,zp,ez,zeroC,csplit6,csplit9,csplit8]
         ·linarith only[bi,ii,cz,hv,pn,uk,tu,lf,xf,bad,zp,ez,zeroC,csplit6,csplit9,csplit8]
   ·rcases fZ with fZ|fZ
    ·rcases vc with vc|vc
     ·rcases lt_or_ge (w) (-1) with csplit13|csplit13
      ·rcases neg with neg|neg
       ·linarith only[neg,csplit13]
       ·rcases lt_or_ge (((r-e)/2)) (32) with csplit0|csplit0
        ·linarith only[ii,nv,stepR,neg,ez,zeroC,csplit0]
        ·linarith only[ut,bi,ii,cz,stepR,neg,vc,pn,lf,xf,bad,fZ,zp,ez,zeroC,csplit13,csplit0]
      ·rcases lt_or_ge (k) (2) with csplit14|csplit14
       ·linarith only[hv,csplit13,csplit14]
       ·linarith only[ut,bi,ii,cz,vc,pn,lf,xf,bad,fZ,zp,ez,zeroC,csplit13,csplit14]
     ·rcases vc2 with vc2|vc2|vc2
      ·linarith only[ut,bi,ii,cz,hv,vc,vc2,pn,lf,xf,bad,fZ,zp,kwz,zeroC]
      ·linarith only[ut,so,ii,cz,hv,vc,vc2,pn,au,lf,xf,bad,zp,ez,zeroC]
      ·linarith only[ut,bi,ii,cz,hv,vc,vc2,pn,au,lf,xf,bad,zp,ez,kz,zeroC]
    ·rcases fixed with fixed|fixed
     ·linarith only[fixed,fZ]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[fixed67,fZ]
      ·linarith only[bi,ii,cz,hv,pn,au,fixed67,lf,xf,bad,zp,ez,kz,kwz,zeroC]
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
  have bad:0≤ -1-((1000041000)*(i-b)+(794877973)*b+(-1040140889)*v+(237214915)*k+(600678010)*(r-u)+(-837889645)*e+(-127183383)*(w-u)+(23620250)*c+(1040201509)*e+(21476902)*p+(43058186)*T+(-375705486)*g+(10)*z+(37376062)*L+(15564485)*xT+(1251841)*yT+28040318*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,bi,so,en,cz,isrc,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,bi,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,bi,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,bi,so,en,cz,we,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,bi,ii,hiv,cz,we,isrc,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,bi,so,hiv,an,cz,isrc,pn,au,uk,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,bi,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,bi,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,bi,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,bi,so,hiv,cz,we,isrc,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
  ·rcases fy with fy|fy|fy|fy|fy
   ·rcases fyU with fyU|fyU
    ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·rcases fx with fx|fx|fx
    ·rcases fyU with fyU|fyU
     ·rcases f0x with f0x|f0x|f0x|f0x
      ·linarith only[ut,nb,so,ii,nv,an,en,pn,au,lf,xf,bad,cm,ff,fx,zp,f0x,fy,fyU]
      ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,xf,bad,gh,ff,zp,f0x,fy,fyU]
      ·linarith only[fx,f0x]
      ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,bad,gh,ff,fx,zp,f0x,fy,fyU]
     ·rcases f0x with f0x|f0x|f0x|f0x
      ·linarith only[ut,nb,so,ii,nv,an,en,pn,au,lf,xf,bad,cm,ff,fx,zp,f0x,fy,fyU]
      ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,xf,bad,gh,ff,zp,f0x,fy,fyU]
      ·linarith only[fx,f0x]
      ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,bad,gh,ff,fx,zp,f0x,fy,fyU]
    ·linarith only[fx,fy]
    ·linarith only[fx,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[fx,fy]
    ·rcases fyU with fyU|fyU
     ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,xf,bad,gh,ff,fx,zp,fy,fyU]
     ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,xf,bad,gh,ff,fx,zp,fy,fyU]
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
  have hpos:(0:ℤ)<128:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000041000)*(i-b)+(794877973)*b+(-1040140889)*v+(237214915)*k+(600678010)*(r-u)+(-837889645)*e+(-127183383)*(w-u)+(23620250)*c+(1040201509)*e+(21476902)*p+(43058186)*T+(-375705486)*g+(10)*z+(37376062)*L+(15564485)*xT+(1251841)*yT+28040318*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,bi,so,ii,nv,an,en,cz,pn,au,bad,nw,nl,zp,nm,ml,mx,my,mz]
   ·linarith only[ut,bi,so,ii,nv,an,en,cz,pn,au,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[ut,bi,so,ii,nv,an,en,cz,pn,au,bad,gh,nw,zp,nm,mx,mz]
   ·linarith only[ut,bi,so,ii,nv,an,en,cz,pn,au,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[ut,bi,so,ii,rn,an,en,cz,pn,au,bad,rb,gh,nw,zp,nm,ml,mx,mz]
  ·rcases mg with mg|mg
   ·rcases my with my|my
    ·rcases mz with mz|mz|mz|mz|mz
     ·linarith only[my,mz]
     ·linarith only[ut,bi,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mx,mz]
     ·linarith only[ut,bi,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,mx,mz]
     ·linarith only[ut,bi,so,ii,en,cz,isrc,pn,uv,bad,nw,zp,nm,ml,mx,mg,mz]
     ·linarith only[ut,bi,so,en,isrc,pn,au,uv,floor,bad,cm,nw,zp,nm,mg,my,mz]
    ·linarith only[ut,bi,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nw,zp,nm,ml,mx,mg,my]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[ut,bi,so,rn,en,lim,pn,au,uv,floor,bad,cm,nw,zp,mx,mg,my,mz]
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
  have stepD:k-r+w=32*((k-r+w)/32):=by clear * - div;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have gdiv:g=128*(g/128):=by clear * - hg;omega
  have cdiv:c=256*(c/256)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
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
  have bad:0≤ -1-((1000041000)*(i-b)+(794877973)*b+(-1040140889)*v+(237214915)*k+(600678010)*(r-u)+(-837889645)*e+(-127183383)*(w-u)+(23620250)*c+(1040201509)*e+(21476902)*p+(43058186)*T+(-375705486)*g+(10)*z+(37376062)*L+(15564485)*xT+(1251841)*yT+28040318*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases lt_or_ge ((c/256)) (1) with csplit5|csplit5
   ·linarith only[cm,cdiv,ma,csplit5]
   ·rcases lt_or_ge (((k-r+w)/32)) (22) with csplit0|csplit0
    ·rcases dbl with dbl|dbl|dbl|dbl|dbl
     ·linarith only[dbl,ma]
     ·rcases trp with trp|trp|trp|trp|trp
      ·linarith only[dbl,trp]
      ·linarith only[ut,nb,so,ii,nv,an,en,stepD,we,pn,au,lf,xf,bad,cm,trp,zp,ma,csplit0]
      ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,xf,bad,cm,dbl,trp,zp,ma]
      ·linarith only[ut,bi,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
      ·rcases lt_or_ge ((g/128)) (4) with csplit2|csplit2
       ·rcases fixed with fixed|fixed
        ·rcases lit0 with lit0|lit0|lit0
         ·linarith only[fixed,lit0]
         ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
         ·rcases hv with hv|hv
          ·rcases lit10 with lit10|lit10|lit10|lit10
           ·linarith only[fixed,lit10]
           ·linarith only[ut,bi,nv,hiv,w2,w5,au,lit0,lit10,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
           ·rcases lt_or_ge (e) (1) with csplit3|csplit3
            ·rcases lit2 with lit2|lit2|lit2|lit2
             ·linarith only[fixed,lit2]
             ·linarith only[ut,bi,ii,nv,we,w2,au,lit10,lit2,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit3,csplit2]
             ·linarith only[ii,hv,lit2,csplit3]
             ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
            ·linarith only[ut,bi,nv,we,w2,w5,au,lit10,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3,csplit2]
           ·linarith only[ut,bi,hiv,hv,we,w2,w5,au,lit10,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
          ·linarith only[ut,bi,nv,hiv,hv,w2,w5,au,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
        ·rcases lt_or_ge (u) (1) with csplit1|csplit1
         ·linarith only[bi,nv,hiv,we,w2,w5,floor,fixed,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1,csplit2]
         ·linarith only[bi,nv,hiv,we,w5,au,floor,fixed,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1,csplit2]
       ·linarith only[ut,nb,so,ii,nv,an,en,stepD,we,pn,au,lf,xf,bad,gdiv,cm,zp,ma,csplit2,csplit0]
     ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,xf,bad,cm,dbl,zp,ma]
     ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,xf,bad,cdiv,dbl,zp,ma,csplit5]
     ·rcases lt_or_ge ((g/128)) (3) with csplit6|csplit6
      ·rcases lit0 with lit0|lit0|lit0
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[fixed67,lit0]
        ·rcases lt_or_ge (u) (1) with csplit1|csplit1
         ·linarith only[bi,nv,en,we,w2,w5,floor,fixed67,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit1,csplit6,csplit5]
         ·linarith only[bi,ii,en,we,w5,au,floor,fixed67,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit1,csplit6,csplit5]
       ·rcases fixed with fixed|fixed
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases lt_or_ge (w) (342) with csplit7|csplit7
          ·linarith only[un,ut,bi,ii,an,we,au,lit0,lf,xf,bad,cdiv,isrc,dbl,zp,ma,csplit5,csplit7]
          ·rcases lt_or_ge (v) (1) with csplit8|csplit8
           ·rcases lt_or_ge (i) (1) with csplit4|csplit4
            ·rcases lt_or_ge (e) (1) with csplit3|csplit3
             ·linarith only[ut,bi,ii,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit6,csplit5,csplit7,csplit8,csplit3]
             ·linarith only[ut,bi,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit6,csplit5,csplit7,csplit8,csplit4,csplit3]
            ·rcases lt_or_ge (p) (159) with csplit9|csplit9
             ·linarith only[ut,bi,nv,hiv,eu,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit6,csplit5,csplit9]
             ·linarith only[ut,bi,eu,we,fixed,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit6,csplit5,csplit7,csplit8,csplit4,csplit9]
           ·linarith only[ut,bi,ii,we,w2,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit6,csplit5,csplit8]
         ·rcases lt_or_ge (i) (1) with csplit4|csplit4
          ·rcases lt_or_ge (e) (1) with csplit3|csplit3
           ·linarith only[ii,lit2,isrc,csplit3]
           ·rcases hv with hv|hv
            ·rcases lt_or_ge (w) (342) with csplit7|csplit7
             ·linarith only[un,ut,bi,ii,hv,we,au,lit0,lf,xf,bad,cdiv,dbl,zp,ma,csplit3,csplit5,csplit7]
             ·linarith only[ut,bi,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit6,csplit4,csplit3,csplit5,csplit7]
            ·rcases lt_or_ge (v) (1) with csplit8|csplit8
             ·linarith only[ut,bi,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit6,csplit4,csplit3,csplit5,csplit8]
             ·linarith only[ut,bi,hv,we,w2,au,lit0,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit6,csplit3,csplit5,csplit8]
          ·linarith only[hiv,eu,lit2,csplit4]
         ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit6]
        ·rcases fixed67 with fixed67|fixed67
         ·linarith only[ut,bi,nv,hiv,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit6]
         ·rcases lt_or_ge (u) (1) with csplit1|csplit1
          ·linarith only[bi,nv,en,we,w2,w5,fixed67,lit0,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit6,csplit1,csplit5]
          ·linarith only[bi,ii,en,we,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit6,csplit1,csplit5]
       ·rcases hv with hv|hv
        ·rcases lt_or_ge (w) (342) with csplit7|csplit7
         ·linarith only[un,ut,bi,ii,eu,hv,we,au,lit0,lf,xf,bad,cdiv,dbl,zp,ma,csplit5,csplit7]
         ·rcases lit10 with lit10|lit10|lit10|lit10
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[fixed67,lit10]
           ·rcases lt_or_ge (u) (1) with csplit1|csplit1
            ·linarith only[bi,nv,en,we,w2,w5,fixed67,lit0,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit1,csplit6,csplit5]
            ·linarith only[bi,ii,hv,we,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit1,csplit6,csplit5]
          ·rcases fixed with fixed|fixed
           ·rcases lit2 with lit2|lit2|lit2|lit2
            ·linarith only[fixed,lit2]
            ·rcases lt_or_ge (i) (1) with csplit4|csplit4
             ·rcases lt_or_ge (e) (1) with csplit3|csplit3
              ·linarith only[we,lit10,lit2,gdiv,csplit6,csplit3,csplit7]
              ·linarith only[we,w5,lit10,gdiv,csplit6,csplit4,csplit3,csplit7]
             ·rcases lt_or_ge (p) (159) with csplit9|csplit9
              ·linarith only[hiv,eu,hv,we,lit0,lit10,lit2,gdiv,dbl,csplit6,csplit9]
              ·linarith only[ut,bi,eu,hv,we,fixed,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit6,csplit4,csplit5,csplit7,csplit9]
            ·rcases lt_or_ge (i) (1) with csplit4|csplit4
             ·rcases lt_or_ge (e) (1) with csplit3|csplit3
              ·linarith only[ii,hv,lit2,csplit3]
              ·linarith only[we,w5,lit10,gdiv,csplit6,csplit4,csplit3,csplit7]
             ·linarith only[eu,hv,lit2,csplit4]
            ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit6]
           ·rcases fixed67 with fixed67|fixed67
            ·linarith only[ut,bi,nv,hiv,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit6]
            ·rcases lt_or_ge (u) (1) with csplit1|csplit1
             ·linarith only[bi,nv,en,we,w2,w5,fixed67,lit0,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit6,csplit1,csplit5]
             ·linarith only[nv,au,lit10,csplit1]
          ·rcases lt_or_ge (e) (1) with csplit3|csplit3
           ·rcases fixed with fixed|fixed
            ·rcases lit2 with lit2|lit2|lit2|lit2
             ·linarith only[fixed,lit2]
             ·linarith only[ut,bi,ii,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit3,csplit6,csplit5,csplit7]
             ·linarith only[ii,hv,lit2,csplit3]
             ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit6]
            ·rcases fixed67 with fixed67|fixed67
             ·linarith only[ut,bi,nv,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit3,csplit6]
             ·rcases lt_or_ge (u) (1) with csplit1|csplit1
              ·linarith only[bi,nv,en,we,w2,w5,fixed67,lit10,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit6,csplit1,csplit5]
              ·linarith only[bi,en,hv,we,w5,au,fixed67,lit10,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit6,csplit1,csplit5]
           ·rcases fixed with fixed|fixed
            ·rcases lit2 with lit2|lit2|lit2|lit2
             ·linarith only[fixed,lit2]
             ·rcases lt_or_ge (i) (1) with csplit4|csplit4
              ·linarith only[ut,bi,hv,we,w5,fixed,lit10,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit3,csplit6,csplit5,csplit7,csplit4]
              ·linarith only[ut,bi,eu,hv,we,fixed,lit10,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit6,csplit5,csplit7,csplit4]
             ·rcases lt_or_ge (i) (1) with csplit4|csplit4
              ·linarith only[ut,bi,hv,we,w5,fixed,lit10,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit3,csplit6,csplit5,csplit7,csplit4]
              ·linarith only[eu,hv,lit2,csplit4]
             ·linarith only[ut,bi,nv,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit3,csplit6,csplit5]
            ·rcases fixed67 with fixed67|fixed67
             ·linarith only[ut,bi,nv,hiv,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit6,csplit5]
             ·linarith only[bi,nv,we,w2,w5,au,fixed67,lit10,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit3,csplit6,csplit5]
          ·rcases fixed with fixed|fixed
           ·rcases lit2 with lit2|lit2|lit2|lit2
            ·linarith only[fixed,lit2]
            ·rcases lt_or_ge (i) (1) with csplit4|csplit4
             ·rcases lt_or_ge (e) (1) with csplit3|csplit3
              ·linarith only[ut,bi,ii,hv,we,fixed,lit10,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit6,csplit3,csplit5,csplit7]
              ·rcases lt_or_ge (k) (182) with csplit10|csplit10
               ·linarith only[nv,w2,w5,gdiv,dbl,csplit6,csplit4,csplit3,csplit10]
               ·linarith only[ut,bi,ii,eu,hv,we,w2,w5,fixed,lit10,lf,xf,bad,gdiv,cdiv,zp,ma,csplit6,csplit5,csplit10]
             ·linarith only[ut,bi,eu,hv,we,fixed,lit10,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit6,csplit4,csplit5,csplit7]
            ·rcases lt_or_ge (i) (1) with csplit4|csplit4
             ·rcases lt_or_ge (e) (1) with csplit3|csplit3
              ·linarith only[ii,hv,lit2,csplit3]
              ·rcases lt_or_ge (k) (182) with csplit10|csplit10
               ·linarith only[nv,w2,w5,gdiv,dbl,csplit6,csplit4,csplit3,csplit10]
               ·linarith only[ut,bi,ii,eu,hv,we,w2,w5,fixed,lit10,lf,xf,bad,gdiv,cdiv,zp,ma,csplit6,csplit5,csplit10]
             ·linarith only[eu,hv,lit2,csplit4]
            ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit6]
           ·rcases fixed67 with fixed67|fixed67
            ·linarith only[ut,bi,nv,hiv,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit6]
            ·rcases lt_or_ge (u) (1) with csplit1|csplit1
             ·linarith only[bi,nv,en,we,w2,w5,fixed67,lit10,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit6,csplit1,csplit5]
             ·linarith only[bi,ii,hv,we,w5,au,fixed67,lit10,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit6,csplit1,csplit5]
        ·rcases lt_or_ge (v) (1) with csplit8|csplit8
         ·rcases fixed with fixed|fixed
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases lt_or_ge (i) (1) with csplit4|csplit4
            ·rcases lt_or_ge (e) (1) with csplit3|csplit3
             ·linarith only[ut,bi,ii,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit8,csplit6,csplit3,csplit5]
             ·rcases lt_or_ge (k) (182) with csplit10|csplit10
              ·linarith only[hv,we,w5,gdiv,dbl,csplit6,csplit4,csplit3,csplit10]
              ·linarith only[ut,bi,ii,eu,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,zp,ma,csplit8,csplit6,csplit5,csplit10]
            ·rcases lt_or_ge (p) (159) with csplit9|csplit9
             ·linarith only[hiv,eu,hv,we,lit0,lit2,gdiv,dbl,csplit8,csplit6,csplit9]
             ·linarith only[ut,bi,eu,hv,we,fixed,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit8,csplit6,csplit4,csplit5,csplit9]
           ·rcases lt_or_ge (i) (1) with csplit4|csplit4
            ·rcases lt_or_ge (e) (1) with csplit3|csplit3
             ·linarith only[ii,lit2,csplit8,csplit3]
             ·rcases lt_or_ge (k) (182) with csplit10|csplit10
              ·linarith only[hv,we,w5,gdiv,dbl,csplit6,csplit4,csplit3,csplit10]
              ·linarith only[ut,bi,ii,eu,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,zp,ma,csplit8,csplit6,csplit5,csplit10]
            ·linarith only[eu,lit2,csplit8,csplit4]
           ·linarith only[ut,bi,nv,en,hv,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit6]
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[ut,bi,nv,hiv,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit6]
           ·rcases lt_or_ge (u) (1) with csplit1|csplit1
            ·linarith only[bi,nv,en,we,w2,w5,fixed67,lit0,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit6,csplit1,csplit5]
            ·linarith only[nv,hv,au,csplit1]
         ·linarith only[ut,bi,ii,eu,hv,we,w2,au,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit8,csplit6,csplit5]
      ·rcases lt_or_ge ((g/128)) (4) with csplit2|csplit2
       ·rcases lit0 with lit0|lit0|lit0
        ·rcases fixed with fixed|fixed
         ·linarith only[fixed,lit0]
         ·rcases lt_or_ge (u) (1) with csplit1|csplit1
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit6]
           ·linarith only[nb,so,ii,nv,an,en,stepD,we,pn,au,lit0,lf,xf,bad,cm,trp,zp,ma,csplit0]
           ·linarith only[nb,so,ii,nv,an,en,we,pn,au,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit6]
           ·linarith only[bi,so,ii,nv,an,en,we,w2,pn,au,fixed,bad,cm,trp,zp,ma]
           ·linarith only[bi,nv,hiv,we,w2,w5,floor,fixed,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1,csplit2]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit6]
           ·linarith only[ut,nb,so,ii,nv,en,stepD,we,pn,au,lf,xf,bad,cm,trp,zp,ma,csplit1,csplit0]
           ·linarith only[ut,nb,so,ii,nv,en,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit1,csplit6]
           ·linarith only[bi,so,ii,nv,an,en,we,w2,pn,au,fixed,bad,cm,trp,zp,ma]
           ·linarith only[bi,nv,hiv,we,w5,au,floor,fixed,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1,csplit2]
        ·rcases fixed with fixed|fixed
         ·rcases trp with trp|trp|trp|trp|trp
          ·linarith only[gdiv,trp,csplit6]
          ·linarith only[ut,nb,so,ii,nv,an,en,stepD,we,pn,au,lf,xf,bad,cm,trp,zp,ma,csplit0]
          ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit6]
          ·linarith only[ut,bi,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
          ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
         ·rcases fixed67 with fixed67|fixed67
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit6]
           ·linarith only[ut,nb,so,ii,nv,an,en,stepD,we,pn,au,lf,xf,bad,cm,trp,zp,ma,csplit0]
           ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit6]
           ·linarith only[bi,so,ii,nv,an,en,we,w2,pn,au,fixed,bad,cm,trp,zp,ma]
           ·linarith only[ut,bi,nv,hiv,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit6]
           ·linarith only[ut,nb,so,ii,nv,an,en,stepD,we,pn,au,lf,xf,bad,cm,trp,zp,ma,csplit0]
           ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit6]
           ·linarith only[bi,so,ii,nv,an,en,we,w2,pn,au,fixed,bad,cm,trp,zp,ma]
           ·linarith only[bi,nv,en,we,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
        ·rcases hv with hv|hv
         ·rcases lit10 with lit10|lit10|lit10|lit10
          ·rcases fixed with fixed|fixed
           ·linarith only[fixed,lit10]
           ·rcases lt_or_ge (u) (1) with csplit1|csplit1
            ·rcases trp with trp|trp|trp|trp|trp
             ·linarith only[gdiv,trp,csplit6]
             ·linarith only[nb,so,ii,nv,an,en,stepD,we,pn,au,lit10,lf,xf,bad,cm,trp,zp,ma,csplit0]
             ·linarith only[nb,so,ii,nv,an,en,we,pn,au,lit10,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit6]
             ·linarith only[bi,so,ii,nv,an,en,we,w2,pn,au,fixed,bad,cm,trp,zp,ma]
             ·linarith only[bi,nv,hiv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1,csplit2]
            ·rcases trp with trp|trp|trp|trp|trp
             ·linarith only[gdiv,trp,csplit6]
             ·linarith only[ut,nb,so,ii,nv,en,stepD,we,pn,au,lf,xf,bad,cm,trp,zp,ma,csplit1,csplit0]
             ·linarith only[ut,nb,so,ii,nv,en,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit1,csplit6]
             ·linarith only[bi,so,ii,nv,an,en,we,w2,pn,au,fixed,bad,cm,trp,zp,ma]
             ·linarith only[bi,hiv,hv,we,w5,au,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit1,csplit2]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit6]
           ·linarith only[ut,nb,so,ii,nv,an,en,stepD,we,pn,au,lf,xf,bad,cm,trp,zp,ma,csplit0]
           ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit6]
           ·linarith only[ut,bi,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
           ·linarith only[ut,bi,nv,hiv,w2,w5,au,lit0,lit10,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
          ·rcases lt_or_ge (e) (1) with csplit3|csplit3
           ·rcases fixed with fixed|fixed
            ·rcases lit2 with lit2|lit2|lit2|lit2
             ·linarith only[fixed,lit2]
             ·rcases trp with trp|trp|trp|trp|trp
              ·linarith only[gdiv,trp,csplit6]
              ·linarith only[ut,nb,so,ii,nv,an,en,stepD,we,pn,au,lf,xf,bad,cm,trp,zp,ma,csplit0]
              ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit6]
              ·linarith only[ut,bi,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
              ·linarith only[ut,bi,ii,nv,we,w2,au,lit10,lit2,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit3,csplit2]
             ·linarith only[ii,hv,lit2,csplit3]
             ·rcases trp with trp|trp|trp|trp|trp
              ·linarith only[gdiv,trp,csplit6]
              ·linarith only[ut,nb,so,ii,nv,an,en,stepD,we,pn,au,lf,xf,bad,cm,trp,zp,ma,csplit0]
              ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit6]
              ·linarith only[ut,bi,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
              ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
            ·rcases fixed67 with fixed67|fixed67
             ·rcases trp with trp|trp|trp|trp|trp
              ·linarith only[gdiv,trp,csplit6]
              ·linarith only[ut,nb,so,ii,nv,an,en,stepD,we,pn,au,lf,xf,bad,cm,trp,zp,ma,csplit0]
              ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit6]
              ·linarith only[bi,so,ii,nv,an,en,we,w2,pn,au,fixed,bad,cm,trp,zp,ma]
              ·linarith only[ut,bi,nv,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3,csplit2]
             ·rcases trp with trp|trp|trp|trp|trp
              ·linarith only[gdiv,trp,csplit6]
              ·linarith only[ut,nb,so,ii,nv,an,en,stepD,we,pn,au,lf,xf,bad,cm,trp,zp,ma,csplit0]
              ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit6]
              ·linarith only[bi,so,ii,nv,an,en,we,w2,pn,au,fixed,bad,cm,trp,zp,ma]
              ·linarith only[bi,nv,en,we,w2,w5,au,fixed67,lit10,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
           ·rcases trp with trp|trp|trp|trp|trp
            ·linarith only[gdiv,trp,csplit6]
            ·linarith only[ut,nb,so,ii,nv,an,stepD,we,pn,au,lf,xf,bad,cm,trp,zp,ma,csplit3,csplit0]
            ·linarith only[ut,nb,so,ii,nv,an,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit3,csplit6]
            ·linarith only[ut,bi,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
            ·linarith only[ut,bi,nv,we,w2,w5,au,lit10,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3,csplit2]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit6]
           ·linarith only[ut,nb,so,ii,nv,an,en,stepD,we,pn,au,lf,xf,bad,cm,trp,zp,ma,csplit0]
           ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit6]
           ·linarith only[ut,bi,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
           ·linarith only[ut,bi,hiv,hv,we,w2,w5,au,lit10,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
         ·rcases lt_or_ge (v) (1) with csplit8|csplit8
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit6]
           ·rcases fixed with fixed|fixed
            ·linarith only[ut,bi,ii,hv,we,w2,pn,fixed,lit0,lf,xf,bad,cm,trp,zp,ma,csplit8]
            ·rcases fixed67 with fixed67|fixed67
             ·linarith only[bi,so,ii,en,hv,we,w2,au,fixed,fixed67,lf,xf,bad,cm,trp,zp,ma]
             ·linarith only[bi,ii,hv,we,w2,au,fixed67,lit0,lf,xf,bad,cm,isrc,trp,zp,ma,csplit8]
           ·rcases fixed with fixed|fixed
            ·linarith only[ut,bi,ii,hv,we,pn,fixed,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit8,csplit6]
            ·rcases fixed67 with fixed67|fixed67
             ·linarith only[ut,bi,ii,hv,we,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit8,csplit6]
             ·linarith only[bi,ii,hv,we,au,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit8,csplit6]
           ·linarith only[ut,bi,so,ii,an,en,hv,we,w2,pn,au,bad,cm,trp,zp,ma]
           ·rcases fixed with fixed|fixed
            ·linarith only[ut,bi,nv,hiv,hv,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
            ·rcases fixed67 with fixed67|fixed67
             ·linarith only[ut,bi,nv,hiv,hv,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
             ·linarith only[bi,nv,en,hv,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2]
          ·rcases trp with trp|trp|trp|trp|trp
           ·linarith only[gdiv,trp,csplit6]
           ·linarith only[ut,bi,ii,hv,we,w2,pn,au,lf,xf,bad,cm,isrc,trp,zp,ma,csplit8]
           ·linarith only[ut,bi,so,ii,hv,we,pn,au,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit6]
           ·linarith only[ut,bi,so,ii,an,en,hv,we,w2,pn,au,bad,cm,trp,zp,ma]
           ·linarith only[ut,bi,ii,eu,hv,we,w2,au,lit0,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit8,csplit2]
       ·linarith only[ut,nb,so,ii,nv,an,en,stepD,we,pn,au,lf,xf,bad,gdiv,cm,zp,ma,csplit2,csplit0]
    ·linarith only[ut,bi,so,ii,nv,an,en,stepD,we,w2,pn,au,lf,xf,bad,cm,zp,ma,csplit0]
  ·linarith only[ut,nb,so,nv,an,en,cz,wh,we,pn,au,bad,gh,zp,ma]
  ·linarith only[ut,nb,so,nv,an,cz,wh,we,pn,au,lf,bad,gh,isrc,zp,ma]
  ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,xf,bad,gh,zp,ma]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (k) (71) with csplit11|csplit11
    ·rcases lt_or_ge (i) (1) with csplit4|csplit4
     ·linarith only[nb,so,nv,an,we,gh,ma,csplit11,csplit4]
     ·rcases lt_or_ge (w) (142) with csplit12|csplit12
      ·linarith only[un,ut,bi,an,cz,we,pn,au,lf,xf,bad,gh,isrc,zp,ma,csplit4,csplit12]
      ·linarith only[ut,nb,so,nv,we,pn,au,lf,xf,bad,cm,isrc,zp,ma,csplit4,csplit12]
    ·rcases lt_or_ge (w) (141) with csplit13|csplit13
     ·linarith only[un,ut,bi,ii,en,cz,hv,we,pn,au,lf,xf,bad,gh,zp,ma,csplit13]
     ·rcases fixed with fixed|fixed
      ·linarith only[ut,bi,ii,en,hv,pn,fixed,lf,xf,bad,cm,zp,ma,csplit11,csplit13]
      ·rcases lt_or_ge (u) (1) with csplit1|csplit1
       ·linarith only[bi,ii,en,hv,we,pn,fixed,lf,xf,bad,cm,zp,ma,csplit11,csplit13,csplit1]
       ·linarith only[ut,bi,so,ii,en,cz,we,pn,au,lf,xf,bad,gh,zp,ma,csplit11,csplit1]
   ·rcases lt_or_ge (w) (141) with csplit13|csplit13
    ·linarith only[un,ut,bi,ii,cz,hv,we,pn,au,lf,xf,bad,gh,isrc,zp,ma,csplit13]
    ·linarith only[hv,we,ma,csplit13]
  ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,bad,gh,zp,ma]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (k) (84) with csplit14|csplit14
    ·rcases lt_or_ge (i) (1) with csplit4|csplit4
     ·linarith only[nb,so,nv,an,we,gh,ma,csplit14,csplit4]
     ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit4]
    ·linarith only[un,ut,bi,ii,en,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit14]
   ·linarith only[ut,bi,so,ii,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma]
  ·rcases fixed with fixed|fixed
   ·rcases lit0 with lit0|lit0|lit0
    ·linarith only[fixed,lit0]
    ·rcases lit2 with lit2|lit2|lit2|lit2
     ·linarith only[fixed,lit2]
     ·rcases lt_or_ge (w) (171) with csplit15|csplit15
      ·linarith only[ut,bi,ii,an,en,cz,we,w2,au,lit0,xf,bad,gh,zp,ma,csplit15]
      ·rcases lt_or_ge (p) (374) with csplit16|csplit16
       ·linarith only[ut,bi,nv,hiv,eu,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit16]
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·linarith only[ut,bi,nv,we,w2,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit15,csplit4]
        ·linarith only[ut,bi,an,we,w2,au,lit2,xf,bad,cm,isrc,zp,ma,csplit16,csplit4]
     ·linarith only[ut,bi,nv,eu,we,w2,w5,fixed,lit0,lit2,xf,bad,cm,zp,ma]
     ·linarith only[ut,bi,nv,en,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (w) (171) with csplit15|csplit15
      ·linarith only[ut,bi,ii,an,eu,cz,we,w2,au,lit0,xf,bad,gh,zp,ma,csplit15]
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·rcases lt_or_ge (e) (1) with csplit3|csplit3
         ·linarith only[ut,bi,ii,we,w2,au,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit3]
         ·linarith only[ut,bi,hv,we,w5,fixed,lit0,xf,bad,cm,zp,ma,csplit4,csplit3,csplit15]
        ·rcases lt_or_ge (p) (374) with csplit16|csplit16
         ·linarith only[ut,bi,eu,hv,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit4,csplit16]
         ·linarith only[ut,bi,an,we,w2,au,lit2,xf,bad,cm,isrc,zp,ma,csplit4,csplit16]
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·rcases lt_or_ge (e) (1) with csplit3|csplit3
         ·linarith only[ii,hv,lit2,csplit3]
         ·linarith only[ut,bi,hv,we,w5,fixed,lit0,xf,bad,cm,zp,ma,csplit4,csplit3,csplit15]
        ·linarith only[eu,hv,lit2,csplit4]
       ·linarith only[ut,bi,nv,en,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
     ·rcases lt_or_ge (v) (1) with csplit8|csplit8
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·rcases lt_or_ge (e) (1) with csplit3|csplit3
         ·linarith only[ut,bi,ii,hv,we,fixed,lit0,lit2,xf,bad,cm,isrc,zp,ma,csplit3]
         ·linarith only[ut,bi,hv,we,w5,fixed,lit0,xf,bad,cm,zp,ma,csplit4,csplit3,csplit8]
        ·linarith only[ut,bi,hiv,eu,hv,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit4]
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·rcases lt_or_ge (e) (1) with csplit3|csplit3
         ·linarith only[ii,lit2,isrc,csplit3]
         ·linarith only[ut,bi,hv,we,w5,fixed,lit0,xf,bad,cm,zp,ma,csplit4,csplit3,csplit8]
        ·linarith only[hiv,eu,lit2,csplit4]
       ·linarith only[ut,bi,nv,en,hv,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
      ·linarith only[ut,bi,ii,eu,hv,we,w2,fixed,lit0,xf,bad,cm,zp,ma,csplit8]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[bi,nv,hiv,an,w2,w5,au,fixed,fixed67,xf,bad,cm,isrc,zp,ma]
    ·linarith only[bi,nv,en,we,w2,w5,au,floor,fixed67,xf,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[bi,nv,hiv,an,w2,w5,au,fixed,fixed67,lf,xf,bad,cm,isrc,zp,ma]
     ·linarith only[bi,nv,en,we,w2,w5,au,floor,fixed67,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,bi,nv,en,we,w2,w5,au,lit0,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,bi,hiv,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]
  ·linarith only[ut,bi,nv,hiv,we,w2,w5,au,floor,lf,xf,bad,cm,isrc,zp,ma]
set_option maxHeartbeats 85000000 in
theorem payG128d472 : TriEligible72 .d .psi 128 ⟨1000041000,878911930,-993213374,245315267,562448597,-807760584,-132413640,0,20880095,993273994,18057160,39396168,-350237652,10,34496707,11234357,2301017⟩ 26306549 0:=by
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
  have bad:0≤ -1-((1000041000)*(i-b)+(878911930)*b+(-993213374)*v+(245315267)*k+(562448597)*(r-u)+(-807760584)*e+(-132413640)*(w-u)+(20880095)*c+(18057160)*p+(39396168)*T+(10)*z+(34496707)*L+(11234357)*xT+(2301017)*yT+26306549*yW):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,so,ii,rn,hs,cz,gap,pn,bad,zp,ezr,erz,zeroC]
   ·linarith only[un,ut,bi,ii,nv,cz,gap,pn,bad,zp,ezr,erz,zeroC]
  ·rcases gap with gap|gap
   ·rcases fixed with fixed|fixed
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[ut,bi,nv,en,cz,hz,tight,pn,fixed,lf,xf,bad,zpay,zp,ez,zeroC]
     ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
      ·linarith only[fixed,zero67plus]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,bi,ii,lim,cz,gap,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,bi,ii,hiv,lim,cz,uv,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
       ·linarith only[un,ut,bi,ii,lim,cz,lf,xf,bad,zpay,zero67plus,zero67,zp,ez,ezr,zeroC]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,bi,en,lim,cz,lf,xf,bad,za,zero67,zp,ez,ezr,erz,zeroC]
        ·linarith only[ut,bi,hiv,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[un,ut,bi,ii,lim,cz,lf,xf,bad,zpay,zero67plus,zero67,zp,ez,ezr,zeroC]
       ·linarith only[un,ut,bi,ii,en,lim,cz,lf,xf,bad,zero67plus,zero67,zp,ez,ezr,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,bi,ii,lim,cz,gap,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,bi,en,lim,cz,lf,xf,bad,za,zero67,zp,ez,ezr,erz,zeroC]
        ·linarith only[ut,bi,hiv,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,hiv,en,lim,cz,fixed,lf,xf,bad,zero67plus,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,rn,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,bi,ii,lim,cz,gap,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,bi,hiv,en,cz,hz,fixed,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,bi,en,lim,cz,lf,xf,bad,za,zero67,zp,ez,ezr,erz,zeroC]
        ·linarith only[ut,bi,hiv,en,cz,hz,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,xf,bad,zero67plus,zero67,zp,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
      ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,xf,bad,zero67plus,zp,ez,ezr,erz,zeroC]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[bi,nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
     ·linarith only[bi,nv,rn,cz,hz,tight,ur,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases zpay with zpay|zpay|zpay
      ·linarith only[fixed,zpay]
      ·linarith only[ut,bi,nv,en,cz,tight,gap,pn,fixed,lf,xf,bad,zpay,zp,ez,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,bi,ii,eu,lim,cz,lf,xf,bad,zpay,zero67,zp,ez,ezr,zeroC]
       ·linarith only[ut,bi,ii,lim,cz,hv,gap,fixed,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[un,ut,bi,ii,nv,lim,cz,gap,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[ut,bi,an,cz,hv,tight,gap,au,lf,xf,bad,zero67,zp,ez,erz,zeroC]
       ·linarith only[un,ut,bi,ii,nv,lim,cz,gap,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
       ·linarith only[un,ut,bi,ii,nv,lim,cz,gap,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[bi,ii,nv,rn,cz,tight,gap,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
      ·linarith only[bi,ii,nv,rn,cz,tight,gap,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
    ·rcases fixed with fixed|fixed
     ·rcases large with large|large
      ·linarith only[nv,en,hv,tight,gap,large,ez,zeroC]
      ·rcases zpay with zpay|zpay|zpay
       ·linarith only[fixed,zpay]
       ·linarith only[nv,en,hv,tight,gap,zpay,ez,zeroC]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,bi,ii,nv,rn,cz,hv,lf,xf,bad,large,zpay,za,zp,ezr,zeroC]
        ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
         ·linarith only[fixed,zero67]
         ·linarith only[un,bi,ii,nv,rn,cz,hv,lf,xf,bad,large,zpay,zero67,zp,ezr,zeroC]
         ·linarith only[un,ut,bi,ii,en,cz,hv,gap,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
         ·linarith only[un,ut,bi,ii,nv,cz,hv,gap,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
         ·linarith only[ut,bi,ii,en,cz,gap,fixed,lf,xf,bad,za,zero67,zp,ezr,erz,zeroC]
         ·linarith only[un,ut,bi,ii,nv,cz,hv,gap,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
         ·linarith only[un,ut,bi,ii,nv,cz,hv,gap,lf,xf,bad,zero67,zp,ezr,erz,zeroC]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[bi,ii,nv,rn,cz,tight,gap,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
      ·linarith only[bi,ii,nv,rn,cz,tight,gap,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases large with large|large
    ·linarith only[ut,bi,nv,en,cz,tight,floor,fixed,lf,xf,bad,large,zp,ez,erz,zeroC]
    ·rcases zpay with zpay|zpay|zpay
     ·linarith only[fixed,zpay]
     ·linarith only[ut,bi,nv,en,cz,tight,pn,fixed,lf,xf,bad,zpay,zp,ez,erz,zeroC]
     ·linarith only[ut,bi,nv,rn,en,cz,tight,lf,xf,bad,zpay,zp,ez,ezr,erz,zeroC]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[bi,nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
    ·linarith only[bi,nv,rn,cz,hz,tight,ur,floor,fixed67,lf,xf,bad,zp,ezr,erz,zeroC]
  ·linarith only[bi,nv,rn,en,cz,tight,floor,lf,xf,bad,rb,zp,ez,ezr,erz,zeroC]
  ·linarith only[ut,bi,so,ii,cz,pn,uk,uv,lf,xf,bad,zp,ez,kwz,zeroC]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (((r-e)/2)) (32) with csplit0|csplit0
    ·linarith only[nv,stepR,ez,kwz,zeroC,csplit0]
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (e) (1) with csplit1|csplit1
      ·linarith only[ut,so,ii,cz,hv,pn,fixed,lf,xf,bad,zp,kz,kwz,zeroC,csplit1]
      ·rcases lt_or_ge (w) (1) with csplit2|csplit2
       ·rcases lt_or_ge (((k-r+w)/32)) (-2) with csplit3|csplit3
        ·linarith only[ut,bi,so,ii,cz,stepD,pn,uk,fixed,lf,xf,bad,zp,ez,kwz,zeroC,csplit3]
        ·linarith only[ut,bi,ii,cz,stepR,stepD,hv,pn,fixed,lf,xf,bad,zp,zeroC,csplit0,csplit1,csplit2,csplit3]
       ·linarith only[ut,nb,so,ii,nv,cz,pn,fixed,lf,xf,bad,zp,ez,zeroC,csplit2]
     ·rcases fZ with fZ|fZ
      ·rcases source with source|source
       ·rcases lt_or_ge (e) (1) with csplit1|csplit1
        ·linarith only[ut,so,cz,source,pn,au,fixed,lf,xf,bad,fZ,zp,kz,kwz,zeroC,csplit1]
        ·rcases lt_or_ge (((k-r+w)/32)) (-2) with csplit3|csplit3
         ·linarith only[so,ii,nv,cz,stepD,pn,au,uk,fixed,lf,xf,bad,fZ,zp,ez,kwz,zeroC,csplit3]
         ·rcases za with za|za|za
          ·linarith only[fZ,za]
          ·rcases lt_or_ge (w) (1) with csplit2|csplit2
           ·linarith only[ut,bi,ii,cz,stepR,stepD,hv,fixed,lf,xf,bad,fZ,za,zp,zeroC,csplit1,csplit0,csplit3,csplit2]
           ·linarith only[ut,nb,so,nv,cz,source,fixed,lf,xf,bad,fZ,za,zp,ez,zeroC,csplit2]
          ·linarith only[un,nb,so,nv,cz,stepR,source,uk,fixed,lf,xf,bad,fZ,za,zp,ez,zeroC,csplit0]
       ·linarith only[ut,bi,cz,hv,source,pn,au,fixed,lf,xf,bad,fZ,zp,kz,kwz,zeroC]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[fixed67,fZ]
       ·rcases lt_or_ge (u) (1) with csplit4|csplit4
        ·rcases lt_or_ge ((T/4)) (1) with csplit5|csplit5
         ·linarith only[tu,fZ,csplit4,csplit5]
         ·rcases lt_or_ge (w) (0) with csplit6|csplit6
          ·linarith only[bi,ii,cz,stepR,hv,pn,au,fixed67,lf,xf,bad,zp,ez,kwz,zeroC,csplit4,csplit6,csplit0]
          ·rcases lt_or_ge (w) (1) with csplit2|csplit2
           ·rcases lt_or_ge (e) (1) with csplit1|csplit1
            ·linarith only[nb,so,cz,pn,uk,tu,lf,xf,bad,zp,kz,zeroC,csplit4,csplit5,csplit6,csplit1]
            ·rcases lt_or_ge (((k-r+w)/32)) (-2) with csplit3|csplit3
             ·linarith only[nb,so,ii,nv,cz,stepD,pn,uk,lf,xf,bad,fZ,zp,ez,zeroC,csplit6,csplit3]
             ·linarith only[bi,ii,cz,stepR,stepD,hv,pn,tu,lf,xf,bad,zp,zeroC,csplit4,csplit5,csplit0,csplit2,csplit1,csplit3]
           ·linarith only[nb,so,ii,nv,cz,pn,tu,lf,xf,bad,zp,ez,zeroC,csplit4,csplit5,csplit2]
        ·rcases lt_or_ge (w) (0) with csplit6|csplit6
         ·linarith only[bi,ii,cz,stepR,hv,pn,au,uk,fixed67,lf,xf,bad,zp,ez,kwz,zeroC,csplit6,csplit0]
         ·rcases lt_or_ge ((T/4)) (3) with csplit7|csplit7
          ·linarith only[bi,ii,cz,hv,au,uk,tu,fixed67,lf,xf,bad,zp,ez,zeroC,csplit4,csplit7,csplit6]
          ·linarith only[bi,ii,cz,hv,pn,uk,tu,lf,xf,bad,zp,ez,zeroC,csplit4,csplit7,csplit6]
   ·rcases fZ with fZ|fZ
    ·rcases vc with vc|vc
     ·rcases lt_or_ge (w) (-1) with csplit10|csplit10
      ·rcases neg with neg|neg
       ·linarith only[neg,csplit10]
       ·rcases lt_or_ge (((r-e)/2)) (32) with csplit0|csplit0
        ·linarith only[ii,nv,stepR,neg,ez,zeroC,csplit0]
        ·linarith only[ut,bi,ii,cz,stepR,neg,vc,pn,lf,xf,bad,fZ,zp,ez,zeroC,csplit10,csplit0]
      ·rcases lt_or_ge (k) (2) with csplit11|csplit11
       ·linarith only[hv,csplit10,csplit11]
       ·linarith only[ut,bi,ii,cz,vc,pn,lf,xf,bad,fZ,zp,ez,zeroC,csplit10,csplit11]
     ·rcases vc2 with vc2|vc2|vc2
      ·linarith only[ut,bi,ii,cz,hv,vc,vc2,pn,lf,xf,bad,fZ,zp,kwz,zeroC]
      ·linarith only[ut,so,ii,cz,hv,vc,vc2,pn,au,lf,xf,bad,zp,ez,zeroC]
      ·linarith only[ut,bi,ii,cz,hv,vc,vc2,pn,au,lf,xf,bad,zp,ez,kz,zeroC]
    ·rcases fixed with fixed|fixed
     ·linarith only[fixed,fZ]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[fixed67,fZ]
      ·linarith only[bi,ii,cz,hv,pn,au,fixed67,lf,xf,bad,zp,ez,kz,kwz,zeroC]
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
  have bad:0≤ -1-((1000041000)*(i-b)+(878911930)*b+(-993213374)*v+(245315267)*k+(562448597)*(r-u)+(-807760584)*e+(-132413640)*(w-u)+(20880095)*c+(993273994)*e+(18057160)*p+(39396168)*T+(-350237652)*g+(10)*z+(34496707)*L+(11234357)*xT+(2301017)*yT+26306549*yW):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fyU with fyU|fyU
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uk,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,en,cz,we,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,bi,ii,hiv,cz,we,isrc,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·rcases fy with fy|fy|fy|fy|fy
    ·linarith only[un,ut,bi,so,ii,hiv,cz,isrc,au,uk,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,bi,so,hiv,cz,we,isrc,au,uv,floor,lf,xf,bad,gh,ff,zp,fy,fyU]
  ·rcases fy with fy|fy|fy|fy|fy
   ·rcases fyU with fyU|fyU
    ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,xf,bad,gh,ff,zp,fy,fyU]
    ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,xf,bad,gh,ff,zp,fy,fyU]
   ·rcases fx with fx|fx|fx
    ·rcases fyU with fyU|fyU
     ·rcases f0x with f0x|f0x|f0x|f0x
      ·linarith only[ut,nb,so,ii,nv,an,en,pn,au,lf,xf,bad,cm,ff,fx,zp,f0x,fy,fyU]
      ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,xf,bad,gh,ff,zp,f0x,fy,fyU]
      ·linarith only[fx,f0x]
      ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,bad,gh,ff,fx,zp,f0x,fy,fyU]
     ·rcases f0x with f0x|f0x|f0x|f0x
      ·linarith only[ut,nb,so,ii,nv,an,en,pn,au,lf,xf,bad,cm,ff,fx,zp,f0x,fy,fyU]
      ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,xf,bad,gh,ff,zp,f0x,fy,fyU]
      ·linarith only[fx,f0x]
      ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,bad,gh,ff,fx,zp,f0x,fy,fyU]
    ·linarith only[fx,fy]
    ·linarith only[fx,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[fx,fy]
    ·rcases fyU with fyU|fyU
     ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,xf,bad,gh,ff,fx,zp,fy,fyU]
     ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,xf,bad,gh,ff,fx,zp,fy,fyU]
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
  have hpos:(0:ℤ)<128:=by omega
  have step:=h.step gh
  have bucket:=h.bucket gh
  obtain ⟨M,nm,ml,mx,mg,my,mz⟩:=triNear72 hpos step cost wu wv
  simp only[TSpec62,psiSpec,auxSpec,jetSpec72,skipSpec] at my mz
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000041000)*(i-b)+(878911930)*b+(-993213374)*v+(245315267)*k+(562448597)*(r-u)+(-807760584)*e+(-132413640)*(w-u)+(20880095)*c+(993273994)*e+(18057160)*p+(39396168)*T+(-350237652)*g+(10)*z+(34496707)*L+(11234357)*xT+(2301017)*yT+26306549*yW):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,bad,nw,nl,zp,nm,ml,mx,my,mz]
   ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,bad,gh,nw,zp,nm,mx,mz]
   ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,bad,gh,nw,zp,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,ii,rn,an,en,cz,pn,au,bad,rb,gh,nw,zp,nm,ml,mx,mz]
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
     ·linarith only[ut,nb,so,rn,en,lim,pn,au,uv,floor,bad,cm,nw,zp,mx,mg,my,mz]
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
  have bad:0≤ -1-((1000041000)*(i-b)+(878911930)*b+(-993213374)*v+(245315267)*k+(562448597)*(r-u)+(-807760584)*e+(-132413640)*(w-u)+(20880095)*c+(993273994)*e+(18057160)*p+(39396168)*T+(-350237652)*g+(10)*z+(34496707)*L+(11234357)*xT+(2301017)*yT+26306549*yW):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases lt_or_ge (((k-r+w)/32)) (22) with csplit0|csplit0
   ·rcases lt_or_ge ((c/256)) (1) with csplit8|csplit8
    ·linarith only[cm,cdiv,ma,csplit8]
    ·rcases fixed67 with fixed67|fixed67
     ·rcases trp with trp|trp|trp|trp|trp
      ·rcases dbl with dbl|dbl|dbl|dbl|dbl
       ·linarith only[dbl,ma]
       ·linarith only[dbl,trp]
       ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,xf,bad,cm,dbl,zp,ma]
       ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,xf,bad,cm,dbl,zp,ma]
       ·rcases lt_or_ge ((g/128)) (3) with csplit7|csplit7
        ·rcases lit0 with lit0|lit0|lit0
         ·linarith only[fixed67,lit0]
         ·rcases fixed with fixed|fixed
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases lt_or_ge (w) (342) with csplit9|csplit9
            ·rcases lt_or_ge (p) (195) with csplit10|csplit10
             ·rcases lt_or_ge (i) (1) with csplit4|csplit4
              ·linarith only[an,lit0,dbl,csplit9,csplit10,csplit4]
              ·linarith only[un,ut,bi,an,we,au,lit0,lf,xf,bad,cdiv,isrc,dbl,zp,ma,csplit8,csplit9,csplit4]
             ·rcases hv with hv|hv
              ·rcases lt_or_ge (((r-e)/2)) (86) with csplit11|csplit11
               ·linarith only[un,ut,bi,ii,an,stepR,we,au,lf,xf,bad,cdiv,dbl,zp,ma,csplit8,csplit9,csplit10,csplit11]
               ·linarith only[ut,bi,ii,an,stepR,hv,we,au,lf,xf,bad,cdiv,isrc,dbl,zp,ma,csplit8,csplit9,csplit10,csplit11]
              ·linarith only[ut,bi,ii,hv,we,w2,fixed,lit0,lf,xf,bad,cdiv,isrc,dbl,zp,ma,csplit8,csplit9]
            ·rcases lt_or_ge (v) (1) with csplit6|csplit6
             ·rcases lt_or_ge (i) (1) with csplit4|csplit4
              ·rcases lt_or_ge (e) (1) with csplit5|csplit5
               ·linarith only[ut,bi,ii,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit7,csplit8,csplit9,csplit6,csplit5]
               ·rcases lt_or_ge (k) (182) with csplit12|csplit12
                ·linarith only[w5,gdiv,dbl,csplit7,csplit9,csplit4,csplit5,csplit12]
                ·linarith only[ut,bi,ii,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,zp,ma,csplit7,csplit8,csplit9,csplit6,csplit5,csplit12]
              ·rcases lt_or_ge (p) (159) with csplit13|csplit13
               ·linarith only[ut,bi,nv,hiv,eu,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit7,csplit8,csplit13]
               ·linarith only[ut,bi,eu,we,fixed,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit7,csplit8,csplit9,csplit6,csplit4,csplit13]
             ·linarith only[ut,bi,ii,we,w2,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit7,csplit8,csplit6]
           ·rcases lt_or_ge (e) (1) with csplit5|csplit5
            ·linarith only[ii,lit2,isrc,csplit5]
            ·rcases lt_or_ge (i) (1) with csplit4|csplit4
             ·rcases hv with hv|hv
              ·rcases lt_or_ge (w) (342) with csplit9|csplit9
               ·linarith only[un,ut,bi,ii,hv,we,au,lit0,lf,xf,bad,cdiv,dbl,zp,ma,csplit5,csplit8,csplit9]
               ·rcases lt_or_ge (k) (182) with csplit12|csplit12
                ·linarith only[w5,gdiv,dbl,csplit7,csplit5,csplit4,csplit9,csplit12]
                ·linarith only[ut,bi,ii,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,zp,ma,csplit7,csplit5,csplit8,csplit9,csplit12]
              ·rcases lt_or_ge (v) (1) with csplit6|csplit6
               ·rcases lt_or_ge (k) (182) with csplit12|csplit12
                ·linarith only[hv,we,w5,gdiv,dbl,csplit7,csplit5,csplit4,csplit12]
                ·linarith only[ut,bi,ii,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,zp,ma,csplit7,csplit5,csplit8,csplit6,csplit12]
               ·linarith only[ut,bi,hv,we,w2,au,lit0,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit7,csplit5,csplit8,csplit6]
             ·linarith only[hiv,eu,lit2,csplit4]
           ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit7]
          ·rcases lt_or_ge (i) (1) with csplit4|csplit4
           ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,dbl,zp,ma,csplit4,csplit7]
           ·linarith only[ut,bi,nv,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit4,csplit7]
         ·rcases hv with hv|hv
          ·rcases lt_or_ge (w) (342) with csplit9|csplit9
           ·linarith only[un,ut,bi,ii,eu,hv,we,au,lit0,lf,xf,bad,cdiv,dbl,zp,ma,csplit8,csplit9]
           ·rcases lit10 with lit10|lit10|lit10|lit10
            ·linarith only[fixed67,lit10]
            ·rcases fixed with fixed|fixed
             ·rcases lit2 with lit2|lit2|lit2|lit2
              ·linarith only[fixed,lit2]
              ·rcases lt_or_ge (i) (1) with csplit4|csplit4
               ·rcases lt_or_ge (e) (1) with csplit5|csplit5
                ·linarith only[we,lit10,lit2,gdiv,csplit7,csplit5,csplit9]
                ·linarith only[we,w5,lit10,gdiv,csplit7,csplit4,csplit5,csplit9]
               ·rcases lt_or_ge (p) (159) with csplit13|csplit13
                ·linarith only[hiv,eu,hv,we,lit0,lit10,lit2,gdiv,dbl,csplit7,csplit13]
                ·linarith only[ut,bi,eu,hv,we,fixed,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit7,csplit4,csplit8,csplit9,csplit13]
              ·rcases lt_or_ge (i) (1) with csplit4|csplit4
               ·rcases lt_or_ge (e) (1) with csplit5|csplit5
                ·linarith only[ii,hv,lit2,csplit5]
                ·linarith only[we,w5,lit10,gdiv,csplit7,csplit4,csplit5,csplit9]
               ·linarith only[eu,hv,lit2,csplit4]
              ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit7]
             ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit7]
            ·rcases lt_or_ge (e) (1) with csplit5|csplit5
             ·rcases fixed with fixed|fixed
              ·rcases lit2 with lit2|lit2|lit2|lit2
               ·linarith only[fixed,lit2]
               ·linarith only[ut,bi,ii,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit5,csplit7,csplit8,csplit9]
               ·linarith only[ii,hv,lit2,csplit5]
               ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit7]
              ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit7]
             ·rcases fixed with fixed|fixed
              ·rcases lit2 with lit2|lit2|lit2|lit2
               ·linarith only[fixed,lit2]
               ·rcases lt_or_ge (i) (1) with csplit4|csplit4
                ·linarith only[ut,bi,hv,we,w5,fixed,lit10,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit5,csplit7,csplit8,csplit9,csplit4]
                ·linarith only[ut,bi,eu,hv,we,fixed,lit10,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit7,csplit8,csplit9,csplit4]
               ·rcases lt_or_ge (i) (1) with csplit4|csplit4
                ·linarith only[ut,bi,hv,we,w5,fixed,lit10,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit5,csplit7,csplit8,csplit9,csplit4]
                ·linarith only[eu,hv,lit2,csplit4]
               ·linarith only[ut,bi,nv,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit5,csplit7,csplit8]
              ·linarith only[ut,bi,nv,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit5,csplit7,csplit8]
            ·rcases lt_or_ge (((k-r+w)/32)) (12) with csplit14|csplit14
             ·rcases fixed with fixed|fixed
              ·rcases lt_or_ge (k) (182) with csplit12|csplit12
               ·rcases lit2 with lit2|lit2|lit2|lit2
                ·linarith only[fixed,lit2]
                ·rcases lt_or_ge (i) (1) with csplit4|csplit4
                 ·rcases lt_or_ge (e) (1) with csplit5|csplit5
                  ·linarith only[ut,bi,ii,hv,we,fixed,lit10,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit8,csplit7,csplit5,csplit9]
                  ·linarith only[nv,w2,w5,gdiv,dbl,csplit7,csplit4,csplit5,csplit12]
                 ·linarith only[ut,bi,eu,hv,we,fixed,lit10,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit8,csplit7,csplit4,csplit9]
                ·rcases lt_or_ge (i) (1) with csplit4|csplit4
                 ·linarith only[nv,w2,w5,lit2,gdiv,dbl,csplit7,csplit4,csplit12]
                 ·linarith only[eu,hv,lit2,csplit4]
                ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit8,csplit7]
               ·linarith only[ut,bi,ii,eu,stepD,hv,we,au,fixed,lit10,lf,xf,bad,gdiv,cdiv,zp,ma,csplit14,csplit8,csplit7,csplit12]
              ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit8,csplit7]
             ·linarith only[ut,bi,hiv,stepD,hv,we,w2,w5,au,lit10,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit14,csplit7]
          ·rcases lt_or_ge (v) (1) with csplit6|csplit6
           ·rcases fixed with fixed|fixed
            ·rcases lit2 with lit2|lit2|lit2|lit2
             ·linarith only[fixed,lit2]
             ·rcases lt_or_ge (i) (1) with csplit4|csplit4
              ·rcases lt_or_ge (e) (1) with csplit5|csplit5
               ·linarith only[ut,bi,ii,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit6,csplit7,csplit5,csplit8]
               ·rcases lt_or_ge (k) (182) with csplit12|csplit12
                ·linarith only[hv,we,w5,gdiv,dbl,csplit7,csplit4,csplit5,csplit12]
                ·rcases lt_or_ge (((k-r+w)/32)) (12) with csplit14|csplit14
                 ·linarith only[ut,bi,ii,eu,stepD,hv,we,fixed,lit0,lf,xf,bad,gdiv,cdiv,zp,ma,csplit6,csplit7,csplit8,csplit12,csplit14]
                 ·linarith only[ut,bi,stepD,hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,zp,ma,csplit7,csplit4,csplit5,csplit8,csplit14]
              ·rcases lt_or_ge (p) (159) with csplit13|csplit13
               ·linarith only[hiv,eu,hv,we,lit0,lit2,gdiv,dbl,csplit6,csplit7,csplit13]
               ·linarith only[ut,bi,eu,hv,we,fixed,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit6,csplit7,csplit4,csplit8,csplit13]
             ·rcases lt_or_ge (i) (1) with csplit4|csplit4
              ·rcases lt_or_ge (e) (1) with csplit5|csplit5
               ·linarith only[ii,lit2,csplit6,csplit5]
               ·rcases lt_or_ge (k) (182) with csplit12|csplit12
                ·linarith only[hv,we,w5,gdiv,dbl,csplit7,csplit4,csplit5,csplit12]
                ·rcases lt_or_ge (((k-r+w)/32)) (12) with csplit14|csplit14
                 ·linarith only[ut,bi,ii,eu,stepD,hv,we,fixed,lit0,lf,xf,bad,gdiv,cdiv,zp,ma,csplit6,csplit7,csplit8,csplit12,csplit14]
                 ·linarith only[ut,bi,stepD,hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,zp,ma,csplit7,csplit4,csplit5,csplit8,csplit14]
              ·linarith only[eu,lit2,csplit6,csplit4]
             ·linarith only[ut,bi,nv,en,hv,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit7]
            ·linarith only[ut,bi,nv,en,hv,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit7]
           ·linarith only[ut,bi,ii,eu,hv,we,w2,au,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit6,csplit7,csplit8]
        ·linarith only[gdiv,trp,csplit7]
      ·linarith only[ut,nb,so,ii,nv,an,en,stepD,we,pn,au,lf,xf,bad,cm,trp,zp,ma,csplit0]
      ·rcases dbl with dbl|dbl|dbl|dbl|dbl
       ·linarith only[dbl,ma]
       ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,xf,bad,cm,dbl,trp,zp,ma]
       ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,xf,bad,cm,dbl,zp,ma]
       ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,xf,bad,cm,dbl,zp,ma]
       ·rcases lt_or_ge ((g/128)) (3) with csplit7|csplit7
        ·rcases lit0 with lit0|lit0|lit0
         ·linarith only[fixed67,lit0]
         ·rcases fixed with fixed|fixed
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases lt_or_ge (w) (342) with csplit9|csplit9
            ·rcases lt_or_ge (p) (195) with csplit10|csplit10
             ·rcases lt_or_ge (i) (1) with csplit4|csplit4
              ·linarith only[an,lit0,dbl,csplit9,csplit10,csplit4]
              ·linarith only[un,ut,bi,an,we,au,lit0,lf,xf,bad,cdiv,isrc,dbl,zp,ma,csplit8,csplit9,csplit4]
             ·rcases hv with hv|hv
              ·rcases lt_or_ge (((r-e)/2)) (86) with csplit11|csplit11
               ·linarith only[un,ut,bi,ii,an,stepR,we,au,lf,xf,bad,cdiv,dbl,zp,ma,csplit8,csplit9,csplit10,csplit11]
               ·linarith only[ut,bi,ii,an,stepR,hv,we,au,lf,xf,bad,cdiv,isrc,dbl,zp,ma,csplit8,csplit9,csplit10,csplit11]
              ·linarith only[ut,bi,ii,hv,we,w2,fixed,lit0,lf,xf,bad,cdiv,isrc,dbl,zp,ma,csplit8,csplit9]
            ·rcases lt_or_ge (v) (1) with csplit6|csplit6
             ·rcases lt_or_ge (i) (1) with csplit4|csplit4
              ·rcases lt_or_ge (e) (1) with csplit5|csplit5
               ·linarith only[ut,bi,ii,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit7,csplit8,csplit9,csplit6,csplit5]
               ·rcases lt_or_ge (k) (182) with csplit12|csplit12
                ·linarith only[w5,gdiv,dbl,csplit7,csplit9,csplit4,csplit5,csplit12]
                ·linarith only[ut,bi,ii,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,zp,ma,csplit7,csplit8,csplit9,csplit6,csplit5,csplit12]
              ·rcases lt_or_ge (p) (159) with csplit13|csplit13
               ·linarith only[ut,bi,nv,hiv,eu,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit7,csplit8,csplit13]
               ·linarith only[ut,bi,eu,we,fixed,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit7,csplit8,csplit9,csplit6,csplit4,csplit13]
             ·linarith only[ut,bi,ii,we,w2,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit7,csplit8,csplit6]
           ·rcases lt_or_ge (e) (1) with csplit5|csplit5
            ·linarith only[ii,lit2,isrc,csplit5]
            ·rcases lt_or_ge (i) (1) with csplit4|csplit4
             ·rcases hv with hv|hv
              ·rcases lt_or_ge (w) (342) with csplit9|csplit9
               ·linarith only[un,ut,bi,ii,hv,we,au,lit0,lf,xf,bad,cdiv,dbl,zp,ma,csplit5,csplit8,csplit9]
               ·rcases lt_or_ge (k) (182) with csplit12|csplit12
                ·linarith only[w5,gdiv,dbl,csplit7,csplit5,csplit4,csplit9,csplit12]
                ·linarith only[ut,bi,ii,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,zp,ma,csplit7,csplit5,csplit8,csplit9,csplit12]
              ·rcases lt_or_ge (v) (1) with csplit6|csplit6
               ·rcases lt_or_ge (k) (182) with csplit12|csplit12
                ·linarith only[hv,we,w5,gdiv,dbl,csplit7,csplit5,csplit4,csplit12]
                ·linarith only[ut,bi,ii,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,zp,ma,csplit7,csplit5,csplit8,csplit6,csplit12]
               ·linarith only[ut,bi,hv,we,w2,au,lit0,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit7,csplit5,csplit8,csplit6]
             ·linarith only[hiv,eu,lit2,csplit4]
           ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit7]
          ·rcases lt_or_ge (i) (1) with csplit4|csplit4
           ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,dbl,zp,ma,csplit4,csplit7]
           ·linarith only[ut,bi,nv,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit4,csplit7]
         ·rcases hv with hv|hv
          ·rcases lt_or_ge (w) (342) with csplit9|csplit9
           ·linarith only[un,ut,bi,ii,eu,hv,we,au,lit0,lf,xf,bad,cdiv,dbl,zp,ma,csplit8,csplit9]
           ·rcases lit10 with lit10|lit10|lit10|lit10
            ·linarith only[fixed67,lit10]
            ·rcases fixed with fixed|fixed
             ·rcases lit2 with lit2|lit2|lit2|lit2
              ·linarith only[fixed,lit2]
              ·rcases lt_or_ge (i) (1) with csplit4|csplit4
               ·rcases lt_or_ge (e) (1) with csplit5|csplit5
                ·linarith only[we,lit10,lit2,gdiv,csplit7,csplit5,csplit9]
                ·linarith only[we,w5,lit10,gdiv,csplit7,csplit4,csplit5,csplit9]
               ·rcases lt_or_ge (p) (159) with csplit13|csplit13
                ·linarith only[hiv,eu,hv,we,lit0,lit10,lit2,gdiv,dbl,csplit7,csplit13]
                ·linarith only[ut,bi,eu,hv,we,fixed,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit7,csplit4,csplit8,csplit9,csplit13]
              ·rcases lt_or_ge (i) (1) with csplit4|csplit4
               ·rcases lt_or_ge (e) (1) with csplit5|csplit5
                ·linarith only[ii,hv,lit2,csplit5]
                ·linarith only[we,w5,lit10,gdiv,csplit7,csplit4,csplit5,csplit9]
               ·linarith only[eu,hv,lit2,csplit4]
              ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit7]
             ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit7]
            ·rcases lt_or_ge (e) (1) with csplit5|csplit5
             ·rcases fixed with fixed|fixed
              ·rcases lit2 with lit2|lit2|lit2|lit2
               ·linarith only[fixed,lit2]
               ·linarith only[ut,bi,ii,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit5,csplit7,csplit8,csplit9]
               ·linarith only[ii,hv,lit2,csplit5]
               ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit7]
              ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit7]
             ·rcases fixed with fixed|fixed
              ·rcases lit2 with lit2|lit2|lit2|lit2
               ·linarith only[fixed,lit2]
               ·rcases lt_or_ge (i) (1) with csplit4|csplit4
                ·linarith only[ut,bi,hv,we,w5,fixed,lit10,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit5,csplit7,csplit8,csplit9,csplit4]
                ·linarith only[ut,bi,eu,hv,we,fixed,lit10,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit7,csplit8,csplit9,csplit4]
               ·rcases lt_or_ge (i) (1) with csplit4|csplit4
                ·linarith only[ut,bi,hv,we,w5,fixed,lit10,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit5,csplit7,csplit8,csplit9,csplit4]
                ·linarith only[eu,hv,lit2,csplit4]
               ·linarith only[ut,bi,nv,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit5,csplit7,csplit8]
              ·linarith only[ut,bi,nv,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit5,csplit7,csplit8]
            ·rcases lt_or_ge (((k-r+w)/32)) (12) with csplit14|csplit14
             ·rcases fixed with fixed|fixed
              ·rcases lt_or_ge (k) (182) with csplit12|csplit12
               ·rcases lit2 with lit2|lit2|lit2|lit2
                ·linarith only[fixed,lit2]
                ·rcases lt_or_ge (i) (1) with csplit4|csplit4
                 ·rcases lt_or_ge (e) (1) with csplit5|csplit5
                  ·linarith only[ut,bi,ii,hv,we,fixed,lit10,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit8,csplit7,csplit5,csplit9]
                  ·linarith only[nv,w2,w5,gdiv,dbl,csplit7,csplit4,csplit5,csplit12]
                 ·linarith only[ut,bi,eu,hv,we,fixed,lit10,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit8,csplit7,csplit4,csplit9]
                ·rcases lt_or_ge (i) (1) with csplit4|csplit4
                 ·linarith only[nv,w2,w5,lit2,gdiv,dbl,csplit7,csplit4,csplit12]
                 ·linarith only[eu,hv,lit2,csplit4]
                ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit8,csplit7]
               ·linarith only[ut,bi,ii,eu,stepD,hv,we,au,fixed,lit10,lf,xf,bad,gdiv,cdiv,zp,ma,csplit14,csplit8,csplit7,csplit12]
              ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit8,csplit7]
             ·linarith only[ut,bi,hiv,stepD,hv,we,w2,w5,au,lit10,lf,xf,bad,gdiv,cm,isrc,zp,ma,csplit14,csplit7]
          ·rcases lt_or_ge (v) (1) with csplit6|csplit6
           ·rcases fixed with fixed|fixed
            ·rcases lit2 with lit2|lit2|lit2|lit2
             ·linarith only[fixed,lit2]
             ·rcases lt_or_ge (i) (1) with csplit4|csplit4
              ·rcases lt_or_ge (e) (1) with csplit5|csplit5
               ·linarith only[ut,bi,ii,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit6,csplit7,csplit5,csplit8]
               ·rcases lt_or_ge (k) (182) with csplit12|csplit12
                ·linarith only[hv,we,w5,gdiv,dbl,csplit7,csplit4,csplit5,csplit12]
                ·rcases lt_or_ge (((k-r+w)/32)) (12) with csplit14|csplit14
                 ·linarith only[ut,bi,ii,eu,stepD,hv,we,fixed,lit0,lf,xf,bad,gdiv,cdiv,zp,ma,csplit6,csplit7,csplit8,csplit12,csplit14]
                 ·linarith only[ut,bi,stepD,hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,zp,ma,csplit7,csplit4,csplit5,csplit8,csplit14]
              ·rcases lt_or_ge (p) (159) with csplit13|csplit13
               ·linarith only[hiv,eu,hv,we,lit0,lit2,gdiv,dbl,csplit6,csplit7,csplit13]
               ·linarith only[ut,bi,eu,hv,we,fixed,lit2,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit6,csplit7,csplit4,csplit8,csplit13]
             ·rcases lt_or_ge (i) (1) with csplit4|csplit4
              ·rcases lt_or_ge (e) (1) with csplit5|csplit5
               ·linarith only[ii,lit2,csplit6,csplit5]
               ·rcases lt_or_ge (k) (182) with csplit12|csplit12
                ·linarith only[hv,we,w5,gdiv,dbl,csplit7,csplit4,csplit5,csplit12]
                ·rcases lt_or_ge (((k-r+w)/32)) (12) with csplit14|csplit14
                 ·linarith only[ut,bi,ii,eu,stepD,hv,we,fixed,lit0,lf,xf,bad,gdiv,cdiv,zp,ma,csplit6,csplit7,csplit8,csplit12,csplit14]
                 ·linarith only[ut,bi,stepD,hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,zp,ma,csplit7,csplit4,csplit5,csplit8,csplit14]
              ·linarith only[eu,lit2,csplit6,csplit4]
             ·linarith only[ut,bi,nv,en,hv,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit7]
            ·linarith only[ut,bi,nv,en,hv,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,zp,ma,csplit7]
           ·linarith only[ut,bi,ii,eu,hv,we,w2,au,lit0,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit6,csplit7,csplit8]
        ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit7]
      ·linarith only[ut,bi,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
      ·rcases lt_or_ge ((g/128)) (4) with csplit3|csplit3
       ·rcases lit0 with lit0|lit0|lit0
        ·linarith only[fixed67,lit0]
        ·rcases fixed with fixed|fixed
         ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
         ·rcases lt_or_ge (i) (1) with csplit4|csplit4
          ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit4,csplit3]
          ·linarith only[ut,bi,nv,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit4,csplit3]
        ·rcases hv with hv|hv
         ·rcases lit10 with lit10|lit10|lit10|lit10
          ·rcases fixed with fixed|fixed
           ·linarith only[fixed,lit10]
           ·rcases lt_or_ge (u) (1) with csplit2|csplit2
            ·linarith only[bi,nv,en,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2,csplit3]
            ·linarith only[bi,en,hv,we,w5,au,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2,csplit3]
          ·linarith only[ut,bi,nv,hiv,w2,w5,au,lit0,lit10,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
          ·rcases lt_or_ge (e) (1) with csplit5|csplit5
           ·rcases fixed with fixed|fixed
            ·rcases lit2 with lit2|lit2|lit2|lit2
             ·linarith only[fixed,lit2]
             ·linarith only[ut,bi,ii,nv,we,w2,au,lit10,lit2,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit5,csplit3]
             ·linarith only[ii,hv,lit2,csplit5]
             ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
            ·linarith only[ut,bi,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
           ·linarith only[ut,bi,hv,we,w2,w5,au,lit10,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit5,csplit3]
          ·linarith only[ut,bi,hiv,hv,we,w2,w5,au,lit10,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
         ·linarith only[ut,bi,nv,hiv,hv,w2,w5,au,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
       ·linarith only[ut,nb,so,ii,nv,an,en,stepD,we,pn,au,lf,xf,bad,gdiv,cm,zp,ma,csplit3,csplit0]
     ·rcases trp with trp|trp|trp|trp|trp
      ·rcases dbl with dbl|dbl|dbl|dbl|dbl
       ·linarith only[dbl,ma]
       ·linarith only[dbl,trp]
       ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,xf,bad,cm,dbl,zp,ma]
       ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,xf,bad,cm,dbl,zp,ma]
       ·rcases lt_or_ge ((g/128)) (3) with csplit7|csplit7
        ·rcases lt_or_ge (u) (1) with csplit2|csplit2
         ·linarith only[bi,ii,nv,en,we,w2,w5,floor,fixed67,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit7,csplit8]
         ·linarith only[bi,ii,en,we,w5,au,floor,fixed67,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit7,csplit8]
        ·linarith only[gdiv,trp,csplit7]
      ·linarith only[ut,nb,so,ii,nv,an,en,stepD,we,pn,au,lf,xf,bad,cm,trp,zp,ma,csplit0]
      ·rcases dbl with dbl|dbl|dbl|dbl|dbl
       ·linarith only[dbl,ma]
       ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,xf,bad,cm,dbl,trp,zp,ma]
       ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,xf,bad,cm,dbl,zp,ma]
       ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,xf,bad,cm,dbl,zp,ma]
       ·rcases lt_or_ge ((g/128)) (3) with csplit7|csplit7
        ·rcases lt_or_ge (u) (1) with csplit2|csplit2
         ·linarith only[bi,ii,nv,en,we,w2,w5,floor,fixed67,lf,xf,bad,gdiv,cdiv,dbl,zp,ma,csplit2,csplit7,csplit8]
         ·linarith only[bi,ii,en,we,w5,au,floor,fixed67,lf,xf,bad,gdiv,cdiv,isrc,dbl,zp,ma,csplit2,csplit7,csplit8]
        ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit7]
      ·linarith only[ut,bi,so,ii,nv,an,en,we,w2,pn,au,bad,cm,trp,zp,ma]
      ·rcases lt_or_ge ((g/128)) (4) with csplit3|csplit3
       ·rcases lit0 with lit0|lit0|lit0
        ·rcases fixed with fixed|fixed
         ·linarith only[fixed,lit0]
         ·rcases hv with hv|hv
          ·rcases lt_or_ge (u) (1) with csplit2|csplit2
           ·linarith only[bi,nv,en,we,w2,w5,floor,fixed,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2,csplit3]
           ·linarith only[bi,en,hv,we,w5,au,floor,fixed,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2,csplit3]
          ·linarith only[bi,nv,en,hv,we,w2,w5,au,floor,fixed67,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit3]
        ·linarith only[bi,ii,en,we,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
        ·rcases hv with hv|hv
         ·rcases lit10 with lit10|lit10|lit10|lit10
          ·rcases fixed with fixed|fixed
           ·linarith only[fixed,lit10]
           ·rcases lt_or_ge (u) (1) with csplit2|csplit2
            ·linarith only[bi,nv,en,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2,csplit3]
            ·linarith only[bi,en,hv,we,w5,au,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit2,csplit3]
          ·linarith only[ut,bi,nv,hiv,w2,w5,au,lit0,lit10,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
          ·linarith only[bi,ii,en,hv,we,w2,w5,au,fixed67,lit10,lf,xf,bad,gdiv,cm,trp,zp,ma,csplit3]
          ·linarith only[ut,bi,hiv,hv,we,w2,w5,au,lit10,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
         ·linarith only[ut,bi,nv,hiv,hv,w2,w5,au,lit0,lf,xf,bad,gdiv,cm,isrc,trp,zp,ma,csplit3]
       ·linarith only[ut,nb,so,ii,nv,an,en,stepD,we,pn,au,lf,xf,bad,gdiv,cm,zp,ma,csplit3,csplit0]
   ·rcases lt_or_ge ((g/128)) (5) with csplit1|csplit1
    ·linarith only[ut,bi,ii,nv,en,stepD,we,w2,w5,pn,au,lf,xf,bad,gdiv,cm,zp,ma,csplit0,csplit1]
    ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,gdiv,cm,zp,ma,csplit1]
  ·linarith only[ut,nb,so,nv,an,en,cz,wh,we,pn,au,bad,gh,zp,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[ut,nb,so,nv,an,cz,wh,we,pn,au,xf,bad,gh,isrc,zp,ma]
  ·rcases lt_or_ge (k) (71) with csplit15|csplit15
   ·rcases lt_or_ge (i) (1) with csplit4|csplit4
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit15,csplit4]
    ·rcases lt_or_ge (w) (142) with csplit16|csplit16
     ·linarith only[un,ut,bi,an,cz,we,pn,au,lf,xf,bad,gh,isrc,zp,ma,csplit4,csplit16]
     ·linarith only[ut,nb,so,nv,we,pn,au,lf,xf,bad,cm,isrc,zp,ma,csplit4,csplit16]
   ·rcases lt_or_ge (w) (141) with csplit17|csplit17
    ·rcases hv with hv|hv
     ·linarith only[ut,bi,ii,an,en,cz,hv,we,pn,au,lf,xf,bad,gh,zp,ma,csplit17]
     ·linarith only[un,ut,bi,ii,cz,hv,we,pn,au,lf,xf,bad,gh,isrc,zp,ma,csplit17]
    ·rcases hv with hv|hv
     ·rcases fixed with fixed|fixed
      ·linarith only[ut,bi,ii,en,hv,pn,fixed,lf,xf,bad,cm,zp,ma,csplit15,csplit17]
      ·rcases lt_or_ge (u) (1) with csplit2|csplit2
       ·rcases lt_or_ge ((T/4)) (1) with csplit18|csplit18
        ·linarith only[bi,ii,en,hv,we,au,tu,fixed,lf,xf,bad,cm,zp,ma,csplit15,csplit2,csplit18]
        ·linarith only[bi,ii,en,hv,pn,tu,lf,xf,bad,cm,zp,ma,csplit15,csplit2,csplit18,csplit17]
       ·linarith only[ut,nb,so,ii,en,cz,we,pn,au,lf,xf,bad,gh,zp,ma,csplit15,csplit2]
     ·linarith only[hv,we,ma,csplit17]
  ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,bad,gh,zp,ma]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (k) (84) with csplit19|csplit19
    ·rcases lt_or_ge (i) (1) with csplit4|csplit4
     ·linarith only[nb,so,nv,an,we,gh,ma,csplit19,csplit4]
     ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,lf,bad,gh,isrc,zp,ma,csplit4]
    ·linarith only[un,ut,bi,ii,en,cz,hv,we,pn,au,lf,bad,gh,zp,ma,csplit19]
   ·linarith only[ut,nb,so,ii,cz,hv,we,pn,au,lf,bad,gh,isrc,zp,ma]
  ·rcases fixed with fixed|fixed
   ·rcases lit0 with lit0|lit0|lit0
    ·linarith only[fixed,lit0]
    ·rcases lit2 with lit2|lit2|lit2|lit2
     ·linarith only[fixed,lit2]
     ·rcases lt_or_ge (w) (171) with csplit20|csplit20
      ·linarith only[ut,bi,ii,an,en,cz,we,w2,au,lit0,xf,bad,gh,zp,ma,csplit20]
      ·rcases lt_or_ge (e) (1) with csplit5|csplit5
       ·linarith only[ut,bi,ii,we,fixed,lit0,lit2,xf,bad,cm,isrc,zp,ma,csplit20,csplit5]
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·linarith only[ut,bi,we,w2,w5,fixed,lit0,xf,bad,cm,zp,ma,csplit20,csplit5,csplit4]
        ·rcases lt_or_ge (p) (374) with csplit21|csplit21
         ·linarith only[ut,bi,nv,hiv,eu,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit21]
         ·linarith only[ut,bi,an,we,w2,au,lit2,xf,bad,cm,zp,ma,csplit5,csplit4,csplit21]
     ·rcases lt_or_ge (e) (1) with csplit5|csplit5
      ·linarith only[ii,lit2,isrc,csplit5]
      ·rcases lt_or_ge (i) (1) with csplit4|csplit4
       ·linarith only[ut,bi,we,w2,w5,au,fixed,lit0,xf,bad,cm,zp,ma,csplit5,csplit4]
       ·linarith only[hiv,eu,lit2,csplit4]
     ·linarith only[ut,bi,nv,en,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (k) (107) with csplit22|csplit22
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·rcases lt_or_ge (e) (1) with csplit5|csplit5
         ·linarith only[ut,bi,ii,nv,we,w2,au,lit0,lit2,xf,bad,cm,zp,ma,csplit5]
         ·linarith only[nv,w2,w5,ma,csplit4,csplit5,csplit22]
        ·rcases lt_or_ge (p) (374) with csplit21|csplit21
         ·linarith only[ut,bi,eu,hv,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit4,csplit21]
         ·linarith only[ut,bi,an,we,w2,au,lit2,xf,bad,cm,isrc,zp,ma,csplit4,csplit21]
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·rcases lt_or_ge (e) (1) with csplit5|csplit5
         ·linarith only[ii,hv,lit2,csplit5]
         ·linarith only[nv,w2,w5,ma,csplit4,csplit5,csplit22]
        ·linarith only[eu,hv,lit2,csplit4]
       ·linarith only[ut,bi,nv,en,we,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
      ·rcases lt_or_ge (w) (171) with csplit20|csplit20
       ·linarith only[ut,bi,ii,an,eu,cz,we,w2,au,lit0,xf,bad,gh,zp,ma,csplit20]
       ·linarith only[ut,bi,ii,eu,hv,we,fixed,lit0,xf,bad,cm,zp,ma,csplit20,csplit22]
     ·rcases lt_or_ge (k) (107) with csplit22|csplit22
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·rcases lt_or_ge (e) (1) with csplit5|csplit5
         ·linarith only[ut,bi,ii,hv,we,fixed,lit0,lit2,xf,bad,cm,isrc,zp,ma,csplit5]
         ·linarith only[hv,we,w5,ma,csplit4,csplit5,csplit22]
        ·linarith only[ut,bi,hiv,eu,hv,we,fixed,lit0,lit2,xf,bad,cm,zp,ma,csplit4]
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·rcases lt_or_ge (e) (1) with csplit5|csplit5
         ·linarith only[ii,lit2,isrc,csplit5]
         ·linarith only[hv,we,w5,ma,csplit4,csplit5,csplit22]
        ·linarith only[hiv,eu,lit2,csplit4]
       ·linarith only[ut,bi,nv,en,hv,w2,w5,au,lit2,xf,bad,cm,isrc,zp,ma]
      ·rcases lt_or_ge (v) (1) with csplit6|csplit6
       ·linarith only[ut,bi,ii,eu,hv,we,fixed,lit0,xf,bad,cm,zp,ma,csplit6,csplit22]
       ·linarith only[ut,bi,ii,eu,hv,we,w2,fixed,lit0,xf,bad,cm,zp,ma,csplit6]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[bi,nv,an,en,w2,w5,au,fixed,fixed67,xf,bad,cm,isrc,zp,ma]
    ·linarith only[bi,nv,en,we,w2,w5,au,floor,fixed67,xf,bad,cm,isrc,zp,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[bi,nv,an,en,w2,w5,au,fixed,fixed67,lf,xf,bad,cm,isrc,zp,ma]
     ·linarith only[bi,nv,en,we,w2,w5,au,floor,fixed67,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,bi,en,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]
   ·linarith only[ut,bi,hiv,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,isrc,zp,ma]
  ·linarith only[ut,bi,nv,en,we,w2,w5,au,floor,lf,xf,bad,cm,isrc,zp,ma]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

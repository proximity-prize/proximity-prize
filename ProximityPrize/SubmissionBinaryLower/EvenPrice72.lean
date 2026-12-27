import ProximityPrize.SubmissionBinaryLower.Fits72
import ProximityPrize.SubmissionBinaryLower.EvenFinish72
import ProximityPrize.SubmissionBinaryLower.Price71

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6407NativePlace BetaKernel.Table B6430Wall1R B6430Wall1R.Point39
set_option maxHeartbeats 36000000
set_option maxRecDepth 8000
theorem evenBid3x72 : Eligible53 .even 16 ⟨241347116800,241347116800,-230500814631,99128830600,93821961800,-192950792400,-117029895000,17901064400,41108997600,205544988000,839613040,0,0,0,0,0,0⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 rw[if_pos rfl]
 refine ⟨rfl,rfl,?_,?_,?_⟩
 ·intro k r e w a H c b v i p T u h lev div zero cost
  norm_num[Level53] at lev
  subst H
  have bi:=h.bi
  have nb:=h.b0
  have so:=h.so
  obtain ⟨re,un,ul,ut,uv,au,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  obtain ⟨_,cz,_,_,⟨en,eu⟩,ii,⟨nv,hiv⟩,rn,an,ki,hs,hv1,he1,hp⟩:=h.q
  have lim:=h.limit
  have tight:=(h.pay.tight rfl).1
  obtain ⟨s0,hz,g0,n0,v0⟩:=zero
  have stepD:k-r+w=8*((k-r+w)/8):=by clear * - div;omega
  have ax:2*(a/2)≤a∧a≤2*(a/2)+1:=by clear * - an;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have source:i≤0∨e=0:=by clear * - s0 hiv nv ii;omega
  have gap:e≤0∨w+1≤r:=by clear * - g0 en eu;omega
  have neg:0≤w∨0≤k+w:=by clear * - n0;omega
  have vc:v≤0∨e=0∧2≤r∧w≤0:=by clear * - v0 hiv nv ii;omega
  have pn:=h.pay.pos
  have fl:=h.pay.floor
  have pl:=h.pay.pole
  have f0:=h.pay.fixed
  have f1:=h.pay.fixed67
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((99128830600)*k+(93821961800)*(r-u)+(-192950792400)*e+(-117029895000)*(w-u)+(241347116800)*i+(-230500814631)*v+(17901064400)*(2*(a/2)+2*T-2*u)+(41108997600)*c+(205544988000)*0+(839613040)*p):=by clear * - contra;omega
  rcases gap with gap|gap
  ·rcases lt_or_ge ((a/2)) (0) with split1|split1
   ·linarith only[an,ax,split1]
   ·rcases hv with hv|hv
    ·linarith only[un,ut,nb,so,ii,rn,cz,hv,bad,hz,gap,pn,split1]
    ·linarith only[un,ut,nb,so,ii,hiv,cz,ax,hv,bad,tight,gap,pn]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (e) (1) with split2|split2
    ·linarith only[un,ut,nb,so,ii,ki,an,cz,ax,hv,bad,gap,pn,split2]
    ·rcases neg with neg|neg
     ·rcases source with source|source
      ·rcases lt_or_ge (((k-r+w)/8)) (0) with split5|split5
       ·linarith only[un,ut,nb,so,nv,an,eu,cz,stepD,ax,bad,source,neg,pn,split5]
       ·rcases lt_or_ge ((a/2)) (0) with split6|split6
        ·linarith only[an,ax,split6]
        ·rcases lt_or_ge (w) (1) with split7|split7
         ·linarith only[un,ut,ii,eu,cz,stepD,hv,bad,gap,pn,split5,split6,split7]
         ·rcases lt_or_ge (((k-r+w)/8)) (1) with split8|split8
          ·rcases lt_or_ge (k) (2) with split9|split9
           ·rcases lt_or_ge ((a/2)) (1) with split10|split10
            ·linarith only[ax,tight,source,split7,split10]
            ·linarith only[un,ut,ii,eu,cz,stepD,ax,hv,bad,tight,gap,pn,split5,split10]
           ·linarith only[un,ut,ii,eu,cz,ax,hv,bad,tight,gap,pn,split7,split9]
          ·linarith only[un,ut,ii,eu,cz,stepD,ax,hv,bad,tight,gap,pn,split6,split8]
      ·linarith only[source,split2]
     ·rcases source with source|source
      ·rcases lt_or_ge (((k-r+w)/8)) (0) with split5|split5
       ·linarith only[un,ut,nb,so,ii,nv,an,eu,cz,stepD,ax,bad,neg,pn,split5]
       ·rcases lt_or_ge ((a/2)) (0) with split6|split6
        ·linarith only[an,ax,split6]
        ·rcases lt_or_ge (w) (1) with split7|split7
         ·linarith only[un,ut,ii,eu,cz,stepD,hv,bad,gap,pn,split5,split6,split7]
         ·rcases lt_or_ge (((k-r+w)/8)) (1) with split8|split8
          ·rcases lt_or_ge (k) (2) with split9|split9
           ·rcases lt_or_ge ((a/2)) (1) with split10|split10
            ·linarith only[ax,tight,source,split7,split10]
            ·linarith only[un,ut,ii,eu,cz,stepD,ax,hv,bad,tight,gap,pn,split5,split10]
           ·linarith only[un,ut,ii,eu,cz,ax,hv,bad,tight,gap,pn,split7,split9]
          ·linarith only[un,ut,ii,eu,cz,stepD,ax,hv,bad,tight,gap,pn,split6,split8]
      ·linarith only[source,split2]
   ·rcases vc with vc|vc
    ·linarith only[un,ut,ii,eu,cz,ax,hv,bad,gap,vc,pn,ue]
    ·linarith only[un,ut,nb,so,ii,hiv,cz,ax,bad,vc,pn,au]
 ·intro k r e w a H g c b v i p T u h lev div gh isrc hw
  norm_num[Level53] at lev
  subst H
  have bi:=h.bi
  have nb:=h.b0
  have so:=h.so
  obtain ⟨re,un,ul,ut,uv,au,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  obtain ⟨_,cz,_,_,⟨en,eu⟩,ii,⟨nv,hiv⟩,rn,an,ki,hs,hv1,he1,hp⟩:=h.q
  have lim:=h.limit
  have we:=hw
  have ax:2*(a/2)≤a∧a≤2*(a/2)+1:=by clear * - an;omega
  have pn:=h.pay.pos
  have fl:=h.pay.floor
  have pl:=h.pay.pole
  have f0:=h.pay.fixed
  have f1:=h.pay.fixed67
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((99128830600)*k+(93821961800)*(r-u)+(-192950792400)*e+(-117029895000)*(w-u)+(241347116800)*i+(-230500814631)*v+(17901064400)*(2*(a/2)+2*T-2*u)+(41108997600)*c+(205544988000)*e+(839613040)*p):=by clear * - contra;omega
  rcases lt_or_ge ((a/2)) (0) with split0|split0
  ·linarith only[an,ax,split0]
  ·linarith only[un,ut,nb,so,ii,rn,cz,bad,we,isrc,pn,ue,split0]
 ·intro k r e w a H g c b v i p T u h lev div high
  norm_num[Level53] at lev
  subst H
  have bi:=h.bi
  have nb:=h.b0
  have so:=h.so
  obtain ⟨re,un,ul,ut,uv,au,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  obtain ⟨_,cz,_,_,⟨en,eu⟩,ii,⟨nv,hiv⟩,rn,an,ki,hs,hv1,he1,hp⟩:=h.q
  have lim:=h.limit
  have hg:=h.hg
  have cg:=h.hc
  obtain ⟨⟨gh,src,hw,we,w2,w5⟩,e0⟩:=high
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have stepD:k-r+w=8*((k-r+w)/8):=by clear * - div;omega
  have ax:2*(a/2)≤a∧a≤2*(a/2)+1:=by clear * - an;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have gdiv:g=16*(g/16):=by clear * - hg;omega
  have cdiv:c=32*(g/32)∧c≤g:=by clear * - hg cg;omega
  have pn:=h.pay.pos
  have fl:=h.pay.floor
  have pl:=h.pay.pole
  have f0:=h.pay.fixed
  have f1:=h.pay.fixed67
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have edge:1 ≤ T ∨ 1 ≤ i ∨ 1 ≤ e ∨ 5*w ≤ 4*g+4*r ∨ a=4*(a/4):=by clear * - e0 ii en pl;omega
  have lit:=h.pay.litH (by clear * - gh;omega) hw we
  unfold Light54.SH Light54.HighLimit at lit
  have lit0:1 ≤ T ∨ 5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a) ≤ 2*p ∨ 5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i) ≤ 2*p:=by clear * - lit pl;omega
  have lit10:1 ≤ T ∨ a ≤ 1 ∨ 5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a) ≤ 2*p ∨ 5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i) ≤ 2*p:=by clear * - lit pl;omega
  have lit2:1 ≤ T ∨ 0 ≤ 2*r-w+e-a ∨ 2 ≤ 3*e+v-2*i ∨ 5*(8*k-4*w+a+e)+35*e-25-21*i ≤ p:=by clear * - lit pl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((99128830600)*k+(93821961800)*(r-u)+(-192950792400)*e+(-117029895000)*(w-u)+(241347116800)*i+(-230500814631)*v+(17901064400)*(2*(a/2)+2*T-2*u)+(41108997600)*c+(205544988000)*e+(839613040)*p):=by clear * - contra;omega
  rcases lt_or_ge (((k-r+w)/8)) (2) with split0|split0
  ·linarith only[un,ut,nb,so,nv,an,en,cz,stepD,ax,bad,gh,src,we,pn,split0]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (w) (20) with split2|split2
    ·rcases lt_or_ge (i) (1) with split3|split3
     ·rcases lt_or_ge (k) (11) with split4|split4
      ·rcases lt_or_ge ((g/32)) (1) with split5|split5
       ·rcases fixed with fixed|fixed
        ·rcases lt_or_ge (e) (1) with split7|split7
         ·rcases lt_or_ge (((r-e)/2)) (7) with split8|split8
          ·linarith only[an,stepR,gh,we,split2,split7,split8]
          ·linarith only[un,ut,ii,cz,stepR,stepD,ax,hv,bad,src,we,cm,pn,split0,split2,split8]
         ·rcases lt_or_ge ((a/2)) (0) with split8|split8
          ·linarith only[an,ax,split8]
          ·linarith only[un,ut,ii,an,cz,stepD,hv,bad,gh,we,pn,split0,split2,split7,split8]
        ·rcases lt_or_ge ((T/4)) (1) with split7|split7
         ·rcases lt_or_ge (((r-e)/2)) (7) with split8|split8
          ·linarith only[un,ut,ii,an,cz,stepR,stepD,ax,bad,gh,we,au,fixed,split0,split2,split8]
          ·linarith only[un,ut,ii,an,en,stepR,stepD,ax,hv,bad,we,cm,fixed,split0,split2,split8]
         ·linarith only[un,nb,so,ii,an,cz,ax,hv,bad,gh,src,we,pn,tu,split2,split7]
       ·linarith only[un,ut,nb,so,ii,an,en,ax,bad,gh,we,w2,cdiv,pn,split2,split5]
      ·linarith only[un,ut,ii,an,en,cz,ax,hv,bad,gh,we,pn,split2,split4]
     ·linarith only[un,ut,an,cz,stepD,ax,hv,bad,gh,src,we,pn,split0,split2,split3]
    ·rcases edge with edge|edge|edge|edge|edge
     ·rcases lt_or_ge (((k-r+w)/8)) (3) with split4|split4
      ·rcases lt_or_ge (i) (1) with split5|split5
       ·linarith only[ut,nb,so,nv,en,cz,stepD,ax,bad,we,cm,pn,edge,split2,split4,split5]
       ·rcases lt_or_ge ((g/32)) (1) with split6|split6
        ·rcases lt_or_ge ((T/4)) (1) with split7|split7
         ·rcases lt_or_ge (u) (1) with split8|split8
          ·linarith only[tu,edge,split7,split8]
          ·linarith only[ut,nb,so,nv,cz,stepD,ax,bad,gh,src,we,pn,au,split4,split5,split8]
         ·linarith only[un,nb,so,nv,hiv,an,cz,stepD,ax,bad,src,pn,tu,split2,split4,split7]
        ·linarith only[nb,so,nv,an,en,stepD,ax,bad,w2,cdiv,pn,au,edge,split4,split5,split6]
      ·rcases lt_or_ge ((g/32)) (1) with split5|split5
       ·rcases fixed with fixed|fixed
        ·linarith only[fixed,edge]
        ·rcases fixed67 with fixed67|fixed67
         ·linarith only[fixed67,edge]
         ·rcases lt_or_ge ((T/4)) (1) with split8|split8
          ·rcases lt_or_ge (k) (14) with split9|split9
           ·rcases lt_or_ge (u) (1) with split10|split10
            ·linarith only[tu,edge,split8,split10]
            ·rcases lt_or_ge (i) (1) with split11|split11
             ·linarith only[nv,stepD,src,we,w5,cm,cdiv,au,split4,split5,split9,split10,split11]
             ·linarith only[ut,stepD,ax,hv,bad,src,we,w5,cm,cdiv,au,fixed67,split4,split5,split10,split11]
           ·rcases lt_or_ge (u) (1) with split10|split10
            ·linarith only[tu,edge,split8,split10]
            ·linarith only[ut,ii,en,ax,hv,bad,we,w5,cm,cdiv,au,fixed,split5,split9,split10]
          ·rcases lt_or_ge ((T/4)) (2) with split9|split9
           ·rcases lt_or_ge (((r-e)/2)) (6) with split10|split10
            ·rcases lt_or_ge (e) (1) with split11|split11
             ·linarith only[nv,an,stepR,gh,src,we,w2,split10,split11]
             ·linarith only[un,ii,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,tu,fixed67,split4,split5,split8,split11]
            ·rcases lt_or_ge (w) (23) with split11|split11
             ·linarith only[un,ii,an,en,stepR,stepD,ax,hv,bad,we,cm,tu,fixed67,split4,split8,split10,split11]
             ·rcases lt_or_ge (u) (1) with split12|split12
              ·rcases lt_or_ge (k) (14) with split13|split13
               ·linarith only[un,nv,stepR,stepD,ax,bad,src,we,w5,cm,cdiv,tu,fixed67,split4,split5,split8,split10,split13]
               ·linarith only[un,ii,en,stepR,ax,hv,bad,we,w5,cm,cdiv,tu,fixed67,split5,split8,split10,split13]
              ·linarith only[ii,stepD,ax,hv,bad,src,we,w5,cm,cdiv,au,tu,fixed67,split4,split5,split8,split12]
           ·linarith only[un,ii,en,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,tu,fixed67,split4,split5,split9]
       ·linarith only[nb,so,ii,nv,en,ax,bad,we,w2,cm,cdiv,pn,au,edge,split5]
     ·rcases lt_or_ge (((k-r+w)/8)) (3) with split4|split4
      ·rcases lt_or_ge ((g/32)) (1) with split5|split5
       ·rcases lt_or_ge (k) (9) with split6|split6
        ·linarith only[nb,so,nv,hiv,split2,split6]
        ·linarith only[un,ut,cz,stepD,ax,hv,bad,src,we,cm,pn,edge,split2,split4,split6]
       ·linarith only[un,ut,nb,so,nv,an,en,stepD,ax,bad,w2,cdiv,pn,edge,split4,split5]
      ·rcases lt_or_ge ((g/32)) (1) with split5|split5
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·rcases fixed with fixed|fixed
         ·linarith only[fixed,lit2]
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[fixed67,lit2]
          ·rcases lt_or_ge ((T/4)) (1) with split9|split9
           ·rcases lt_or_ge (u) (1) with split10|split10
            ·linarith only[tu,lit2,split9,split10]
            ·linarith only[ut,stepD,ax,hv,bad,src,we,w5,cm,cdiv,au,fixed67,edge,split4,split5,split10]
           ·linarith only[un,nv,stepD,ax,bad,src,we,w2,w5,cm,cdiv,tu,fixed67,edge,split4,split5,split9]
        ·rcases lit0 with lit0|lit0|lit0
         ·rcases fixed with fixed|fixed
          ·linarith only[fixed,lit0]
          ·linarith only[nv,eu,stepD,ax,bad,we,w2,cm,cdiv,au,fixed,lit0,lit2,edge,split4,split5]
         ·rcases lt_or_ge (w) (22) with split8|split8
          ·linarith only[un,ut,an,cz,stepD,ax,hv,bad,gh,src,we,pn,edge,split4,split8]
          ·linarith only[un,ut,eu,stepD,ax,hv,bad,we,cm,cdiv,pn,lit2,edge,split4,split5,split8]
         ·rcases lt_or_ge (w) (22) with split8|split8
          ·linarith only[un,ut,an,eu,cz,stepD,ax,hv,bad,gh,we,lit0,edge,split4,split8]
          ·linarith only[un,ut,eu,stepD,ax,hv,bad,we,cm,cdiv,pn,lit2,edge,split4,split5,split8]
        ·linarith only[eu,hv,lit2,edge]
        ·rcases lt_or_ge (w) (23) with split7|split7
         ·rcases lt_or_ge (w) (22) with split8|split8
          ·linarith only[un,ut,an,cz,stepD,ax,hv,bad,gh,src,we,lit2,edge,split4,split8]
          ·rcases lt_or_ge (k) (13) with split9|split9
           ·linarith only[nv,hiv,stepD,w2,split4,split7,split9]
           ·linarith only[un,ut,nv,an,ax,bad,src,we,w2,cm,lit2,edge,split7,split9]
         ·rcases fixed67 with fixed67|fixed67
          ·rcases lt_or_ge (w) (24) with split9|split9
           ·rcases lt_or_ge (((k-r+w)/8)) (4) with split10|split10
            ·rcases lt_or_ge (k) (13) with split11|split11
             ·linarith only[nv,hiv,stepD,src,w5,cm,cdiv,split4,split5,split7,split11]
             ·linarith only[un,ut,stepD,ax,hv,bad,src,we,cm,cdiv,lit2,edge,split5,split7,split10,split11]
            ·linarith only[un,ut,nv,an,en,stepD,ax,bad,we,w2,cm,lit2,edge,split9,split10]
           ·linarith only[un,ut,stepD,ax,hv,bad,src,we,w5,cm,cdiv,lit2,edge,split4,split5,split9]
          ·rcases lt_or_ge ((T/4)) (1) with split9|split9
           ·rcases lt_or_ge (u) (1) with split10|split10
            ·rcases lt_or_ge (k) (13) with split11|split11
             ·linarith only[nv,hiv,stepD,src,w5,cm,cdiv,split4,split5,split7,split11]
             ·linarith only[un,ut,ax,hv,bad,src,we,w5,cm,cdiv,fixed67,edge,split5,split7,split11]
            ·linarith only[ut,stepD,ax,hv,bad,src,we,w5,cm,cdiv,au,fixed67,edge,split4,split5,split10]
           ·linarith only[un,stepD,ax,hv,bad,src,we,w5,cm,cdiv,tu,fixed67,edge,split4,split5,split7,split9]
       ·linarith only[un,ut,nb,so,nv,an,ax,bad,src,we,w2,cm,cdiv,pn,edge,split5]
     ·rcases lt_or_ge (((k-r+w)/8)) (3) with split4|split4
      ·rcases lt_or_ge (i) (1) with split5|split5
       ·rcases lt_or_ge ((g/32)) (1) with split6|split6
        ·rcases lt_or_ge ((a/2)) (1) with split7|split7
         ·linarith only[nb,so,nv,stepD,ax,we,cm,cdiv,split2,split4,split5,split6,split7]
         ·linarith only[un,ut,nb,so,nv,cz,stepD,ax,bad,gh,we,pn,edge,split4,split5,split7]
        ·linarith only[un,ut,nb,so,ii,nv,an,stepD,ax,bad,w2,cdiv,pn,edge,split4,split6]
       ·rcases lt_or_ge ((g/32)) (1) with split6|split6
        ·rcases lt_or_ge (k) (9) with split7|split7
         ·linarith only[nb,so,nv,hiv,split2,split7]
         ·linarith only[un,ut,cz,stepD,ax,hv,bad,src,we,cm,pn,split2,split4,split5,split7]
        ·linarith only[un,ut,nb,so,nv,an,stepD,ax,bad,w2,cdiv,pn,edge,split4,split5,split6]
      ·rcases lt_or_ge ((g/32)) (1) with split5|split5
       ·rcases lit0 with lit0|lit0|lit0
        ·rcases fixed with fixed|fixed
         ·linarith only[fixed,lit0]
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[fixed67,lit0]
          ·rcases lt_or_ge ((T/4)) (1) with split9|split9
           ·rcases lt_or_ge (u) (1) with split10|split10
            ·linarith only[tu,lit0,split9,split10]
            ·linarith only[ut,stepD,ax,hv,bad,we,w5,cm,cdiv,au,fixed,fixed67,edge,split4,split5,split10]
           ·linarith only[un,ii,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,tu,fixed67,edge,split4,split5,split9]
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·rcases fixed with fixed|fixed
          ·linarith only[fixed,lit2]
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[fixed67,lit2]
           ·rcases lt_or_ge ((T/4)) (1) with split10|split10
            ·rcases lt_or_ge (u) (1) with split11|split11
             ·linarith only[tu,lit2,split10,split11]
             ·linarith only[ut,stepD,ax,hv,bad,we,w5,cm,cdiv,au,fixed,fixed67,edge,split4,split5,split11]
            ·linarith only[un,ii,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,tu,fixed67,edge,split4,split5,split10]
         ·rcases lt_or_ge (w) (22) with split8|split8
          ·rcases lt_or_ge (i) (1) with split9|split9
           ·rcases lt_or_ge (p) (35) with split10|split10
            ·linarith only[an,stepD,lit0,split4,split8,split9,split10]
            ·rcases lt_or_ge (((k-r+w)/8)) (4) with split11|split11
             ·rcases lt_or_ge (k) (15) with split12|split12
              ·rcases lt_or_ge ((a/2)) (0) with split13|split13
               ·linarith only[an,ax,split13]
               ·linarith only[un,ut,ii,an,cz,stepD,hv,bad,gh,we,edge,split4,split8,split10,split13]
              ·linarith only[un,ut,ii,an,cz,ax,hv,bad,w2,lit0,edge,split8,split12]
             ·linarith only[un,ut,ii,nv,an,cz,stepD,ax,bad,w2,lit0,edge,split8,split11]
           ·linarith only[un,ut,an,cz,stepD,ax,hv,bad,gh,src,we,pn,split4,split8,split9]
          ·rcases lt_or_ge (i) (1) with split9|split9
           ·rcases lt_or_ge (w) (24) with split10|split10
            ·rcases lt_or_ge (w) (23) with split11|split11
             ·rcases lt_or_ge (k) (14) with split12|split12
              ·linarith only[stepD,w5,cm,cdiv,edge,split4,split5,split8,split9,split12]
              ·rcases lt_or_ge (((k-r+w)/8)) (4) with split13|split13
               ·rcases lt_or_ge (k) (15) with split14|split14
                ·rcases fixed with fixed|fixed
                 ·rcases lt_or_ge (p) (25) with split16|split16
                  ·linarith only[stepD,we,cm,cdiv,lit0,split4,split5,split9,split11,split12,split16]
                  ·rcases lt_or_ge (((r-e)/2)) (6) with split17|split17
                   ·linarith only[eu,stepR,stepD,split8,split12,split13,split17]
                   ·linarith only[un,ut,ii,cz,stepR,ax,hv,bad,we,cm,edge,split11,split12,split16,split17]
                 ·linarith only[un,ut,ii,an,stepD,ax,hv,bad,we,cm,fixed,edge,split8,split12,split13]
                ·linarith only[un,ut,ii,an,stepD,ax,hv,bad,we,cm,lit0,edge,split8,split13,split14]
               ·linarith only[un,ut,ii,nv,an,stepD,ax,bad,w2,w5,cm,lit0,edge,split11,split13]
             ·rcases lt_or_ge (k) (15) with split12|split12
              ·rcases fixed with fixed|fixed
               ·rcases lt_or_ge (p) (15) with split14|split14
                ·linarith only[eu,stepD,we,cm,cdiv,lit0,lit2,split4,split5,split9,split10,split14]
                ·rcases lt_or_ge ((a/2)) (2) with split15|split15
                 ·linarith only[ax,we,w5,cm,cdiv,lit2,split5,split9,split11,split15]
                 ·linarith only[un,ut,ii,eu,cz,stepD,ax,hv,bad,lit2,split4,split10,split14,split15]
               ·linarith only[un,ut,ii,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit2,split4,split5,split11]
              ·linarith only[un,ut,ii,ax,hv,bad,we,w5,cm,cdiv,lit0,edge,split5,split11,split12]
            ·linarith only[un,ut,ii,eu,stepD,ax,hv,bad,we,cm,cdiv,pn,lit2,split4,split5,split10]
           ·linarith only[un,ut,eu,stepD,ax,hv,bad,we,cm,cdiv,pn,lit2,split4,split5,split8,split9]
         ·rcases lt_or_ge (i) (1) with split8|split8
          ·rcases lt_or_ge (w) (25) with split9|split9
           ·rcases lt_or_ge (p) (5) with split10|split10
            ·linarith only[stepD,we,w5,cm,cdiv,lit0,edge,split4,split5,split8,split9,split10]
            ·rcases lt_or_ge (w) (24) with split11|split11
             ·rcases lt_or_ge (k) (14) with split12|split12
              ·linarith only[nv,stepD,w2,w5,cm,cdiv,edge,split4,split5,split8,split12]
              ·rcases lt_or_ge (k) (15) with split13|split13
               ·rcases fixed with fixed|fixed
                ·rcases lt_or_ge (p) (15) with split15|split15
                 ·linarith only[stepD,we,cm,cdiv,lit0,split4,split5,split8,split11,split12,split15]
                 ·rcases lt_or_ge (w) (23) with split16|split16
                  ·rcases lt_or_ge (p) (25) with split17|split17
                   ·linarith only[stepD,we,cm,cdiv,lit0,split4,split5,split8,split12,split16,split17]
                   ·rcases lt_or_ge (w) (22) with split18|split18
                    ·rcases lt_or_ge (p) (35) with split19|split19
                     ·linarith only[an,stepD,lit0,split4,split8,split18,split19]
                     ·rcases lt_or_ge ((a/2)) (0) with split20|split20
                      ·linarith only[an,ax,split20]
                      ·linarith only[un,ut,ii,an,cz,hv,bad,gh,we,edge,split12,split18,split19,split20]
                    ·rcases lt_or_ge (((k-r+w)/8)) (4) with split19|split19
                     ·rcases lt_or_ge (((r-e)/2)) (6) with split20|split20
                      ·linarith only[eu,stepR,stepD,split12,split18,split19,split20]
                      ·linarith only[un,ut,ii,cz,stepR,ax,hv,bad,we,cm,edge,split12,split16,split17,split20]
                     ·linarith only[nv,stepD,w2,split8,split13,split16,split19]
                  ·rcases lt_or_ge (((k-r+w)/8)) (4) with split17|split17
                   ·rcases lt_or_ge ((a/2)) (2) with split18|split18
                    ·linarith only[stepD,ax,we,cm,cdiv,split5,split12,split16,split17,split18]
                    ·linarith only[un,ut,ii,cz,ax,hv,bad,gh,we,lit0,edge,split11,split12,split18]
                   ·linarith only[nv,stepD,w2,split8,split11,split13,split17]
                ·linarith only[un,ut,ii,ax,hv,bad,we,w2,w5,cm,cdiv,fixed,edge,split5,split12]
               ·linarith only[un,ut,ii,ax,hv,bad,we,w2,w5,cm,cdiv,lit0,edge,split5,split13]
             ·rcases lt_or_ge (((k-r+w)/8)) (4) with split12|split12
              ·rcases lt_or_ge (k) (15) with split13|split13
               ·rcases fixed with fixed|fixed
                ·rcases lt_or_ge (((r-e)/2)) (7) with split15|split15
                 ·linarith only[eu,stepR,w5,cm,cdiv,split5,split8,split11,split15]
                 ·linarith only[un,ut,ii,cz,stepR,stepD,ax,hv,bad,we,cm,edge,split4,split9,split10,split15]
                ·linarith only[un,ut,stepD,ax,hv,bad,we,w5,cm,cdiv,fixed,edge,split4,split5,split8,split11]
               ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,cm,lit0,edge,split10,split11,split12,split13]
              ·linarith only[un,ut,ii,nv,an,stepD,ax,bad,w2,w5,cm,lit0,edge,split9,split12]
           ·linarith only[un,ut,stepD,ax,hv,bad,we,w5,cm,cdiv,pn,edge,split4,split5,split8,split9]
          ·linarith only[eu,hv,lit2,split8]
         ·rcases lt_or_ge (w) (23) with split8|split8
          ·rcases lt_or_ge (w) (22) with split9|split9
           ·linarith only[un,ut,ii,an,cz,stepD,ax,hv,bad,gh,we,lit2,edge,split4,split9]
           ·rcases lt_or_ge (k) (13) with split10|split10
            ·linarith only[nv,hiv,stepD,w2,split4,split8,split10]
            ·rcases lt_or_ge (i) (1) with split11|split11
             ·rcases lt_or_ge (((k-r+w)/8)) (4) with split12|split12
              ·rcases lt_or_ge (k) (14) with split13|split13
               ·linarith only[stepD,w5,cm,cdiv,edge,split4,split5,split9,split11,split13]
               ·linarith only[un,ut,ii,an,stepD,ax,hv,bad,we,cm,lit2,edge,split9,split12,split13]
              ·linarith only[un,ut,ii,nv,an,stepD,ax,bad,w2,w5,cm,lit2,edge,split8,split12]
             ·linarith only[un,ut,an,ax,hv,bad,we,w2,cm,lit2,edge,split8,split10,split11]
          ·rcases fixed67 with fixed67|fixed67
           ·rcases lt_or_ge (w) (24) with split10|split10
            ·rcases lt_or_ge (((k-r+w)/8)) (4) with split11|split11
             ·rcases lt_or_ge (i) (1) with split12|split12
              ·linarith only[un,ut,stepD,ax,hv,bad,we,w5,cm,cdiv,lit2,edge,split4,split5,split8,split12]
              ·rcases lt_or_ge (k) (13) with split13|split13
               ·linarith only[nv,hiv,stepD,src,w5,cm,cdiv,split4,split5,split8,split13]
               ·linarith only[un,ut,stepD,ax,hv,bad,we,cm,cdiv,lit2,edge,split5,split8,split11,split12,split13]
             ·linarith only[un,ut,ii,nv,an,stepD,ax,bad,w2,w5,cm,lit2,edge,split10,split11]
            ·linarith only[un,ut,stepD,ax,hv,bad,src,we,w5,cm,cdiv,lit2,edge,split4,split5,split10]
           ·rcases lt_or_ge ((T/4)) (1) with split10|split10
            ·rcases lt_or_ge (u) (1) with split11|split11
             ·rcases lt_or_ge (k) (13) with split12|split12
              ·linarith only[nv,hiv,stepD,src,w5,cm,cdiv,split4,split5,split8,split12]
              ·rcases lt_or_ge (i) (1) with split13|split13
               ·linarith only[un,ut,stepD,ax,hv,bad,we,w5,cm,cdiv,lit2,edge,split4,split5,split8,split13]
               ·linarith only[un,ut,ax,hv,bad,we,w5,cm,cdiv,fixed67,edge,split5,split8,split12,split13]
             ·linarith only[ut,stepD,ax,hv,bad,we,w5,cm,cdiv,au,fixed67,lit2,edge,split4,split5,split11]
            ·linarith only[un,stepD,ax,hv,bad,src,we,w5,cm,cdiv,tu,fixed67,edge,split4,split5,split8,split10]
        ·rcases lt_or_ge (i) (1) with split7|split7
         ·rcases lit10 with lit10|lit10|lit10|lit10
          ·rcases fixed with fixed|fixed
           ·linarith only[fixed,lit10]
           ·rcases fixed67 with fixed67|fixed67
            ·linarith only[fixed67,lit10]
            ·rcases lt_or_ge ((T/4)) (1) with split11|split11
             ·rcases lt_or_ge (u) (1) with split12|split12
              ·linarith only[tu,lit10,split11,split12]
              ·linarith only[ut,stepD,ax,hv,bad,we,w5,cm,cdiv,au,fixed,fixed67,edge,split4,split5,split12]
             ·linarith only[un,ii,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,tu,fixed67,edge,split4,split5,split11]
          ·rcases lt_or_ge (k) (14) with split9|split9
           ·linarith only[nv,stepD,w2,w5,cm,cdiv,edge,split4,split5,split7,split9]
           ·rcases fixed with fixed|fixed
            ·rcases lt_or_ge (((k-r+w)/8)) (4) with split11|split11
             ·rcases lt_or_ge (w) (22) with split12|split12
              ·rcases lt_or_ge (k) (15) with split13|split13
               ·rcases lt_or_ge (p) (35) with split14|split14
                ·linarith only[eu,stepD,hv,gh,we,lit0,split4,split7,split9,split12,split14]
                ·rcases lt_or_ge ((a/2)) (0) with split15|split15
                 ·linarith only[an,ax,split15]
                 ·linarith only[un,ut,ii,an,cz,hv,bad,gh,we,edge,split9,split12,split14,split15]
               ·linarith only[un,ut,ii,an,eu,cz,ax,hv,bad,w2,lit0,split12,split13]
              ·linarith only[stepD,we,cm,cdiv,lit10,split5,split9,split11,split12]
             ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,lit0,edge,split5,split11]
            ·linarith only[un,ut,ii,ax,hv,bad,we,w2,w5,cm,cdiv,fixed,edge,split5,split9]
          ·rcases lt_or_ge (w) (24) with split9|split9
           ·rcases lt_or_ge (k) (14) with split10|split10
            ·linarith only[nv,stepD,w2,w5,cm,cdiv,edge,split4,split5,split7,split10]
            ·rcases lt_or_ge (k) (15) with split11|split11
             ·rcases fixed with fixed|fixed
              ·rcases lt_or_ge (p) (40) with split13|split13
               ·rcases lt_or_ge (w) (22) with split14|split14
                ·linarith only[an,stepD,lit10,split4,split7,split13,split14]
                ·rcases lt_or_ge (p) (30) with split15|split15
                 ·rcases lt_or_ge (w) (23) with split16|split16
                  ·linarith only[stepD,we,cm,cdiv,lit10,split4,split5,split7,split10,split15,split16]
                  ·rcases lt_or_ge (p) (20) with split17|split17
                   ·linarith only[stepD,we,cm,cdiv,lit10,split4,split5,split7,split9,split10,split17]
                   ·rcases lt_or_ge (((k-r+w)/8)) (4) with split18|split18
                    ·rcases lt_or_ge ((a/2)) (2) with split19|split19
                     ·linarith only[stepD,ax,we,cm,cdiv,split5,split10,split16,split18,split19]
                     ·linarith only[un,ut,ii,cz,ax,hv,bad,gh,we,lit10,edge,split9,split10,split19]
                    ·linarith only[an,stepD,lit10,split7,split9,split15,split18]
                 ·rcases lt_or_ge (((k-r+w)/8)) (4) with split16|split16
                  ·rcases lt_or_ge (((r-e)/2)) (6) with split17|split17
                   ·linarith only[eu,stepR,stepD,split10,split14,split16,split17]
                   ·linarith only[un,ut,ii,cz,stepR,ax,hv,bad,we,cm,edge,split9,split10,split15,split17]
                  ·linarith only[nv,stepD,w2,split7,split9,split11,split16]
               ·rcases lt_or_ge (((k-r+w)/8)) (4) with split14|split14
                ·rcases lt_or_ge ((a/2)) (0) with split15|split15
                 ·linarith only[an,ax,split15]
                 ·rcases lt_or_ge (w) (22) with split16|split16
                  ·linarith only[un,ut,ii,an,cz,hv,bad,gh,we,lit10,edge,split10,split15,split16]
                  ·linarith only[un,ut,ii,cz,stepD,ax,hv,bad,we,cm,edge,split10,split13,split14,split16]
                ·linarith only[nv,stepD,w2,split7,split9,split11,split14]
              ·linarith only[un,ut,ii,ax,hv,bad,we,w2,w5,cm,cdiv,fixed,edge,split5,split10]
             ·linarith only[un,ut,ii,ax,hv,bad,we,w2,w5,cm,cdiv,lit10,edge,split5,split11]
           ·linarith only[un,ut,stepD,ax,hv,bad,we,w5,cm,cdiv,lit10,edge,split4,split5,split7,split9]
          ·rcases lt_or_ge (k) (14) with split9|split9
           ·linarith only[nv,stepD,w2,w5,cm,cdiv,edge,split4,split5,split7,split9]
           ·rcases lt_or_ge (((k-r+w)/8)) (4) with split10|split10
            ·rcases lt_or_ge (k) (15) with split11|split11
             ·rcases fixed with fixed|fixed
              ·rcases lt_or_ge (w) (23) with split13|split13
               ·rcases lt_or_ge (p) (20) with split14|split14
                ·linarith only[eu,stepD,hv,gh,we,lit10,split4,split7,split9,split13,split14]
                ·rcases lt_or_ge (w) (22) with split15|split15
                 ·rcases lt_or_ge (p) (40) with split16|split16
                  ·linarith only[eu,stepD,hv,gh,we,lit10,split4,split7,split9,split15,split16]
                  ·rcases lt_or_ge ((a/2)) (0) with split17|split17
                   ·linarith only[an,ax,split17]
                   ·linarith only[un,ut,ii,an,cz,hv,bad,gh,we,edge,split9,split15,split16,split17]
                 ·rcases lt_or_ge (((r-e)/2)) (6) with split16|split16
                  ·linarith only[eu,stepR,stepD,split9,split10,split15,split16]
                  ·linarith only[un,ut,ii,cz,stepR,ax,hv,bad,we,cm,edge,split9,split13,split14,split16]
               ·rcases lt_or_ge ((a/2)) (2) with split14|split14
                ·linarith only[stepD,ax,we,cm,cdiv,split5,split9,split10,split13,split14]
                ·rcases lt_or_ge (w) (24) with split15|split15
                 ·linarith only[un,ut,ii,cz,ax,hv,bad,gh,we,pn,edge,split9,split14,split15]
                 ·rcases lt_or_ge (((r-e)/2)) (7) with split16|split16
                  ·linarith only[eu,stepR,stepD,split9,split10,split15,split16]
                  ·linarith only[un,ut,ii,stepR,ax,hv,bad,we,w5,cm,cdiv,pn,edge,split5,split9,split16]
              ·linarith only[un,ut,ii,an,cz,stepD,ax,hv,bad,we,cm,fixed,edge,split9,split10]
             ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,w5,cm,pn,lit10,edge,split10,split11]
            ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,lit10,edge,split5,split10]
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·rcases fixed with fixed|fixed
           ·linarith only[fixed,lit2]
           ·rcases fixed67 with fixed67|fixed67
            ·linarith only[fixed67,lit2]
            ·rcases lt_or_ge ((T/4)) (1) with split11|split11
             ·rcases lt_or_ge (u) (1) with split12|split12
              ·linarith only[tu,lit2,split11,split12]
              ·linarith only[ut,stepD,ax,hv,bad,we,w5,cm,cdiv,au,fixed67,edge,split4,split5,split7,split12]
             ·linarith only[un,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,tu,fixed67,edge,split4,split5,split7,split11]
          ·rcases lt_or_ge (w) (22) with split9|split9
           ·linarith only[un,ut,an,eu,cz,stepD,ax,hv,bad,gh,we,lit0,split4,split7,split9]
           ·linarith only[un,ut,eu,stepD,ax,hv,bad,we,cm,cdiv,pn,lit2,split4,split5,split7,split9]
          ·linarith only[eu,hv,lit2,split7]
          ·rcases lt_or_ge (w) (23) with split9|split9
           ·rcases lt_or_ge (w) (22) with split10|split10
            ·linarith only[un,ut,an,cz,stepD,ax,hv,bad,gh,we,lit2,edge,split4,split7,split10]
            ·rcases lt_or_ge (k) (13) with split11|split11
             ·linarith only[nv,hiv,stepD,w2,split4,split9,split11]
             ·linarith only[un,ut,an,ax,hv,bad,we,w2,cm,lit2,edge,split7,split9,split11]
           ·rcases fixed67 with fixed67|fixed67
            ·rcases lt_or_ge (w) (24) with split11|split11
             ·rcases lt_or_ge (((k-r+w)/8)) (4) with split12|split12
              ·rcases lt_or_ge (k) (13) with split13|split13
               ·linarith only[nv,hiv,stepD,src,w5,cm,cdiv,split4,split5,split9,split13]
               ·linarith only[un,ut,stepD,ax,hv,bad,we,cm,cdiv,lit2,edge,split5,split7,split9,split12,split13]
              ·linarith only[un,ut,nv,an,stepD,ax,bad,w2,w5,cm,lit2,edge,split7,split11,split12]
             ·linarith only[un,ut,stepD,ax,hv,bad,src,we,w5,cm,cdiv,lit2,edge,split4,split5,split11]
            ·rcases lt_or_ge ((T/4)) (1) with split11|split11
             ·rcases lt_or_ge (u) (1) with split12|split12
              ·rcases lt_or_ge (k) (13) with split13|split13
               ·linarith only[nv,hiv,stepD,src,w5,cm,cdiv,split4,split5,split9,split13]
               ·linarith only[un,ut,ax,hv,bad,we,w5,cm,cdiv,fixed67,edge,split5,split7,split9,split13]
              ·linarith only[ut,stepD,ax,hv,bad,we,w5,cm,cdiv,au,fixed67,edge,split4,split5,split7,split12]
             ·linarith only[un,stepD,ax,hv,bad,src,we,w5,cm,cdiv,tu,fixed67,edge,split4,split5,split9,split11]
       ·rcases lt_or_ge (((k-r+w)/8)) (8) with split6|split6
        ·linarith only[un,ut,nb,so,ii,nv,an,stepD,ax,bad,w2,cdiv,pn,edge,split5,split6]
        ·rcases lt_or_ge (((k-r+w)/8)) (9) with split7|split7
         ·rcases lt_or_ge ((g/16)) (3) with split8|split8
          ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,w2,w5,cm,gdiv,pn,edge,split6,split8]
          ·rcases fixed with fixed|fixed
           ·rcases lt_or_ge (k) (33) with split10|split10
            ·rcases lt_or_ge (i) (1) with split11|split11
             ·rcases lt_or_ge ((g/32)) (2) with split12|split12
              ·rcases lt_or_ge (((r-e)/2)) (16) with split13|split13
               ·linarith only[un,ut,nv,an,eu,stepR,stepD,ax,bad,we,w2,w5,cm,pn,split6,split13]
               ·linarith only[un,ut,nb,so,nv,stepR,ax,bad,we,w5,cm,pn,edge,split10,split11,split13]
              ·linarith only[un,ut,nb,so,nv,an,ax,bad,w2,cdiv,pn,edge,split10,split11,split12]
             ·linarith only[un,ut,nb,so,nv,stepD,ax,bad,we,w2,w5,cm,pn,edge,split6,split11]
            ·linarith only[un,ut,nb,so,ii,stepD,ax,bad,we,w2,w5,cm,pn,edge,split7,split10]
           ·rcases lt_or_ge (i) (1) with split10|split10
            ·rcases lt_or_ge ((T/4)) (1) with split11|split11
             ·rcases lt_or_ge (u) (1) with split12|split12
              ·rcases lt_or_ge (k) (33) with split13|split13
               ·rcases lt_or_ge ((g/32)) (2) with split14|split14
                ·rcases lt_or_ge (((r-e)/2)) (16) with split15|split15
                 ·linarith only[un,ut,nv,an,eu,stepR,stepD,ax,bad,w2,w5,cm,fixed,split6,split10,split15]
                 ·linarith only[un,ut,nb,so,nv,stepR,ax,bad,we,w5,cm,pn,edge,split10,split13,split15]
                ·linarith only[un,ut,nb,so,nv,an,ax,bad,w2,cdiv,pn,edge,split10,split13,split14]
               ·linarith only[un,ut,nb,so,ii,an,stepD,ax,bad,we,w2,cm,fixed,edge,split7,split13]
              ·linarith only[ut,nb,so,stepD,ax,bad,we,w2,w5,cm,pn,au,fixed,edge,split6,split12]
             ·linarith only[un,nb,so,ii,nv,an,stepD,ax,bad,w2,w5,cm,pn,tu,edge,split6,split11]
            ·linarith only[un,ut,nb,so,nv,stepD,ax,bad,we,w2,w5,cm,pn,edge,split6,split10]
         ·linarith only[un,ut,nb,so,ii,nv,an,stepD,ax,bad,w2,w5,cm,pn,edge,split7]
     ·rcases lt_or_ge (((k-r+w)/8)) (3) with split4|split4
      ·rcases lt_or_ge ((g/32)) (1) with split5|split5
       ·rcases lt_or_ge (k) (9) with split6|split6
        ·linarith only[nb,so,nv,hiv,split2,split6]
        ·rcases lt_or_ge (i) (1) with split7|split7
         ·rcases lt_or_ge ((a/2)) (1) with split8|split8
          ·linarith only[nb,so,nv,stepD,ax,we,cm,cdiv,split2,split4,split5,split7,split8]
          ·linarith only[un,ut,nb,so,nv,en,cz,stepD,ax,bad,gh,src,we,pn,split4,split8]
         ·linarith only[un,ut,cz,stepD,ax,hv,bad,src,we,cm,pn,split2,split4,split6,split7]
       ·linarith only[un,ut,nb,so,ii,nv,an,en,stepD,ax,bad,we,cdiv,pn,edge,split4,split5]
      ·rcases lt_or_ge ((g/32)) (1) with split5|split5
       ·rcases lit0 with lit0|lit0|lit0
        ·rcases fixed with fixed|fixed
         ·linarith only[fixed,lit0]
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[fixed67,lit0]
          ·rcases lt_or_ge ((T/4)) (1) with split9|split9
           ·rcases lt_or_ge (u) (1) with split10|split10
            ·linarith only[tu,lit0,split9,split10]
            ·linarith only[ut,ii,en,stepD,ax,hv,bad,we,cm,cdiv,au,fixed,edge,split4,split5,split10]
           ·linarith only[un,ii,en,stepD,ax,hv,bad,we,w2,cm,cdiv,tu,fixed67,edge,split4,split5,split9]
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·rcases fixed with fixed|fixed
          ·linarith only[fixed,lit2]
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[fixed67,lit2]
           ·rcases lt_or_ge ((T/4)) (1) with split10|split10
            ·rcases lt_or_ge (u) (1) with split11|split11
             ·linarith only[tu,lit2,split10,split11]
             ·linarith only[ut,ii,en,stepD,ax,hv,bad,we,cm,cdiv,au,fixed,edge,split4,split5,split11]
            ·linarith only[un,ii,en,stepD,ax,hv,bad,we,w2,cm,cdiv,tu,fixed67,edge,split4,split5,split10]
         ·rcases lt_or_ge (i) (1) with split8|split8
          ·rcases lt_or_ge (w) (24) with split9|split9
           ·rcases lt_or_ge (w) (23) with split10|split10
            ·rcases lt_or_ge (w) (22) with split11|split11
             ·rcases lt_or_ge (p) (35) with split12|split12
              ·linarith only[an,stepD,lit0,split4,split8,split11,split12]
              ·rcases lt_or_ge (((k-r+w)/8)) (4) with split13|split13
               ·rcases lt_or_ge (k) (15) with split14|split14
                ·rcases fixed with fixed|fixed
                 ·rcases lt_or_ge (e) (1) with split16|split16
                  ·rcases lt_or_ge (((r-e)/2)) (6) with split17|split17
                   ·linarith only[an,stepR,gh,we,split11,split16,split17]
                   ·linarith only[un,ut,ii,cz,stepR,stepD,ax,hv,bad,src,we,cm,split4,split11,split12,split17]
                  ·rcases lt_or_ge ((a/2)) (0) with split17|split17
                   ·linarith only[an,ax,split17]
                   ·linarith only[un,ut,ii,an,cz,stepD,hv,bad,gh,we,split4,split11,split12,split16,split17]
                 ·linarith only[un,ut,ii,an,cz,stepD,ax,hv,bad,gh,src,we,fixed,split4,split11]
                ·linarith only[un,ut,ii,an,en,cz,ax,hv,bad,w2,lit0,split11,split14]
               ·linarith only[un,ut,ii,an,en,cz,stepD,ax,bad,we,w2,lit0,edge,split11,split13]
             ·rcases lt_or_ge (e) (1) with split12|split12
              ·rcases lit10 with lit10|lit10|lit10|lit10
               ·linarith only[ut,ii,stepD,ax,hv,bad,we,cm,cdiv,lit0,lit10,lit2,split4,split5,split11,split12]
               ·linarith only[we,cm,cdiv,lit10,lit2,split5,split11,split12]
               ·rcases lt_or_ge (p) (30) with split14|split14
                ·linarith only[stepD,we,cm,cdiv,lit10,lit2,split4,split5,split8,split10,split12,split14]
                ·rcases lt_or_ge (((k-r+w)/8)) (4) with split15|split15
                 ·rcases lt_or_ge (k) (15) with split16|split16
                  ·rcases fixed with fixed|fixed
                   ·rcases lt_or_ge ((a/2)) (1) with split18|split18
                    ·linarith only[ax,we,cm,cdiv,lit2,split5,split11,split12,split18]
                    ·linarith only[un,ut,ii,cz,stepD,ax,hv,bad,lit2,split4,split10,split12,split14,split18]
                   ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit2,split4,split5,split11,split12]
                  ·linarith only[un,ut,ii,an,en,stepD,ax,hv,bad,we,cm,lit10,split11,split15,split16]
                 ·linarith only[un,ut,ii,an,en,stepD,ax,bad,we,w2,cm,lit10,edge,split10,split15]
               ·rcases lt_or_ge (p) (40) with split14|split14
                ·linarith only[stepD,hv,we,cm,cdiv,lit10,lit2,split4,split5,split8,split10,split12,split14]
                ·rcases fixed with fixed|fixed
                 ·rcases lt_or_ge (k) (15) with split16|split16
                  ·rcases lt_or_ge ((a/2)) (1) with split17|split17
                   ·linarith only[ax,we,cm,cdiv,lit2,split5,split11,split12,split17]
                   ·linarith only[un,ut,ii,cz,stepD,ax,hv,bad,lit2,split4,split10,split12,split14,split17]
                  ·linarith only[un,ut,ii,ax,hv,bad,we,w2,cm,cdiv,lit10,edge,split5,split12,split16]
                 ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit2,split4,split5,split11,split12]
              ·rcases lt_or_ge (k) (14) with split13|split13
               ·linarith only[stepD,cm,cdiv,edge,split4,split5,split11,split13]
               ·rcases lt_or_ge (((k-r+w)/8)) (4) with split14|split14
                ·rcases lt_or_ge (k) (15) with split15|split15
                 ·rcases fixed with fixed|fixed
                  ·rcases lt_or_ge (p) (25) with split17|split17
                   ·linarith only[stepD,we,cm,cdiv,lit0,split4,split5,split8,split10,split13,split17]
                   ·rcases lt_or_ge (((r-e)/2)) (6) with split18|split18
                    ·linarith only[eu,stepR,stepD,split11,split13,split14,split18]
                    ·linarith only[un,ut,ii,cz,stepR,ax,hv,bad,we,cm,split10,split12,split13,split17,split18]
                  ·linarith only[un,ut,ii,an,stepD,ax,hv,bad,we,cm,fixed,split11,split12,split13,split14]
                 ·linarith only[un,ut,ii,an,stepD,ax,hv,bad,we,cm,lit0,split11,split12,split14,split15]
                ·linarith only[un,ut,ii,an,stepD,ax,bad,we,w2,cm,lit0,edge,split10,split12,split14]
            ·rcases lt_or_ge (p) (15) with split11|split11
             ·linarith only[eu,stepD,we,cm,cdiv,lit0,lit2,split4,split5,split8,split9,split11]
             ·rcases lt_or_ge ((a/2)) (2) with split12|split12
              ·linarith only[ax,we,cm,cdiv,edge,split5,split10,split12]
              ·linarith only[un,ut,ii,eu,cz,stepD,ax,hv,bad,lit2,split4,split9,split11,split12]
           ·linarith only[un,ut,ii,eu,stepD,ax,hv,bad,we,cm,cdiv,pn,lit2,split4,split5,split9]
          ·linarith only[un,ut,an,stepD,ax,hv,bad,src,we,cm,cdiv,pn,edge,split4,split5,split8]
         ·rcases lt_or_ge (e) (1) with split8|split8
          ·linarith only[ii,hv,lit2,split8]
          ·rcases lt_or_ge (w) (25) with split9|split9
           ·rcases lt_or_ge (i) (1) with split10|split10
            ·rcases lt_or_ge (p) (5) with split11|split11
             ·linarith only[stepD,we,cm,cdiv,lit0,edge,split4,split5,split9,split10,split11]
             ·rcases lt_or_ge (w) (24) with split12|split12
              ·rcases lt_or_ge (k) (14) with split13|split13
               ·linarith only[an,stepD,we,cm,cdiv,edge,split4,split5,split13]
               ·rcases lt_or_ge (k) (15) with split14|split14
                ·rcases fixed with fixed|fixed
                 ·rcases lt_or_ge (p) (15) with split16|split16
                  ·linarith only[stepD,we,cm,cdiv,lit0,split4,split5,split10,split12,split13,split16]
                  ·rcases lt_or_ge (w) (23) with split17|split17
                   ·rcases lt_or_ge (p) (25) with split18|split18
                    ·linarith only[stepD,we,cm,cdiv,lit0,split4,split5,split10,split13,split17,split18]
                    ·rcases lt_or_ge (w) (22) with split19|split19
                     ·rcases lt_or_ge (p) (35) with split20|split20
                      ·linarith only[an,stepD,lit0,split4,split10,split19,split20]
                      ·rcases lt_or_ge ((a/2)) (0) with split21|split21
                       ·linarith only[an,ax,split21]
                       ·linarith only[un,ut,ii,an,cz,hv,bad,gh,we,split8,split13,split19,split20,split21]
                     ·rcases lt_or_ge (((k-r+w)/8)) (4) with split20|split20
                      ·rcases lt_or_ge (((r-e)/2)) (6) with split21|split21
                       ·linarith only[eu,stepR,stepD,split13,split19,split20,split21]
                       ·linarith only[un,ut,ii,cz,stepR,ax,hv,bad,we,cm,split8,split13,split17,split18,split21]
                      ·linarith only[an,stepD,we,edge,split14,split17,split20]
                   ·rcases lt_or_ge (((k-r+w)/8)) (4) with split18|split18
                    ·rcases lt_or_ge ((a/2)) (2) with split19|split19
                     ·linarith only[stepD,ax,we,cm,cdiv,split5,split13,split17,split18,split19]
                     ·linarith only[un,ut,ii,cz,ax,hv,bad,gh,we,lit0,split8,split12,split13,split19]
                    ·linarith only[an,stepD,we,edge,split12,split14,split18]
                 ·linarith only[un,ut,ii,ax,hv,bad,we,w2,cm,cdiv,fixed,edge,split5,split8,split13]
                ·linarith only[un,ut,ii,ax,hv,bad,we,w2,cm,cdiv,lit0,edge,split5,split8,split14]
              ·rcases lt_or_ge ((a/2)) (3) with split13|split13
               ·linarith only[ax,we,cm,cdiv,edge,split5,split12,split13]
               ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,cm,edge,split4,split8,split9,split11,split13]
            ·linarith only[eu,hv,lit2,split10]
           ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,cm,cdiv,pn,edge,split4,split5,split8,split9]
         ·rcases lt_or_ge (w) (22) with split8|split8
          ·linarith only[un,ut,ii,an,cz,stepD,ax,hv,bad,gh,src,we,lit2,split4,split8]
          ·rcases lt_or_ge (k) (14) with split9|split9
           ·linarith only[stepD,cm,cdiv,edge,split4,split5,split8,split9]
           ·rcases lt_or_ge (((k-r+w)/8)) (4) with split10|split10
            ·linarith only[un,ut,ii,an,stepD,ax,hv,bad,src,we,cm,lit2,split8,split9,split10]
            ·linarith only[un,ut,ii,en,stepD,ax,hv,bad,we,w2,cm,cdiv,lit2,edge,split5,split10]
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·rcases fixed with fixed|fixed
          ·linarith only[fixed,lit10]
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[fixed67,lit10]
           ·rcases lt_or_ge ((T/4)) (1) with split10|split10
            ·rcases lt_or_ge (u) (1) with split11|split11
             ·linarith only[tu,lit10,split10,split11]
             ·linarith only[ut,ii,en,stepD,ax,hv,bad,we,cm,cdiv,au,fixed,edge,split4,split5,split11]
            ·linarith only[un,ii,en,stepD,ax,hv,bad,we,w2,cm,cdiv,tu,fixed67,edge,split4,split5,split10]
         ·rcases lt_or_ge (k) (14) with split8|split8
          ·linarith only[an,stepD,we,cm,cdiv,edge,split4,split5,split8]
          ·rcases lt_or_ge (i) (1) with split9|split9
           ·rcases fixed with fixed|fixed
            ·rcases lt_or_ge (((k-r+w)/8)) (4) with split11|split11
             ·rcases lt_or_ge (w) (22) with split12|split12
              ·rcases lt_or_ge (k) (15) with split13|split13
               ·rcases lt_or_ge (p) (35) with split14|split14
                ·linarith only[eu,stepD,hv,gh,we,lit0,split4,split8,split9,split12,split14]
                ·rcases lt_or_ge (e) (1) with split15|split15
                 ·rcases lt_or_ge (p) (55) with split16|split16
                  ·linarith only[stepD,hv,gh,we,lit0,split4,split8,split9,split12,split15,split16]
                  ·rcases lt_or_ge (((r-e)/2)) (6) with split17|split17
                   ·linarith only[an,stepR,gh,we,split12,split15,split17]
                   ·linarith only[un,ut,ii,cz,stepR,ax,hv,bad,src,we,cm,split8,split12,split16,split17]
                 ·rcases lt_or_ge ((a/2)) (0) with split16|split16
                  ·linarith only[an,ax,split16]
                  ·linarith only[un,ut,ii,an,cz,hv,bad,gh,we,split8,split12,split14,split15,split16]
               ·linarith only[un,ut,ii,an,eu,cz,ax,hv,bad,w2,lit0,split12,split13]
              ·linarith only[stepD,we,cm,cdiv,lit10,split5,split8,split11,split12]
             ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,lit0,edge,split5,split11]
            ·rcases lt_or_ge (((k-r+w)/8)) (4) with split11|split11
             ·linarith only[un,ut,ii,an,en,cz,stepD,ax,hv,bad,we,cm,fixed,split8,split11]
             ·linarith only[un,ut,ii,en,stepD,ax,hv,bad,we,w2,cm,cdiv,fixed,edge,split5,split11]
           ·linarith only[un,ut,an,eu,ax,hv,bad,we,cm,cdiv,lit0,edge,split5,split8,split9]
         ·rcases lt_or_ge (i) (1) with split8|split8
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·rcases fixed with fixed|fixed
            ·linarith only[fixed,lit2]
            ·rcases fixed67 with fixed67|fixed67
             ·linarith only[fixed67,lit2]
             ·rcases lt_or_ge ((T/4)) (1) with split12|split12
              ·rcases lt_or_ge (u) (1) with split13|split13
               ·linarith only[tu,lit2,split12,split13]
               ·linarith only[ut,ii,en,stepD,ax,hv,bad,we,cm,cdiv,au,fixed,edge,split4,split5,split13]
              ·linarith only[un,ii,en,stepD,ax,hv,bad,we,w2,cm,cdiv,tu,fixed67,edge,split4,split5,split12]
           ·rcases lt_or_ge (e) (1) with split10|split10
            ·rcases lt_or_ge (w) (23) with split11|split11
             ·rcases lt_or_ge (w) (22) with split12|split12
              ·rcases lt_or_ge (p) (55) with split13|split13
               ·linarith only[an,stepD,hv,gh,src,we,lit0,split4,split10,split12,split13]
               ·rcases lt_or_ge (((k-r+w)/8)) (4) with split14|split14
                ·rcases lt_or_ge (k) (15) with split15|split15
                 ·rcases lt_or_ge (((r-e)/2)) (6) with split16|split16
                  ·linarith only[an,stepR,gh,we,edge,split10,split16]
                  ·linarith only[un,ut,ii,cz,stepR,stepD,ax,hv,bad,src,we,cm,split4,split12,split13,split16]
                 ·linarith only[un,ut,ii,an,cz,ax,hv,bad,w2,lit0,split10,split12,split15]
                ·linarith only[un,ut,ii,nv,an,en,cz,stepD,ax,bad,w2,lit10,split12,split14]
              ·rcases lt_or_ge (p) (35) with split13|split13
               ·linarith only[stepD,hv,we,cm,cdiv,lit0,lit2,split4,split5,split8,split10,split11,split13]
               ·rcases fixed with fixed|fixed
                ·rcases lt_or_ge (k) (15) with split15|split15
                 ·rcases lt_or_ge ((a/2)) (1) with split16|split16
                  ·linarith only[ax,we,cm,cdiv,lit2,split5,split10,split12,split16]
                  ·linarith only[un,ut,ii,cz,stepD,ax,hv,bad,lit2,split4,split10,split11,split13,split16]
                 ·linarith only[un,ut,ii,ax,hv,bad,we,cm,cdiv,lit0,lit2,split5,split10,split12,split15]
                ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit2,split4,split5,split10,split12]
             ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,cm,cdiv,lit0,lit2,split4,split5,split10,split11]
            ·rcases lt_or_ge (w) (24) with split11|split11
             ·rcases lt_or_ge (w) (23) with split12|split12
              ·rcases lt_or_ge (w) (22) with split13|split13
               ·rcases lt_or_ge (p) (40) with split14|split14
                ·linarith only[an,stepD,lit10,split4,split8,split13,split14]
                ·rcases lt_or_ge (((k-r+w)/8)) (4) with split15|split15
                 ·rcases lt_or_ge (k) (15) with split16|split16
                  ·rcases lt_or_ge ((a/2)) (0) with split17|split17
                   ·linarith only[an,ax,split17]
                   ·linarith only[un,ut,ii,an,cz,stepD,hv,bad,gh,we,split4,split10,split13,split14,split17]
                  ·linarith only[un,ut,ii,an,cz,ax,hv,bad,w2,lit10,split10,split13,split16]
                 ·linarith only[un,ut,ii,nv,an,cz,stepD,ax,bad,w2,lit10,split10,split13,split15]
               ·rcases lt_or_ge (k) (14) with split14|split14
                ·linarith only[stepD,cm,cdiv,edge,split4,split5,split13,split14]
                ·rcases lt_or_ge (k) (15) with split15|split15
                 ·rcases fixed with fixed|fixed
                  ·rcases lt_or_ge (p) (30) with split17|split17
                   ·linarith only[stepD,we,cm,cdiv,lit10,split4,split5,split8,split12,split14,split17]
                   ·rcases lt_or_ge (((k-r+w)/8)) (4) with split18|split18
                    ·rcases lt_or_ge (((r-e)/2)) (6) with split19|split19
                     ·linarith only[eu,stepR,stepD,split13,split14,split18,split19]
                     ·linarith only[un,ut,ii,cz,stepR,ax,hv,bad,we,cm,split10,split12,split14,split17,split19]
                    ·linarith only[an,stepD,we,edge,split12,split15,split18]
                  ·linarith only[un,ut,ii,ax,hv,bad,we,cm,cdiv,fixed,edge,split5,split10,split13,split14]
                 ·linarith only[un,ut,ii,an,ax,hv,bad,we,w2,cm,lit10,split10,split12,split15]
              ·rcases lt_or_ge (p) (20) with split13|split13
               ·linarith only[eu,stepD,we,cm,cdiv,lit10,lit2,split4,split5,split8,split11,split13]
               ·rcases lt_or_ge ((a/2)) (2) with split14|split14
                ·linarith only[ax,we,cm,cdiv,edge,split5,split12,split14]
                ·linarith only[un,ut,ii,eu,cz,stepD,ax,hv,bad,lit2,split4,split11,split13,split14]
             ·linarith only[un,ut,ii,eu,stepD,ax,hv,bad,we,cm,cdiv,lit10,lit2,split4,split5,split11]
           ·rcases lt_or_ge (e) (1) with split10|split10
            ·linarith only[ii,hv,lit2,split10]
            ·rcases lt_or_ge (w) (24) with split11|split11
             ·rcases lt_or_ge (k) (14) with split12|split12
              ·linarith only[an,stepD,we,cm,cdiv,edge,split4,split5,split12]
              ·rcases lt_or_ge (k) (15) with split13|split13
               ·rcases fixed with fixed|fixed
                ·rcases lt_or_ge (p) (40) with split15|split15
                 ·rcases lt_or_ge (w) (22) with split16|split16
                  ·linarith only[an,stepD,lit10,split4,split8,split15,split16]
                  ·rcases lt_or_ge (p) (30) with split17|split17
                   ·rcases lt_or_ge (w) (23) with split18|split18
                    ·linarith only[stepD,we,cm,cdiv,lit10,split4,split5,split8,split12,split17,split18]
                    ·rcases lt_or_ge (p) (20) with split19|split19
                     ·linarith only[stepD,we,cm,cdiv,lit10,split4,split5,split8,split11,split12,split19]
                     ·rcases lt_or_ge (((k-r+w)/8)) (4) with split20|split20
                      ·rcases lt_or_ge ((a/2)) (2) with split21|split21
                       ·linarith only[stepD,ax,we,cm,cdiv,split5,split12,split18,split20,split21]
                       ·linarith only[un,ut,ii,cz,ax,hv,bad,gh,we,lit10,split10,split11,split12,split21]
                      ·linarith only[an,stepD,we,edge,split11,split13,split20]
                   ·rcases lt_or_ge (((k-r+w)/8)) (4) with split18|split18
                    ·rcases lt_or_ge (((r-e)/2)) (6) with split19|split19
                     ·linarith only[eu,stepR,stepD,split12,split16,split18,split19]
                     ·linarith only[un,ut,ii,cz,stepR,ax,hv,bad,we,cm,split10,split11,split12,split17,split19]
                    ·linarith only[an,stepD,we,edge,split11,split13,split18]
                 ·rcases lt_or_ge (((k-r+w)/8)) (4) with split16|split16
                  ·rcases lt_or_ge ((a/2)) (0) with split17|split17
                   ·linarith only[an,ax,split17]
                   ·rcases lt_or_ge (w) (22) with split18|split18
                    ·linarith only[un,ut,ii,an,cz,hv,bad,gh,we,lit10,split10,split12,split17,split18]
                    ·linarith only[un,ut,ii,cz,stepD,ax,hv,bad,we,cm,split10,split12,split15,split16,split18]
                  ·linarith only[an,stepD,we,edge,split11,split13,split16]
                ·linarith only[un,ut,ii,ax,hv,bad,we,w2,cm,cdiv,fixed,edge,split5,split10,split12]
               ·linarith only[un,ut,ii,ax,hv,bad,we,w2,cm,cdiv,lit10,edge,split5,split10,split13]
             ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,cm,cdiv,lit10,edge,split4,split5,split10,split11]
           ·rcases lt_or_ge (w) (22) with split10|split10
            ·linarith only[un,ut,ii,an,cz,stepD,ax,hv,bad,gh,src,we,lit2,split4,split10]
            ·rcases lt_or_ge (k) (14) with split11|split11
             ·linarith only[stepD,cm,cdiv,edge,split4,split5,split10,split11]
             ·rcases lt_or_ge (((k-r+w)/8)) (4) with split12|split12
              ·linarith only[un,ut,ii,an,stepD,ax,hv,bad,src,we,cm,lit2,split10,split11,split12]
              ·linarith only[un,ut,ii,en,stepD,ax,hv,bad,we,w2,cm,cdiv,lit2,edge,split5,split12]
          ·linarith only[un,ut,an,eu,stepD,ax,hv,bad,we,cm,cdiv,lit0,edge,split4,split5,split8]
         ·rcases lt_or_ge (k) (14) with split8|split8
          ·linarith only[an,stepD,we,cm,cdiv,edge,split4,split5,split8]
          ·rcases lt_or_ge (((k-r+w)/8)) (4) with split9|split9
           ·rcases lit2 with lit2|lit2|lit2|lit2
            ·linarith only[ut,ii,cz,stepD,ax,hv,bad,we,cm,pn,lit10,lit2,split8,split9]
            ·rcases lt_or_ge (i) (1) with split11|split11
             ·rcases lt_or_ge (e) (1) with split12|split12
              ·rcases lt_or_ge (w) (23) with split13|split13
               ·rcases lt_or_ge (k) (15) with split14|split14
                ·rcases fixed with fixed|fixed
                 ·rcases lt_or_ge (p) (40) with split16|split16
                  ·linarith only[stepD,hv,gh,we,lit10,split4,split8,split11,split12,split13,split16]
                  ·rcases lt_or_ge (w) (22) with split17|split17
                   ·rcases lt_or_ge (p) (60) with split18|split18
                    ·linarith only[stepD,hv,gh,we,lit10,split4,split8,split11,split12,split17,split18]
                    ·rcases lt_or_ge (((r-e)/2)) (6) with split19|split19
                     ·linarith only[an,stepR,gh,we,edge,split12,split19]
                     ·linarith only[un,ut,ii,cz,stepR,ax,hv,bad,src,we,cm,split8,split17,split18,split19]
                   ·rcases lt_or_ge ((a/2)) (1) with split18|split18
                    ·linarith only[stepD,ax,we,cm,cdiv,split5,split8,split9,split17,split18]
                    ·linarith only[un,ut,ii,cz,ax,hv,bad,lit2,split8,split12,split13,split16,split18]
                 ·linarith only[un,ut,ii,an,en,cz,stepD,ax,hv,bad,we,cm,fixed,split8,split9]
                ·linarith only[un,ut,ii,cz,stepD,ax,hv,bad,we,cm,lit10,split9,split12,split13,split14]
               ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,cm,cdiv,lit10,lit2,split4,split5,split12,split13]
              ·rcases lt_or_ge (k) (15) with split13|split13
               ·rcases fixed with fixed|fixed
                ·rcases lt_or_ge (w) (23) with split15|split15
                 ·rcases lt_or_ge (p) (20) with split16|split16
                  ·linarith only[eu,stepD,hv,gh,we,lit10,split4,split8,split11,split15,split16]
                  ·rcases lt_or_ge (w) (22) with split17|split17
                   ·rcases lt_or_ge (p) (40) with split18|split18
                    ·linarith only[eu,stepD,hv,gh,we,lit10,split4,split8,split11,split17,split18]
                    ·rcases lt_or_ge ((a/2)) (0) with split19|split19
                     ·linarith only[an,ax,split19]
                     ·linarith only[un,ut,ii,an,cz,hv,bad,gh,we,split8,split12,split17,split18,split19]
                   ·rcases lt_or_ge ((a/2)) (1) with split18|split18
                    ·linarith only[stepD,ax,we,cm,cdiv,split5,split8,split9,split17,split18]
                    ·linarith only[un,ut,ii,cz,ax,hv,bad,gh,we,split8,split12,split15,split16,split18]
                 ·rcases lt_or_ge ((a/2)) (2) with split16|split16
                  ·linarith only[stepD,ax,we,cm,cdiv,split5,split8,split9,split15,split16]
                  ·linarith only[un,ut,ii,eu,stepD,hv,bad,we,cm,cdiv,pn,lit2,split5,split8,split9,split16]
                ·linarith only[un,ut,ii,an,cz,stepD,ax,hv,bad,we,cm,fixed,split8,split9,split12]
               ·linarith only[un,ut,ii,eu,stepD,ax,hv,bad,we,w5,cm,lit10,lit2,split9,split13]
             ·linarith only[un,ut,eu,stepD,ax,hv,bad,we,cm,pn,lit10,edge,split8,split9,split11]
            ·rcases lt_or_ge (e) (1) with split11|split11
             ·linarith only[ii,hv,lit2,split11]
             ·rcases lt_or_ge (i) (1) with split12|split12
              ·rcases lt_or_ge (k) (15) with split13|split13
               ·rcases fixed with fixed|fixed
                ·rcases lt_or_ge (w) (23) with split15|split15
                 ·rcases lt_or_ge (p) (20) with split16|split16
                  ·linarith only[eu,stepD,hv,gh,we,lit10,split4,split8,split12,split15,split16]
                  ·rcases lt_or_ge (w) (22) with split17|split17
                   ·rcases lt_or_ge (p) (40) with split18|split18
                    ·linarith only[eu,stepD,hv,gh,we,lit10,split4,split8,split12,split17,split18]
                    ·rcases lt_or_ge ((a/2)) (0) with split19|split19
                     ·linarith only[an,ax,split19]
                     ·linarith only[un,ut,ii,an,cz,hv,bad,gh,we,split8,split11,split17,split18,split19]
                   ·rcases lt_or_ge ((a/2)) (1) with split18|split18
                    ·linarith only[stepD,ax,we,cm,cdiv,split5,split8,split9,split17,split18]
                    ·linarith only[un,ut,ii,cz,ax,hv,bad,gh,we,split8,split11,split15,split16,split18]
                 ·rcases lt_or_ge ((a/2)) (2) with split16|split16
                  ·linarith only[stepD,ax,we,cm,cdiv,split5,split8,split9,split15,split16]
                  ·rcases lt_or_ge (((r-e)/2)) (7) with split17|split17
                   ·linarith only[un,ut,ii,eu,cz,stepR,stepD,hv,bad,pn,split8,split9,split16,split17]
                   ·linarith only[un,ut,ii,stepR,ax,hv,bad,we,cm,cdiv,pn,edge,split5,split8,split11,split17]
                ·linarith only[un,ut,ii,an,cz,stepD,ax,hv,bad,we,cm,fixed,split8,split9,split11]
               ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,w5,cm,pn,lit10,edge,split9,split13]
              ·linarith only[eu,hv,lit2,split12]
            ·linarith only[un,ut,ii,an,cz,stepD,ax,hv,bad,src,we,cm,lit2,split8,split9]
           ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,lit10,edge,split5,split9]
       ·rcases lt_or_ge ((a/2)) (0) with split6|split6
        ·linarith only[an,ax,split6]
        ·linarith only[un,ut,nb,so,ii,an,en,bad,we,w2,cm,cdiv,pn,edge,split5,split6]
     ·rcases lt_or_ge (((k-r+w)/8)) (3) with split4|split4
      ·rcases lt_or_ge (i) (1) with split5|split5
       ·rcases lt_or_ge (e) (1) with split6|split6
        ·rcases lt_or_ge ((g/32)) (1) with split7|split7
         ·rcases lt_or_ge ((a/4)) (1) with split8|split8
          ·linarith only[nb,so,nv,stepD,we,cm,cdiv,edge,split2,split4,split5,split7,split8]
          ·linarith only[un,ut,nb,so,nv,en,cz,stepD,ax,bad,gh,src,we,pn,edge,split4,split8]
         ·linarith only[un,ut,nb,so,ii,nv,an,en,stepD,ax,bad,w2,cdiv,pn,split4,split7]
        ·rcases lt_or_ge ((g/32)) (1) with split7|split7
         ·rcases lt_or_ge ((a/4)) (1) with split8|split8
          ·linarith only[nb,so,nv,stepD,we,cm,cdiv,edge,split2,split4,split5,split7,split8]
          ·linarith only[un,ut,nb,so,nv,cz,stepD,ax,bad,gh,we,pn,edge,split4,split5,split6,split8]
         ·linarith only[un,ut,nb,so,ii,nv,an,stepD,ax,bad,w2,cdiv,pn,split4,split6,split7]
       ·rcases lt_or_ge ((g/32)) (1) with split6|split6
        ·rcases lt_or_ge (k) (9) with split7|split7
         ·linarith only[nb,so,nv,hiv,split2,split7]
         ·linarith only[un,ut,cz,stepD,ax,hv,bad,src,we,cm,pn,split2,split4,split5,split7]
        ·linarith only[un,ut,nb,so,nv,an,en,stepD,ax,bad,w2,cdiv,pn,split4,split5,split6]
      ·rcases lt_or_ge ((g/32)) (1) with split5|split5
       ·rcases lit0 with lit0|lit0|lit0
        ·rcases fixed with fixed|fixed
         ·linarith only[fixed,lit0]
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[fixed67,lit0]
          ·rcases lt_or_ge ((T/4)) (1) with split9|split9
           ·rcases lt_or_ge (k) (14) with split10|split10
            ·rcases lt_or_ge (u) (1) with split11|split11
             ·linarith only[tu,lit0,split9,split11]
             ·rcases lt_or_ge (i) (1) with split12|split12
              ·linarith only[nv,stepD,src,we,w5,cm,cdiv,au,split4,split5,split10,split11,split12]
              ·linarith only[ut,stepD,ax,hv,bad,src,we,w5,cm,cdiv,au,fixed67,split4,split5,split11,split12]
            ·rcases lt_or_ge (u) (1) with split11|split11
             ·linarith only[tu,lit0,split9,split11]
             ·linarith only[ut,ii,en,ax,hv,bad,we,w5,cm,cdiv,au,fixed,split5,split10,split11]
           ·rcases lt_or_ge ((T/4)) (2) with split10|split10
            ·rcases lt_or_ge (((r-e)/2)) (6) with split11|split11
             ·rcases lt_or_ge (e) (1) with split12|split12
              ·linarith only[nv,an,stepR,gh,src,we,w2,split11,split12]
              ·linarith only[un,ii,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,tu,fixed67,split4,split5,split9,split12]
             ·rcases lt_or_ge (w) (23) with split12|split12
              ·linarith only[un,ii,an,en,stepR,stepD,ax,hv,bad,we,cm,tu,fixed67,split4,split9,split11,split12]
              ·rcases lt_or_ge (u) (1) with split13|split13
               ·rcases lt_or_ge (k) (14) with split14|split14
                ·linarith only[un,nv,stepR,stepD,ax,bad,src,we,w5,cm,cdiv,tu,fixed67,split4,split5,split9,split11,split14]
                ·linarith only[un,ii,en,stepR,ax,hv,bad,we,w5,cm,cdiv,tu,fixed67,split5,split9,split11,split14]
               ·linarith only[ii,stepD,ax,hv,bad,src,we,w5,cm,cdiv,au,tu,fixed67,split4,split5,split9,split13]
            ·linarith only[un,ii,en,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,tu,fixed67,split4,split5,split10]
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·rcases fixed with fixed|fixed
          ·linarith only[fixed,lit2]
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[fixed67,lit2]
           ·rcases lt_or_ge ((T/4)) (1) with split10|split10
            ·rcases lt_or_ge (k) (14) with split11|split11
             ·rcases lt_or_ge (u) (1) with split12|split12
              ·linarith only[tu,lit2,split10,split12]
              ·rcases lt_or_ge (i) (1) with split13|split13
               ·linarith only[nv,stepD,src,we,w5,cm,cdiv,au,split4,split5,split11,split12,split13]
               ·linarith only[ut,stepD,ax,hv,bad,src,we,w5,cm,cdiv,au,fixed67,split4,split5,split12,split13]
             ·rcases lt_or_ge (u) (1) with split12|split12
              ·linarith only[tu,lit2,split10,split12]
              ·linarith only[ut,ii,en,ax,hv,bad,we,w5,cm,cdiv,au,fixed,split5,split11,split12]
            ·rcases lt_or_ge ((T/4)) (2) with split11|split11
             ·rcases lt_or_ge (((r-e)/2)) (6) with split12|split12
              ·rcases lt_or_ge (e) (1) with split13|split13
               ·linarith only[nv,an,stepR,gh,src,we,w2,split12,split13]
               ·linarith only[un,ii,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,tu,fixed67,split4,split5,split10,split13]
              ·rcases lt_or_ge (w) (23) with split13|split13
               ·linarith only[un,ii,an,en,stepR,stepD,ax,hv,bad,we,cm,tu,fixed67,split4,split10,split12,split13]
               ·rcases lt_or_ge (u) (1) with split14|split14
                ·rcases lt_or_ge (k) (14) with split15|split15
                 ·linarith only[un,nv,stepR,stepD,ax,bad,src,we,w5,cm,cdiv,tu,fixed67,split4,split5,split10,split12,split15]
                 ·linarith only[un,ii,en,stepR,ax,hv,bad,we,w5,cm,cdiv,tu,fixed67,split5,split10,split12,split15]
                ·linarith only[ii,stepD,ax,hv,bad,src,we,w5,cm,cdiv,au,tu,fixed67,split4,split5,split10,split14]
             ·linarith only[un,ii,en,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,tu,lit0,split4,split5,split11]
         ·rcases lt_or_ge (w) (22) with split8|split8
          ·rcases lt_or_ge (i) (1) with split9|split9
           ·rcases lt_or_ge (p) (35) with split10|split10
            ·linarith only[an,stepD,lit0,split4,split8,split9,split10]
            ·rcases lt_or_ge (((k-r+w)/8)) (4) with split11|split11
             ·rcases lt_or_ge (k) (15) with split12|split12
              ·rcases fixed with fixed|fixed
               ·rcases lt_or_ge (e) (1) with split14|split14
                ·rcases lt_or_ge (((r-e)/2)) (6) with split15|split15
                 ·linarith only[an,stepR,gh,we,split8,split14,split15]
                 ·linarith only[un,ut,ii,cz,stepR,stepD,ax,hv,bad,src,we,cm,split4,split8,split10,split15]
                ·rcases lt_or_ge ((a/2)) (0) with split15|split15
                 ·linarith only[an,ax,split15]
                 ·linarith only[un,ut,ii,an,cz,stepD,hv,bad,gh,we,split4,split8,split10,split14,split15]
               ·linarith only[un,ut,ii,an,cz,stepD,ax,hv,bad,gh,src,we,fixed,split4,split8]
              ·linarith only[un,ut,ii,an,en,cz,ax,hv,bad,w2,lit0,split8,split12]
             ·linarith only[un,ut,ii,nv,an,cz,stepD,ax,bad,w2,lit0,lit2,split8,split11]
           ·linarith only[un,ut,an,cz,stepD,ax,hv,bad,gh,src,we,pn,split4,split8,split9]
          ·rcases lt_or_ge (i) (1) with split9|split9
           ·rcases lt_or_ge (w) (24) with split10|split10
            ·rcases lt_or_ge (w) (23) with split11|split11
             ·rcases lt_or_ge (e) (1) with split12|split12
              ·rcases lit10 with lit10|lit10|lit10|lit10
               ·linarith only[ut,ii,stepD,ax,hv,bad,we,cm,cdiv,lit0,lit10,lit2,split4,split5,split8,split12]
               ·linarith only[we,cm,cdiv,lit10,lit2,split5,split8,split12]
               ·rcases lt_or_ge (p) (30) with split14|split14
                ·linarith only[stepD,we,cm,cdiv,lit10,lit2,split4,split5,split9,split11,split12,split14]
                ·rcases lt_or_ge (((k-r+w)/8)) (4) with split15|split15
                 ·rcases lt_or_ge (k) (15) with split16|split16
                  ·rcases fixed with fixed|fixed
                   ·rcases lt_or_ge ((a/4)) (1) with split18|split18
                    ·linarith only[we,cm,cdiv,lit2,edge,split5,split8,split12,split18]
                    ·linarith only[un,ut,ii,cz,stepD,ax,hv,bad,gh,src,we,edge,split4,split11,split14,split18]
                   ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit2,split4,split5,split8,split12]
                  ·linarith only[un,ut,ii,an,en,stepD,ax,hv,bad,we,cm,lit10,split8,split15,split16]
                 ·linarith only[un,ut,ii,nv,an,cz,stepD,ax,bad,w2,lit10,lit2,split11,split15]
               ·rcases lt_or_ge (p) (40) with split14|split14
                ·linarith only[stepD,hv,we,cm,cdiv,lit10,lit2,split4,split5,split9,split11,split12,split14]
                ·rcases fixed with fixed|fixed
                 ·rcases lt_or_ge (k) (15) with split16|split16
                  ·rcases lt_or_ge ((a/4)) (1) with split17|split17
                   ·linarith only[we,cm,cdiv,lit2,edge,split5,split8,split12,split17]
                   ·linarith only[un,ut,ii,cz,stepD,ax,hv,bad,gh,src,we,edge,split4,split11,split14,split17]
                  ·linarith only[un,ut,ii,ax,hv,bad,we,w2,cm,cdiv,lit10,lit2,split5,split12,split16]
                 ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit2,split4,split5,split8,split12]
              ·rcases lt_or_ge (k) (14) with split13|split13
               ·linarith only[stepD,w5,cm,cdiv,split4,split5,split8,split9,split12,split13]
               ·rcases lt_or_ge (((k-r+w)/8)) (4) with split14|split14
                ·rcases lt_or_ge (k) (15) with split15|split15
                 ·rcases fixed with fixed|fixed
                  ·rcases lt_or_ge (p) (25) with split17|split17
                   ·linarith only[stepD,we,cm,cdiv,lit0,split4,split5,split9,split11,split13,split17]
                   ·rcases lt_or_ge ((a/4)) (1) with split18|split18
                    ·linarith only[stepD,we,cm,cdiv,edge,split5,split8,split13,split14,split18]
                    ·linarith only[un,ut,ii,cz,ax,hv,bad,gh,we,edge,split11,split12,split13,split17,split18]
                  ·linarith only[un,ut,ii,an,stepD,ax,hv,bad,we,cm,fixed,split8,split12,split13,split14]
                 ·linarith only[un,ut,ii,an,stepD,ax,hv,bad,we,cm,lit0,split8,split12,split14,split15]
                ·linarith only[un,ut,ii,nv,an,stepD,ax,bad,w2,w5,cm,lit0,split11,split12,split14]
             ·rcases lt_or_ge (k) (15) with split12|split12
              ·rcases fixed with fixed|fixed
               ·rcases lt_or_ge (p) (15) with split14|split14
                ·linarith only[eu,stepD,we,cm,cdiv,lit0,lit2,split4,split5,split9,split10,split14]
                ·rcases lt_or_ge ((a/2)) (2) with split15|split15
                 ·linarith only[ax,we,w5,cm,cdiv,lit2,split5,split9,split11,split15]
                 ·linarith only[un,ut,ii,eu,cz,stepD,ax,hv,bad,lit2,split4,split10,split14,split15]
               ·linarith only[un,ut,ii,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit2,split4,split5,split11]
              ·linarith only[un,ut,ii,ax,hv,bad,we,w5,cm,cdiv,lit0,lit2,split5,split11,split12]
            ·linarith only[un,ut,ii,eu,stepD,ax,hv,bad,we,cm,cdiv,pn,lit2,split4,split5,split10]
           ·linarith only[un,ut,eu,stepD,ax,hv,bad,we,cm,cdiv,pn,lit2,split4,split5,split8,split9]
         ·rcases lt_or_ge (i) (1) with split8|split8
          ·rcases lt_or_ge (e) (1) with split9|split9
           ·linarith only[ii,hv,lit2,split9]
           ·rcases lt_or_ge (w) (25) with split10|split10
            ·rcases lt_or_ge (p) (5) with split11|split11
             ·linarith only[stepD,we,w5,cm,cdiv,lit0,split4,split5,split8,split9,split10,split11]
             ·rcases lt_or_ge (w) (24) with split12|split12
              ·rcases lt_or_ge (k) (14) with split13|split13
               ·linarith only[nv,stepD,w2,w5,cm,cdiv,split4,split5,split8,split9,split13]
               ·rcases lt_or_ge (k) (15) with split14|split14
                ·rcases fixed with fixed|fixed
                 ·rcases lt_or_ge (p) (15) with split16|split16
                  ·linarith only[stepD,we,cm,cdiv,lit0,split4,split5,split8,split12,split13,split16]
                  ·rcases lt_or_ge (w) (23) with split17|split17
                   ·rcases lt_or_ge (p) (25) with split18|split18
                    ·linarith only[stepD,we,cm,cdiv,lit0,split4,split5,split8,split13,split17,split18]
                    ·rcases lt_or_ge (w) (22) with split19|split19
                     ·rcases lt_or_ge (p) (35) with split20|split20
                      ·linarith only[an,stepD,lit0,split4,split8,split19,split20]
                      ·rcases lt_or_ge ((a/2)) (0) with split21|split21
                       ·linarith only[an,ax,split21]
                       ·linarith only[un,ut,ii,an,cz,hv,bad,gh,we,split9,split13,split19,split20,split21]
                     ·rcases lt_or_ge (((k-r+w)/8)) (4) with split20|split20
                      ·rcases lt_or_ge ((a/4)) (1) with split21|split21
                       ·linarith only[stepD,we,cm,cdiv,edge,split5,split13,split19,split20,split21]
                       ·linarith only[un,ut,ii,cz,ax,hv,bad,gh,we,edge,split9,split13,split17,split18,split21]
                      ·linarith only[nv,stepD,w2,split8,split14,split17,split20]
                   ·rcases lt_or_ge (((k-r+w)/8)) (4) with split18|split18
                    ·rcases lt_or_ge ((a/2)) (2) with split19|split19
                     ·linarith only[stepD,ax,we,cm,cdiv,split5,split13,split17,split18,split19]
                     ·linarith only[un,ut,ii,cz,ax,hv,bad,gh,we,lit0,split9,split12,split13,split19]
                    ·linarith only[nv,stepD,w2,split8,split12,split14,split18]
                 ·linarith only[un,ut,ii,ax,hv,bad,we,w2,w5,cm,cdiv,fixed,split5,split9,split13]
                ·linarith only[un,ut,ii,ax,hv,bad,we,w2,w5,cm,cdiv,lit0,split5,split9,split14]
              ·rcases lt_or_ge (((k-r+w)/8)) (4) with split13|split13
               ·rcases lt_or_ge (k) (15) with split14|split14
                ·rcases fixed with fixed|fixed
                 ·rcases lt_or_ge ((a/4)) (2) with split16|split16
                  ·linarith only[we,w5,cm,cdiv,edge,split5,split8,split9,split12,split16]
                  ·linarith only[un,ut,ii,cz,stepD,ax,hv,bad,gh,we,edge,split4,split9,split10,split11,split16]
                 ·linarith only[un,ut,stepD,ax,hv,bad,we,w5,cm,cdiv,fixed,split4,split5,split8,split9,split12]
                ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,cm,lit0,split9,split11,split12,split13,split14]
               ·linarith only[un,ut,ii,nv,an,stepD,ax,bad,w2,w5,cm,lit0,split9,split10,split13]
            ·linarith only[un,ut,stepD,ax,hv,bad,we,w5,cm,cdiv,pn,split4,split5,split8,split9,split10]
          ·linarith only[eu,hv,lit2,split8]
         ·rcases lt_or_ge (w) (23) with split8|split8
          ·rcases lt_or_ge (w) (22) with split9|split9
           ·linarith only[un,ut,ii,an,cz,stepD,ax,hv,bad,gh,src,we,lit2,split4,split9]
           ·rcases lt_or_ge (k) (13) with split10|split10
            ·linarith only[nv,hiv,stepD,w2,split4,split8,split10]
            ·rcases lt_or_ge (i) (1) with split11|split11
             ·rcases lt_or_ge (((k-r+w)/8)) (4) with split12|split12
              ·rcases lt_or_ge (k) (14) with split13|split13
               ·rcases lt_or_ge (u) (1) with split14|split14
                ·rcases lt_or_ge ((T/4)) (2) with split15|split15
                 ·rcases lt_or_ge ((a/2)) (1) with split16|split16
                  ·rcases lt_or_ge (((r-e)/2)) (6) with split17|split17
                   ·linarith only[eu,stepR,w5,cm,cdiv,split5,split9,split11,split17]
                   ·linarith only[en,stepR,stepD,split4,split8,split13,split17]
                  ·linarith only[stepD,ax,gh,we,split4,split8,split13,split16]
                 ·linarith only[un,ii,an,en,ax,hv,bad,we,w2,cm,tu,lit2,split8,split10,split15]
                ·linarith only[nv,stepD,gh,we,au,split4,split8,split13,split14]
               ·linarith only[un,ut,ii,an,en,stepD,ax,hv,bad,we,cm,lit2,split9,split12,split13]
              ·linarith only[un,ut,ii,nv,an,en,cz,stepD,ax,bad,w2,lit2,split8,split12]
             ·linarith only[un,ut,nv,an,ax,bad,src,we,w2,cm,lit2,split8,split10,split11]
          ·rcases fixed67 with fixed67|fixed67
           ·rcases lt_or_ge (w) (24) with split10|split10
            ·rcases lt_or_ge (((k-r+w)/8)) (4) with split11|split11
             ·rcases lt_or_ge (i) (1) with split12|split12
              ·rcases lt_or_ge (k) (14) with split13|split13
               ·linarith only[en,stepD,w5,cm,cdiv,split4,split5,split8,split12,split13]
               ·linarith only[un,ut,ii,en,stepD,ax,hv,bad,we,cm,cdiv,lit2,split5,split8,split11,split13]
              ·rcases lt_or_ge (k) (13) with split13|split13
               ·linarith only[nv,hiv,stepD,src,w5,cm,cdiv,split4,split5,split8,split13]
               ·linarith only[un,ut,stepD,ax,hv,bad,src,we,cm,cdiv,lit2,split5,split8,split11,split12,split13]
             ·linarith only[un,ut,ii,nv,an,en,stepD,ax,bad,we,w2,cm,lit2,split10,split11]
            ·rcases lt_or_ge (i) (1) with split11|split11
             ·rcases lt_or_ge (k) (14) with split12|split12
              ·linarith only[en,stepD,w5,cm,cdiv,split4,split5,split10,split11,split12]
              ·rcases lt_or_ge (((k-r+w)/8)) (4) with split13|split13
               ·linarith only[un,ut,ii,stepD,ax,hv,bad,src,we,cm,cdiv,lit2,split5,split10,split12,split13]
               ·linarith only[un,ut,ii,en,stepD,ax,bad,src,we,w2,w5,cm,cdiv,lit2,split5,split13]
             ·linarith only[un,ut,stepD,ax,hv,bad,src,we,w5,cm,cdiv,lit2,split4,split5,split10,split11]
           ·rcases lt_or_ge (i) (1) with split10|split10
            ·rcases lt_or_ge (k) (14) with split11|split11
             ·linarith only[en,stepD,w5,cm,cdiv,split4,split5,split8,split10,split11]
             ·rcases fixed with fixed|fixed
              ·rcases lt_or_ge (((k-r+w)/8)) (4) with split13|split13
               ·linarith only[un,ut,ii,stepD,ax,hv,bad,src,we,cm,cdiv,lit2,split5,split8,split11,split13]
               ·linarith only[un,ut,ii,en,stepD,ax,bad,src,we,w2,w5,cm,cdiv,lit2,split5,split13]
              ·rcases lt_or_ge (((k-r+w)/8)) (4) with split13|split13
               ·linarith only[un,ut,ii,en,stepD,ax,hv,bad,we,cm,cdiv,fixed,split5,split8,split11,split13]
               ·linarith only[un,ut,en,stepD,ax,hv,bad,src,we,w2,w5,cm,cdiv,fixed,split5,split13]
            ·rcases lt_or_ge ((T/4)) (1) with split11|split11
             ·rcases lt_or_ge (u) (1) with split12|split12
              ·rcases lt_or_ge (k) (13) with split13|split13
               ·linarith only[nv,hiv,stepD,src,w5,cm,cdiv,split4,split5,split8,split13]
               ·linarith only[un,ut,ax,hv,bad,src,we,w5,cm,cdiv,fixed67,split5,split8,split10,split13]
              ·linarith only[ut,stepD,ax,hv,bad,src,we,w5,cm,cdiv,au,fixed67,split4,split5,split10,split12]
             ·linarith only[un,stepD,ax,hv,bad,src,we,w5,cm,cdiv,tu,fixed67,split4,split5,split8,split10,split11]
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·rcases fixed with fixed|fixed
          ·linarith only[fixed,lit2]
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[fixed67,lit2]
           ·rcases lt_or_ge ((T/4)) (1) with split10|split10
            ·rcases lt_or_ge (k) (14) with split11|split11
             ·rcases lt_or_ge (u) (1) with split12|split12
              ·linarith only[tu,lit2,split10,split12]
              ·rcases lt_or_ge (i) (1) with split13|split13
               ·linarith only[nv,stepD,src,we,w5,cm,cdiv,au,split4,split5,split11,split12,split13]
               ·linarith only[ut,stepD,ax,hv,bad,src,we,w5,cm,cdiv,au,fixed67,split4,split5,split12,split13]
             ·rcases lt_or_ge (u) (1) with split12|split12
              ·linarith only[tu,lit2,split10,split12]
              ·linarith only[ut,ii,en,ax,hv,bad,we,w5,cm,cdiv,au,fixed,split5,split11,split12]
            ·rcases lt_or_ge ((T/4)) (2) with split11|split11
             ·rcases lt_or_ge (((r-e)/2)) (6) with split12|split12
              ·rcases lt_or_ge (e) (1) with split13|split13
               ·linarith only[nv,an,stepR,gh,src,we,w2,split12,split13]
               ·linarith only[un,ii,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,tu,fixed67,split4,split5,split10,split13]
              ·rcases lt_or_ge (w) (23) with split13|split13
               ·linarith only[un,ii,an,en,stepR,stepD,ax,hv,bad,we,cm,tu,fixed67,split4,split10,split12,split13]
               ·rcases lt_or_ge (u) (1) with split14|split14
                ·rcases lt_or_ge (k) (14) with split15|split15
                 ·linarith only[un,nv,stepR,stepD,ax,bad,src,we,w5,cm,cdiv,tu,fixed67,split4,split5,split10,split12,split15]
                 ·linarith only[un,ii,en,stepR,ax,hv,bad,we,w5,cm,cdiv,tu,fixed67,split5,split10,split12,split15]
                ·linarith only[ii,stepD,ax,hv,bad,src,we,w5,cm,cdiv,au,tu,fixed67,split4,split5,split10,split14]
             ·linarith only[un,ii,en,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,tu,lit0,split4,split5,split11]
         ·rcases lt_or_ge (i) (1) with split8|split8
          ·rcases lit10 with lit10|lit10|lit10|lit10
           ·rcases fixed with fixed|fixed
            ·linarith only[fixed,lit10]
            ·rcases fixed67 with fixed67|fixed67
             ·linarith only[fixed67,lit10]
             ·rcases lt_or_ge (e) (1) with split12|split12
              ·rcases lt_or_ge ((T/4)) (1) with split13|split13
               ·linarith only[ii,stepD,ax,hv,bad,we,cm,cdiv,au,tu,fixed,lit10,lit2,split4,split5,split12,split13]
               ·linarith only[un,ii,nv,stepD,ax,bad,we,w2,cm,cdiv,tu,fixed67,lit2,split4,split5,split12,split13]
              ·rcases lt_or_ge ((T/4)) (1) with split13|split13
               ·rcases lt_or_ge (u) (1) with split14|split14
                ·linarith only[tu,lit10,split13,split14]
                ·linarith only[ut,stepD,ax,hv,bad,we,w5,cm,cdiv,au,fixed,lit2,split4,split5,split12,split14]
               ·linarith only[un,ii,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,tu,fixed67,split4,split5,split12,split13]
           ·rcases lt_or_ge (k) (14) with split10|split10
            ·linarith only[nv,stepD,we,w2,w5,cm,cdiv,lit2,split4,split5,split8,split10]
            ·rcases fixed with fixed|fixed
             ·rcases lt_or_ge (((k-r+w)/8)) (4) with split12|split12
              ·rcases lt_or_ge (w) (22) with split13|split13
               ·rcases lt_or_ge (k) (15) with split14|split14
                ·rcases lt_or_ge (p) (35) with split15|split15
                 ·linarith only[eu,stepD,hv,gh,we,lit0,split4,split8,split10,split13,split15]
                 ·rcases lt_or_ge (e) (1) with split16|split16
                  ·rcases lt_or_ge (p) (55) with split17|split17
                   ·linarith only[stepD,hv,gh,we,lit0,split4,split8,split10,split13,split16,split17]
                   ·rcases lt_or_ge (((r-e)/2)) (6) with split18|split18
                    ·linarith only[an,stepR,gh,we,split13,split16,split18]
                    ·linarith only[un,ut,ii,en,cz,stepR,ax,hv,bad,we,cm,split10,split13,split17,split18]
                  ·rcases lt_or_ge ((a/2)) (0) with split17|split17
                   ·linarith only[an,ax,split17]
                   ·linarith only[un,ut,ii,an,cz,hv,bad,gh,we,split10,split13,split15,split16,split17]
                ·linarith only[un,ut,ii,an,eu,cz,ax,hv,bad,w2,lit0,split13,split14]
               ·linarith only[stepD,we,cm,cdiv,lit10,split5,split10,split12,split13]
              ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,lit0,lit2,split5,split12]
             ·rcases lt_or_ge (((k-r+w)/8)) (4) with split12|split12
              ·linarith only[un,ut,ii,an,en,cz,stepD,ax,hv,bad,we,cm,fixed,split10,split12]
              ·linarith only[un,ut,ii,nv,stepD,ax,bad,we,w2,w5,cm,cdiv,fixed,lit2,split5,split12]
           ·rcases lt_or_ge (w) (24) with split10|split10
            ·rcases lt_or_ge (w) (23) with split11|split11
             ·rcases lt_or_ge (w) (22) with split12|split12
              ·rcases lt_or_ge (p) (40) with split13|split13
               ·linarith only[an,stepD,lit10,split4,split8,split12,split13]
               ·rcases lt_or_ge (e) (1) with split14|split14
                ·rcases lt_or_ge (p) (55) with split15|split15
                 ·linarith only[an,stepD,hv,gh,src,we,lit0,split4,split12,split14,split15]
                 ·rcases lt_or_ge (((k-r+w)/8)) (4) with split16|split16
                  ·rcases lt_or_ge (k) (15) with split17|split17
                   ·rcases lt_or_ge (((r-e)/2)) (6) with split18|split18
                    ·linarith only[an,stepR,gh,we,split12,split14,split18]
                    ·linarith only[un,ut,ii,cz,stepR,stepD,ax,hv,bad,src,we,cm,split4,split12,split15,split18]
                   ·linarith only[un,ut,ii,an,cz,ax,hv,bad,w2,lit0,split12,split14,split17]
                  ·linarith only[un,ut,ii,nv,an,en,cz,stepD,ax,bad,w2,lit10,split12,split16]
                ·rcases lt_or_ge (((k-r+w)/8)) (4) with split15|split15
                 ·rcases lt_or_ge (k) (15) with split16|split16
                  ·rcases lt_or_ge ((a/2)) (0) with split17|split17
                   ·linarith only[an,ax,split17]
                   ·linarith only[un,ut,ii,an,cz,stepD,hv,bad,gh,we,split4,split12,split13,split14,split17]
                  ·linarith only[un,ut,ii,an,cz,ax,hv,bad,w2,lit10,split12,split14,split16]
                 ·linarith only[un,ut,ii,nv,an,cz,stepD,ax,bad,w2,lit10,split12,split14,split15]
              ·rcases lt_or_ge (e) (1) with split13|split13
               ·rcases lt_or_ge (p) (35) with split14|split14
                ·linarith only[stepD,hv,we,cm,cdiv,lit0,lit2,split4,split5,split8,split11,split13,split14]
                ·rcases fixed with fixed|fixed
                 ·rcases lt_or_ge (k) (15) with split16|split16
                  ·rcases lt_or_ge ((a/4)) (1) with split17|split17
                   ·linarith only[we,cm,cdiv,lit2,edge,split5,split12,split13,split17]
                   ·linarith only[un,ut,ii,cz,stepD,ax,hv,bad,gh,src,we,edge,split4,split11,split14,split17]
                  ·linarith only[un,ut,ii,ax,hv,bad,we,cm,cdiv,lit0,lit2,split5,split12,split13,split16]
                 ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit2,split4,split5,split12,split13]
               ·rcases lt_or_ge (k) (14) with split14|split14
                ·linarith only[stepD,w5,cm,cdiv,split4,split5,split8,split12,split13,split14]
                ·rcases lt_or_ge (k) (15) with split15|split15
                 ·rcases fixed with fixed|fixed
                  ·rcases lt_or_ge (p) (30) with split17|split17
                   ·linarith only[stepD,we,cm,cdiv,lit10,split4,split5,split8,split11,split14,split17]
                   ·rcases lt_or_ge (((k-r+w)/8)) (4) with split18|split18
                    ·rcases lt_or_ge ((a/4)) (1) with split19|split19
                     ·linarith only[stepD,we,cm,cdiv,edge,split5,split12,split14,split18,split19]
                     ·linarith only[un,ut,ii,cz,ax,hv,bad,gh,we,edge,split11,split13,split14,split17,split19]
                    ·linarith only[nv,stepD,w2,split8,split11,split15,split18]
                  ·linarith only[un,ut,ii,ax,hv,bad,we,w5,cm,cdiv,fixed,split5,split12,split13,split14]
                 ·linarith only[un,ut,ii,an,ax,hv,bad,we,w2,cm,lit10,split11,split13,split15]
             ·rcases lt_or_ge (e) (1) with split12|split12
              ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,cm,cdiv,lit0,lit2,split4,split5,split11,split12]
              ·rcases lt_or_ge (k) (15) with split13|split13
               ·rcases fixed with fixed|fixed
                ·rcases lt_or_ge (p) (20) with split15|split15
                 ·linarith only[eu,stepD,we,cm,cdiv,lit10,lit2,split4,split5,split8,split10,split15]
                 ·rcases lt_or_ge ((a/2)) (2) with split16|split16
                  ·linarith only[ax,we,w5,cm,cdiv,lit2,split5,split8,split11,split16]
                  ·linarith only[un,ut,ii,eu,cz,stepD,ax,hv,bad,lit2,split4,split10,split15,split16]
                ·linarith only[un,ut,ii,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit2,split4,split5,split11]
               ·linarith only[un,ut,ii,ax,hv,bad,we,w5,cm,cdiv,lit10,split5,split11,split12,split13]
            ·linarith only[un,ut,ii,eu,stepD,ax,hv,bad,we,cm,cdiv,lit10,lit2,split4,split5,split10]
           ·rcases lt_or_ge (w) (23) with split10|split10
            ·rcases lt_or_ge (w) (22) with split11|split11
             ·rcases lt_or_ge (p) (40) with split12|split12
              ·linarith only[an,eu,stepD,hv,gh,we,lit10,split4,split8,split11,split12]
              ·rcases fixed with fixed|fixed
               ·rcases lt_or_ge (k) (15) with split14|split14
                ·rcases lt_or_ge (e) (1) with split15|split15
                 ·rcases lt_or_ge (p) (60) with split16|split16
                  ·linarith only[un,an,stepD,gh,src,we,au,lit10,split4,split11,split15,split16]
                  ·rcases lt_or_ge (((r-e)/2)) (6) with split17|split17
                   ·linarith only[an,stepR,gh,we,split11,split15,split17]
                   ·linarith only[un,ut,ii,cz,stepR,stepD,ax,hv,bad,src,we,cm,split4,split11,split16,split17]
                 ·rcases lt_or_ge ((a/2)) (0) with split16|split16
                  ·linarith only[an,ax,split16]
                  ·linarith only[un,ut,ii,an,cz,stepD,hv,bad,gh,we,split4,split11,split12,split15,split16]
                ·linarith only[un,ut,ii,an,eu,cz,ax,hv,bad,w2,lit10,split11,split14]
               ·linarith only[un,ut,ii,an,en,cz,stepD,ax,hv,bad,gh,we,fixed,split4,split11]
             ·rcases lt_or_ge (e) (1) with split12|split12
              ·rcases lt_or_ge (p) (40) with split13|split13
               ·linarith only[stepD,hv,we,cm,cdiv,lit10,lit2,split4,split5,split8,split10,split12,split13]
               ·rcases fixed with fixed|fixed
                ·rcases lt_or_ge (k) (15) with split15|split15
                 ·rcases lt_or_ge ((a/4)) (1) with split16|split16
                  ·linarith only[we,cm,cdiv,lit2,edge,split5,split11,split12,split16]
                  ·linarith only[un,ut,ii,cz,stepD,ax,hv,bad,gh,src,we,edge,split4,split10,split13,split16]
                 ·linarith only[un,ut,ii,ax,hv,bad,we,w2,cm,cdiv,lit10,lit2,split5,split12,split15]
                ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit2,split4,split5,split11,split12]
              ·rcases lt_or_ge (k) (14) with split13|split13
               ·linarith only[stepD,w5,cm,cdiv,split4,split5,split8,split11,split12,split13]
               ·rcases lt_or_ge (k) (15) with split14|split14
                ·rcases fixed with fixed|fixed
                 ·rcases lt_or_ge (p) (20) with split16|split16
                  ·linarith only[eu,stepD,hv,gh,we,lit10,split4,split8,split10,split13,split16]
                  ·rcases lt_or_ge (((k-r+w)/8)) (4) with split17|split17
                   ·rcases lt_or_ge ((a/4)) (1) with split18|split18
                    ·linarith only[stepD,we,cm,cdiv,edge,split5,split11,split13,split17,split18]
                    ·linarith only[un,ut,ii,cz,ax,hv,bad,gh,we,edge,split10,split12,split13,split16,split18]
                   ·linarith only[nv,stepD,w2,split8,split10,split14,split17]
                 ·linarith only[un,ut,ii,ax,hv,bad,we,w5,cm,cdiv,fixed,split5,split11,split12,split13]
                ·linarith only[un,ut,ii,ax,hv,bad,we,w5,cm,cdiv,lit10,split5,split11,split12,split14]
            ·rcases lt_or_ge (((k-r+w)/8)) (4) with split11|split11
             ·rcases lt_or_ge (e) (1) with split12|split12
              ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,cm,cdiv,lit10,lit2,split4,split5,split10,split12]
              ·rcases lt_or_ge (k) (15) with split13|split13
               ·rcases fixed with fixed|fixed
                ·rcases lt_or_ge ((a/2)) (2) with split15|split15
                 ·linarith only[ax,we,w5,cm,cdiv,lit2,split5,split8,split10,split15]
                 ·linarith only[un,ut,ii,eu,stepD,ax,hv,bad,we,cm,cdiv,pn,lit2,split4,split5,split15]
                ·linarith only[un,ut,ii,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit2,split4,split5,split10]
               ·linarith only[un,ut,ii,eu,stepD,ax,hv,bad,we,w5,cm,lit10,lit2,split11,split13]
             ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,lit10,lit2,split5,split11]
          ·rcases lt_or_ge (w) (22) with split9|split9
           ·linarith only[un,ut,an,eu,cz,stepD,ax,hv,bad,gh,we,lit0,split4,split8,split9]
           ·linarith only[un,ut,eu,stepD,ax,hv,bad,we,cm,cdiv,pn,lit2,split4,split5,split8,split9]
         ·rcases lt_or_ge (i) (1) with split8|split8
          ·rcases lit10 with lit10|lit10|lit10|lit10
           ·rcases fixed with fixed|fixed
            ·linarith only[fixed,lit10]
            ·rcases fixed67 with fixed67|fixed67
             ·linarith only[fixed67,lit10]
             ·rcases lt_or_ge (e) (1) with split12|split12
              ·linarith only[ii,hv,lit2,split12]
              ·rcases lt_or_ge ((T/4)) (1) with split13|split13
               ·rcases lt_or_ge (u) (1) with split14|split14
                ·linarith only[tu,lit10,split13,split14]
                ·linarith only[ut,stepD,ax,hv,bad,we,w5,cm,cdiv,au,fixed,fixed67,split4,split5,split12,split14]
               ·linarith only[un,ii,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,tu,fixed67,split4,split5,split12,split13]
           ·rcases lt_or_ge (k) (14) with split10|split10
            ·linarith only[nv,stepD,w2,w5,cm,cdiv,lit2,split4,split5,split8,split10]
            ·rcases fixed with fixed|fixed
             ·rcases lt_or_ge (((k-r+w)/8)) (4) with split12|split12
              ·rcases lt_or_ge (w) (22) with split13|split13
               ·rcases lt_or_ge (k) (15) with split14|split14
                ·rcases lt_or_ge (p) (35) with split15|split15
                 ·linarith only[eu,stepD,hv,gh,we,lit0,split4,split8,split10,split13,split15]
                 ·rcases lt_or_ge (e) (1) with split16|split16
                  ·linarith only[ii,hv,lit2,split16]
                  ·rcases lt_or_ge ((a/2)) (0) with split17|split17
                   ·linarith only[an,ax,split17]
                   ·linarith only[un,ut,ii,an,cz,hv,bad,gh,we,split10,split13,split15,split16,split17]
                ·linarith only[un,ut,ii,an,eu,cz,ax,hv,bad,w2,lit0,split13,split14]
               ·linarith only[stepD,we,cm,cdiv,lit10,split5,split10,split12,split13]
              ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,lit0,lit2,split5,split12]
             ·rcases lt_or_ge (e) (1) with split12|split12
              ·linarith only[ii,hv,lit2,split12]
              ·linarith only[un,ut,ii,ax,hv,bad,we,w2,w5,cm,cdiv,fixed,split5,split10,split12]
           ·rcases lt_or_ge (e) (1) with split10|split10
            ·linarith only[ii,hv,lit2,split10]
            ·rcases lt_or_ge (w) (24) with split11|split11
             ·rcases lt_or_ge (k) (14) with split12|split12
              ·linarith only[nv,stepD,w2,w5,cm,cdiv,split4,split5,split8,split10,split12]
              ·rcases lt_or_ge (k) (15) with split13|split13
               ·rcases fixed with fixed|fixed
                ·rcases lt_or_ge (p) (40) with split15|split15
                 ·rcases lt_or_ge (w) (22) with split16|split16
                  ·linarith only[an,stepD,lit10,split4,split8,split15,split16]
                  ·rcases lt_or_ge (p) (30) with split17|split17
                   ·rcases lt_or_ge (w) (23) with split18|split18
                    ·linarith only[stepD,we,cm,cdiv,lit10,split4,split5,split8,split12,split17,split18]
                    ·rcases lt_or_ge (p) (20) with split19|split19
                     ·linarith only[stepD,we,cm,cdiv,lit10,split4,split5,split8,split11,split12,split19]
                     ·rcases lt_or_ge (((k-r+w)/8)) (4) with split20|split20
                      ·rcases lt_or_ge ((a/2)) (2) with split21|split21
                       ·linarith only[stepD,ax,we,cm,cdiv,split5,split12,split18,split20,split21]
                       ·linarith only[un,ut,ii,cz,ax,hv,bad,gh,we,lit10,split10,split11,split12,split21]
                      ·linarith only[an,stepD,lit10,split8,split11,split17,split20]
                   ·rcases lt_or_ge (((k-r+w)/8)) (4) with split18|split18
                    ·rcases lt_or_ge ((a/4)) (1) with split19|split19
                     ·linarith only[stepD,we,cm,cdiv,edge,split5,split12,split16,split18,split19]
                     ·linarith only[un,ut,ii,cz,ax,hv,bad,gh,we,edge,split10,split11,split12,split17,split19]
                    ·linarith only[nv,stepD,w2,split8,split11,split13,split18]
                 ·rcases lt_or_ge (((k-r+w)/8)) (4) with split16|split16
                  ·rcases lt_or_ge ((a/2)) (0) with split17|split17
                   ·linarith only[an,ax,split17]
                   ·rcases lt_or_ge (w) (22) with split18|split18
                    ·linarith only[un,ut,ii,an,cz,hv,bad,gh,we,lit10,split10,split12,split17,split18]
                    ·linarith only[un,ut,ii,cz,stepD,ax,hv,bad,we,cm,split10,split12,split15,split16,split18]
                  ·linarith only[nv,stepD,w2,split8,split11,split13,split16]
                ·linarith only[un,ut,ii,ax,hv,bad,we,w2,w5,cm,cdiv,fixed,split5,split10,split12]
               ·linarith only[un,ut,ii,ax,hv,bad,we,w2,w5,cm,cdiv,lit10,split5,split10,split13]
             ·linarith only[un,ut,stepD,ax,hv,bad,we,w5,cm,cdiv,lit10,split4,split5,split8,split10,split11]
           ·rcases lt_or_ge (e) (1) with split10|split10
            ·linarith only[ii,hv,lit2,split10]
            ·rcases lt_or_ge (k) (14) with split11|split11
             ·linarith only[nv,stepD,w2,w5,cm,cdiv,split4,split5,split8,split10,split11]
             ·rcases lt_or_ge (((k-r+w)/8)) (4) with split12|split12
              ·rcases lt_or_ge (k) (15) with split13|split13
               ·rcases fixed with fixed|fixed
                ·rcases lt_or_ge (w) (23) with split15|split15
                 ·rcases lt_or_ge (p) (20) with split16|split16
                  ·linarith only[eu,stepD,hv,gh,we,lit10,split4,split8,split11,split15,split16]
                  ·rcases lt_or_ge (w) (22) with split17|split17
                   ·rcases lt_or_ge (p) (40) with split18|split18
                    ·linarith only[eu,stepD,hv,gh,we,lit10,split4,split8,split11,split17,split18]
                    ·rcases lt_or_ge ((a/2)) (0) with split19|split19
                     ·linarith only[an,ax,split19]
                     ·linarith only[un,ut,ii,an,cz,hv,bad,gh,we,split10,split11,split17,split18,split19]
                   ·rcases lt_or_ge ((a/4)) (1) with split18|split18
                    ·linarith only[stepD,we,cm,cdiv,edge,split5,split11,split12,split17,split18]
                    ·linarith only[un,ut,ii,cz,ax,hv,bad,gh,we,edge,split10,split11,split15,split16,split18]
                 ·rcases lt_or_ge ((a/2)) (2) with split16|split16
                  ·linarith only[stepD,ax,we,cm,cdiv,split5,split11,split12,split15,split16]
                  ·rcases lt_or_ge (w) (24) with split17|split17
                   ·linarith only[un,ut,ii,cz,ax,hv,bad,gh,we,pn,split10,split11,split16,split17]
                   ·rcases lt_or_ge ((a/4)) (2) with split18|split18
                    ·linarith only[stepD,we,cm,cdiv,edge,split5,split11,split12,split17,split18]
                    ·linarith only[un,ut,ii,ax,hv,bad,we,w5,cm,cdiv,pn,edge,split5,split10,split11,split18]
                ·linarith only[un,ut,ii,an,cz,stepD,ax,hv,bad,we,cm,fixed,split10,split11,split12]
               ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,w5,cm,pn,lit10,split10,split12,split13]
              ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,lit10,split5,split10,split12]
          ·linarith only[eu,hv,lit2,split8]
         ·rcases lt_or_ge (w) (23) with split8|split8
          ·rcases lt_or_ge (w) (22) with split9|split9
           ·linarith only[un,ut,ii,an,cz,stepD,ax,hv,bad,gh,src,we,lit2,split4,split9]
           ·rcases lt_or_ge (k) (13) with split10|split10
            ·linarith only[nv,hiv,stepD,w2,split4,split8,split10]
            ·rcases lt_or_ge (i) (1) with split11|split11
             ·rcases lt_or_ge (((k-r+w)/8)) (4) with split12|split12
              ·rcases lt_or_ge (k) (14) with split13|split13
               ·rcases lt_or_ge ((T/4)) (2) with split14|split14
                ·rcases lt_or_ge (u) (1) with split15|split15
                 ·rcases lt_or_ge ((a/2)) (1) with split16|split16
                  ·rcases lt_or_ge (((r-e)/2)) (6) with split17|split17
                   ·linarith only[eu,stepR,w5,cm,cdiv,split5,split9,split11,split17]
                   ·linarith only[en,stepR,stepD,split4,split8,split13,split17]
                  ·linarith only[stepD,ax,gh,we,split4,split8,split13,split16]
                 ·linarith only[nv,stepD,gh,we,au,split4,split8,split13,split15]
                ·linarith only[un,ii,an,en,ax,hv,bad,we,w2,cm,tu,lit2,split8,split10,split14]
               ·linarith only[un,ut,ii,an,en,stepD,ax,hv,bad,we,cm,lit2,split9,split12,split13]
              ·linarith only[un,ut,ii,nv,an,en,cz,stepD,ax,bad,w2,lit2,split8,split12]
             ·linarith only[un,ut,nv,an,ax,bad,src,we,w2,cm,lit2,split8,split10,split11]
          ·rcases fixed67 with fixed67|fixed67
           ·rcases lt_or_ge (w) (24) with split10|split10
            ·rcases lt_or_ge (((k-r+w)/8)) (4) with split11|split11
             ·rcases lt_or_ge (i) (1) with split12|split12
              ·rcases lt_or_ge (k) (14) with split13|split13
               ·linarith only[en,stepD,w5,cm,cdiv,split4,split5,split8,split12,split13]
               ·linarith only[un,ut,ii,en,stepD,ax,hv,bad,we,cm,cdiv,lit2,split5,split8,split11,split13]
              ·rcases lt_or_ge (k) (13) with split13|split13
               ·linarith only[nv,hiv,stepD,src,w5,cm,cdiv,split4,split5,split8,split13]
               ·linarith only[un,ut,stepD,ax,hv,bad,src,we,cm,cdiv,lit2,split5,split8,split11,split12,split13]
             ·linarith only[un,ut,ii,nv,an,en,stepD,ax,bad,we,w2,cm,lit2,split10,split11]
            ·rcases lt_or_ge (i) (1) with split11|split11
             ·rcases lt_or_ge (k) (14) with split12|split12
              ·linarith only[en,stepD,w5,cm,cdiv,split4,split5,split10,split11,split12]
              ·rcases lt_or_ge (((k-r+w)/8)) (4) with split13|split13
               ·linarith only[un,ut,ii,stepD,ax,hv,bad,src,we,cm,cdiv,lit2,split5,split10,split12,split13]
               ·linarith only[un,ut,ii,en,stepD,ax,bad,src,we,w2,w5,cm,cdiv,lit2,split5,split13]
             ·linarith only[un,ut,stepD,ax,hv,bad,src,we,w5,cm,cdiv,lit2,split4,split5,split10,split11]
           ·rcases lt_or_ge (i) (1) with split10|split10
            ·rcases lt_or_ge (k) (14) with split11|split11
             ·linarith only[en,stepD,w5,cm,cdiv,split4,split5,split8,split10,split11]
             ·rcases fixed with fixed|fixed
              ·rcases lt_or_ge (((k-r+w)/8)) (4) with split13|split13
               ·linarith only[un,ut,ii,stepD,ax,hv,bad,src,we,cm,cdiv,lit2,split5,split8,split11,split13]
               ·linarith only[un,ut,ii,en,stepD,ax,bad,src,we,w2,w5,cm,cdiv,lit2,split5,split13]
              ·rcases lt_or_ge (((k-r+w)/8)) (4) with split13|split13
               ·linarith only[un,ut,ii,en,stepD,ax,hv,bad,we,cm,cdiv,fixed,split5,split8,split11,split13]
               ·linarith only[un,ut,en,stepD,ax,hv,bad,src,we,w2,w5,cm,cdiv,fixed,split5,split13]
            ·rcases lt_or_ge ((T/4)) (1) with split11|split11
             ·rcases lt_or_ge (u) (1) with split12|split12
              ·rcases lt_or_ge (k) (13) with split13|split13
               ·linarith only[nv,hiv,stepD,src,w5,cm,cdiv,split4,split5,split8,split13]
               ·linarith only[un,ut,ax,hv,bad,src,we,w5,cm,cdiv,fixed67,split5,split8,split10,split13]
              ·linarith only[ut,stepD,ax,hv,bad,src,we,w5,cm,cdiv,au,fixed67,split4,split5,split10,split12]
             ·linarith only[un,stepD,ax,hv,bad,src,we,w5,cm,cdiv,tu,fixed67,split4,split5,split8,split10,split11]
       ·rcases lt_or_ge (((k-r+w)/8)) (9) with split6|split6
        ·rcases lt_or_ge ((g/16)) (3) with split7|split7
         ·linarith only[un,ut,nb,so,ii,nv,an,en,ax,bad,we,w2,gdiv,cdiv,pn,split5,split7]
         ·rcases lt_or_ge (((r-e)/2)) (16) with split8|split8
          ·linarith only[un,ut,nb,so,nv,an,eu,stepR,ax,bad,we,w2,cm,gdiv,pn,split7,split8]
          ·rcases lt_or_ge (e) (1) with split9|split9
           ·rcases lt_or_ge ((a/2)) (0) with split10|split10
            ·linarith only[an,ax,split10]
            ·linarith only[un,ut,nb,so,ii,nv,en,stepD,bad,w2,cm,gdiv,pn,split6,split7,split10]
           ·linarith only[un,ut,nb,so,ii,nv,stepR,stepD,ax,bad,we,w5,cm,pn,split6,split8,split9]
        ·linarith only[un,ut,nb,so,ii,nv,en,stepD,ax,bad,we,w2,w5,cm,pn,split6]
   ·rcases lt_or_ge (((k-r+w)/8)) (3) with split2|split2
    ·linarith only[un,ut,nb,so,ii,cz,stepD,ax,hv,bad,gh,src,we,pn,split2]
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (v) (1) with split4|split4
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases edge with edge|edge|edge|edge|edge
        ·linarith only[fixed,edge]
        ·linarith only[un,ut,eu,cz,ax,hv,bad,we,cm,pn,lit2,edge,split4]
        ·rcases lt_or_ge (i) (1) with split7|split7
         ·rcases lit0 with lit0|lit0|lit0
          ·linarith only[fixed,lit0]
          ·rcases lt_or_ge ((g/32)) (1) with split9|split9
           ·rcases lt_or_ge (w) (22) with split10|split10
            ·linarith only[un,ut,ii,cz,stepD,ax,hv,bad,gh,we,lit0,edge,split2,split4,split10]
            ·linarith only[hv,we,w5,cm,cdiv,edge,split7,split9,split10]
           ·linarith only[un,ut,ii,ax,hv,bad,we,w2,cm,cdiv,lit0,edge,split4,split9]
          ·rcases lt_or_ge ((g/32)) (1) with split9|split9
           ·rcases lt_or_ge (w) (22) with split10|split10
            ·linarith only[un,ut,ii,eu,cz,stepD,ax,hv,bad,gh,we,lit0,split2,split4,split10]
            ·linarith only[hv,we,w5,cm,cdiv,edge,split7,split9,split10]
           ·linarith only[un,ut,ii,ax,hv,bad,we,w2,cm,cdiv,pn,lit0,split4,split9]
         ·linarith only[un,ut,eu,cz,ax,hv,bad,we,cm,pn,lit2,split4,split7]
        ·rcases lt_or_ge (i) (1) with split7|split7
         ·rcases lit0 with lit0|lit0|lit0
          ·linarith only[fixed,lit0]
          ·rcases lt_or_ge ((g/32)) (1) with split9|split9
           ·rcases lt_or_ge (w) (22) with split10|split10
            ·linarith only[un,ut,ii,en,cz,stepD,ax,hv,bad,gh,we,lit0,split2,split4,split10]
            ·linarith only[hv,we,cm,cdiv,edge,split9,split10]
           ·linarith only[un,ut,ii,en,ax,hv,bad,we,w2,cm,cdiv,lit0,split4,split9]
          ·rcases lt_or_ge ((g/32)) (1) with split9|split9
           ·rcases lt_or_ge (w) (22) with split10|split10
            ·linarith only[un,ut,ii,eu,cz,stepD,ax,hv,bad,gh,we,lit0,split2,split4,split10]
            ·linarith only[hv,we,cm,cdiv,edge,split9,split10]
           ·linarith only[un,ut,ii,ax,hv,bad,we,w2,cm,cdiv,pn,lit0,split4,split9]
         ·linarith only[un,ut,stepD,ax,hv,bad,src,we,cm,pn,edge,split2,split4,split7]
        ·rcases lt_or_ge (i) (1) with split7|split7
         ·rcases lit0 with lit0|lit0|lit0
          ·linarith only[fixed,lit0]
          ·rcases lt_or_ge ((g/32)) (1) with split9|split9
           ·rcases lt_or_ge (w) (22) with split10|split10
            ·linarith only[un,ut,ii,en,cz,stepD,ax,hv,bad,gh,we,lit0,split2,split4,split10]
            ·linarith only[hv,we,w5,cm,cdiv,lit2,split7,split9,split10]
           ·linarith only[un,ut,ii,en,ax,hv,bad,we,w2,cm,cdiv,lit0,split4,split9]
          ·rcases lt_or_ge ((g/32)) (1) with split9|split9
           ·rcases lt_or_ge (w) (22) with split10|split10
            ·linarith only[un,ut,ii,eu,cz,stepD,ax,hv,bad,gh,we,lit0,split2,split4,split10]
            ·linarith only[hv,we,w5,cm,cdiv,lit2,split7,split9,split10]
           ·linarith only[un,ut,ii,ax,hv,bad,we,w2,cm,cdiv,pn,lit0,split4,split9]
         ·linarith only[un,ut,eu,cz,ax,hv,bad,we,cm,pn,lit2,split4,split7]
       ·rcases lit0 with lit0|lit0|lit0
        ·linarith only[fixed,lit0]
        ·rcases lt_or_ge (i) (1) with split7|split7
         ·rcases lt_or_ge (e) (1) with split8|split8
          ·linarith only[ii,lit2,split4,split8]
          ·rcases lt_or_ge ((g/32)) (1) with split9|split9
           ·rcases lt_or_ge (w) (22) with split10|split10
            ·linarith only[un,ut,ii,cz,stepD,ax,hv,bad,gh,we,lit0,split2,split4,split8,split10]
            ·linarith only[hv,we,w5,cm,cdiv,split7,split8,split9,split10]
           ·linarith only[un,ut,ii,ax,hv,bad,we,w2,cm,cdiv,lit0,split4,split8,split9]
         ·linarith only[eu,lit2,split4,split7]
        ·rcases lt_or_ge (i) (1) with split7|split7
         ·rcases lt_or_ge ((g/32)) (1) with split8|split8
          ·rcases lt_or_ge (w) (22) with split9|split9
           ·linarith only[un,ut,ii,eu,cz,stepD,ax,hv,bad,gh,we,lit0,split2,split4,split9]
           ·linarith only[hv,we,w5,cm,cdiv,lit2,split4,split7,split8,split9]
          ·linarith only[un,ut,ii,ax,hv,bad,we,w2,cm,cdiv,pn,lit0,split4,split8]
         ·linarith only[eu,lit2,split4,split7]
       ·rcases edge with edge|edge|edge|edge|edge
        ·linarith only[fixed,edge]
        ·linarith only[un,ut,nv,cz,ax,hv,bad,src,we,w2,cm,lit2,edge]
        ·rcases lt_or_ge (i) (1) with split7|split7
         ·rcases lt_or_ge (k) (14) with split8|split8
          ·linarith only[stepD,hv,we,w5,edge,split2,split7,split8]
          ·rcases lt_or_ge (((k-r+w)/8)) (4) with split9|split9
           ·linarith only[un,ut,ii,cz,stepD,ax,hv,bad,we,cm,lit2,edge,split4,split8,split9]
           ·rcases lt_or_ge ((g/32)) (1) with split10|split10
            ·linarith only[un,ut,stepD,ax,hv,bad,w2,w5,cm,cdiv,lit2,edge,split4,split7,split9,split10]
            ·linarith only[un,ut,ii,ax,hv,bad,we,w2,cm,cdiv,lit2,edge,split4,split10]
         ·linarith only[un,ut,cz,ax,hv,bad,we,w2,cm,lit2,edge,split4,split7]
        ·rcases lt_or_ge (i) (1) with split7|split7
         ·rcases lt_or_ge (w) (22) with split8|split8
          ·linarith only[un,ut,ii,cz,stepD,ax,hv,bad,gh,src,we,lit2,split2,split4,split8]
          ·rcases lt_or_ge ((g/32)) (1) with split9|split9
           ·linarith only[hv,we,cm,cdiv,edge,split8,split9]
           ·linarith only[un,ut,ii,en,ax,hv,bad,src,we,w2,cm,cdiv,lit2,split9]
         ·linarith only[un,ut,cz,ax,hv,bad,src,we,cm,lit2,edge,split4,split7]
        ·rcases lt_or_ge (i) (1) with split7|split7
         ·rcases lt_or_ge (w) (22) with split8|split8
          ·linarith only[un,ut,ii,cz,stepD,ax,hv,bad,gh,src,we,lit2,split2,split4,split8]
          ·rcases lt_or_ge ((g/32)) (1) with split9|split9
           ·rcases lt_or_ge (((k-r+w)/8)) (4) with split10|split10
            ·rcases lt_or_ge ((a/2)) (1) with split11|split11
             ·rcases lt_or_ge (((r-e)/2)) (6) with split12|split12
              ·linarith only[eu,stepR,hv,we,w5,split7,split8,split12]
              ·linarith only[un,ut,ii,en,stepR,stepD,ax,hv,bad,src,we,cm,cdiv,lit2,split2,split9,split12]
             ·linarith only[ax,hv,split11]
            ·linarith only[un,ut,en,stepD,ax,hv,bad,src,we,w2,w5,cm,cdiv,lit2,split9,split10]
           ·linarith only[un,ut,ii,en,ax,hv,bad,src,we,w2,cm,cdiv,lit2,split9]
         ·linarith only[un,ut,nv,cz,ax,hv,bad,src,we,w2,cm,lit2,split7]
      ·rcases lit0 with lit0|lit0|lit0
       ·linarith only[fixed,lit0]
       ·rcases lt_or_ge ((g/32)) (1) with split6|split6
        ·linarith only[un,ut,ii,stepD,ax,hv,bad,src,we,w2,cm,cdiv,lit0,split2,split4,split6]
        ·linarith only[un,ut,nb,so,ii,ax,hv,bad,src,we,w2,cm,cdiv,pn,split6]
       ·rcases lt_or_ge ((g/32)) (1) with split6|split6
        ·linarith only[un,ut,ii,eu,stepD,ax,hv,bad,we,w2,cm,cdiv,lit0,split2,split4,split6]
        ·linarith only[un,ut,nb,so,ii,ax,hv,bad,src,we,w2,cm,cdiv,pn,split6]
     ·rcases fixed67 with fixed67|fixed67
      ·rcases lt_or_ge (v) (1) with split5|split5
       ·rcases edge with edge|edge|edge|edge|edge
        ·linarith only[fixed67,edge]
        ·linarith only[un,ut,nv,cz,ax,hv,bad,src,we,w2,cm,fixed,edge]
        ·rcases lt_or_ge (i) (1) with split7|split7
         ·rcases lt_or_ge (w) (22) with split8|split8
          ·linarith only[un,ut,ii,cz,stepD,ax,hv,bad,gh,we,fixed,edge,split2,split5,split8]
          ·rcases lt_or_ge (((k-r+w)/8)) (4) with split9|split9
           ·rcases lt_or_ge ((g/32)) (1) with split10|split10
            ·linarith only[hv,we,w5,cm,cdiv,edge,split7,split8,split10]
            ·linarith only[un,ut,ii,stepD,ax,hv,bad,w2,cdiv,fixed,edge,split5,split9,split10]
           ·rcases lt_or_ge ((g/32)) (1) with split10|split10
            ·linarith only[un,ut,stepD,ax,hv,bad,w2,w5,cm,cdiv,fixed,edge,split5,split7,split9,split10]
            ·linarith only[un,ut,ii,ax,hv,bad,we,w2,cm,cdiv,fixed,edge,split5,split10]
         ·linarith only[un,ut,cz,ax,hv,bad,we,w2,cm,fixed,edge,split5,split7]
        ·rcases lt_or_ge (i) (1) with split7|split7
         ·rcases lt_or_ge (w) (22) with split8|split8
          ·linarith only[un,ut,ii,en,cz,stepD,ax,hv,bad,gh,we,fixed,split2,split5,split8]
          ·rcases lt_or_ge ((g/32)) (1) with split9|split9
           ·linarith only[hv,we,cm,cdiv,edge,split8,split9]
           ·linarith only[un,ut,ii,en,ax,hv,bad,src,we,w2,cm,cdiv,fixed,split9]
         ·linarith only[un,ut,cz,ax,hv,bad,src,we,cm,fixed,edge,split5,split7]
        ·rcases lt_or_ge (i) (1) with split7|split7
         ·rcases lt_or_ge (w) (22) with split8|split8
          ·linarith only[un,ut,ii,en,cz,stepD,ax,hv,bad,gh,we,fixed,split2,split5,split8]
          ·rcases lt_or_ge (((k-r+w)/8)) (4) with split9|split9
           ·rcases lt_or_ge ((g/32)) (1) with split10|split10
            ·rcases lt_or_ge ((a/2)) (1) with split11|split11
             ·rcases lt_or_ge (((r-e)/2)) (6) with split12|split12
              ·linarith only[eu,stepR,hv,we,w5,split7,split8,split12]
              ·linarith only[un,ut,ii,en,stepR,stepD,ax,hv,bad,src,we,cm,cdiv,fixed,split2,split10,split12]
             ·linarith only[ax,hv,split11]
            ·linarith only[un,ut,ii,stepD,ax,hv,bad,src,w2,cdiv,fixed,split5,split9,split10]
           ·rcases lt_or_ge ((g/32)) (1) with split10|split10
            ·linarith only[un,ut,ii,en,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,fixed,split9,split10]
            ·linarith only[un,ut,ii,en,ax,hv,bad,src,we,w2,cm,cdiv,fixed,split10]
         ·linarith only[un,ut,nv,cz,ax,hv,bad,src,we,w2,cm,fixed,split7]
       ·rcases lt_or_ge ((g/32)) (1) with split6|split6
        ·linarith only[un,ut,ii,stepD,ax,hv,bad,src,we,w2,cm,cdiv,fixed,split2,split5,split6]
        ·linarith only[un,ut,ii,ax,hv,bad,src,we,w2,cm,cdiv,fixed,split5,split6]
      ·rcases tv with tv|tv
       ·rcases lt_or_ge (v) (1) with split6|split6
        ·rcases edge with edge|edge|edge|edge|edge
         ·linarith only[tv,edge]
         ·linarith only[un,ut,nv,cz,ax,hv,bad,src,we,w2,cm,fixed67,edge]
         ·rcases lt_or_ge (i) (1) with split8|split8
          ·rcases lt_or_ge (w) (22) with split9|split9
           ·linarith only[un,ut,ii,cz,stepD,ax,hv,bad,gh,we,fixed,edge,split2,split6,split9]
           ·rcases lt_or_ge ((g/32)) (1) with split10|split10
            ·linarith only[hv,we,w5,cm,cdiv,edge,split8,split9,split10]
            ·linarith only[un,ut,ii,ax,hv,bad,we,w2,cm,cdiv,fixed,edge,split6,split10]
          ·linarith only[un,ut,cz,ax,hv,bad,we,w2,cm,fixed67,edge,split6,split8]
         ·rcases lt_or_ge (i) (1) with split8|split8
          ·rcases lt_or_ge (w) (22) with split9|split9
           ·linarith only[un,ut,ii,cz,stepD,ax,hv,bad,gh,src,we,fixed,split2,split6,split9]
           ·rcases lt_or_ge ((g/32)) (1) with split10|split10
            ·linarith only[hv,we,cm,cdiv,edge,split9,split10]
            ·linarith only[un,ut,ii,en,ax,hv,bad,src,we,w2,cm,cdiv,fixed,split10]
          ·linarith only[un,ut,cz,ax,hv,bad,src,we,cm,fixed67,edge,split6,split8]
         ·rcases lt_or_ge (i) (1) with split8|split8
          ·rcases lt_or_ge (w) (22) with split9|split9
           ·linarith only[un,ut,ii,cz,stepD,ax,hv,bad,gh,src,we,fixed,split2,split6,split9]
           ·rcases lt_or_ge (((r-e)/2)) (6) with split10|split10
            ·linarith only[eu,stepR,hv,we,w5,split8,split9,split10]
            ·rcases lt_or_ge (((k-r+w)/8)) (4) with split11|split11
             ·rcases lt_or_ge ((g/32)) (1) with split12|split12
              ·linarith only[un,ut,ii,en,stepR,stepD,ax,hv,bad,src,we,cm,cdiv,fixed,split2,split10,split12]
              ·linarith only[un,ut,ii,en,stepD,ax,hv,bad,w2,cdiv,fixed,split6,split11,split12]
             ·rcases lt_or_ge ((g/32)) (1) with split12|split12
              ·linarith only[un,ut,ii,en,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,fixed,split11,split12]
              ·linarith only[un,ut,ii,en,ax,hv,bad,src,we,w2,cm,cdiv,fixed,split12]
          ·linarith only[un,ut,nv,cz,ax,hv,bad,src,we,w2,cm,fixed67,split8]
        ·rcases lt_or_ge ((g/32)) (1) with split7|split7
         ·linarith only[un,ut,ii,stepD,ax,hv,bad,src,we,w2,cm,cdiv,fixed,split2,split6,split7]
         ·linarith only[un,ut,ii,ax,hv,bad,src,we,w2,cm,cdiv,fixed,split6,split7]
       ·rcases edge with edge|edge|edge|edge|edge
        ·rcases lt_or_ge (i) (1) with split7|split7
         ·rcases lt_or_ge ((g/32)) (1) with split8|split8
          ·rcases lt_or_ge ((T/4)) (1) with split9|split9
           ·linarith only[nv,hv,au,tu,edge,split9]
           ·rcases lt_or_ge ((T/4)) (2) with split10|split10
            ·rcases lt_or_ge (k) (14) with split11|split11
             ·rcases lt_or_ge (u) (1) with split12|split12
              ·rcases lt_or_ge ((a/2)) (1) with split13|split13
               ·rcases lt_or_ge (((r-e)/2)) (6) with split14|split14
                ·linarith only[eu,stepR,stepD,hv,we,w5,split2,split7,split11,split14]
                ·linarith only[en,stepR,stepD,hv,split2,split11,split14]
               ·linarith only[ax,hv,split13]
              ·linarith only[nv,hv,au,split12]
             ·linarith only[un,ii,en,ax,hv,bad,we,w2,w5,cm,cdiv,tu,fixed67,split8,split9,split11]
            ·linarith only[un,ii,en,cz,ax,hv,bad,src,we,w2,cm,tu,fixed67,split10]
          ·linarith only[ii,en,ax,hv,bad,src,we,w2,cm,cdiv,au,fixed,edge,split8]
         ·linarith only[nv,cz,ax,hv,bad,src,we,w2,cm,au,fixed67,edge,split7]
        ·linarith only[un,ut,nv,cz,ax,hv,bad,src,we,w2,cm,fixed67,edge]
        ·rcases lt_or_ge (i) (1) with split7|split7
         ·rcases lt_or_ge ((g/32)) (1) with split8|split8
          ·rcases lt_or_ge ((T/4)) (1) with split9|split9
           ·rcases lt_or_ge (u) (1) with split10|split10
            ·rcases lt_or_ge (w) (22) with split11|split11
             ·linarith only[un,ut,ii,cz,stepD,ax,hv,bad,gh,we,tv,fixed,edge,split2,split11]
             ·linarith only[hv,we,w5,cm,cdiv,edge,split7,split8,split11]
            ·linarith only[nv,hv,au,split10]
           ·linarith only[un,ii,stepD,ax,hv,bad,we,w5,cm,cdiv,tu,tv,fixed67,edge,split2,split8,split9]
          ·linarith only[un,ut,ii,ax,hv,bad,we,w2,cm,cdiv,tv,fixed,edge,split8]
         ·linarith only[un,ut,cz,ax,hv,bad,we,w2,cm,tv,fixed67,edge,split7]
        ·rcases lt_or_ge (i) (1) with split7|split7
         ·rcases lt_or_ge ((g/32)) (1) with split8|split8
          ·rcases lt_or_ge ((T/4)) (1) with split9|split9
           ·rcases lt_or_ge (u) (1) with split10|split10
            ·rcases lt_or_ge (w) (22) with split11|split11
             ·linarith only[un,ut,ii,cz,stepD,ax,hv,bad,gh,src,we,tv,fixed,split2,split11]
             ·linarith only[hv,we,cm,cdiv,edge,split8,split11]
            ·linarith only[nv,hv,au,split10]
           ·linarith only[un,ii,stepD,ax,hv,bad,src,we,cm,cdiv,tu,tv,fixed67,edge,split2,split8,split9]
          ·linarith only[un,ut,ii,en,ax,hv,bad,src,we,w2,cm,cdiv,fixed,split8]
         ·linarith only[un,ut,cz,ax,hv,bad,src,we,cm,tv,fixed67,edge,split7]
        ·rcases lt_or_ge (i) (1) with split7|split7
         ·rcases lt_or_ge ((g/32)) (1) with split8|split8
          ·rcases lt_or_ge ((T/4)) (1) with split9|split9
           ·rcases lt_or_ge (u) (1) with split10|split10
            ·rcases lt_or_ge (w) (22) with split11|split11
             ·linarith only[un,ut,ii,cz,stepD,ax,hv,bad,gh,src,we,tv,fixed,split2,split11]
             ·rcases lt_or_ge (((r-e)/2)) (6) with split12|split12
              ·linarith only[eu,stepR,hv,we,w5,split7,split11,split12]
              ·linarith only[un,ut,ii,en,stepR,stepD,ax,hv,bad,src,we,cm,cdiv,fixed,split2,split8,split12]
            ·linarith only[nv,hv,au,split10]
           ·rcases lt_or_ge ((T/4)) (2) with split10|split10
            ·rcases lt_or_ge (k) (14) with split11|split11
             ·rcases lt_or_ge (u) (1) with split12|split12
              ·rcases lt_or_ge ((a/2)) (1) with split13|split13
               ·rcases lt_or_ge (((r-e)/2)) (6) with split14|split14
                ·linarith only[eu,stepR,stepD,hv,we,w5,split2,split7,split11,split14]
                ·linarith only[en,stepR,stepD,hv,split2,split11,split14]
               ·linarith only[ax,hv,split13]
              ·linarith only[nv,hv,au,split12]
             ·linarith only[un,ii,en,ax,hv,bad,we,w2,w5,cm,cdiv,tu,fixed67,split8,split9,split11]
            ·linarith only[un,ii,en,cz,ax,hv,bad,src,we,w2,cm,tu,fixed67,split10]
          ·linarith only[un,ut,ii,en,ax,hv,bad,src,we,w2,cm,cdiv,fixed,split8]
         ·linarith only[un,ut,nv,cz,ax,hv,bad,src,we,w2,cm,fixed67,split7]
theorem activeE16y72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit:Fits72 x z)
 (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
 (ri:wall1RowIII x) (le:lossEven72 x) (h16:EvenSmall53 x z db (2*dt+du) back dt) :
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have b:=mv.base53
 have cuts:=cut_disjunction mv.core.row
 simp only[EvenSmall53,uDegree,yDegree] at h16
 obtain ⟨_,J,C,xr,S,band,fee,prices⟩:=h16
 have pair:=band.pair1671 rfl
 have mn:=band.mn
 norm_num only[Int.cast_ofNat] at mn
 unfold wall1RowIII uDegree yDegree qDegree at ri
 unfold lossEven72 uDegree yDegree qDegree at le
 have q0:=prices _ evenBid0x72
 norm_num[Line53.total,Line53.offset] at q0
 have q1:=prices _ evenBid1x72
 norm_num[Line53.total,Line53.offset] at q1
 have q2:=prices _ evenBid2x72
 norm_num[Line53.total,Line53.offset] at q2
 have q3:=prices _ evenBid3x72
 norm_num[Line53.total,Line53.offset] at q3
 have cut:(x 15-2*x 19≤13520∧448*J≤2097152+199*(x 15-2*x 19)) ∨
    (13520≤x 15-2*x 19∧320*J≤2097152+133*(x 15-2*x 19)∧x 15-2*x 19≤31600) ∨
    31600≤x 15-2*x 19:=by
  rcases pair with ⟨high|⟨mid,_⟩,lo⟩
  ·exact Or.inr (Or.inr high)
  rcases lo with hy|hy
  ·rcases le_total (x 15-2*x 19) 31600 with h|h
   ·exact Or.inr (Or.inl ⟨hy,mid,h⟩)
   exact Or.inr (Or.inr h)
  rcases le_total (x 15-2*x 19) 13520 with h|h
  ·exact Or.inl ⟨h,hy⟩
  rcases le_total (x 15-2*x 19) 31600 with t|t
  ·exact Or.inr (Or.inl ⟨h,mid,t⟩)
  exact Or.inr (Or.inr t)
 rcases cut with ⟨hy,cap⟩|⟨hy,cap,upper⟩|hy
 ·constructor
  ·left;linarith only[b.n0,b.n1,b.n3,b.p11,b.p13,b.p16,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,gate.crossFour68,band.cc,mn,band.cap,cap,fit.volume,q0]
  ·linarith only[b.n1,b.n3,b.p11,b.p13,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r6,b.r7,gate.short41b,gate.crossFour68,band.cc,mn,band.cap,cap,fit.volume,q0]
  ·intro eqdb eqdt eqdu eqix
   rcases cuts with cc|⟨c,p,bb⟩
   ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p11,b.p13,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r6,gate.crossFour68,band.cc,mn,band.cap,cap,q0,q3,cc]
   ·unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    linarith only[b.n0,b.n1,b.n3,b.p11,b.p13,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r6,gate.crossFour68,band.cc,mn,band.cap,cap,q0,q3,bb]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  refine ⟨?_,?_⟩
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases cuts with cc|⟨c,p,bb⟩
   ·linarith only[b.n0,b.n1,b.n3,b.p11,b.p13,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r6,gate.crossFour68,band.cc,mn,band.cap,cap,q0,q3,jn,l1,hbad,bad3,cc]
   ·unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    linarith only[b.n0,b.n1,b.n3,b.p11,b.p13,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r6,gate.crossFour68,band.cc,mn,band.cap,cap,q0,q3,jn,l1,hbad,bad3,bb]
  ·linarith only[b.n3,b.p11,b.p13,b.p16,b.dn,b.un,b.sn,b.ht,b.ha,b.ixn,b.r6,b.r7,gate.crossFour68,band.cc,mn,band.cap,cap,fit.volume,q0,q3,hn,ln,l1,gn,hbad]
 ·constructor
  ·left;linarith only[b.n0,b.n1,b.n3,b.p11,b.p13,b.p16,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r6,b.r7,gate.crossFour68,hy,band.cc,mn,cap,fit.volume,q0]
  ·linarith only[b.n1,b.n3,b.p11,b.p13,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r6,b.r7,gate.short41b,gate.crossFour68,hy,band.cc,mn,cap,fit.volume,q0]
  ·intro eqdb eqdt eqdu eqix
   linarith only[b.n0,b.n1,b.p11,b.p13,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r6,b.r7,gate.crossFour68,hy,band.cc,mn,cap,fit.spread,q3]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  refine ⟨?_,?_⟩
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases cuts with cc|⟨c,p,bb⟩
   ·linarith only[b.n0,b.n1,b.n3,b.p11,b.p13,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r6,gate.crossFour68,hy,band.cc,mn,cap,q0,q3,jn,l1,hbad,bad3,cc]
   ·unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    linarith only[b.n0,b.n1,b.n3,b.p11,b.p13,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r6,gate.crossFour68,hy,band.cc,mn,cap,q0,q3,jn,l1,hbad,bad3,bb]
  ·linarith only[b.n3,b.p11,b.p13,b.p16,b.dn,b.un,b.sn,b.ht,b.ha,b.ixn,b.r6,b.r7,gate.crossFour68,hy,band.cc,mn,cap,fit.volume,q0,q3,hn,ln,l1,gn,hbad]
 ·constructor
  ·left;linarith only[b.n0,b.n1,b.n3,b.p11,b.p13,b.p16,b.p17,b.dn,b.un,b.sn,b.ha,b.r0,b.r6,b.r7,gate.short41b,gate.crossFour68,hy,band.cc,mn,band.cap,q2]
  ·linarith only[b.n1,b.n3,b.p11,b.p13,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r6,b.r7,gate.short41b,gate.crossFour68,hy,band.cc,mn,band.cap,q2]
  ·intro eqdb eqdt eqdu eqix
   linarith only[b.n0,b.n1,b.n3,b.p11,b.p13,b.p16,b.p17,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r6,b.r7,gate.crossFour68,hy,band.cc,mn,band.cap,q2]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  refine ⟨?_,?_⟩
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases cuts with cc|⟨c,p,bb⟩
   ·linarith only[b.n0,b.n1,b.n3,b.p11,b.p13,b.p16,b.p17,b.bn,b.dn,b.un,b.sn,b.ha,b.r0,b.r6,gate.crossFour68,hy,band.cc,mn,band.cap,q2,jn,l1,gn,hbad,bad5,cc]
   ·unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    linarith only[b.n0,b.n1,b.n3,b.p16,b.p17,b.bn,b.dn,b.un,b.sn,b.ha,b.r0,b.r4,b.r6,b.r7,gate.crossFour68,hy,band.cc,mn,band.cap,q2,jn,l1,gn,hbad,bad5,bb]
  ·linarith only[b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.bn,b.dn,b.un,b.sn,b.ha,b.r0,b.r6,b.r7,gate.short41b,gate.crossFour68,hy,band.cc,mn,band.cap,q2,hn,jn1,l1,gn,hbad]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

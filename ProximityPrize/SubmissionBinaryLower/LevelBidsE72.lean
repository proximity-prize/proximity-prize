import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 B6407NativePlace
set_option maxRecDepth 7800
-- Keep memory bounded by checking one long certificate at a time.
set_option Elab.async false
set_option maxHeartbeats 32000000 in
theorem payE256wx72 : Eligible53 .even 256 ⟨100000128,128,-145120293,32529064,76474947,-109003931,-67470952,8873724,25937974,235755404,3682640,32,0,0,0,0,0⟩:=by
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
  have stepD:k-r+w=128*((k-r+w)/128):=by clear * - div;omega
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
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((32529064)*k+(76474947)*(r-u)+(-109003931)*e+(-67470952)*(w-u)+(100000128)*i+(-100000000)*b+(-145120293)*v+(8873724)*(2*(a/2)+2*T-2*u)+(25937974)*c+(235755404)*0+(32)*T+(3682640)*p):=by clear * - contra;omega
  rcases vc with vc|vc
  ·rcases lt_or_ge ((a/2)) (0) with csplit1|csplit1
   ·linarith only[an,ax,csplit1]
   ·rcases gap with gap|gap
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (i) (1) with csplit0|csplit0
      ·linarith only[un,ut,bi,so,rn,cz,hv,bad,hz,gap,pn,csplit0,csplit1]
      ·rcases lt_or_ge (((k-r+w)/128)) (1) with csplit2|csplit2
       ·rcases lt_or_ge (w) (1) with csplit3|csplit3
        ·rcases lt_or_ge (((k-r+w)/128)) (0) with csplit4|csplit4
         ·linarith only[un,ut,bi,hiv,rn,ki,an,cz,stepD,ax,hv,bad,gap,pn,csplit4]
         ·linarith only[un,ut,bi,rn,cz,stepD,hv,bad,gap,pn,csplit0,csplit3,csplit4,csplit1]
        ·rcases lt_or_ge (k) (0) with csplit5|csplit5
         ·linarith only[un,ut,so,nv,hiv,rn,cz,bad,gap,pn,csplit3,csplit5,csplit1]
         ·linarith only[un,ut,bi,an,cz,stepD,ax,hv,bad,gap,pn,csplit0,csplit2,csplit3,csplit5]
       ·linarith only[un,ut,bi,hiv,rn,cz,stepD,ax,bad,hz,tight,gap,pn,floor,csplit2]
     ·linarith only[un,ut,bi,hiv,cz,ax,hv,bad,tight,gap,vc,pn]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (e) (1) with csplit6|csplit6
      ·linarith only[un,ut,bi,hiv,rn,ki,an,cz,ax,hv,bad,gap,pn,csplit6]
      ·rcases source with source|source
       ·rcases lt_or_ge (((k-r+w)/128)) (0) with csplit4|csplit4
        ·rcases neg with neg|neg
         ·linarith only[un,ut,bi,so,nv,an,eu,cz,stepD,ax,bad,source,neg,pn,csplit4]
         ·linarith only[un,ut,bi,so,eu,cz,stepD,ax,hv,bad,source,neg,pn,au,csplit4]
        ·linarith only[un,ut,bi,eu,cz,stepD,hv,bad,source,gap,pn,ue,csplit4,csplit1]
       ·linarith only[source,csplit6]
     ·linarith only[un,ut,bi,eu,cz,ax,hv,bad,gap,vc,pn,ue]
  ·linarith only[un,ut,bi,so,ii,hiv,cz,ax,bad,vc,pn,au]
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
  have bad:0≤ -1-((32529064)*k+(76474947)*(r-u)+(-109003931)*e+(-67470952)*(w-u)+(100000128)*i+(-100000000)*b+(-145120293)*v+(8873724)*(2*(a/2)+2*T-2*u)+(25937974)*c+(235755404)*e+(32)*T+(3682640)*p):=by clear * - contra;omega
  rcases lt_or_ge ((a/2)) (0) with csplit0|csplit0
  ·linarith only[an,ax,csplit0]
  ·linarith only[un,ut,bi,so,nv,rn,en,cz,bad,we,isrc,pn,csplit0]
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
  have stepD:k-r+w=128*((k-r+w)/128):=by clear * - div;omega
  have ax:2*(a/2)≤a∧a≤2*(a/2)+1:=by clear * - an;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have gdiv:g=256*(g/256):=by clear * - hg;omega
  have cdiv:c=512*(c/512)∧c≤g:=by clear * - hg cg;omega
  have pn:=h.pay.pos
  have fl:=h.pay.floor
  have pl:=h.pay.pole
  have f0:=h.pay.fixed
  have f1:=h.pay.fixed67
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have edge:1≤T∨1≤ i∨1≤e∨5*w≤4*g+4*r∨a=4*(a/4):=by clear * - e0 ii en pl;omega
  have lit:=h.pay.litH (by clear * - gh;omega) hw we
  unfold Light54.SH Light54.HighLimit at lit
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((32529064)*k+(76474947)*(r-u)+(-109003931)*e+(-67470952)*(w-u)+(100000128)*i+(-100000000)*b+(-145120293)*v+(8873724)*(2*(a/2)+2*T-2*u)+(25937974)*c+(235755404)*e+(32)*T+(3682640)*p):=by clear * - contra;omega
  rcases lt_or_ge ((c/512)) (1) with csplit4|csplit4
  ·rcases lt_or_ge (((k-r+w)/128)) (3) with csplit0|csplit0
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (k) (155) with csplit1|csplit1
     ·rcases lt_or_ge (w) (308) with csplit6|csplit6
      ·rcases lt_or_ge (e) (1) with csplit3|csplit3
       ·rcases lt_or_ge (((r-e)/2)) (103) with csplit7|csplit7
        ·linarith only[an,stepR,gh,we,csplit3,csplit6,csplit7]
        ·linarith only[un,ut,bi,so,en,cz,stepR,ax,hv,bad,src,we,cm,pn,csplit6,csplit7]
       ·linarith only[un,ut,bi,so,an,cz,ax,hv,bad,gh,src,we,pn,csplit3,csplit6]
      ·rcases lt_or_ge (e) (1) with csplit3|csplit3
       ·rcases lt_or_ge ((a/2)) (1) with csplit8|csplit8
        ·linarith only[nb,so,nv,stepD,ax,src,we,cm,cdiv,csplit0,csplit3,csplit4,csplit6,csplit8]
        ·linarith only[un,ut,nb,so,nv,cz,ax,bad,gh,src,we,pn,csplit1,csplit3,csplit8]
       ·linarith only[un,ut,bi,so,nv,cz,stepD,ax,bad,src,we,cm,pn,csplit0,csplit3,csplit6]
     ·linarith only[un,ut,bi,ii,an,en,cz,stepD,ax,hv,bad,gh,we,pn,csplit0,csplit1]
    ·linarith only[un,ut,bi,so,ii,cz,stepD,ax,hv,bad,gh,src,we,pn,csplit0]
   ·rcases fixed67 with fixed67|fixed67
    ·rcases lit2 with lit2|lit2|lit2|lit2
     ·linarith only[fixed67,lit2]
     ·rcases hv with hv|hv
      ·rcases lit0 with lit0|lit0|lit0
       ·linarith only[fixed67,lit0]
       ·rcases lt_or_ge (i) (1) with csplit10|csplit10
        ·linarith only[un,ut,bi,an,stepD,ax,bad,src,we,w2,cm,cdiv,lit0,lit2,csplit0,csplit4,csplit10]
        ·rcases lt_or_ge (w) (342) with csplit11|csplit11
         ·linarith only[un,ut,bi,an,cz,stepD,ax,hv,bad,gh,src,we,lit0,csplit0,csplit10,csplit11]
         ·rcases lit10 with lit10|lit10|lit10|lit10
          ·linarith only[fixed67,lit10]
          ·rcases lt_or_ge (b) (1) with csplit12|csplit12
           ·linarith only[un,ut,an,stepD,ax,bad,src,we,w2,cm,cdiv,lit0,lit2,csplit0,csplit4,csplit10,csplit12]
           ·rcases lt_or_ge (((k-r+w)/128)) (4) with csplit13|csplit13
            ·rcases lt_or_ge (p) (799) with csplit14|csplit14
             ·linarith only[nv,hiv,eu,stepD,we,cm,cdiv,lit0,lit10,lit2,csplit0,csplit4,csplit14]
             ·linarith only[un,ut,bi,stepD,ax,hv,bad,src,we,cm,cdiv,lit2,csplit0,csplit4,csplit10,csplit11,csplit14]
            ·linarith only[un,ut,bi,hiv,an,stepD,ax,bad,src,we,w2,cm,cdiv,lit0,lit2,csplit4,csplit13]
          ·linarith only[un,ut,bi,hiv,eu,stepD,ax,hv,bad,we,cm,cdiv,lit10,lit2,csplit0,csplit4,csplit11]
          ·linarith only[un,ut,bi,hiv,eu,stepD,ax,hv,bad,we,cm,cdiv,lit10,lit2,csplit0,csplit4,csplit11]
       ·rcases lt_or_ge (i) (1) with csplit10|csplit10
        ·linarith only[un,ut,bi,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,lit0,lit2,csplit0,csplit4,csplit10]
        ·rcases lt_or_ge (w) (342) with csplit11|csplit11
         ·linarith only[un,ut,bi,an,cz,stepD,ax,hv,bad,gh,src,we,lit0,csplit0,csplit10,csplit11]
         ·rcases lit10 with lit10|lit10|lit10|lit10
          ·linarith only[fixed67,lit10]
          ·rcases lt_or_ge (p) (799) with csplit14|csplit14
           ·linarith only[hiv,eu,stepD,hv,we,cm,cdiv,lit0,lit10,lit2,csplit0,csplit4,csplit14]
           ·linarith only[un,ut,bi,stepD,ax,hv,bad,src,we,cm,cdiv,lit2,csplit0,csplit4,csplit10,csplit11,csplit14]
          ·linarith only[un,ut,bi,hiv,eu,stepD,ax,hv,bad,we,cm,cdiv,lit10,lit2,csplit0,csplit4,csplit11]
          ·linarith only[un,ut,bi,hiv,eu,stepD,ax,hv,bad,we,cm,cdiv,lit10,lit2,csplit0,csplit4,csplit11]
      ·rcases lit0 with lit0|lit0|lit0
       ·linarith only[fixed67,lit0]
       ·rcases lt_or_ge (b) (1) with csplit12|csplit12
        ·linarith only[un,ut,ii,stepD,ax,hv,bad,src,we,w2,cm,cdiv,lit0,lit2,csplit0,csplit4,csplit12]
        ·rcases lt_or_ge (p) (799) with csplit14|csplit14
         ·linarith only[nv,hiv,eu,stepD,hv,we,cm,cdiv,lit0,lit2,csplit0,csplit4,csplit14]
         ·linarith only[un,ut,bi,hiv,stepD,ax,hv,bad,src,we,cm,cdiv,lit2,csplit0,csplit4,csplit12,csplit14]
       ·rcases lt_or_ge (b) (1) with csplit12|csplit12
        ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,lit0,lit2,csplit0,csplit4,csplit12]
        ·rcases lt_or_ge (p) (799) with csplit14|csplit14
         ·linarith only[bi,hiv,eu,stepD,hv,we,cm,cdiv,lit0,lit2,csplit0,csplit4,csplit12,csplit14]
         ·linarith only[un,ut,bi,hiv,stepD,ax,hv,bad,src,we,cm,cdiv,lit2,csplit0,csplit4,csplit12,csplit14]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (i) (1) with csplit10|csplit10
       ·rcases lt_or_ge (e) (1) with csplit3|csplit3
        ·linarith only[ii,hv,lit2,csplit3]
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·linarith only[fixed67,lit10]
         ·rcases lit0 with lit0|lit0|lit0
          ·linarith only[fixed67,lit0]
          ·linarith only[un,ut,bi,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,lit0,csplit0,csplit4,csplit10,csplit3]
          ·linarith only[un,ut,bi,stepD,ax,hv,bad,we,w5,cm,cdiv,lit0,lit10,csplit0,csplit4,csplit10,csplit3]
         ·linarith only[un,ut,bi,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,lit10,csplit0,csplit4,csplit10,csplit3]
         ·rcases lt_or_ge (w) (373) with csplit15|csplit15
          ·rcases lt_or_ge (k) (222) with csplit16|csplit16
           ·rcases lt_or_ge (w) (372) with csplit17|csplit17
            ·linarith only[un,ut,bi,stepD,ax,hv,bad,we,w5,cm,cdiv,lit10,csplit0,csplit4,csplit10,csplit3,csplit17]
            ·rcases lt_or_ge (p) (325) with csplit18|csplit18
             ·linarith only[eu,stepD,hv,we,w5,cm,cdiv,lit10,csplit0,csplit4,csplit10,csplit15,csplit18]
             ·linarith only[un,ut,bi,stepD,ax,hv,bad,we,w5,cm,cdiv,csplit0,csplit4,csplit10,csplit3,csplit17,csplit18]
           ·linarith only[un,ut,bi,ax,hv,bad,we,w5,cm,cdiv,lit10,csplit4,csplit10,csplit3,csplit15,csplit16]
          ·linarith only[un,ut,bi,stepD,ax,hv,bad,we,w5,cm,cdiv,floor,csplit0,csplit4,csplit10,csplit3,csplit15]
       ·linarith only[eu,hv,lit2,csplit10]
      ·rcases lit0 with lit0|lit0|lit0
       ·linarith only[fixed67,lit0]
       ·linarith only[un,ut,bi,eu,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,lit0,lit2,csplit0,csplit4]
       ·rcases lt_or_ge (i) (1) with csplit10|csplit10
        ·linarith only[un,ut,bi,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,lit0,lit2,csplit0,csplit4,csplit10]
        ·linarith only[hiv,eu,lit2,csplit10]
     ·linarith only[un,ut,bi,nv,en,stepD,ax,bad,src,we,w2,w5,cm,cdiv,lit2,csplit0,csplit4]
    ·linarith only[un,ut,bi,nv,en,stepD,ax,bad,src,we,w2,w5,cm,cdiv,fixed67,csplit0,csplit4]
  ·rcases lt_or_ge (((k-r+w)/128)) (9) with csplit19|csplit19
   ·rcases lt_or_ge (e) (1) with csplit3|csplit3
    ·rcases lt_or_ge (k) (513) with csplit20|csplit20
     ·rcases lt_or_ge (((k-r+w)/128)) (8) with csplit21|csplit21
      ·linarith only[un,ut,bi,so,nv,an,en,stepD,ax,bad,src,w2,cdiv,pn,csplit4,csplit21]
      ·rcases lt_or_ge (u) (1) with csplit23|csplit23
       ·rcases lt_or_ge ((g/256)) (3) with csplit24|csplit24
        ·linarith only[un,ut,bi,nv,stepD,ax,bad,src,we,w2,w5,cm,gdiv,floor,csplit3,csplit21,csplit24]
        ·rcases lt_or_ge ((c/512)) (2) with csplit25|csplit25
         ·rcases lt_or_ge ((T/4)) (1) with csplit5|csplit5
          ·rcases lt_or_ge ((a/2)) (0) with csplit22|csplit22
           ·linarith only[an,ax,csplit22]
           ·linarith only[un,ut,bi,so,nv,en,bad,src,w2,cm,gdiv,pn,csplit20,csplit24,csplit22]
          ·linarith only[un,bi,so,nv,en,stepD,ax,bad,src,we,w2,w5,cm,pn,tu,csplit21,csplit5]
         ·linarith only[un,ut,bi,so,nv,an,en,ax,bad,src,w2,cdiv,pn,csplit20,csplit25]
       ·linarith only[ut,bi,so,nv,en,stepD,ax,bad,src,we,w5,cm,pn,au,csplit21,csplit23]
     ·linarith only[un,ut,bi,nv,en,stepD,ax,bad,src,we,w2,w5,cm,pn,csplit19,csplit20]
    ·linarith only[un,ut,bi,so,nv,an,ax,bad,src,we,w2,cm,cdiv,pn,csplit4,csplit3]
   ·linarith only[un,ut,bi,so,nv,en,stepD,ax,bad,src,we,w2,w5,cm,pn,csplit19]

set_option maxHeartbeats 32000000 in
theorem payE256hx72 : Eligible53 .even 256 ⟨100000128,100000128,-120325816,41880102,55955103,-97835125,-58119914,1138296,18404703,20325912,2063414,32,0,0,0,0,0⟩:=by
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
  have stepD:k-r+w=128*((k-r+w)/128):=by clear * - div;omega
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
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((41880102)*k+(55955103)*(r-u)+(-97835125)*e+(-58119914)*(w-u)+(100000128)*i+(-120325816)*v+(1138296)*(2*(a/2)+2*T-2*u)+(18404703)*c+(20325912)*0+(32)*T+(2063414)*p):=by clear * - contra;omega
  rcases lt_or_ge ((a/2)) (0) with csplit0|csplit0
  ·linarith only[an,ax,csplit0]
  ·rcases gap with gap|gap
   ·rcases hv with hv|hv
    ·linarith only[un,ut,nb,so,ii,rn,cz,hv,bad,hz,gap,pn,csplit0]
    ·linarith only[un,ut,nb,so,ii,hiv,cz,ax,hv,bad,tight,gap,pn]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (e) (1) with csplit1|csplit1
     ·linarith only[un,ut,nb,so,ii,rn,an,cz,ax,hv,bad,gap,pn,csplit1]
     ·rcases source with source|source
      ·rcases lt_or_ge (((k-r+w)/128)) (0) with csplit2|csplit2
       ·rcases neg with neg|neg
        ·linarith only[un,ut,nb,so,nv,an,eu,cz,stepD,ax,bad,source,neg,pn,csplit2]
        ·linarith only[un,ut,nb,so,ii,nv,an,eu,cz,stepD,ax,bad,neg,pn,csplit2]
       ·rcases lt_or_ge (w) (1) with csplit3|csplit3
        ·linarith only[un,ut,ii,eu,cz,stepD,hv,bad,gap,pn,csplit2,csplit0,csplit3]
        ·rcases lt_or_ge (((k-r+w)/128)) (1) with csplit4|csplit4
         ·rcases lt_or_ge (k) (2) with csplit5|csplit5
          ·rcases lt_or_ge ((a/2)) (1) with csplit6|csplit6
           ·linarith only[ax,tight,source,csplit3,csplit6]
           ·rcases lt_or_ge (w) (2) with csplit7|csplit7
            ·linarith only[un,ut,ii,eu,cz,stepD,hv,bad,gap,pn,csplit2,csplit6,csplit7]
            ·rcases lt_or_ge ((a/2)) (2) with csplit8|csplit8
             ·linarith only[ax,tight,source,csplit7,csplit8]
             ·linarith only[un,ut,nb,so,ii,eu,cz,hv,bad,gap,pn,csplit7,csplit8]
          ·linarith only[un,ut,ii,eu,cz,ax,hv,bad,tight,gap,pn,csplit3,csplit5]
         ·linarith only[un,ut,nb,so,ii,eu,cz,stepD,ax,hv,bad,tight,gap,floor,csplit4]
      ·linarith only[source,csplit1]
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
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have stepD:k-r+w=128*((k-r+w)/128):=by clear * - div;omega
  have ax:2*(a/2)≤a∧a≤2*(a/2)+1:=by clear * - an;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have pn:=h.pay.pos
  have fl:=h.pay.floor
  have pl:=h.pay.pole
  have f0:=h.pay.fixed
  have f1:=h.pay.fixed67
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((41880102)*k+(55955103)*(r-u)+(-97835125)*e+(-58119914)*(w-u)+(100000128)*i+(-120325816)*v+(1138296)*(2*(a/2)+2*T-2*u)+(18404703)*c+(20325912)*e+(32)*T+(2063414)*p):=by clear * - contra;omega
  rcases lt_or_ge (((k-r+w)/128)) (1) with csplit6|csplit6
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (((k-r+w)/128)) (0) with csplit3|csplit3
    ·linarith only[un,ut,nb,so,ki,an,eu,cz,stepD,ax,hv,bad,pn,ue,csplit3]
    ·rcases lt_or_ge ((a/2)) (0) with csplit2|csplit2
     ·linarith only[an,ax,csplit2]
     ·rcases lt_or_ge (i) (1) with csplit0|csplit0
      ·rcases lt_or_ge (e) (1) with csplit1|csplit1
       ·linarith only[un,ut,nb,so,ii,rn,cz,hv,bad,we,pn,csplit1,csplit2]
       ·rcases lt_or_ge (w) (1) with csplit4|csplit4
        ·linarith only[un,ut,ii,an,cz,stepD,ax,hv,bad,pn,ue,csplit1,csplit3,csplit4]
        ·rcases lt_or_ge (k) (1) with csplit5|csplit5
         ·linarith only[nb,so,nv,csplit0,csplit4,csplit5]
         ·linarith only[un,ut,nb,so,ii,an,eu,cz,stepD,ax,hv,bad,pn,csplit5,csplit6]
      ·rcases lt_or_ge (k) (0) with csplit7|csplit7
       ·rcases lt_or_ge (((r-e)/2)) (0) with csplit8|csplit8
        ·linarith only[rn,eu,stepR,csplit8]
        ·linarith only[nb,so,nv,hiv,stepR,stepD,isrc,csplit3,csplit7,csplit8]
       ·linarith only[un,ut,nb,so,an,eu,cz,stepD,ax,hv,bad,pn,csplit0,csplit6,csplit7]
   ·rcases lt_or_ge (((k-r+w)/128)) (0) with csplit3|csplit3
    ·linarith only[un,ut,nb,so,hiv,eu,cz,stepD,ax,hv,bad,pn,au,ue,csplit3]
    ·rcases lt_or_ge (k) (3) with csplit10|csplit10
     ·rcases lt_or_ge (((r-e)/2)) (1) with csplit11|csplit11
      ·rcases lt_or_ge (w) (0) with csplit12|csplit12
       ·linarith only[un,ut,ii,hiv,cz,stepD,ax,hv,bad,pn,au,ue,csplit3,csplit12]
       ·linarith only[eu,stepR,stepD,hv,csplit11,csplit12,csplit6]
      ·linarith only[un,ut,nb,so,ii,eu,cz,stepR,ax,hv,bad,pn,au,csplit10,csplit11]
     ·linarith only[un,ut,nb,so,ii,hiv,eu,cz,stepD,ax,bad,pn,au,csplit10,csplit6]
  ·linarith only[un,ut,nb,so,ii,hiv,eu,cz,stepD,ax,bad,we,pn,au,csplit6]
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
  have stepD:k-r+w=128*((k-r+w)/128):=by clear * - div;omega
  have ax:2*(a/2)≤a∧a≤2*(a/2)+1:=by clear * - an;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have gdiv:g=256*(g/256):=by clear * - hg;omega
  have cdiv:c=512*(c/512)∧c≤g:=by clear * - hg cg;omega
  have pn:=h.pay.pos
  have fl:=h.pay.floor
  have pl:=h.pay.pole
  have f0:=h.pay.fixed
  have f1:=h.pay.fixed67
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have edge:1≤T∨1≤ i∨1≤e∨5*w≤4*g+4*r∨a=4*(a/4):=by clear * - e0 ii en pl;omega
  have lit:=h.pay.litH (by clear * - gh;omega) hw we
  unfold Light54.SH Light54.HighLimit at lit
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((41880102)*k+(55955103)*(r-u)+(-97835125)*e+(-58119914)*(w-u)+(100000128)*i+(-120325816)*v+(1138296)*(2*(a/2)+2*T-2*u)+(18404703)*c+(20325912)*e+(32)*T+(2063414)*p):=by clear * - contra;omega
  rcases lt_or_ge (((k-r+w)/128)) (9) with csplit18|csplit18
  ·rcases lt_or_ge (i) (1) with csplit1|csplit1
   ·rcases lt_or_ge ((a/2)) (0) with csplit5|csplit5
    ·linarith only[an,ax,csplit5]
    ·rcases lt_or_ge (((k-r+w)/128)) (3) with csplit2|csplit2
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (k) (154) with csplit4|csplit4
       ·linarith only[un,ut,nb,so,nv,an,eu,cz,ax,bad,gh,we,pn,csplit1,csplit4]
       ·rcases lt_or_ge (w) (308) with csplit6|csplit6
        ·linarith only[un,ut,ii,an,eu,cz,hv,bad,gh,we,pn,csplit4,csplit5,csplit6]
        ·rcases lt_or_ge ((a/2)) (1) with csplit7|csplit7
         ·linarith only[un,ut,nb,so,ii,eu,stepD,ax,bad,we,cm,pn,csplit2,csplit4,csplit6,csplit7]
         ·linarith only[un,ut,nb,so,nv,eu,cz,stepD,ax,bad,gh,we,pn,csplit1,csplit2,csplit7]
      ·linarith only[un,ut,nb,so,ii,eu,cz,stepD,ax,hv,bad,gh,we,pn,au,csplit2]
     ·rcases lt_or_ge ((c/512)) (1) with csplit8|csplit8
      ·rcases lit0 with lit0|lit0|lit0
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[fixed67,lit0]
        ·rcases lt_or_ge (e) (1) with csplit3|csplit3
         ·rcases hv with hv|hv
          ·linarith only[un,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,floor,fixed67,csplit1,csplit2,csplit8,csplit3]
          ·linarith only[un,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,floor,fixed67,csplit1,csplit2,csplit8,csplit3]
         ·rcases lt_or_ge (k) (214) with csplit11|csplit11
          ·linarith only[nv,stepD,w2,w5,cm,cdiv,csplit1,csplit2,csplit8,csplit3,csplit11]
          ·rcases hv with hv|hv
           ·rcases lt_or_ge ((T/4)) (87) with csplit10|csplit10
            ·linarith only[un,ii,eu,ax,hv,bad,we,w5,cm,cdiv,tu,floor,fixed67,csplit8,csplit10,csplit11]
            ·linarith only[un,eu,ax,hv,bad,we,w2,w5,cm,cdiv,tu,floor,csplit1,csplit8,csplit10,csplit11]
           ·rcases tv with tv|tv
            ·linarith only[tv,lit0]
            ·rcases lt_or_ge ((T/4)) (86) with csplit9|csplit9
             ·linarith only[un,stepD,ax,hv,bad,we,w5,cm,cdiv,tu,tv,fixed67,csplit1,csplit2,csplit8,csplit3,csplit9]
             ·linarith only[un,eu,ax,hv,bad,we,w5,cm,cdiv,tu,tv,floor,csplit1,csplit8,csplit9,csplit11]
       ·linarith only[un,ut,ii,hiv,eu,stepD,ax,bad,we,w2,w5,cm,cdiv,lit0,csplit2,csplit8]
       ·rcases fixed with fixed|fixed
        ·rcases hv with hv|hv
         ·rcases lit10 with lit10|lit10|lit10|lit10
          ·linarith only[fixed,lit10]
          ·linarith only[un,ut,eu,stepD,ax,hv,bad,we,w5,cm,cdiv,lit0,lit10,csplit1,csplit2,csplit8]
          ·linarith only[un,ut,eu,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,lit10,csplit1,csplit2,csplit8]
          ·rcases lt_or_ge (w) (373) with csplit12|csplit12
           ·rcases lt_or_ge (k) (222) with csplit13|csplit13
            ·rcases lt_or_ge (w) (372) with csplit14|csplit14
             ·linarith only[un,ut,eu,stepD,ax,hv,bad,we,w5,cm,cdiv,lit10,csplit1,csplit2,csplit8,csplit14]
             ·rcases lt_or_ge (p) (325) with csplit15|csplit15
              ·linarith only[eu,stepD,hv,we,w5,cm,cdiv,lit10,csplit1,csplit2,csplit8,csplit12,csplit15]
              ·linarith only[un,ut,eu,stepD,ax,hv,bad,we,w5,cm,cdiv,csplit1,csplit2,csplit8,csplit14,csplit15]
            ·linarith only[un,ut,ii,eu,ax,hv,bad,we,w5,cm,cdiv,lit10,csplit8,csplit12,csplit13]
           ·linarith only[un,ut,eu,stepD,ax,hv,bad,we,w5,cm,cdiv,floor,csplit1,csplit2,csplit8,csplit12]
         ·linarith only[un,ut,eu,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,lit0,csplit1,csplit2,csplit8]
        ·linarith only[un,ii,hiv,eu,stepD,ax,bad,we,w5,cm,cdiv,floor,fixed,lit0,csplit2,csplit8]
      ·rcases lt_or_ge (((k-r+w)/128)) (8) with csplit16|csplit16
       ·linarith only[un,ut,nb,so,nv,an,eu,stepD,ax,bad,we,w2,w5,cdiv,pn,csplit8,csplit16]
       ·rcases hv with hv|hv
        ·rcases lt_or_ge ((g/256)) (3) with csplit22|csplit22
         ·rcases lit0 with lit0|lit0|lit0
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[fixed67,lit0]
           ·linarith only[un,eu,stepD,ax,hv,bad,we,w2,w5,cm,gdiv,floor,fixed67,csplit1,csplit16,csplit22]
          ·linarith only[un,ut,eu,stepD,ax,hv,bad,we,w2,w5,cm,gdiv,lit0,csplit1,csplit16,csplit22]
          ·linarith only[un,ut,eu,stepD,ax,hv,bad,we,w5,cm,gdiv,floor,lit0,csplit1,csplit16,csplit22]
         ·rcases lt_or_ge (w) (1024) with csplit23|csplit23
          ·linarith only[un,ut,ii,an,eu,stepD,ax,hv,bad,we,cm,gdiv,pn,csplit16,csplit22,csplit23]
          ·rcases lt_or_ge (e) (1) with csplit3|csplit3
           ·linarith only[un,ut,nb,so,ii,nv,stepD,bad,w2,cm,gdiv,pn,csplit18,csplit22,csplit3,csplit5]
           ·rcases lt_or_ge (k) (513) with csplit24|csplit24
            ·rcases lt_or_ge (((r-e)/2)) (256) with csplit26|csplit26
             ·linarith only[an,eu,stepR,we,w5,csplit1,csplit23,csplit26]
             ·linarith only[nb,so,nv,stepR,stepD,csplit1,csplit16,csplit3,csplit24,csplit26]
            ·linarith only[un,ut,ii,eu,stepD,ax,hv,bad,we,cm,gdiv,pn,csplit18,csplit22,csplit23,csplit24]
        ·linarith only[un,ut,ii,eu,ax,hv,bad,we,w2,w5,cm,cdiv,pn,csplit8]
   ·rcases lt_or_ge (w) (308) with csplit6|csplit6
    ·linarith only[un,ut,nb,so,an,eu,cz,ax,bad,gh,we,pn,au,csplit1,csplit6]
    ·rcases lt_or_ge ((c/512)) (1) with csplit8|csplit8
     ·rcases lt_or_ge (((k-r+w)/128)) (3) with csplit2|csplit2
      ·rcases lt_or_ge (k) (153) with csplit27|csplit27
       ·linarith only[nb,so,nv,hiv,csplit6,csplit27]
       ·linarith only[un,ut,hiv,eu,cz,stepD,ax,bad,we,cm,pn,csplit1,csplit6,csplit2,csplit27]
      ·rcases lit0 with lit0|lit0|lit0
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[fixed67,lit0]
        ·rcases lt_or_ge (k) (213) with csplit30|csplit30
         ·rcases lt_or_ge (w) (343) with csplit29|csplit29
          ·linarith only[nv,hiv,stepD,w2,csplit2,csplit29,csplit30]
          ·linarith only[nv,hiv,stepD,src,w5,cm,cdiv,csplit2,csplit8,csplit29,csplit30]
         ·rcases lt_or_ge ((T/4)) (89) with csplit28|csplit28
          ·rcases lt_or_ge (w) (346) with csplit31|csplit31
           ·rcases lt_or_ge (((k-r+w)/128)) (4) with csplit32|csplit32
            ·rcases lt_or_ge ((T/4)) (88) with csplit33|csplit33
             ·linarith only[un,hiv,eu,stepD,ax,bad,we,cm,cdiv,tu,fixed67,csplit1,csplit8,csplit30,csplit31,csplit32,csplit33]
             ·rcases lt_or_ge (((r-e)/2)) (87) with csplit34|csplit34
              ·linarith only[un,hiv,eu,stepR,stepD,ax,bad,we,cm,cdiv,tu,fixed67,csplit1,csplit8,csplit28,csplit30,csplit32,csplit34]
              ·linarith only[un,hiv,eu,cz,stepR,ax,bad,we,cm,floor,fixed67,csplit1,csplit30,csplit31,csplit34]
            ·linarith only[un,an,eu,stepD,ax,bad,we,w2,w5,cm,tu,floor,fixed67,csplit28,csplit31,csplit32]
           ·linarith only[un,hiv,stepD,ax,bad,src,we,w5,cm,cdiv,tu,fixed67,csplit1,csplit2,csplit8,csplit28,csplit31]
          ·rcases lt_or_ge (((k-r+w)/128)) (4) with csplit32|csplit32
           ·rcases lt_or_ge (w) (345) with csplit35|csplit35
            ·linarith only[un,hiv,eu,cz,stepD,ax,bad,we,cm,tu,floor,csplit1,csplit28,csplit30,csplit32,csplit35]
            ·rcases lt_or_ge (k) (214) with csplit11|csplit11
             ·rcases lt_or_ge (u) (1) with csplit17|csplit17
              ·rcases lt_or_ge ((T/4)) (90) with csplit36|csplit36
               ·rcases lt_or_ge (((r-e)/2)) (87) with csplit34|csplit34
                ·linarith only[eu,stepR,stepD,csplit30,csplit32,csplit35,csplit34]
                ·linarith only[nv,hiv,stepR,stepD,src,w5,cm,cdiv,csplit2,csplit8,csplit11,csplit34]
               ·linarith only[un,hiv,eu,stepD,ax,bad,we,w5,cm,cdiv,tu,floor,csplit1,csplit8,csplit30,csplit32,csplit36]
              ·linarith only[hiv,eu,stepD,ax,bad,we,w5,cm,cdiv,tu,floor,csplit1,csplit8,csplit28,csplit30,csplit32,csplit17]
             ·linarith only[un,hiv,eu,stepD,ax,bad,we,w5,cm,cdiv,tu,floor,csplit1,csplit8,csplit28,csplit32,csplit11]
           ·linarith only[un,nv,hiv,eu,stepD,ax,bad,we,w2,w5,cm,cdiv,tu,floor,csplit8,csplit28,csplit32]
       ·linarith only[un,ut,hiv,eu,stepD,ax,bad,we,w2,w5,cm,cdiv,lit0,csplit1,csplit2,csplit8]
       ·rcases fixed with fixed|fixed
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·linarith only[fixed,lit10]
         ·linarith only[un,ut,hiv,eu,stepD,ax,bad,we,w2,w5,cm,cdiv,lit0,lit10,csplit2,csplit8]
         ·linarith only[un,ut,hiv,eu,stepD,ax,bad,we,w2,w5,cm,cdiv,lit10,csplit1,csplit2,csplit8]
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·linarith only[un,ut,hiv,eu,stepD,ax,bad,we,w2,cm,cdiv,lit10,lit2,csplit1,csplit2,csplit8]
          ·linarith only[hiv,eu,lit2,csplit1]
          ·linarith only[un,ut,nv,hiv,stepD,ax,bad,src,we,w2,w5,cm,cdiv,lit2,csplit2,csplit8]
        ·linarith only[un,hiv,eu,stepD,ax,bad,we,w5,cm,cdiv,floor,fixed,lit0,csplit1,csplit2,csplit8]
     ·rcases lt_or_ge (((k-r+w)/128)) (8) with csplit16|csplit16
      ·linarith only[un,ut,nb,so,nv,an,eu,stepD,ax,bad,w2,cdiv,pn,csplit1,csplit8,csplit16]
      ·rcases lt_or_ge (((r-e)/2)) (256) with csplit26|csplit26
       ·linarith only[un,ut,nv,an,eu,stepR,stepD,ax,bad,w2,cdiv,pn,csplit1,csplit8,csplit16,csplit26]
       ·rcases lt_or_ge ((g/256)) (3) with csplit22|csplit22
        ·linarith only[un,ut,nb,so,hiv,eu,stepR,ax,bad,we,w5,cm,gdiv,pn,floor,csplit26,csplit22]
        ·rcases lt_or_ge (w) (1026) with csplit21|csplit21
         ·linarith only[un,ut,hiv,stepR,stepD,ax,bad,src,we,cm,gdiv,pn,csplit1,csplit16,csplit26,csplit22,csplit21]
         ·rcases lt_or_ge (w) (1027) with csplit37|csplit37
          ·rcases lt_or_ge (k) (512) with csplit38|csplit38
           ·linarith only[nb,so,nv,hiv,csplit21,csplit38]
           ·linarith only[un,ut,hiv,eu,stepD,ax,bad,we,cm,gdiv,pn,csplit1,csplit18,csplit22,csplit21,csplit38]
          ·linarith only[un,ut,nb,so,nv,hiv,eu,stepD,ax,bad,we,w5,cm,pn,csplit18,csplit37]
  ·linarith only[un,ut,nb,so,nv,an,eu,stepD,ax,bad,we,w2,w5,cm,pn,csplit18]

set_option maxHeartbeats 32000000 in
theorem payE512wx72 : Eligible53 .even 512 ⟨100000128,128,-125841394,34599158,71950255,-106549333,-65400858,0,24252384,1200000032,3147621,4734502,0,0,0,0,0⟩:=by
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
  have stepD:k-r+w=256*((k-r+w)/256):=by clear * - div;omega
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
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((34599158)*k+(71950255)*(r-u)+(-106549333)*e+(-65400858)*(w-u)+(100000128)*i+(-100000000)*b+(-125841394)*v+(24252384)*c+(1200000032)*0+(4734502)*T+(3147621)*p):=by clear * - contra;omega
  rcases vc with vc|vc
  ·rcases gap with gap|gap
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (i) (1) with csplit0|csplit0
     ·linarith only[un,ut,bi,so,rn,cz,hv,bad,hz,gap,pn,csplit0]
     ·rcases lt_or_ge (((k-r+w)/256)) (1) with csplit1|csplit1
      ·rcases lt_or_ge (w) (1) with csplit2|csplit2
       ·rcases lt_or_ge (((k-r+w)/256)) (0) with csplit3|csplit3
        ·linarith only[un,ut,bi,hiv,rn,ki,cz,stepD,hv,bad,gap,pn,csplit3]
        ·linarith only[un,ut,bi,rn,cz,stepD,hv,bad,gap,pn,csplit0,csplit2,csplit3]
       ·rcases lt_or_ge (b) (1) with csplit4|csplit4
        ·linarith only[un,ut,so,rn,cz,hv,bad,hz,gap,pn,csplit0,csplit4]
        ·rcases lt_or_ge (k) (0) with csplit5|csplit5
         ·linarith only[so,nv,hiv,csplit2,csplit4,csplit5]
         ·linarith only[un,ut,bi,cz,stepD,hv,bad,gap,pn,csplit0,csplit1,csplit2,csplit5]
      ·linarith only[un,ut,bi,hiv,rn,cz,stepD,bad,hz,tight,gap,pn,floor,csplit1]
    ·linarith only[un,ut,bi,hiv,cz,hv,bad,tight,gap,vc,pn]
   ·rcases hv with hv|hv
    ·rcases source with source|source
     ·rcases neg with neg|neg
      ·rcases lt_or_ge (((k-r+w)/256)) (0) with csplit3|csplit3
       ·linarith only[un,ut,bi,so,nv,eu,cz,stepD,bad,source,neg,pn,csplit3]
       ·linarith only[un,ut,bi,eu,cz,stepD,hv,bad,gap,neg,pn,ue,csplit3]
      ·rcases lt_or_ge (((k-r+w)/256)) (0) with csplit3|csplit3
       ·linarith only[un,ut,bi,so,nv,eu,cz,stepD,bad,source,neg,pn,csplit3]
       ·linarith only[un,ut,bi,eu,cz,stepD,hv,bad,source,gap,pn,ue,csplit3]
     ·rcases lt_or_ge (e) (1) with csplit6|csplit6
      ·linarith only[un,ut,bi,hiv,rn,ki,cz,hv,bad,gap,pn,csplit6]
      ·linarith only[source,csplit6]
    ·linarith only[un,ut,bi,eu,cz,hv,bad,gap,vc,pn,ue]
  ·linarith only[un,ut,bi,so,ii,hiv,cz,bad,vc,pn]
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
  have pn:=h.pay.pos
  have fl:=h.pay.floor
  have pl:=h.pay.pole
  have f0:=h.pay.fixed
  have f1:=h.pay.fixed67
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((34599158)*k+(71950255)*(r-u)+(-106549333)*e+(-65400858)*(w-u)+(100000128)*i+(-100000000)*b+(-125841394)*v+(24252384)*c+(1200000032)*e+(4734502)*T+(3147621)*p):=by clear * - contra;omega
  linarith only[un,ut,bi,so,nv,rn,en,cz,bad,we,isrc,pn]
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
  have stepD:k-r+w=256*((k-r+w)/256):=by clear * - div;omega
  have ax:2*(a/2)≤a∧a≤2*(a/2)+1:=by clear * - an;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have cdiv:c=1024*(c/1024)∧c≤g:=by clear * - hg cg;omega
  have pn:=h.pay.pos
  have fl:=h.pay.floor
  have pl:=h.pay.pole
  have f0:=h.pay.fixed
  have f1:=h.pay.fixed67
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have edge:1≤T∨1≤ i∨1≤e∨5*w≤4*g+4*r∨a=4*(a/4):=by clear * - e0 ii en pl;omega
  have lit:=h.pay.litH (by clear * - gh;omega) hw we
  unfold Light54.SH Light54.HighLimit at lit
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((34599158)*k+(71950255)*(r-u)+(-106549333)*e+(-65400858)*(w-u)+(100000128)*i+(-100000000)*b+(-125841394)*v+(24252384)*c+(1200000032)*e+(4734502)*T+(3147621)*p):=by clear * - contra;omega
  rcases lt_or_ge (((k-r+w)/256)) (3) with csplit0|csplit0
  ·rcases lt_or_ge (k) (308) with csplit1|csplit1
   ·rcases lt_or_ge (i) (1) with csplit2|csplit2
    ·rcases lt_or_ge (e) (1) with csplit3|csplit3
     ·rcases lt_or_ge (((k-r+w)/256)) (2) with csplit4|csplit4
      ·linarith only[un,ut,bi,so,nv,an,en,cz,stepD,bad,gh,src,we,pn,csplit4]
      ·linarith only[nb,so,nv,an,stepD,gh,we,csplit1,csplit2,csplit4]
     ·linarith only[un,ut,nb,so,nv,an,cz,bad,gh,we,pn,csplit1,csplit2,csplit3]
    ·linarith only[un,ut,nb,so,nv,an,cz,bad,gh,src,we,pn,csplit1,csplit2]
   ·linarith only[un,ut,bi,ii,an,en,cz,stepD,bad,gh,src,we,pn,csplit0,csplit1]
  ·rcases lt_or_ge ((c/1024)) (1) with csplit5|csplit5
   ·rcases fixed67 with fixed67|fixed67
    ·rcases lit0 with lit0|lit0|lit0
     ·linarith only[fixed67,lit0]
     ·rcases fixed with fixed|fixed
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (w) (683) with csplit21|csplit21
        ·linarith only[un,ut,bi,ii,an,en,cz,stepD,bad,gh,src,we,lit0,csplit0,csplit21]
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·linarith only[fixed,lit10]
         ·rcases lt_or_ge (p) (1680) with csplit22|csplit22
          ·rcases lt_or_ge (e) (1) with csplit3|csplit3
           ·linarith only[nv,stepD,src,we,cm,cdiv,lit0,lit10,lit2,csplit0,csplit5,csplit3,csplit22]
           ·linarith only[un,ut,bi,an,stepD,bad,src,we,w2,cm,cdiv,lit0,lit2,csplit0,csplit5,csplit3]
          ·rcases hv with hv|hv
           ·linarith only[un,ut,bi,ii,en,stepD,hv,bad,we,cm,cdiv,lit2,csplit0,csplit5,csplit21,csplit22]
           ·linarith only[un,ut,bi,ii,en,stepD,hv,bad,src,we,cm,cdiv,lit2,csplit0,csplit5,csplit22]
         ·linarith only[un,ut,bi,ii,en,stepD,bad,src,we,cm,cdiv,lit10,lit2,csplit0,csplit5,csplit21]
         ·linarith only[un,ut,bi,an,en,stepD,bad,src,we,w2,cm,cdiv,lit10,lit2,csplit0,csplit5]
       ·linarith only[un,ut,bi,ii,stepD,bad,src,we,w2,w5,cm,cdiv,lit0,lit2,csplit0,csplit5]
       ·linarith only[un,ut,bi,nv,en,stepD,bad,src,we,w2,w5,cm,cdiv,lit2,csplit0,csplit5]
      ·linarith only[bi,nv,en,stepD,bad,src,we,w2,w5,cm,cdiv,au,fixed,lit0,csplit0,csplit5]
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed67,lit2]
      ·rcases fixed with fixed|fixed
       ·rcases lt_or_ge (w) (683) with csplit21|csplit21
        ·linarith only[un,ut,bi,ii,an,en,cz,stepD,bad,gh,src,we,lit0,csplit0,csplit21]
        ·linarith only[un,ut,bi,ii,en,stepD,bad,src,we,cm,cdiv,lit0,lit2,csplit0,csplit5,csplit21]
       ·linarith only[bi,an,en,stepD,bad,src,we,w2,cm,cdiv,au,fixed,lit0,lit2,csplit0,csplit5]
      ·rcases lit10 with lit10|lit10|lit10|lit10
       ·linarith only[fixed67,lit10]
       ·linarith only[un,ut,bi,ii,stepD,bad,src,we,w2,cm,cdiv,lit0,lit10,lit2,csplit0,csplit5]
       ·linarith only[un,ut,bi,ii,stepD,bad,src,we,w2,w5,cm,cdiv,lit10,lit2,csplit0,csplit5]
       ·rcases hv with hv|hv
        ·rcases lt_or_ge (i) (1) with csplit2|csplit2
         ·rcases lt_or_ge (((k-r+w)/256)) (4) with csplit14|csplit14
          ·rcases lt_or_ge (e) (1) with csplit3|csplit3
           ·linarith only[ii,hv,lit2,csplit3]
           ·rcases lt_or_ge (k) (443) with csplit25|csplit25
            ·rcases lt_or_ge (w) (743) with csplit26|csplit26
             ·rcases lt_or_ge (k) (442) with csplit27|csplit27
              ·linarith only[un,ut,bi,stepD,hv,bad,we,w5,cm,cdiv,lit10,csplit0,csplit5,csplit2,csplit27,csplit3]
              ·linarith only[un,ut,bi,hv,bad,we,w5,cm,cdiv,lit10,csplit5,csplit2,csplit26,csplit27,csplit3]
             ·rcases lt_or_ge ((a/2)) (68) with csplit28|csplit28
              ·linarith only[ax,hv,we,w5,cm,cdiv,lit2,csplit5,csplit2,csplit26,csplit28]
              ·rcases lt_or_ge (((r-e)/2)) (209) with csplit29|csplit29
               ·rcases lt_or_ge (p) (700) with csplit30|csplit30
                ·rcases lt_or_ge (w) (744) with csplit31|csplit31
                 ·linarith only[eu,stepD,ax,hv,gh,we,lit10,csplit0,csplit2,csplit28,csplit30,csplit31]
                 ·linarith only[eu,stepR,ax,we,w5,csplit2,csplit28,csplit29,csplit31]
                ·rcases lt_or_ge (w) (744) with csplit31|csplit31
                 ·linarith only[un,ut,bi,ii,cz,stepR,stepD,ax,hv,bad,gh,we,csplit0,csplit28,csplit29,csplit30,csplit31]
                 ·linarith only[eu,stepR,ax,we,w5,csplit2,csplit28,csplit29,csplit31]
               ·linarith only[stepR,stepD,w5,cm,cdiv,csplit0,csplit5,csplit2,csplit25,csplit29,csplit3]
            ·linarith only[un,ut,bi,cz,stepD,hv,bad,we,cm,floor,lit10,csplit2,csplit25,csplit14,csplit3]
          ·linarith only[un,ut,bi,ii,stepD,hv,bad,we,w5,cm,cdiv,floor,lit10,lit2,csplit5,csplit14]
         ·linarith only[eu,hv,lit2,csplit2]
        ·linarith only[un,ut,bi,ii,stepD,hv,bad,src,we,w2,cm,cdiv,lit10,lit2,csplit0,csplit5]
      ·linarith only[un,ut,bi,nv,en,stepD,bad,src,we,w2,w5,cm,cdiv,lit2,csplit0,csplit5]
    ·rcases lt_or_ge (e) (1) with csplit3|csplit3
     ·rcases lt_or_ge ((T/4)) (171) with csplit6|csplit6
      ·rcases lt_or_ge (w) (687) with csplit9|csplit9
       ·rcases lt_or_ge (k) (428) with csplit10|csplit10
        ·rcases lt_or_ge (w) (686) with csplit12|csplit12
         ·rcases lt_or_ge (k) (427) with csplit13|csplit13
          ·linarith only[nv,stepD,src,w2,w5,cm,cdiv,csplit0,csplit5,csplit3,csplit13]
          ·rcases lt_or_ge (((k-r+w)/256)) (4) with csplit14|csplit14
           ·linarith only[un,bi,ii,en,stepD,bad,src,we,cm,cdiv,tu,fixed67,csplit5,csplit6,csplit12,csplit13,csplit14]
           ·linarith only[un,bi,nv,an,stepD,bad,src,we,w2,cm,tu,fixed67,csplit6,csplit10,csplit12,csplit14]
         ·rcases lt_or_ge ((T/4)) (170) with csplit11|csplit11
          ·linarith only[un,bi,nv,en,stepD,bad,src,we,w5,cm,cdiv,tu,fixed67,csplit0,csplit5,csplit11,csplit12]
          ·rcases lt_or_ge (((r-e)/2)) (173) with csplit15|csplit15
           ·linarith only[nv,stepR,src,w5,cm,cdiv,csplit5,csplit3,csplit12,csplit15]
           ·linarith only[un,bi,ii,en,cz,stepR,stepD,bad,src,we,cm,tu,floor,csplit0,csplit9,csplit11,csplit15]
        ·linarith only[un,bi,ii,en,bad,src,we,w5,cm,cdiv,tu,fixed67,csplit5,csplit6,csplit9,csplit10]
       ·linarith only[un,bi,nv,en,stepD,bad,src,we,w5,cm,cdiv,floor,fixed67,csplit0,csplit5,csplit9]
      ·rcases lt_or_ge (i) (1) with csplit2|csplit2
       ·rcases lt_or_ge (k) (427) with csplit13|csplit13
        ·linarith only[nv,en,stepD,w2,w5,cm,cdiv,csplit0,csplit5,csplit2,csplit13]
        ·rcases tv with tv|tv
         ·linarith only[un,tu,tv,csplit6]
         ·rcases lt_or_ge (((k-r+w)/256)) (4) with csplit14|csplit14
          ·rcases lt_or_ge ((T/4)) (172) with csplit18|csplit18
           ·rcases lt_or_ge (w) (685) with csplit19|csplit19
            ·linarith only[un,bi,ii,en,stepD,bad,src,we,cm,cdiv,tu,fixed67,csplit5,csplit13,csplit14,csplit18,csplit19]
            ·linarith only[un,bi,ii,en,cz,stepD,bad,src,we,cm,tu,floor,csplit6,csplit13,csplit14,csplit19]
           ·linarith only[un,bi,en,cz,stepD,bad,src,we,cm,au,tu,tv,floor,csplit13,csplit14,csplit18]
          ·linarith only[un,bi,en,stepD,bad,src,we,w2,w5,cm,cdiv,tu,floor,csplit5,csplit6,csplit2,csplit14]
       ·linarith only[un,bi,nv,stepD,bad,src,we,w2,w5,cm,cdiv,tu,floor,csplit0,csplit5,csplit6,csplit2]
     ·linarith only[un,bi,nv,stepD,bad,src,we,w2,w5,cm,cdiv,floor,fixed67,csplit0,csplit5,csplit3]
   ·rcases lt_or_ge (((k-r+w)/256)) (9) with csplit32|csplit32
    ·linarith only[un,ut,bi,so,nv,en,stepD,bad,src,w2,cdiv,pn,csplit5,csplit32]
    ·linarith only[un,ut,bi,so,nv,en,stepD,bad,src,w2,w5,cm,pn,csplit32]

set_option maxHeartbeats 32000000 in
theorem payE512ux72 : Eligible53 .even 512 ⟨100000128,128,-147258473,2000016,145258569,-147258505,-98000000,25938774,48741495,1200000032,9762862,32,0,0,0,0,0⟩:=by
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
  have stepD:k-r+w=256*((k-r+w)/256):=by clear * - div;omega
  have ax:2*(a/2)≤a∧a≤2*(a/2)+1:=by clear * - an;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have source:i≤0∨e=0:=by clear * - s0 hiv nv ii;omega
  have gap:e≤0∨w+1≤r:=by clear * - g0 en eu;omega
  have vc:v≤0∨e=0∧2≤r∧w≤0:=by clear * - v0 hiv nv ii;omega
  have pn:=h.pay.pos
  have fl:=h.pay.floor
  have pl:=h.pay.pole
  have f0:=h.pay.fixed
  have f1:=h.pay.fixed67
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((2000016)*k+(145258569)*(r-u)+(-147258505)*e+(-98000000)*(w-u)+(100000128)*i+(-100000000)*b+(-147258473)*v+(25938774)*(2*(a/2)+2*T-2*u)+(48741495)*c+(1200000032)*0+(32)*T+(9762862)*p):=by clear * - contra;omega
  rcases vc with vc|vc
  ·rcases lt_or_ge ((a/2)) (0) with csplit1|csplit1
   ·linarith only[an,ax,csplit1]
   ·rcases gap with gap|gap
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (i) (1) with csplit0|csplit0
      ·linarith only[un,ut,bi,so,rn,cz,hv,bad,hz,gap,pn,csplit0,csplit1]
      ·rcases lt_or_ge (((k-r+w)/256)) (1) with csplit2|csplit2
       ·rcases lt_or_ge (w) (1) with csplit3|csplit3
        ·rcases lt_or_ge (((k-r+w)/256)) (0) with csplit4|csplit4
         ·linarith only[un,ut,bi,so,hiv,rn,ki,an,cz,stepD,ax,bad,gap,pn,csplit4]
         ·linarith only[un,ut,bi,rn,cz,stepD,hv,bad,gap,pn,csplit0,csplit3,csplit4,csplit1]
        ·rcases lt_or_ge (k) (0) with csplit5|csplit5
         ·linarith only[un,ut,so,nv,hiv,rn,cz,bad,gap,pn,csplit3,csplit5,csplit1]
         ·linarith only[un,ut,bi,an,cz,stepD,ax,hv,bad,gap,pn,csplit0,csplit2,csplit3,csplit5]
       ·linarith only[un,ut,bi,nv,hiv,rn,cz,stepD,ax,bad,hz,tight,gap,floor,csplit2]
     ·linarith only[un,ut,bi,hiv,cz,ax,hv,bad,tight,gap,vc,pn]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (e) (1) with csplit7|csplit7
      ·linarith only[un,ut,bi,hiv,rn,ki,an,cz,ax,hv,bad,gap,pn,csplit7]
      ·rcases source with source|source
       ·rcases lt_or_ge (((k-r+w)/256)) (0) with csplit4|csplit4
        ·linarith only[un,ut,bi,ki,an,eu,cz,stepD,ax,hv,bad,source,pn,ue,csplit4]
        ·linarith only[un,ut,bi,eu,cz,stepD,hv,bad,source,gap,pn,ue,csplit4,csplit1]
       ·linarith only[source,csplit7]
     ·linarith only[un,ut,bi,eu,cz,ax,hv,bad,gap,vc,pn,ue]
  ·linarith only[un,ut,bi,so,ii,hiv,cz,ax,bad,vc,pn,au]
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
  have bad:0≤ -1-((2000016)*k+(145258569)*(r-u)+(-147258505)*e+(-98000000)*(w-u)+(100000128)*i+(-100000000)*b+(-147258473)*v+(25938774)*(2*(a/2)+2*T-2*u)+(48741495)*c+(1200000032)*e+(32)*T+(9762862)*p):=by clear * - contra;omega
  rcases lt_or_ge ((a/2)) (0) with csplit0|csplit0
  ·linarith only[an,ax,csplit0]
  ·linarith only[un,ut,bi,so,ii,rn,en,cz,bad,we,isrc,pn,csplit0]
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
  have stepD:k-r+w=256*((k-r+w)/256):=by clear * - div;omega
  have ax:2*(a/2)≤a∧a≤2*(a/2)+1:=by clear * - an;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have gdiv:g=512*(g/512):=by clear * - hg;omega
  have cdiv:c=1024*(c/1024)∧c≤g:=by clear * - hg cg;omega
  have pn:=h.pay.pos
  have fl:=h.pay.floor
  have pl:=h.pay.pole
  have f0:=h.pay.fixed
  have f1:=h.pay.fixed67
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have edge:1≤T∨1≤ i∨1≤e∨5*w≤4*g+4*r∨a=4*(a/4):=by clear * - e0 ii en pl;omega
  have lit:=h.pay.litH (by clear * - gh;omega) hw we
  unfold Light54.SH Light54.HighLimit at lit
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((2000016)*k+(145258569)*(r-u)+(-147258505)*e+(-98000000)*(w-u)+(100000128)*i+(-100000000)*b+(-147258473)*v+(25938774)*(2*(a/2)+2*T-2*u)+(48741495)*c+(1200000032)*e+(32)*T+(9762862)*p):=by clear * - contra;omega
  rcases lt_or_ge ((a/2)) (0) with csplit7|csplit7
  ·linarith only[an,ax,csplit7]
  ·rcases lt_or_ge (((k-r+w)/256)) (3) with csplit0|csplit0
   ·rcases lt_or_ge (k) (309) with csplit1|csplit1
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (e) (1) with csplit2|csplit2
      ·rcases lt_or_ge (((k-r+w)/256)) (2) with csplit3|csplit3
       ·linarith only[un,ut,bi,so,nv,an,en,cz,stepD,ax,bad,gh,src,we,pn,csplit3]
       ·rcases lt_or_ge (k) (308) with csplit6|csplit6
        ·linarith only[nb,so,nv,an,stepD,gh,src,we,csplit2,csplit3,csplit6]
        ·linarith only[un,ut,bi,ii,an,en,cz,stepD,hv,bad,gh,we,pn,csplit0,csplit6,csplit7]
      ·linarith only[un,ut,bi,so,nv,an,cz,stepD,ax,bad,gh,src,we,pn,csplit0,csplit2]
     ·linarith only[un,ut,bi,ii,en,cz,ax,hv,bad,gh,src,we,pn,csplit1]
    ·linarith only[un,ut,bi,ii,an,en,cz,stepD,ax,bad,gh,src,we,pn,csplit0,csplit1]
   ·rcases lt_or_ge ((c/1024)) (1) with csplit4|csplit4
    ·rcases fixed67 with fixed67|fixed67
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed67,lit2]
      ·rcases lit0 with lit0|lit0|lit0
       ·linarith only[fixed67,lit0]
       ·rcases lt_or_ge (w) (683) with csplit8|csplit8
        ·linarith only[un,ut,bi,nv,an,en,cz,stepD,ax,bad,gh,src,we,lit0,csplit0,csplit8]
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·linarith only[fixed67,lit10]
         ·rcases lt_or_ge (e) (1) with csplit2|csplit2
          ·rcases lt_or_ge (p) (1680) with csplit9|csplit9
           ·linarith only[nv,stepD,src,we,cm,cdiv,lit0,lit10,lit2,csplit0,csplit4,csplit2,csplit9]
           ·linarith only[un,ut,bi,ii,en,stepD,ax,bad,src,we,cm,cdiv,lit2,csplit0,csplit4,csplit8,csplit9]
          ·linarith only[un,ut,bi,nv,an,stepD,ax,bad,src,we,cm,cdiv,lit0,lit2,csplit0,csplit4,csplit2]
         ·linarith only[un,ut,bi,nv,en,stepD,ax,bad,src,we,cm,cdiv,lit10,lit2,csplit0,csplit4,csplit8]
         ·linarith only[un,ut,bi,an,en,stepD,ax,bad,src,we,w2,cm,cdiv,lit10,lit2,csplit0,csplit4]
       ·linarith only[un,ut,bi,an,en,stepD,ax,bad,src,we,w2,cm,cdiv,lit0,lit2,csplit0,csplit4]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (e) (1) with csplit2|csplit2
        ·linarith only[ii,hv,lit2,csplit2]
        ·rcases lt_or_ge (i) (1) with csplit10|csplit10
         ·rcases lit10 with lit10|lit10|lit10|lit10
          ·linarith only[fixed67,lit10]
          ·rcases lit0 with lit0|lit0|lit0
           ·linarith only[fixed67,lit0]
           ·linarith only[un,ut,bi,an,stepD,ax,bad,we,w2,w5,cm,cdiv,lit0,csplit0,csplit4,csplit2,csplit10]
           ·linarith only[un,ut,bi,stepD,ax,hv,bad,we,w5,cm,cdiv,lit0,lit10,csplit0,csplit4,csplit2,csplit10]
          ·linarith only[un,ut,bi,nv,stepD,ax,bad,we,w2,w5,cm,cdiv,lit10,csplit0,csplit4,csplit2,csplit10]
          ·rcases lt_or_ge (k) (442) with csplit14|csplit14
           ·rcases lt_or_ge (p) (745) with csplit16|csplit16
            ·linarith only[stepD,hv,we,w5,cm,cdiv,lit10,csplit0,csplit4,csplit2,csplit10,csplit14,csplit16]
            ·rcases lt_or_ge (w) (740) with csplit15|csplit15
             ·linarith only[un,ut,bi,stepD,ax,hv,bad,we,w5,cm,cdiv,lit10,csplit0,csplit4,csplit2,csplit10,csplit15]
             ·linarith only[un,ut,bi,stepD,ax,hv,bad,we,w5,cm,cdiv,csplit0,csplit4,csplit2,csplit10,csplit16,csplit15]
           ·rcases lit0 with lit0|lit0|lit0
            ·linarith only[fixed67,lit0]
            ·linarith only[un,ut,bi,an,stepD,ax,bad,we,w2,w5,cm,cdiv,lit0,csplit0,csplit4,csplit2,csplit10]
            ·rcases edge with edge|edge|edge|edge|edge
             ·linarith only[fixed67,edge]
             ·linarith only[eu,hv,lit2,edge]
             ·rcases lt_or_ge (k) (443) with csplit11|csplit11
              ·rcases lt_or_ge (((r-e)/2)) (209) with csplit12|csplit12
               ·rcases lt_or_ge (w) (744) with csplit13|csplit13
                ·rcases lt_or_ge (((k-r+w)/256)) (4) with csplit17|csplit17
                 ·linarith only[un,ut,bi,cz,stepD,ax,hv,bad,gh,we,lit10,edge,csplit10,csplit13,csplit14,csplit17]
                 ·linarith only[nv,stepD,w2,csplit10,csplit11,csplit13,csplit17]
                ·linarith only[eu,stepR,w5,cm,cdiv,csplit4,csplit10,csplit12,csplit13]
               ·linarith only[stepR,stepD,w5,cm,cdiv,edge,csplit0,csplit4,csplit10,csplit11,csplit12]
              ·linarith only[un,ut,bi,ax,hv,bad,we,w5,cm,cdiv,floor,lit0,edge,csplit4,csplit10,csplit11]
             ·rcases lt_or_ge (k) (443) with csplit11|csplit11
              ·rcases lt_or_ge (((r-e)/2)) (209) with csplit12|csplit12
               ·rcases lt_or_ge (((k-r+w)/256)) (4) with csplit17|csplit17
                ·rcases lt_or_ge (w) (744) with csplit13|csplit13
                 ·linarith only[un,ut,bi,cz,stepD,ax,hv,bad,gh,we,lit10,csplit2,csplit10,csplit17,csplit13,csplit14]
                 ·linarith only[eu,stepR,cm,cdiv,edge,csplit4,csplit12,csplit13]
                ·linarith only[an,eu,stepR,stepD,we,edge,csplit11,csplit12,csplit17]
               ·linarith only[stepR,stepD,cm,cdiv,edge,csplit0,csplit4,csplit2,csplit11,csplit12]
              ·linarith only[un,ut,bi,ax,hv,bad,we,cm,cdiv,floor,lit0,edge,csplit4,csplit2,csplit10,csplit11]
             ·rcases lt_or_ge (k) (443) with csplit11|csplit11
              ·rcases lt_or_ge ((a/4)) (35) with csplit18|csplit18
               ·rcases lt_or_ge (((k-r+w)/256)) (4) with csplit17|csplit17
                ·linarith only[un,ut,bi,stepD,ax,hv,bad,we,cm,cdiv,lit10,edge,csplit4,csplit2,csplit10,csplit18,csplit14,csplit17]
                ·linarith only[nb,so,nv,stepD,w2,csplit10,csplit11,csplit17]
               ·linarith only[stepD,we,w5,cm,cdiv,edge,csplit0,csplit4,csplit2,csplit10,csplit11,csplit18]
              ·linarith only[un,ut,bi,ax,hv,bad,we,w5,cm,cdiv,floor,lit0,csplit4,csplit2,csplit10,csplit11]
         ·linarith only[eu,hv,lit2,csplit10]
       ·rcases lit0 with lit0|lit0|lit0
        ·linarith only[fixed67,lit0]
        ·linarith only[un,ut,bi,ii,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,lit0,lit2,csplit0,csplit4]
        ·linarith only[un,ut,bi,ii,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,lit0,lit2,csplit0,csplit4]
      ·linarith only[un,ut,bi,nv,en,stepD,ax,bad,src,we,w2,w5,cm,cdiv,lit2,csplit0,csplit4]
     ·linarith only[un,ut,bi,nv,en,stepD,ax,bad,src,we,w2,w5,cm,cdiv,fixed67,csplit0,csplit4]
    ·rcases lt_or_ge (((k-r+w)/256)) (9) with csplit19|csplit19
     ·rcases lt_or_ge (((k-r+w)/256)) (8) with csplit23|csplit23
      ·linarith only[un,ut,bi,so,nv,an,en,stepD,ax,bad,src,w2,cdiv,pn,csplit4,csplit23]
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[bi,so,nv,en,ax,bad,src,we,w2,w5,cm,cdiv,pn,au,lit2,csplit4]
       ·linarith only[un,ut,bi,an,en,stepD,bad,src,we,w2,cm,cdiv,pn,lit2,csplit4,csplit23,csplit7]
       ·linarith only[un,ut,bi,so,ii,ax,bad,src,we,w2,cm,cdiv,pn,au,lit2,csplit4]
       ·rcases lt_or_ge ((g/512)) (3) with csplit20|csplit20
        ·linarith only[un,ut,bi,nv,en,stepD,ax,bad,src,we,w2,w5,cm,gdiv,lit2,csplit23,csplit20]
        ·rcases lt_or_ge (k) (1025) with csplit21|csplit21
         ·linarith only[un,ut,bi,so,nv,en,bad,src,w2,cm,gdiv,pn,csplit20,csplit21,csplit7]
         ·linarith only[un,ut,bi,ii,an,en,stepD,ax,bad,src,we,cm,pn,lit2,csplit19,csplit21]
     ·rcases lit0 with lit0|lit0|lit0
      ·linarith only[bi,so,nv,en,ax,bad,src,we,w2,w5,cm,cdiv,pn,au,lit0,csplit4]
      ·linarith only[un,ut,bi,nv,an,en,stepD,ax,bad,src,we,w2,cm,pn,lit0,csplit19]
      ·linarith only[un,ut,bi,nv,en,stepD,ax,bad,src,we,w2,w5,cm,pn,lit0,csplit19]


end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

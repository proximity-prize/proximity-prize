import ProximityPrize.SubmissionBinaryLower.StableGuard72
import ProximityPrize.SubmissionBinaryLower.Strong53

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R B6430Wall1R.Point39
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000
theorem evenBid0x72 : Eligible53 .even 16 ⟨17,17,-30,8,7,-15,-9,1,3,15,0,0,0,0,0,0,0⟩:=by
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
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((8)*k+(7)*(r-u)+(-15)*e+(-9)*(w-u)+(17)*i+(-30)*v+(1)*(2*(a/2)+2*T-2*u)+(3)*c+(15)*0):=by clear * - contra;omega
  rcases gap with gap|gap
  ·rcases hv with hv|hv
   ·rcases lt_or_ge ((a/2)) (0) with split2|split2
    ·linarith only[an,ax,split2]
    ·linarith only[un,ut,nb,so,rn,cz,hv,bad,hz,gap,split2]
   ·rcases vc with vc|vc
    ·linarith only[un,ut,ii,cz,ax,hv,bad,tight,gap,vc]
    ·linarith only[un,ut,nb,so,ii,hiv,cz,ax,hv,bad,gap,vc]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (e) (1) with split2|split2
    ·linarith only[un,ut,nb,so,ii,ki,an,cz,ax,hv,bad,gap,split2]
    ·rcases neg with neg|neg
     ·rcases source with source|source
      ·rcases lt_or_ge (((k-r+w)/8)) (0) with split5|split5
       ·linarith only[un,ut,nb,so,an,eu,cz,stepD,ax,bad,source,neg,split5]
       ·rcases lt_or_ge ((a/2)) (0) with split6|split6
        ·linarith only[an,ax,split6]
        ·rcases lt_or_ge (w) (1) with split7|split7
         ·linarith only[un,ut,ii,eu,cz,stepD,hv,bad,gap,split5,split6,split7]
         ·rcases lt_or_ge ((a/2)) (1) with split8|split8
          ·linarith only[ax,tight,source,split7,split8]
          ·rcases lt_or_ge (w) (2) with split9|split9
           ·linarith only[un,ut,ii,eu,cz,stepD,hv,bad,gap,split5,split8,split9]
           ·rcases lt_or_ge ((a/2)) (2) with split10|split10
            ·linarith only[ax,tight,source,split9,split10]
            ·linarith only[un,ut,nb,so,ii,eu,cz,hv,bad,gap,split9,split10]
      ·linarith only[source,split2]
     ·rcases source with source|source
      ·rcases lt_or_ge (((k-r+w)/8)) (0) with split5|split5
       ·linarith only[un,ut,nb,so,an,eu,cz,stepD,ax,hv,bad,neg,split5]
       ·rcases lt_or_ge ((a/2)) (0) with split6|split6
        ·linarith only[an,ax,split6]
        ·rcases lt_or_ge (w) (1) with split7|split7
         ·linarith only[un,ut,ii,eu,cz,stepD,hv,bad,gap,split5,split6,split7]
         ·rcases lt_or_ge ((a/2)) (1) with split8|split8
          ·linarith only[ax,tight,source,split7,split8]
          ·rcases lt_or_ge (w) (2) with split9|split9
           ·linarith only[un,ut,ii,eu,cz,stepD,hv,bad,gap,split5,split8,split9]
           ·rcases lt_or_ge ((a/2)) (2) with split10|split10
            ·linarith only[ax,tight,source,split9,split10]
            ·linarith only[un,ut,nb,so,ii,eu,cz,hv,bad,gap,split9,split10]
      ·linarith only[source,split2]
   ·rcases vc with vc|vc
    ·linarith only[un,ut,ii,eu,cz,ax,hv,bad,gap,vc]
    ·linarith only[un,ut,nb,so,ii,hiv,cz,ax,hv,bad,vc]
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
  have stepD:k-r+w=8*((k-r+w)/8):=by clear * - div;omega
  have ax:2*(a/2)≤a∧a≤2*(a/2)+1:=by clear * - an;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((8)*k+(7)*(r-u)+(-15)*e+(-9)*(w-u)+(17)*i+(-30)*v+(1)*(2*(a/2)+2*T-2*u)+(3)*c+(15)*e):=by clear * - contra;omega
  rcases hv with hv|hv
  ·rcases lt_or_ge ((a/2)) (0) with split1|split1
   ·linarith only[an,ax,split1]
   ·linarith only[un,ut,nb,so,rn,cz,hv,bad,we,split1]
  ·rcases lt_or_ge (v) (1) with split1|split1
   ·linarith only[un,ut,ii,cz,ax,hv,bad,we,split1]
   ·rcases lt_or_ge (((k-r+w)/8)) (1) with split2|split2
    ·rcases lt_or_ge (w) (0) with split3|split3
     ·rcases lt_or_ge (((k-r+w)/8)) (0) with split4|split4
      ·linarith only[un,ut,nb,so,ii,hiv,cz,stepD,ax,hv,bad,split4]
      ·linarith only[un,ut,ii,hiv,cz,stepD,ax,hv,bad,split3,split4]
     ·linarith only[un,ut,nb,so,hiv,cz,stepD,ax,hv,bad,split2,split3]
    ·linarith only[un,ut,nb,so,ii,hiv,cz,stepD,ax,hv,bad,we,split2]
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
  have cdiv:c=32*(g/32)∧c≤g:=by clear * - hg cg;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((8)*k+(7)*(r-u)+(-15)*e+(-9)*(w-u)+(17)*i+(-30)*v+(1)*(2*(a/2)+2*T-2*u)+(3)*c+(15)*e):=by clear * - contra;omega
  rcases hv with hv|hv
  ·rcases lt_or_ge (((k-r+w)/8)) (2) with split1|split1
   ·linarith only[un,ut,nb,so,hiv,an,cz,stepD,ax,hv,bad,gh,we,split1]
   ·rcases lt_or_ge (k) (10) with split2|split2
    ·rcases lt_or_ge (i) (1) with split3|split3
     ·linarith only[nb,so,nv,an,stepD,gh,we,split1,split2,split3]
     ·rcases lt_or_ge (w) (20) with split4|split4
      ·linarith only[un,ut,an,cz,stepD,ax,hv,bad,gh,we,split1,split3,split4]
      ·rcases lt_or_ge (((k-r+w)/8)) (3) with split5|split5
       ·rcases lt_or_ge ((g/32)) (1) with split6|split6
        ·rcases lt_or_ge (k) (9) with split7|split7
         ·linarith only[nb,so,nv,hiv,split4,split7]
         ·linarith only[un,ut,cz,stepD,ax,hv,bad,we,cm,split3,split5,split7]
        ·linarith only[un,ut,nb,so,an,stepD,ax,bad,w2,cdiv,split5,split6]
       ·linarith only[nb,so,nv,hiv,stepD,w2,split2,split5]
    ·rcases lt_or_ge (((k-r+w)/8)) (3) with split3|split3
     ·rcases lt_or_ge ((a/2)) (0) with split4|split4
      ·linarith only[an,ax,split4]
      ·rcases lt_or_ge (w) (20) with split5|split5
       ·linarith only[un,ut,ii,an,cz,hv,bad,gh,we,split2,split4,split5]
       ·rcases lt_or_ge ((a/2)) (1) with split6|split6
        ·linarith only[un,ut,nb,so,stepD,ax,hv,bad,we,cm,split2,split3,split5,split6]
        ·linarith only[un,ut,nb,so,cz,stepD,ax,hv,bad,gh,we,split2,split3,split6]
     ·rcases lt_or_ge (k) (14) with split4|split4
      ·rcases lt_or_ge (i) (1) with split5|split5
       ·rcases lt_or_ge ((g/32)) (1) with split6|split6
        ·rcases lt_or_ge (((r-e)/2)) (6) with split7|split7
         ·linarith only[nv,stepR,stepD,w2,w5,cm,cdiv,split3,split4,split5,split6,split7]
         ·linarith only[nv,stepR,stepD,src,w5,cm,cdiv,split3,split4,split5,split6,split7]
        ·linarith only[un,ut,nb,so,nv,an,ax,bad,w2,cdiv,split4,split5,split6]
       ·rcases lt_or_ge (w) (22) with split6|split6
        ·linarith only[un,ut,an,cz,stepD,ax,hv,bad,gh,we,split3,split5,split6]
        ·rcases lt_or_ge ((g/32)) (1) with split7|split7
         ·rcases lt_or_ge (w) (23) with split8|split8
          ·rcases lt_or_ge (k) (13) with split9|split9
           ·linarith only[nv,hiv,stepD,w2,split3,split8,split9]
           ·rcases lt_or_ge (((k-r+w)/8)) (4) with split10|split10
            ·linarith only[un,ut,cz,stepD,ax,hv,bad,we,cm,split5,split9,split10]
            ·linarith only[un,ut,nv,an,cz,stepD,ax,bad,w2,split4,split8,split10]
          ·rcases lt_or_ge (k) (13) with split9|split9
           ·linarith only[nv,hiv,stepD,src,w5,cm,cdiv,split3,split7,split8,split9]
           ·rcases lt_or_ge (((k-r+w)/8)) (4) with split10|split10
            ·linarith only[un,ut,cz,stepD,ax,hv,bad,we,cm,split5,split9,split10]
            ·linarith only[nb,so,nv,hiv,stepD,w2,split4,split10]
         ·linarith only[un,ut,nb,so,nv,hiv,an,ax,bad,w2,cdiv,split4,split7]
      ·rcases lt_or_ge (((k-r+w)/8)) (4) with split5|split5
       ·rcases lt_or_ge ((a/2)) (0) with split6|split6
        ·linarith only[an,ax,split6]
        ·rcases lt_or_ge (w) (22) with split7|split7
         ·linarith only[un,ut,ii,an,cz,hv,bad,gh,we,split4,split6,split7]
         ·rcases lt_or_ge ((a/2)) (1) with split8|split8
          ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,cm,split4,split5,split7,split8]
          ·rcases lt_or_ge (w) (23) with split9|split9
           ·linarith only[un,ut,ii,cz,ax,hv,bad,gh,we,split4,split8,split9]
           ·rcases lt_or_ge ((a/2)) (2) with split10|split10
            ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,cm,split4,split5,split9,split10]
            ·rcases lt_or_ge (w) (24) with split11|split11
             ·linarith only[un,ut,ii,cz,ax,hv,bad,gh,we,split4,split10,split11]
             ·rcases lt_or_ge ((a/2)) (3) with split12|split12
              ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,cm,split4,split5,split11,split12]
              ·rcases lt_or_ge (e) (1) with split13|split13
               ·rcases lt_or_ge (w) (25) with split14|split14
                ·linarith only[un,ut,ii,cz,ax,hv,bad,gh,we,split4,split12,split14]
                ·rcases lt_or_ge ((a/2)) (4) with split15|split15
                 ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,cm,split4,split5,split14,split15]
                 ·rcases lt_or_ge (w) (26) with split16|split16
                  ·linarith only[un,ut,ii,cz,ax,hv,bad,gh,we,split4,split15,split16]
                  ·rcases lt_or_ge ((a/2)) (5) with split17|split17
                   ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,cm,split4,split5,split16,split17]
                   ·linarith only[un,ut,ii,en,stepD,ax,hv,bad,we,w5,cm,split4,split5,split17]
               ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,w5,cm,split4,split5,split12,split13]
       ·rcases lt_or_ge ((g/32)) (1) with split6|split6
        ·linarith only[un,ut,ii,en,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,split5,split6]
        ·rcases lt_or_ge ((a/2)) (0) with split7|split7
         ·linarith only[an,ax,split7]
         ·rcases lt_or_ge (((k-r+w)/8)) (9) with split8|split8
          ·linarith only[un,ut,nb,so,stepD,bad,w2,cdiv,split6,split7,split8]
          ·linarith only[un,ut,nb,so,ii,en,stepD,ax,bad,we,w2,w5,cm,split8]
  ·rcases lt_or_ge (((k-r+w)/8)) (2) with split1|split1
   ·linarith only[un,ut,nb,so,ii,hiv,cz,stepD,ax,hv,bad,gh,we,split1]
   ·rcases lt_or_ge (v) (1) with split2|split2
    ·rcases lt_or_ge (((k-r+w)/8)) (3) with split3|split3
     ·linarith only[un,ut,ii,cz,stepD,ax,hv,bad,gh,we,split2,split3]
     ·rcases lt_or_ge (i) (1) with split4|split4
      ·rcases lt_or_ge (w) (22) with split5|split5
       ·linarith only[un,ut,ii,cz,stepD,ax,hv,bad,gh,we,split2,split3,split5]
       ·rcases lt_or_ge (((k-r+w)/8)) (4) with split6|split6
        ·rcases lt_or_ge ((g/32)) (1) with split7|split7
         ·rcases lt_or_ge (((r-e)/2)) (6) with split8|split8
          ·linarith only[eu,stepR,hv,we,w5,split4,split5,split8]
          ·linarith only[en,stepR,hv,we,cm,cdiv,split5,split7,split8]
         ·linarith only[un,ut,ii,stepD,ax,hv,bad,w2,cdiv,split2,split6,split7]
        ·rcases lt_or_ge ((g/32)) (1) with split7|split7
         ·linarith only[un,ut,ii,en,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,split6,split7]
         ·linarith only[un,ut,ii,ax,hv,bad,we,w2,cm,cdiv,split2,split7]
      ·rcases lt_or_ge (((k-r+w)/8)) (4) with split5|split5
       ·linarith only[un,ut,cz,stepD,ax,hv,bad,gh,we,split2,split4,split5]
       ·linarith only[un,ut,stepD,ax,hv,bad,we,w2,cm,split2,split4,split5]
    ·rcases lt_or_ge (w) (19) with split3|split3
     ·linarith only[un,ut,ii,hiv,cz,stepD,ax,hv,bad,gh,we,split1,split3]
     ·rcases lt_or_ge (((k-r+w)/8)) (3) with split4|split4
      ·rcases lt_or_ge ((g/32)) (1) with split5|split5
       ·linarith only[stepD,hv,we,cm,cdiv,split3,split4,split5]
       ·linarith only[un,ut,nb,so,stepD,ax,hv,bad,w2,cdiv,split4,split5]
      ·rcases lt_or_ge ((g/32)) (1) with split5|split5
       ·rcases lt_or_ge (w) (21) with split6|split6
        ·linarith only[un,ut,ii,hiv,cz,stepD,ax,hv,bad,gh,we,split4,split6]
        ·linarith only[hiv,hv,we,w2,cm,cdiv,split2,split5,split6]
       ·linarith only[un,ut,nb,so,ii,ax,hv,bad,we,w2,cm,cdiv,split5]
theorem evenBid1x72 : Eligible53 .even 16 ⟨36,36,-64,17,15,-32,-19,2,6,28,0,0,0,0,0,0,0⟩:=by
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
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((17)*k+(15)*(r-u)+(-32)*e+(-19)*(w-u)+(36)*i+(-64)*v+(2)*(2*(a/2)+2*T-2*u)+(6)*c+(28)*0):=by clear * - contra;omega
  rcases gap with gap|gap
  ·rcases hv with hv|hv
   ·rcases lt_or_ge ((a/2)) (0) with split2|split2
    ·linarith only[an,ax,split2]
    ·linarith only[un,ut,nb,so,rn,cz,hv,bad,hz,gap,split2]
   ·rcases vc with vc|vc
    ·linarith only[un,ut,ii,cz,ax,hv,bad,tight,gap,vc]
    ·linarith only[un,ut,nb,so,ii,hiv,cz,ax,hv,bad,gap,vc]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (e) (1) with split2|split2
    ·linarith only[un,ut,nb,so,ii,ki,an,cz,ax,hv,bad,gap,split2]
    ·rcases neg with neg|neg
     ·rcases source with source|source
      ·rcases lt_or_ge (((k-r+w)/8)) (0) with split5|split5
       ·linarith only[un,ut,nb,so,an,eu,cz,stepD,ax,bad,source,neg,split5]
       ·rcases lt_or_ge ((a/2)) (0) with split6|split6
        ·linarith only[an,ax,split6]
        ·rcases lt_or_ge (w) (1) with split7|split7
         ·linarith only[un,ut,ii,eu,cz,stepD,hv,bad,gap,split5,split6,split7]
         ·rcases lt_or_ge (((k-r+w)/8)) (1) with split8|split8
          ·rcases lt_or_ge (k) (2) with split9|split9
           ·rcases lt_or_ge ((a/2)) (1) with split10|split10
            ·linarith only[ax,tight,source,split7,split10]
            ·rcases lt_or_ge (w) (2) with split11|split11
             ·linarith only[un,ut,ii,eu,cz,stepD,hv,bad,gap,split5,split10,split11]
             ·rcases lt_or_ge ((a/2)) (2) with split12|split12
              ·linarith only[ax,tight,source,split11,split12]
              ·linarith only[un,ut,nb,so,ii,eu,cz,hv,bad,gap,split11,split12]
           ·linarith only[un,ut,ii,eu,cz,ax,hv,bad,tight,gap,split9]
          ·linarith only[un,ut,ii,eu,cz,stepD,ax,hv,bad,tight,gap,split8]
      ·linarith only[source,split2]
     ·rcases source with source|source
      ·rcases lt_or_ge (((k-r+w)/8)) (0) with split5|split5
       ·linarith only[un,ut,nb,so,an,eu,cz,stepD,ax,hv,bad,neg,split5]
       ·rcases lt_or_ge ((a/2)) (0) with split6|split6
        ·linarith only[an,ax,split6]
        ·rcases lt_or_ge (w) (1) with split7|split7
         ·linarith only[un,ut,ii,eu,cz,stepD,hv,bad,gap,split5,split6,split7]
         ·rcases lt_or_ge (((k-r+w)/8)) (1) with split8|split8
          ·rcases lt_or_ge (k) (2) with split9|split9
           ·rcases lt_or_ge ((a/2)) (1) with split10|split10
            ·linarith only[ax,tight,source,split7,split10]
            ·rcases lt_or_ge (w) (2) with split11|split11
             ·linarith only[un,ut,ii,eu,cz,stepD,hv,bad,gap,split5,split10,split11]
             ·rcases lt_or_ge ((a/2)) (2) with split12|split12
              ·linarith only[ax,tight,source,split11,split12]
              ·linarith only[un,ut,nb,so,ii,eu,cz,hv,bad,gap,split11,split12]
           ·linarith only[un,ut,ii,eu,cz,ax,hv,bad,tight,gap,split9]
          ·linarith only[un,ut,ii,eu,cz,stepD,ax,hv,bad,tight,gap,split8]
      ·linarith only[source,split2]
   ·rcases vc with vc|vc
    ·linarith only[un,ut,ii,eu,cz,ax,hv,bad,gap,vc]
    ·linarith only[un,ut,nb,so,ii,hiv,cz,ax,hv,bad,vc]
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
  have stepD:k-r+w=8*((k-r+w)/8):=by clear * - div;omega
  have ax:2*(a/2)≤a∧a≤2*(a/2)+1:=by clear * - an;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((17)*k+(15)*(r-u)+(-32)*e+(-19)*(w-u)+(36)*i+(-64)*v+(2)*(2*(a/2)+2*T-2*u)+(6)*c+(28)*e):=by clear * - contra;omega
  rcases hv with hv|hv
  ·rcases lt_or_ge ((a/2)) (0) with split1|split1
   ·linarith only[an,ax,split1]
   ·rcases lt_or_ge (e) (1) with split2|split2
    ·linarith only[un,ut,nb,so,rn,cz,hv,bad,we,split1,split2]
    ·rcases lt_or_ge (((k-r+w)/8)) (0) with split3|split3
     ·linarith only[un,ut,nb,so,ki,eu,cz,stepD,hv,bad,split1,split3]
     ·rcases lt_or_ge (w) (0) with split4|split4
      ·linarith only[un,ut,ii,rn,eu,cz,stepD,hv,bad,split1,split3,split4]
      ·rcases lt_or_ge (i) (1) with split5|split5
       ·rcases lt_or_ge (((k-r+w)/8)) (1) with split6|split6
        ·rcases lt_or_ge (k) (1) with split7|split7
         ·rcases lt_or_ge (u) (1) with split8|split8
          ·rcases lt_or_ge (c) (1) with split9|split9
           ·rcases lt_or_ge (((r-e)/2)) (0) with split10|split10
            ·linarith only[rn,eu,stepR,split10]
            ·linarith only[un,ut,nb,so,nv,cz,stepR,bad,split1,split2,split5,split7,split10]
           ·linarith only[un,ut,nb,so,rn,eu,hv,bad,we,split1,split9]
          ·linarith only[ut,nb,so,rn,eu,cz,hv,bad,we,split1,split8]
         ·linarith only[un,ut,nb,so,ii,eu,cz,stepD,hv,bad,split1,split6,split7]
        ·linarith only[un,ut,nb,so,eu,cz,stepD,hv,bad,we,split1,split6]
       ·rcases lt_or_ge (((k-r+w)/8)) (1) with split6|split6
        ·rcases lt_or_ge (w) (1) with split7|split7
         ·linarith only[un,ut,rn,eu,cz,stepD,hv,bad,split1,split3,split5,split7]
         ·rcases lt_or_ge (k) (0) with split8|split8
          ·rcases lt_or_ge (u) (1) with split9|split9
           ·rcases lt_or_ge (c) (1) with split10|split10
            ·rcases lt_or_ge (((r-e)/2)) (0) with split11|split11
             ·linarith only[rn,eu,stepR,split11]
             ·linarith only[un,ut,nb,so,nv,hiv,cz,stepR,bad,isrc,split1,split8,split11]
            ·linarith only[un,ut,nb,so,hiv,rn,eu,bad,we,split1,split8,split10]
           ·linarith only[ut,nb,so,hiv,rn,eu,cz,bad,we,split1,split8,split9]
          ·linarith only[un,ut,nb,so,eu,cz,stepD,hv,bad,split1,split5,split6,split8]
        ·linarith only[un,ut,nb,so,eu,cz,stepD,hv,bad,we,split1,split6]
  ·rcases lt_or_ge (v) (1) with split1|split1
   ·linarith only[un,ut,ii,eu,cz,ax,hv,bad,we,split1]
   ·rcases lt_or_ge (((k-r+w)/8)) (0) with split2|split2
    ·linarith only[un,ut,nb,so,ii,hiv,eu,cz,stepD,ax,hv,bad,split2]
    ·rcases lt_or_ge (k) (3) with split3|split3
     ·rcases lt_or_ge (c) (1) with split4|split4
      ·rcases lt_or_ge (u) (1) with split5|split5
       ·rcases lt_or_ge (w) (0) with split6|split6
        ·linarith only[un,ut,ii,hiv,eu,cz,stepD,ax,hv,bad,split2,split6]
        ·rcases lt_or_ge ((a/2)) (1) with split7|split7
         ·rcases lt_or_ge (((r-e)/2)) (1) with split8|split8
          ·rcases lt_or_ge (((k-r+w)/8)) (1) with split9|split9
           ·linarith only[eu,stepR,stepD,hv,split6,split8,split9]
           ·linarith only[stepD,hv,split3,split9]
          ·linarith only[un,ut,nb,so,ii,cz,stepR,ax,hv,bad,isrc,split3,split8]
         ·linarith only[ax,hv,split7]
       ·rcases lt_or_ge (((k-r+w)/8)) (1) with split6|split6
        ·rcases lt_or_ge (w) (0) with split7|split7
         ·linarith only[ut,ii,hiv,eu,cz,stepD,ax,hv,bad,split2,split5,split7]
         ·linarith only[ut,nb,so,hiv,eu,cz,stepD,ax,hv,bad,split5,split6,split7]
        ·linarith only[stepD,hv,split3,split6]
      ·rcases lt_or_ge (((k-r+w)/8)) (1) with split5|split5
       ·rcases lt_or_ge (w) (0) with split6|split6
        ·linarith only[un,ut,ii,hiv,eu,stepD,ax,hv,bad,split2,split4,split6]
        ·linarith only[un,ut,nb,so,hiv,eu,stepD,ax,hv,bad,split4,split5,split6]
       ·linarith only[stepD,hv,split3,split5]
     ·rcases lt_or_ge (((k-r+w)/8)) (1) with split4|split4
      ·linarith only[un,ut,nb,so,ii,hiv,eu,cz,stepD,ax,hv,bad,split3,split4]
      ·linarith only[un,ut,nb,so,ii,hiv,eu,cz,stepD,ax,hv,bad,we,split4]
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
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((17)*k+(15)*(r-u)+(-32)*e+(-19)*(w-u)+(36)*i+(-64)*v+(2)*(2*(a/2)+2*T-2*u)+(6)*c+(28)*e):=by clear * - contra;omega
  rcases hv with hv|hv
  ·rcases lt_or_ge (((k-r+w)/8)) (2) with split1|split1
   ·linarith only[un,ut,nb,so,hiv,an,eu,cz,stepD,ax,hv,bad,gh,we,split1]
   ·rcases lt_or_ge (k) (10) with split2|split2
    ·rcases lt_or_ge (i) (1) with split3|split3
     ·linarith only[nb,so,nv,an,stepD,gh,we,split1,split2,split3]
     ·rcases lt_or_ge (w) (20) with split4|split4
      ·linarith only[un,ut,an,eu,cz,stepD,ax,hv,bad,gh,we,split1,split3,split4]
      ·rcases lt_or_ge (((k-r+w)/8)) (3) with split5|split5
       ·rcases lt_or_ge ((g/32)) (1) with split6|split6
        ·rcases lt_or_ge (k) (9) with split7|split7
         ·linarith only[nb,so,nv,hiv,split4,split7]
         ·linarith only[un,ut,eu,cz,stepD,ax,hv,bad,we,cm,split3,split5,split7]
        ·linarith only[un,ut,nb,so,an,eu,stepD,ax,bad,w2,cdiv,split5,split6]
       ·linarith only[nb,so,nv,hiv,stepD,w2,split2,split5]
    ·rcases lt_or_ge (((k-r+w)/8)) (3) with split3|split3
     ·rcases lt_or_ge (e) (1) with split4|split4
      ·linarith only[un,ut,ii,cz,stepD,ax,hv,bad,we,cm,split2,split3,split4]
      ·rcases lt_or_ge ((a/2)) (0) with split5|split5
       ·linarith only[an,ax,split5]
       ·rcases lt_or_ge (w) (20) with split6|split6
        ·linarith only[un,ut,ii,an,eu,cz,hv,bad,gh,we,split2,split5,split6]
        ·rcases lt_or_ge ((g/32)) (1) with split7|split7
         ·rcases lt_or_ge ((a/2)) (1) with split8|split8
          ·linarith only[stepD,ax,we,cm,cdiv,split2,split3,split6,split7,split8]
          ·linarith only[un,ut,nb,so,eu,cz,stepD,ax,hv,bad,gh,we,split2,split3,split8]
         ·linarith only[un,ut,nb,so,eu,stepD,bad,w2,cdiv,split3,split5,split7]
     ·rcases lt_or_ge (k) (14) with split4|split4
      ·rcases lt_or_ge (i) (1) with split5|split5
       ·rcases lt_or_ge ((g/32)) (1) with split6|split6
        ·rcases lt_or_ge (((r-e)/2)) (6) with split7|split7
         ·linarith only[nv,stepR,stepD,w2,w5,cm,cdiv,split3,split4,split5,split6,split7]
         ·linarith only[nv,stepR,stepD,src,w5,cm,cdiv,split3,split4,split5,split6,split7]
        ·linarith only[un,ut,nb,so,nv,an,eu,ax,bad,w2,cdiv,split4,split5,split6]
       ·rcases lt_or_ge (w) (22) with split6|split6
        ·linarith only[un,ut,an,eu,cz,stepD,ax,hv,bad,gh,we,split3,split5,split6]
        ·rcases lt_or_ge ((g/32)) (1) with split7|split7
         ·rcases lt_or_ge (w) (23) with split8|split8
          ·rcases lt_or_ge (k) (13) with split9|split9
           ·linarith only[nv,hiv,stepD,w2,split3,split8,split9]
           ·rcases lt_or_ge (((k-r+w)/8)) (4) with split10|split10
            ·linarith only[un,ut,eu,cz,stepD,ax,hv,bad,we,cm,split5,split9,split10]
            ·linarith only[un,ut,nv,an,eu,cz,stepD,ax,bad,w2,split4,split8,split10]
          ·rcases lt_or_ge (k) (13) with split9|split9
           ·linarith only[nv,hiv,stepD,src,w5,cm,cdiv,split3,split7,split8,split9]
           ·rcases lt_or_ge (((k-r+w)/8)) (4) with split10|split10
            ·linarith only[un,ut,eu,cz,stepD,ax,hv,bad,we,cm,split5,split9,split10]
            ·linarith only[nb,so,nv,hiv,stepD,w2,split4,split10]
         ·linarith only[un,ut,nb,so,nv,hiv,an,eu,ax,bad,w2,cdiv,split4,split7]
      ·rcases lt_or_ge (((k-r+w)/8)) (4) with split5|split5
       ·rcases lt_or_ge (e) (1) with split6|split6
        ·linarith only[un,ut,ii,cz,stepD,ax,hv,bad,we,cm,split4,split5,split6]
        ·rcases lt_or_ge ((a/2)) (0) with split7|split7
         ·linarith only[an,ax,split7]
         ·rcases lt_or_ge (w) (22) with split8|split8
          ·linarith only[un,ut,ii,an,eu,cz,hv,bad,gh,we,split4,split7,split8]
          ·rcases lt_or_ge (i) (1) with split9|split9
           ·rcases lt_or_ge (k) (15) with split10|split10
            ·rcases lt_or_ge ((g/32)) (1) with split11|split11
             ·rcases lt_or_ge ((a/2)) (1) with split12|split12
              ·linarith only[stepD,ax,we,cm,cdiv,split4,split5,split8,split11,split12]
              ·rcases lt_or_ge (w) (23) with split13|split13
               ·linarith only[un,ut,ii,eu,cz,ax,hv,bad,gh,we,split4,split12,split13]
               ·rcases lt_or_ge ((a/2)) (2) with split14|split14
                ·linarith only[stepD,ax,we,cm,cdiv,split4,split5,split11,split13,split14]
                ·rcases lt_or_ge (w) (24) with split15|split15
                 ·linarith only[un,ut,ii,eu,cz,ax,hv,bad,gh,we,split4,split14,split15]
                 ·rcases lt_or_ge (((r-e)/2)) (7) with split16|split16
                  ·linarith only[eu,stepR,stepD,split4,split5,split15,split16]
                  ·linarith only[un,ut,stepR,stepD,ax,hv,bad,we,w5,cm,cdiv,split3,split6,split10,split11,split16]
             ·linarith only[un,ut,nb,so,eu,stepD,bad,w2,cdiv,split5,split7,split11]
            ·linarith only[un,ut,ii,eu,cz,stepD,ax,hv,bad,we,cm,split5,split10]
           ·linarith only[un,ut,eu,cz,stepD,ax,hv,bad,we,cm,split4,split5,split9]
       ·rcases lt_or_ge ((g/32)) (1) with split6|split6
        ·linarith only[un,ut,ii,stepD,ax,hv,bad,src,we,w2,w5,cm,cdiv,split5,split6]
        ·rcases lt_or_ge (((k-r+w)/8)) (8) with split7|split7
         ·linarith only[un,ut,nb,so,an,eu,stepD,ax,bad,w2,cdiv,split6,split7]
         ·rcases lt_or_ge ((a/2)) (0) with split8|split8
          ·linarith only[an,ax,split8]
          ·rcases lt_or_ge (((k-r+w)/8)) (9) with split9|split9
           ·rcases lt_or_ge (i) (1) with split10|split10
            ·rcases lt_or_ge (e) (1) with split11|split11
             ·linarith only[un,ut,nb,so,stepD,bad,w2,cdiv,split6,split8,split9,split11]
             ·rcases lt_or_ge ((g/16)) (3) with split12|split12
              ·linarith only[un,ut,ii,stepD,ax,hv,bad,we,w2,w5,cm,gdiv,split7,split11,split12]
              ·rcases lt_or_ge (k) (33) with split13|split13
               ·rcases lt_or_ge ((g/32)) (2) with split14|split14
                ·rcases lt_or_ge (((r-e)/2)) (16) with split15|split15
                 ·linarith only[un,ut,nv,eu,stepR,stepD,bad,w2,w5,cm,split7,split8,split15]
                 ·linarith only[un,ut,nb,so,stepR,ax,hv,bad,we,w5,cm,split10,split11,split13,split15]
                ·linarith only[un,ut,nb,so,nv,eu,bad,w2,cdiv,split8,split10,split13,split14]
               ·linarith only[un,ut,ii,eu,stepD,ax,hv,bad,we,w5,cm,split8,split9,split13]
            ·rcases lt_or_ge ((g/32)) (2) with split11|split11
             ·rcases lt_or_ge (w) (65) with split12|split12
              ·linarith only[un,ut,eu,stepD,ax,bad,we,w2,w5,cm,split7,split10,split12]
              ·rcases lt_or_ge ((g/16)) (3) with split13|split13
               ·linarith only[un,ut,nb,so,hiv,ax,hv,bad,src,we,w5,cm,gdiv,split12,split13]
               ·rcases lt_or_ge (k) (32) with split14|split14
                ·rcases lt_or_ge (((r-e)/2)) (16) with split15|split15
                 ·linarith only[nv,hiv,eu,stepR,w2,split12,split15]
                 ·linarith only[un,ut,nb,so,nv,stepR,ax,bad,src,we,w5,cm,split10,split14,split15]
                ·linarith only[un,ut,eu,stepD,ax,hv,bad,we,w2,w5,cm,split9,split10,split14]
             ·linarith only[un,ut,nb,so,eu,stepD,bad,w2,cdiv,split8,split9,split11]
           ·linarith only[un,ut,nb,so,eu,stepD,hv,bad,w2,w5,cm,split8,split9]
  ·rcases lt_or_ge (((k-r+w)/8)) (2) with split1|split1
   ·linarith only[un,ut,nb,so,ii,hiv,eu,cz,stepD,ax,hv,bad,gh,we,split1]
   ·rcases lt_or_ge (v) (1) with split2|split2
    ·rcases lt_or_ge (((k-r+w)/8)) (3) with split3|split3
     ·linarith only[un,ut,ii,eu,cz,stepD,ax,hv,bad,gh,we,split2,split3]
     ·rcases lt_or_ge (w) (22) with split4|split4
      ·linarith only[un,ut,ii,eu,cz,stepD,ax,hv,bad,gh,we,split2,split3,split4]
      ·rcases lt_or_ge (((k-r+w)/8)) (4) with split5|split5
       ·rcases lt_or_ge (i) (1) with split6|split6
        ·rcases lt_or_ge ((g/32)) (1) with split7|split7
         ·rcases lt_or_ge (((r-e)/2)) (6) with split8|split8
          ·linarith only[eu,stepR,hv,we,w5,split4,split6,split8]
          ·linarith only[en,stepR,hv,we,cm,cdiv,split4,split7,split8]
         ·linarith only[un,ut,ii,eu,stepD,ax,hv,bad,w2,cdiv,split2,split5,split7]
        ·linarith only[un,ut,eu,cz,stepD,ax,hv,bad,gh,we,split2,split5,split6]
       ·rcases lt_or_ge (i) (1) with split6|split6
        ·rcases lt_or_ge ((g/32)) (1) with split7|split7
         ·linarith only[un,ut,ii,en,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,split5,split7]
         ·linarith only[un,ut,ii,eu,ax,hv,bad,w2,w5,cm,cdiv,split2,split7]
        ·linarith only[un,ut,eu,stepD,ax,hv,bad,we,w2,cm,split2,split5,split6]
    ·rcases lt_or_ge (w) (19) with split3|split3
     ·linarith only[un,ut,ii,hiv,eu,cz,stepD,ax,hv,bad,gh,we,split1,split3]
     ·rcases lt_or_ge (((k-r+w)/8)) (3) with split4|split4
      ·rcases lt_or_ge ((g/32)) (1) with split5|split5
       ·linarith only[stepD,hv,we,cm,cdiv,split3,split4,split5]
       ·linarith only[un,ut,nb,so,eu,stepD,ax,hv,bad,w2,cdiv,split4,split5]
      ·rcases lt_or_ge ((g/32)) (1) with split5|split5
       ·rcases lt_or_ge (w) (21) with split6|split6
        ·linarith only[un,ut,ii,hiv,eu,cz,stepD,ax,hv,bad,gh,we,split4,split6]
        ·linarith only[hiv,hv,we,w2,cm,cdiv,split2,split5,split6]
       ·rcases lt_or_ge (((k-r+w)/8)) (8) with split6|split6
        ·linarith only[un,ut,nb,so,eu,stepD,ax,hv,bad,w2,cdiv,split5,split6]
        ·rcases lt_or_ge ((g/32)) (2) with split7|split7
         ·linarith only[un,ut,ii,eu,stepD,ax,hv,bad,we,w2,cm,cdiv,split2,split6,split7]
         ·linarith only[un,ut,nb,so,ii,eu,ax,hv,bad,we,w2,cm,cdiv,split7]
theorem evenBid2x72 : Eligible53 .even 16 ⟨56,56,-64,27,25,-52,-29,2,6,8,0,0,0,0,0,0,0⟩:=by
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
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((27)*k+(25)*(r-u)+(-52)*e+(-29)*(w-u)+(56)*i+(-64)*v+(2)*(2*(a/2)+2*T-2*u)+(6)*c+(8)*0):=by clear * - contra;omega
  rcases gap with gap|gap
  ·rcases lt_or_ge (i) (1) with split1|split1
   ·rcases lt_or_ge ((a/2)) (0) with split2|split2
    ·linarith only[an,ax,split2]
    ·rcases hv with hv|hv
     ·linarith only[un,ut,nb,so,rn,cz,hv,bad,hz,gap,split2]
     ·linarith only[un,ut,nb,so,ii,hiv,cz,ax,hv,bad,tight,gap]
   ·rcases lt_or_ge (b) (1) with split2|split2
    ·rcases lt_or_ge (((k-r+w)/8)) (1) with split3|split3
     ·rcases lt_or_ge (k) (0) with split4|split4
      ·rcases lt_or_ge (((k-r+w)/8)) (0) with split5|split5
       ·linarith only[un,ut,nb,so,rn,ki,an,cz,stepD,ax,bad,gap,split5]
       ·rcases lt_or_ge (u) (1) with split6|split6
        ·rcases lt_or_ge ((a/2)) (0) with split7|split7
         ·linarith only[an,ax,split7]
         ·linarith only[un,ut,nb,so,hiv,rn,cz,bad,hz,gap,split4,split7]
        ·linarith only[ut,nb,so,hiv,rn,cz,ax,bad,hz,tight,gap,split4,split6]
      ·linarith only[un,ut,hiv,cz,stepD,ax,bad,tight,gap,split1,split3,split4]
     ·linarith only[un,ut,hiv,cz,stepD,ax,bad,hz,tight,gap,split1,split3]
    ·linarith only[un,ut,so,hiv,rn,cz,ax,bad,hz,tight,gap,split1,split2]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (e) (1) with split2|split2
    ·linarith only[un,ut,nb,so,ii,ki,an,cz,ax,hv,bad,gap,split2]
    ·rcases neg with neg|neg
     ·rcases source with source|source
      ·rcases lt_or_ge (((k-r+w)/8)) (0) with split5|split5
       ·linarith only[un,ut,nb,so,nv,an,eu,cz,stepD,ax,bad,source,neg,split5]
       ·rcases lt_or_ge ((a/2)) (0) with split6|split6
        ·linarith only[an,ax,split6]
        ·rcases lt_or_ge (w) (1) with split7|split7
         ·linarith only[un,ut,ii,eu,cz,stepD,hv,bad,gap,split5,split6,split7]
         ·rcases lt_or_ge (((k-r+w)/8)) (1) with split8|split8
          ·rcases lt_or_ge (k) (2) with split9|split9
           ·rcases lt_or_ge ((a/2)) (1) with split10|split10
            ·linarith only[ax,tight,source,split7,split10]
            ·rcases lt_or_ge (w) (2) with split11|split11
             ·linarith only[un,ut,ii,eu,cz,stepD,hv,bad,gap,split5,split10,split11]
             ·rcases lt_or_ge ((a/2)) (2) with split12|split12
              ·linarith only[ax,tight,source,split11,split12]
              ·linarith only[un,ut,nb,so,ii,eu,cz,hv,bad,gap,split11,split12]
           ·linarith only[un,ut,ii,eu,cz,ax,hv,bad,tight,gap,split9]
          ·linarith only[un,ut,ii,eu,cz,stepD,ax,hv,bad,tight,gap,split8]
      ·linarith only[source,split2]
     ·rcases source with source|source
      ·rcases lt_or_ge (((k-r+w)/8)) (0) with split5|split5
       ·linarith only[un,ut,nb,so,nv,an,eu,cz,stepD,ax,bad,neg,split5]
       ·rcases lt_or_ge ((a/2)) (0) with split6|split6
        ·linarith only[an,ax,split6]
        ·rcases lt_or_ge (w) (1) with split7|split7
         ·linarith only[un,ut,ii,eu,cz,stepD,hv,bad,gap,split5,split6,split7]
         ·rcases lt_or_ge (((k-r+w)/8)) (1) with split8|split8
          ·rcases lt_or_ge (k) (2) with split9|split9
           ·rcases lt_or_ge ((a/2)) (1) with split10|split10
            ·linarith only[ax,tight,source,split7,split10]
            ·rcases lt_or_ge (w) (2) with split11|split11
             ·linarith only[un,ut,ii,eu,cz,stepD,hv,bad,gap,split5,split10,split11]
             ·rcases lt_or_ge ((a/2)) (2) with split12|split12
              ·linarith only[ax,tight,source,split11,split12]
              ·linarith only[un,ut,nb,so,ii,eu,cz,hv,bad,gap,split11,split12]
           ·linarith only[un,ut,ii,eu,cz,ax,hv,bad,tight,gap,split9]
          ·linarith only[un,ut,ii,eu,cz,stepD,ax,hv,bad,tight,gap,split8]
      ·linarith only[source,split2]
   ·rcases vc with vc|vc
    ·linarith only[un,ut,ii,eu,cz,ax,hv,bad,gap,vc]
    ·linarith only[un,ut,nb,so,ii,hiv,cz,ax,hv,bad,vc]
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
  have stepD:k-r+w=8*((k-r+w)/8):=by clear * - div;omega
  have ax:2*(a/2)≤a∧a≤2*(a/2)+1:=by clear * - an;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((27)*k+(25)*(r-u)+(-52)*e+(-29)*(w-u)+(56)*i+(-64)*v+(2)*(2*(a/2)+2*T-2*u)+(6)*c+(8)*e):=by clear * - contra;omega
  rcases lt_or_ge (e) (1) with split0|split0
  ·rcases lt_or_ge ((a/2)) (0) with split1|split1
   ·linarith only[an,ax,split1]
   ·linarith only[un,ut,nb,so,ii,rn,cz,bad,we,isrc,split0,split1]
  ·rcases lt_or_ge (i) (1) with split1|split1
   ·rcases lt_or_ge (((k-r+w)/8)) (0) with split2|split2
    ·linarith only[un,ut,nb,so,rn,ki,an,eu,cz,stepD,ax,bad,split2]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (w) (1) with split4|split4
      ·rcases lt_or_ge (k) (1) with split5|split5
       ·rcases lt_or_ge (c) (8) with split6|split6
        ·rcases lt_or_ge (u) (1) with split7|split7
         ·rcases lt_or_ge (((r-e)/2)) (0) with split8|split8
          ·linarith only[rn,eu,stepR,split8]
          ·linarith only[stepR,stepD,split0,split2,split4,split5,split8]
         ·rcases lt_or_ge (u) (6) with split8|split8
          ·rcases lt_or_ge ((a/2)) (0) with split9|split9
           ·linarith only[an,ax,split9]
           ·rcases lt_or_ge (c) (1) with split10|split10
            ·rcases lt_or_ge (((r-e)/2)) (0) with split11|split11
             ·linarith only[rn,eu,stepR,split11]
             ·linarith only[stepR,stepD,split0,split2,split4,split5,split11]
            ·rcases lt_or_ge (u) (5) with split11|split11
             ·rcases lt_or_ge (((r-e)/2)) (0) with split12|split12
              ·linarith only[rn,eu,stepR,split12]
              ·linarith only[stepR,stepD,split0,split2,split4,split5,split12]
             ·linarith only[ut,nb,so,rn,eu,bad,we,split4,split5,split9,split10,split11]
          ·linarith only[ut,nb,so,rn,an,eu,cz,ax,bad,we,split4,split5,split8]
        ·linarith only[un,ut,nb,so,rn,an,eu,ax,bad,we,split4,split5,split6]
       ·rcases lt_or_ge (((k-r+w)/8)) (1) with split6|split6
        ·linarith only[un,ut,ii,an,eu,cz,stepD,ax,hv,bad,split4,split5,split6]
        ·linarith only[un,ut,ii,rn,an,eu,cz,stepD,ax,hv,bad,split4,split6]
      ·rcases lt_or_ge (((k-r+w)/8)) (1) with split5|split5
       ·rcases lt_or_ge (k) (1) with split6|split6
        ·linarith only[nb,so,nv,split1,split4,split6]
        ·rcases lt_or_ge (w) (2) with split7|split7
         ·linarith only[un,ut,ii,an,eu,cz,stepD,ax,hv,bad,split5,split6,split7]
         ·rcases lt_or_ge ((a/2)) (0) with split8|split8
          ·linarith only[an,ax,split8]
          ·linarith only[un,ut,nb,so,ii,eu,cz,stepD,bad,split5,split6,split7,split8]
       ·linarith only[un,ut,nb,so,an,eu,cz,stepD,ax,hv,bad,we,split5]
     ·rcases lt_or_ge (v) (1) with split4|split4
      ·linarith only[un,ut,ii,eu,cz,ax,hv,bad,we,split4]
      ·rcases lt_or_ge (k) (3) with split5|split5
       ·rcases lt_or_ge (c) (1) with split6|split6
        ·rcases lt_or_ge (((r-e)/2)) (1) with split7|split7
         ·rcases lt_or_ge (((k-r+w)/8)) (1) with split8|split8
          ·rcases lt_or_ge (w) (0) with split9|split9
           ·linarith only[un,ut,ii,hiv,eu,cz,stepD,ax,hv,bad,split2,split9]
           ·linarith only[eu,stepR,stepD,hv,split7,split8,split9]
          ·linarith only[stepD,we,split1,split5,split8]
         ·linarith only[un,ut,nb,so,ii,cz,stepR,stepD,ax,hv,bad,split2,split5,split7]
        ·rcases lt_or_ge (((k-r+w)/8)) (1) with split7|split7
         ·rcases lt_or_ge (w) (0) with split8|split8
          ·linarith only[un,ut,ii,hiv,eu,stepD,ax,hv,bad,split2,split6,split8]
          ·linarith only[un,ut,nb,so,ii,eu,stepD,ax,hv,bad,split6,split7,split8]
         ·linarith only[stepD,we,split1,split5,split7]
       ·rcases lt_or_ge (((k-r+w)/8)) (1) with split6|split6
        ·linarith only[un,ut,nb,so,ii,hiv,eu,cz,stepD,ax,hv,bad,split5,split6]
        ·linarith only[un,ut,nb,so,ii,hiv,eu,cz,stepD,ax,hv,bad,we,split6]
   ·rcases lt_or_ge (((k-r+w)/8)) (0) with split2|split2
    ·linarith only[un,ut,nb,so,hiv,ki,an,eu,cz,stepD,ax,bad,split1,split2]
    ·rcases lt_or_ge (w) (1) with split3|split3
     ·linarith only[un,ut,hiv,rn,an,eu,cz,stepD,ax,bad,split1,split2,split3]
     ·rcases lt_or_ge (((k-r+w)/8)) (1) with split4|split4
      ·rcases lt_or_ge (k) (0) with split5|split5
       ·rcases lt_or_ge (u) (6) with split6|split6
        ·rcases lt_or_ge ((a/2)) (0) with split7|split7
         ·linarith only[an,ax,split7]
         ·rcases lt_or_ge (c) (1) with split8|split8
          ·rcases lt_or_ge (((r-e)/2)) (0) with split9|split9
           ·linarith only[rn,eu,stepR,split9]
           ·linarith only[nb,so,nv,hiv,stepR,stepD,isrc,split2,split5,split9]
          ·rcases lt_or_ge (u) (5) with split9|split9
           ·rcases lt_or_ge (((r-e)/2)) (0) with split10|split10
            ·linarith only[rn,eu,stepR,split10]
            ·linarith only[nb,so,nv,hiv,stepR,stepD,isrc,split2,split5,split10]
           ·linarith only[ut,nb,so,hiv,rn,eu,bad,we,split5,split7,split8,split9]
        ·linarith only[ut,nb,so,hiv,rn,an,eu,cz,ax,bad,we,split5,split6]
       ·rcases lt_or_ge (w) (3) with split6|split6
        ·linarith only[un,ut,hiv,an,eu,cz,stepD,ax,bad,split1,split4,split5,split6]
        ·rcases lt_or_ge ((a/2)) (0) with split7|split7
         ·linarith only[an,ax,split7]
         ·linarith only[un,ut,nb,so,nv,eu,cz,stepD,bad,split4,split5,split6,split7]
      ·linarith only[un,ut,nb,so,hiv,an,eu,cz,stepD,ax,bad,we,split1,split4]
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
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((27)*k+(25)*(r-u)+(-52)*e+(-29)*(w-u)+(56)*i+(-64)*v+(2)*(2*(a/2)+2*T-2*u)+(6)*c+(8)*e):=by clear * - contra;omega
  rcases lt_or_ge (((k-r+w)/8)) (2) with split0|split0
  ·linarith only[un,ut,nb,so,nv,hiv,an,eu,cz,stepD,ax,bad,gh,we,split0]
  ·rcases lt_or_ge (i) (1) with split1|split1
   ·rcases lt_or_ge (e) (1) with split2|split2
    ·rcases lt_or_ge (((k-r+w)/8)) (3) with split3|split3
     ·linarith only[un,ut,nb,so,nv,an,cz,stepD,ax,bad,gh,we,split1,split2,split3]
     ·rcases lt_or_ge ((g/32)) (1) with split4|split4
      ·rcases lt_or_ge (w) (22) with split5|split5
       ·linarith only[un,ut,ii,an,cz,stepD,ax,bad,gh,we,w2,split2,split3,split5]
       ·rcases lt_or_ge (((r-e)/2)) (6) with split6|split6
        ·linarith only[nv,stepR,w2,split1,split2,split5,split6]
        ·rcases lt_or_ge (w) (23) with split7|split7
         ·linarith only[un,ut,ii,cz,stepR,stepD,ax,bad,src,we,cm,split2,split3,split6,split7]
         ·linarith only[un,ut,ii,stepD,ax,bad,src,we,w5,cm,cdiv,split2,split3,split4,split7]
      ·rcases lt_or_ge (((k-r+w)/8)) (8) with split5|split5
       ·linarith only[un,ut,nb,so,nv,an,stepD,ax,bad,w2,cdiv,split2,split4,split5]
       ·rcases lt_or_ge ((a/2)) (0) with split6|split6
        ·linarith only[an,ax,split6]
        ·rcases lt_or_ge (((k-r+w)/8)) (9) with split7|split7
         ·linarith only[un,ut,nb,so,nv,stepD,bad,w2,cdiv,split2,split4,split6,split7]
         ·linarith only[un,ut,nb,so,nv,stepD,bad,w2,w5,cm,split2,split6,split7]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (k) (10) with split4|split4
      ·linarith only[nb,so,nv,an,stepD,gh,we,split0,split1,split4]
      ·rcases lt_or_ge (((k-r+w)/8)) (3) with split5|split5
       ·rcases lt_or_ge ((a/2)) (0) with split6|split6
        ·linarith only[an,ax,split6]
        ·rcases lt_or_ge (w) (20) with split7|split7
         ·linarith only[un,ut,ii,an,eu,cz,hv,bad,gh,we,split4,split6,split7]
         ·rcases lt_or_ge ((g/32)) (1) with split8|split8
          ·rcases lt_or_ge ((a/2)) (1) with split9|split9
           ·linarith only[stepD,ax,we,cm,cdiv,split4,split5,split7,split8,split9]
           ·linarith only[un,ut,nb,so,nv,eu,cz,stepD,ax,bad,gh,we,split1,split5,split9]
          ·linarith only[un,ut,nb,so,nv,an,eu,stepD,bad,we,cdiv,split1,split5,split6,split8]
       ·rcases lt_or_ge (k) (14) with split6|split6
        ·rcases lt_or_ge ((g/32)) (1) with split7|split7
         ·linarith only[nv,stepD,w2,w5,cm,cdiv,split1,split2,split5,split6,split7]
         ·linarith only[un,ut,nb,so,nv,an,eu,ax,bad,we,cdiv,split1,split6,split7]
        ·rcases lt_or_ge (((k-r+w)/8)) (4) with split7|split7
         ·rcases lt_or_ge ((a/2)) (0) with split8|split8
          ·linarith only[an,ax,split8]
          ·rcases lt_or_ge (w) (22) with split9|split9
           ·linarith only[un,ut,ii,an,eu,cz,hv,bad,gh,we,split6,split8,split9]
           ·rcases lt_or_ge (k) (15) with split10|split10
            ·rcases lt_or_ge ((g/32)) (1) with split11|split11
             ·rcases lt_or_ge ((a/2)) (1) with split12|split12
              ·linarith only[stepD,ax,we,cm,cdiv,split6,split7,split9,split11,split12]
              ·rcases lt_or_ge (w) (23) with split13|split13
               ·linarith only[un,ut,ii,eu,cz,ax,hv,bad,gh,we,split6,split12,split13]
               ·rcases lt_or_ge ((a/2)) (2) with split14|split14
                ·linarith only[stepD,ax,we,cm,cdiv,split6,split7,split11,split13,split14]
                ·rcases lt_or_ge (w) (24) with split15|split15
                 ·linarith only[un,ut,ii,eu,cz,ax,hv,bad,gh,we,split6,split14,split15]
                 ·rcases lt_or_ge (((r-e)/2)) (7) with split16|split16
                  ·linarith only[eu,stepR,stepD,split6,split7,split15,split16]
                  ·linarith only[un,ut,ii,eu,stepR,stepD,ax,hv,bad,we,w5,cm,cdiv,split5,split11,split16]
             ·linarith only[un,ut,nb,so,ii,an,eu,stepD,bad,we,cdiv,split6,split7,split8,split11]
            ·linarith only[un,ut,ii,eu,cz,stepD,ax,hv,bad,we,cm,split7,split10]
         ·rcases lt_or_ge ((g/32)) (1) with split8|split8
          ·linarith only[un,ut,ii,eu,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,split7,split8]
          ·rcases lt_or_ge (((k-r+w)/8)) (7) with split9|split9
           ·linarith only[un,ut,nb,so,nv,an,eu,stepD,ax,bad,w2,cdiv,split8,split9]
           ·rcases lt_or_ge (((k-r+w)/8)) (9) with split10|split10
            ·rcases lt_or_ge ((g/16)) (3) with split11|split11
             ·linarith only[un,ut,ii,eu,stepD,ax,hv,bad,we,w2,w5,gdiv,cdiv,split8,split9,split11]
             ·rcases lt_or_ge (w) (64) with split12|split12
              ·rcases lt_or_ge (((k-r+w)/8)) (8) with split13|split13
               ·linarith only[un,ut,nb,so,nv,an,eu,stepD,ax,bad,we,cm,gdiv,split1,split11,split13]
               ·linarith only[un,ut,ii,an,eu,stepD,ax,hv,bad,we,cm,gdiv,split11,split12,split13]
              ·rcases lt_or_ge (((k-r+w)/8)) (8) with split13|split13
               ·linarith only[un,ut,nb,so,nv,eu,stepD,ax,bad,we,w5,cm,split1,split12,split13]
               ·rcases lt_or_ge (k) (33) with split14|split14
                ·rcases lt_or_ge ((g/32)) (2) with split15|split15
                 ·rcases lt_or_ge ((a/2)) (0) with split16|split16
                  ·linarith only[an,ax,split16]
                  ·rcases lt_or_ge (((r-e)/2)) (16) with split17|split17
                   ·linarith only[nv,eu,stepR,w2,split1,split12,split17]
                   ·linarith only[nb,so,nv,stepR,stepD,split1,split2,split13,split14,split17]
                 ·linarith only[un,ut,nb,so,nv,an,eu,ax,bad,w2,cdiv,split1,split14,split15]
                ·linarith only[un,ut,ii,eu,stepD,ax,hv,bad,we,cm,gdiv,split10,split11,split14]
            ·rcases lt_or_ge ((g/32)) (2) with split11|split11
             ·linarith only[un,ut,ii,eu,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,split10,split11]
             ·linarith only[un,ut,nb,so,nv,an,eu,ax,bad,w2,w5,cm,cdiv,split11]
     ·rcases lt_or_ge (((k-r+w)/8)) (3) with split4|split4
      ·linarith only[un,ut,nb,so,ii,eu,cz,stepD,ax,hv,bad,gh,we,split4]
      ·rcases lt_or_ge ((g/32)) (1) with split5|split5
       ·rcases lt_or_ge (w) (22) with split6|split6
        ·linarith only[un,ut,ii,eu,cz,stepD,ax,hv,bad,gh,we,w2,split4,split6]
        ·linarith only[hv,we,w5,cm,cdiv,split1,split2,split5,split6]
       ·rcases lt_or_ge (((k-r+w)/8)) (8) with split6|split6
        ·linarith only[un,ut,nb,so,ii,eu,stepD,ax,hv,bad,w2,cdiv,split5,split6]
        ·rcases lt_or_ge ((g/32)) (2) with split7|split7
         ·linarith only[un,ut,ii,eu,stepD,ax,hv,bad,we,w2,cm,cdiv,split6,split7]
         ·linarith only[un,ut,nb,so,ii,eu,ax,hv,bad,we,w2,cm,cdiv,split7]
   ·rcases lt_or_ge (w) (20) with split2|split2
    ·linarith only[un,ut,hiv,an,eu,cz,stepD,ax,bad,gh,we,split0,split1,split2]
    ·rcases lt_or_ge (((k-r+w)/8)) (3) with split3|split3
     ·rcases lt_or_ge ((g/32)) (1) with split4|split4
      ·rcases lt_or_ge (k) (9) with split5|split5
       ·linarith only[nb,so,nv,hiv,split2,split5]
       ·linarith only[un,ut,hiv,eu,cz,stepD,ax,bad,we,cm,split1,split3,split5]
      ·linarith only[un,ut,nb,so,nv,hiv,an,eu,stepD,ax,bad,we,cdiv,split3,split4]
     ·rcases lt_or_ge ((g/32)) (1) with split4|split4
      ·rcases lt_or_ge (w) (23) with split5|split5
       ·rcases lt_or_ge (k) (13) with split6|split6
        ·linarith only[nv,hiv,stepD,w2,split3,split5,split6]
        ·rcases lt_or_ge (((k-r+w)/8)) (4) with split7|split7
         ·linarith only[un,ut,hiv,eu,cz,stepD,ax,bad,we,cm,split1,split6,split7]
         ·linarith only[un,ut,an,eu,stepD,ax,bad,we,w2,w5,cm,split1,split5,split7]
       ·rcases lt_or_ge (k) (13) with split6|split6
        ·linarith only[nv,hiv,stepD,src,w5,cm,cdiv,split3,split4,split5,split6]
        ·rcases lt_or_ge (((k-r+w)/8)) (4) with split7|split7
         ·linarith only[un,ut,hiv,eu,cz,stepD,ax,bad,we,cm,split1,split6,split7]
         ·linarith only[un,ut,hiv,eu,stepD,ax,bad,we,w2,w5,cm,cdiv,split1,split4,split7]
      ·rcases lt_or_ge (((k-r+w)/8)) (7) with split5|split5
       ·linarith only[un,ut,nb,so,nv,an,eu,stepD,ax,bad,w2,cdiv,split4,split5]
       ·rcases lt_or_ge (((r-e)/2)) (16) with split6|split6
        ·rcases lt_or_ge (((k-r+w)/8)) (8) with split7|split7
         ·rcases lt_or_ge ((g/16)) (3) with split8|split8
          ·linarith only[un,ut,hiv,eu,stepD,ax,bad,we,w2,w5,gdiv,cdiv,split1,split4,split5,split8]
          ·linarith only[nb,so,nv,hiv,an,eu,stepR,stepD,we,gdiv,split6,split7,split8]
         ·linarith only[un,ut,nv,an,eu,stepR,stepD,ax,bad,w2,cdiv,split4,split6,split7]
        ·rcases lt_or_ge (((k-r+w)/8)) (9) with split7|split7
         ·rcases lt_or_ge ((g/16)) (3) with split8|split8
          ·linarith only[un,ut,nb,so,hiv,eu,stepR,ax,bad,we,w5,cm,gdiv,split1,split6,split8]
          ·rcases lt_or_ge (w) (66) with split9|split9
           ·rcases lt_or_ge (((k-r+w)/8)) (8) with split10|split10
            ·linarith only[un,ut,nb,so,nv,eu,stepR,stepD,ax,bad,we,cm,gdiv,split1,split6,split8,split10]
            ·linarith only[un,ut,hiv,stepR,stepD,ax,bad,src,we,cm,gdiv,split1,split6,split8,split9,split10]
           ·rcases lt_or_ge (k) (32) with split10|split10
            ·linarith only[nb,so,nv,hiv,split9,split10]
            ·linarith only[un,ut,hiv,eu,stepD,ax,bad,we,cm,gdiv,split1,split7,split8,split10]
         ·rcases lt_or_ge ((g/32)) (2) with split8|split8
          ·linarith only[un,ut,hiv,eu,stepD,ax,bad,we,w2,w5,cm,cdiv,split1,split7,split8]
          ·linarith only[un,ut,nb,so,nv,eu,ax,bad,we,w2,cm,cdiv,split1,split8]
theorem caseE16x72 {x:ℕ→ℚ} {z back:ℚ} (gate:StableGuard72 x z) (b:Plain53 x z)
 (ri:wall1RowIII x) (le:lossEven72 x) (h16:EvenSmall53 x z 0 0 back 0) : Fits60 x z:=by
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
  ·linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.short41b,gate.cross15,band.cc,mn,band.cap,cap,q0]
  ·linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.short41b,gate.crossFour68,band.cc,mn,band.cap,cap,q0]
  ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.crossFour68,band.cc,mn,band.cap,cap,q0]
  ·linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.short41b,gate.cross15,band.cc,mn,band.cap,cap,q0]
  ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.crossFour68,band.cc,mn,band.cap,cap,q0]
  ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.crossFour68,band.cc,mn,band.cap,cap,q0]
  ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.crossFour68,band.cc,mn,band.cap,cap,q0]
  ·linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.short41b,gate.cross15,band.cc,mn,band.cap,cap,q0]
  ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.crossFour68,band.cc,mn,band.cap,cap,q0]
  ·linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.short41b,gate.cross15,band.cc,mn,band.cap,cap,q0]
  ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p16,b.p17,b.r0,gate.short41b,gate.crossFour68,band.cc,mn,band.cap,cap,q0]
  ·left;linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.crossFour68,band.cc,mn,band.cap,cap,q0]
 ·constructor
  ·linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.short41b,gate.crossFour68,hy,band.cc,mn,cap,q0]
  ·linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.short41b,gate.crossFour68,hy,band.cc,mn,cap,q0]
  ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.crossFour68,hy,band.cc,mn,cap,q0]
  ·linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.short41b,gate.crossFour68,hy,band.cc,mn,cap,q0]
  ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.crossFour68,hy,band.cc,mn,cap,q0]
  ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.crossFour68,hy,band.cc,mn,cap,q0]
  ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.crossFour68,hy,band.cc,mn,cap,q0]
  ·linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.short41b,gate.crossFour68,hy,band.cc,mn,cap,q0]
  ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,gate.crossFour68,hy,band.cc,mn,cap,q0]
  ·linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.short41b,gate.crossFour68,hy,band.cc,mn,cap,q0]
  ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p16,b.p17,b.r0,gate.short41b,gate.crossFour68,hy,band.cc,mn,cap,q0]
  ·left;linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,gate.crossFour68,hy,band.cc,mn,cap,q0]
 ·constructor
  ·linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.short41b,gate.crossFour68,hy,band.cc,mn,band.cap,q2]
  ·linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.short41b,gate.crossFour68,band.cc,mn,band.cap,q1,q2]
  ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.crossFour68,hy,band.cc,mn,band.cap,q2]
  ·linarith only[b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.short41b,gate.crossFour68,hy,band.cc,mn,band.cap,q1,q2]
  ·linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.crossFour68,hy,band.cc,mn,band.cap,q1,q2]
  ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.crossFour68,hy,band.cc,mn,band.cap,q2]
  ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.crossFour68,hy,band.cc,mn,band.cap,q2]
  ·linarith only[b.n0,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.short41b,gate.crossFour68,hy,band.cc,mn,band.cap,q1,q2]
  ·linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r2,b.r3,gate.crossFour68,hy,band.cc,band.cap,q1,q2]
  ·linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,gate.short41b,gate.crossFour68,hy,band.cc,band.cap,q2]
  ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p16,b.p17,b.r0,gate.short41b,gate.crossFour68,band.cc,mn,band.cap,q1,q2]
  ·left;linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r2,b.r3,gate.crossFour68,hy,band.cc,band.cap,q1,q2]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

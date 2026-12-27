import ProximityPrize.SubmissionBinaryLower.EvenCutWitness72
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 B6407NativePlace
set_option maxRecDepth 7800
-- Keep memory bounded by checking one long certificate at a time.
set_option Elab.async false
set_option maxHeartbeats 76000000 in
theorem cutPay64x0 : EligibleCut72 64 ⟨100000128,63683039,-117934611,43206060,51694242,-94900222,-56793956,2549873,18687691,148143878,1601163,-25234974,0,0,0,3279010,40270536⟩:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,rfl,rfl,?_,?_,?_⟩
 ·intro k r e w a H c b v i p T u o f h lev div zero cost nmin tmin tp no2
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
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have stepD:k-r+w=32*((k-r+w)/32):=by clear * - div;omega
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
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((43206060)*k+(51694242)*(r-u)+(-94900222)*e+(-56793956)*(w-u)+(100000128)*i+(-36317089)*b+(-117934611)*v+(2549873)*(2*(a/2)+2*T-2*u)+(18687691)*c+(148143878)*0+(-25234974)*T+(1601163)*p+3279010*o+40270536*f):=by clear * - contra;omega
  rcases lt_or_ge ((a/2)) (0) with csplit2|csplit2
  ·linarith only[an,ax,csplit2]
  ·rcases gap with gap|gap
   ·rcases lt_or_ge ((T/4)) (1) with csplit0|csplit0
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (i) (1) with csplit1|csplit1
      ·rcases lt_or_ge (u) (1) with csplit3|csplit3
       ·linarith only[bi,so,cz,hv,bad,hz,gap,pn,ur,tu,nmin,tmin,csplit0,csplit1,csplit2,csplit3]
       ·linarith only[bi,so,cz,ax,hv,bad,hz,tight,gap,pn,ur,nmin,tmin,tp,csplit1,csplit3]
      ·rcases lt_or_ge (((k-r+w)/32)) (1) with csplit4|csplit4
       ·rcases lt_or_ge (k) (0) with csplit5|csplit5
        ·rcases lt_or_ge (b) (1) with csplit6|csplit6
         ·linarith only[so,hiv,rn,cz,bad,hz,gap,pn,uk,tu,nmin,tmin,csplit0,csplit5,csplit6,csplit2]
         ·linarith only[so,nv,hiv,rn,cz,ax,bad,gap,pn,au,uk,tu,nmin,tmin,csplit0,csplit5,csplit6]
        ·linarith only[bi,so,cz,stepD,ax,hv,bad,gap,pn,au,tu,nmin,tmin,tp,csplit0,csplit1,csplit4,csplit5]
       ·linarith only[bi,hiv,rn,cz,stepD,ax,hv,bad,hz,tight,gap,pn,au,nmin,tmin,tp,csplit4]
     ·linarith only[bi,so,hiv,cz,ax,hv,bad,tight,gap,pn,au,uv,tu,nmin,tmin,csplit0]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (i) (1) with csplit1|csplit1
      ·linarith only[un,bi,so,rn,cz,hv,bad,hz,gap,pn,tu,nmin,tp,csplit0,csplit1,csplit2]
      ·rcases lt_or_ge (((k-r+w)/32)) (1) with csplit4|csplit4
       ·rcases lt_or_ge (k) (0) with csplit5|csplit5
        ·linarith only[un,so,nv,hiv,rn,cz,bad,hz,gap,pn,tu,nmin,tp,csplit0,csplit5,csplit2]
        ·linarith only[un,bi,an,cz,stepD,ax,hv,bad,tight,gap,pn,tu,nmin,tp,csplit0,csplit1,csplit4,csplit5]
       ·linarith only[bi,hiv,rn,cz,stepD,ax,hv,bad,hz,tight,gap,pn,au,nmin,tmin,tp,csplit4]
     ·linarith only[un,bi,so,ii,hiv,cz,ax,hv,bad,tight,gap,pn,tu,nmin,tp,csplit0]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (e) (1) with csplit9|csplit9
     ·linarith only[bi,so,ii,ki,an,cz,ax,hv,bad,gap,pn,au,nmin,tmin,tp,csplit9]
     ·rcases source with source|source
      ·rcases lt_or_ge (((k-r+w)/32)) (0) with csplit7|csplit7
       ·rcases neg with neg|neg
        ·linarith only[nb,so,nv,an,eu,cz,stepD,ax,bad,source,neg,pn,uk,nmin,tmin,tp,csplit7]
        ·linarith only[bi,so,nv,an,eu,cz,stepD,ax,bad,source,neg,pn,au,nmin,tmin,tp,csplit7]
       ·rcases fixed with fixed|fixed
        ·rcases lt_or_ge (w) (1) with csplit10|csplit10
         ·linarith only[bi,ii,eu,cz,stepD,hv,bad,gap,pn,ue,fixed,nmin,tmin,csplit7,csplit2,csplit10]
         ·rcases lt_or_ge (((k-r+w)/32)) (1) with csplit4|csplit4
          ·rcases lt_or_ge (k) (2) with csplit11|csplit11
           ·rcases lt_or_ge ((a/2)) (1) with csplit12|csplit12
            ·linarith only[ax,tight,source,csplit10,csplit12]
            ·rcases lt_or_ge (w) (2) with csplit13|csplit13
             ·linarith only[ut,bi,ii,eu,cz,stepD,hv,bad,gap,pn,fixed,nmin,tmin,csplit7,csplit12,csplit13]
             ·rcases lt_or_ge ((a/2)) (2) with csplit14|csplit14
              ·linarith only[ax,tight,source,csplit13,csplit14]
              ·linarith only[ut,bi,so,ii,eu,cz,bad,gap,pn,fixed,nmin,tmin,csplit11,csplit13,csplit14]
           ·linarith only[ut,bi,ii,eu,cz,ax,hv,bad,tight,gap,pn,fixed,nmin,tmin,csplit10,csplit11]
          ·linarith only[ut,bi,ii,eu,cz,stepD,ax,hv,bad,tight,gap,pn,floor,fixed,nmin,tmin,csplit4]
        ·rcases fixed67 with fixed67|fixed67
         ·linarith only[un,bi,so,ii,eu,cz,stepD,ax,hv,bad,tight,gap,fixed,fixed67,nmin,tmin,csplit7]
         ·rcases lt_or_ge ((T/4)) (1) with csplit0|csplit0
          ·rcases lt_or_ge (((k-r+w)/32)) (1) with csplit4|csplit4
           ·rcases lt_or_ge (((r-e)/2)) (1) with csplit15|csplit15
            ·linarith only[bi,ii,eu,cz,stepR,stepD,ax,hv,bad,gap,au,ue,tu,fixed,nmin,tmin,csplit7,csplit0,csplit15]
            ·rcases no2 with no2|no2|no2|no2|no2|no2|no2|no2|no2|no2
             ·rcases lt_or_ge (u) (1) with csplit3|csplit3
              ·linarith only[bi,so,ii,eu,cz,stepD,ax,hv,bad,tight,gap,tu,fixed,nmin,tmin,csplit7,csplit0,csplit3]
              ·linarith only[ut,no2,csplit3]
             ·linarith only[ul,tu,no2,csplit0]
             ·linarith only[no2,csplit9]
             ·linarith only[stepD,gap,no2,csplit7]
             ·linarith only[bi,so,ii,eu,cz,ax,hv,bad,tight,gap,tu,fixed67,nmin,tmin,tp,no2,csplit0]
             ·linarith only[stepR,no2,csplit9,csplit15]
             ·rcases lt_or_ge (w) (3) with csplit16|csplit16
              ·linarith only[bi,ii,eu,cz,stepD,ax,hv,bad,tight,tu,fixed67,nmin,tmin,tp,no2,csplit7,csplit0,csplit16]
              ·linarith only[nb,so,nv,eu,cz,stepD,ax,bad,tight,source,tu,fixed67,nmin,tmin,tp,csplit0,csplit16,csplit4]
             ·linarith only[bi,ii,cz,stepR,stepD,ax,hv,bad,au,tu,fixed67,nmin,tmin,tp,no2,csplit9,csplit7,csplit0,csplit15]
             ·linarith only[nb,so,nv,eu,cz,stepD,ax,bad,tight,source,tu,fixed67,nmin,tmin,tp,no2,csplit0,csplit4]
             ·linarith only[source,no2]
           ·linarith only[un,bi,so,ii,eu,cz,stepD,ax,hv,bad,tight,gap,fixed67,nmin,tmin,tp,csplit4]
          ·rcases lt_or_ge (w) (1) with csplit10|csplit10
           ·linarith only[un,bi,ii,eu,cz,stepD,hv,bad,tight,gap,tu,fixed67,nmin,tp,csplit7,csplit0,csplit10,csplit2]
           ·rcases lt_or_ge (k) (2) with csplit11|csplit11
            ·rcases lt_or_ge (u) (1) with csplit3|csplit3
             ·rcases lt_or_ge ((a/2)) (1) with csplit12|csplit12
              ·linarith only[ax,tight,source,csplit10,csplit12]
              ·rcases lt_or_ge (w) (2) with csplit13|csplit13
               ·linarith only[un,bi,ii,eu,cz,stepD,hv,bad,gap,pn,tu,nmin,tp,csplit7,csplit0,csplit12,csplit13]
               ·rcases lt_or_ge ((a/2)) (2) with csplit14|csplit14
                ·linarith only[ax,tight,source,csplit13,csplit14]
                ·linarith only[un,bi,so,ii,eu,cz,bad,gap,pn,tu,nmin,tp,csplit0,csplit11,csplit13,csplit14]
             ·linarith only[bi,ii,eu,cz,stepD,ax,hv,bad,tight,gap,pn,au,tu,nmin,tp,csplit7,csplit0,csplit3]
            ·linarith only[un,bi,so,ii,eu,cz,ax,hv,bad,tight,gap,tu,fixed67,nmin,tp,csplit0,csplit11]
      ·linarith only[source,csplit9]
    ·rcases vc with vc|vc
     ·linarith only[un,bi,ii,eu,cz,ax,hv,bad,gap,vc,pn,ue,nmin,tmin,tp]
     ·linarith only[un,bi,so,ii,hiv,cz,ax,bad,vc,pn,au,nmin,tmin,tp]
 ·intro k r e w a H g c b v i p T u o f h lev div gh isrc hw nmin tmin tp mc shape
  norm_num[Level53] at lev
  subst H
  have bi:=h.bi
  have nb:=h.b0
  have so:=h.so
  obtain ⟨re,un,ul,ut,uv,au,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  obtain ⟨_,cz,_,_,⟨en,eu⟩,ii,⟨nv,hiv⟩,rn,an,ki,hs,hv1,he1,hp⟩:=h.q
  have lim:=h.limit
  have we:=hw
  have stepD:k-r+w=32*((k-r+w)/32):=by clear * - div;omega
  have ax:2*(a/2)≤a∧a≤2*(a/2)+1:=by clear * - an;omega
  have pn:=h.pay.pos
  have fl:=h.pay.floor
  have pl:=h.pay.pole
  have f0:=h.pay.fixed
  have f1:=h.pay.fixed67
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((43206060)*k+(51694242)*(r-u)+(-94900222)*e+(-56793956)*(w-u)+(100000128)*i+(-36317089)*b+(-117934611)*v+(2549873)*(2*(a/2)+2*T-2*u)+(18687691)*c+(148143878)*e+(-25234974)*T+(1601163)*p+3279010*o+40270536*f):=by clear * - contra;omega
  rcases lt_or_ge ((a/2)) (0) with csplit1|csplit1
  ·linarith only[an,ax,csplit1]
  ·rcases lt_or_ge ((T/4)) (1) with csplit0|csplit0
   ·rcases lt_or_ge (u) (1) with csplit2|csplit2
    ·linarith only[bi,so,ii,en,cz,bad,we,isrc,pn,ur,tu,nmin,tmin,csplit0,csplit1,csplit2]
    ·rcases shape with shape|shape|shape|shape|shape
     ·rcases lt_or_ge (((k-r+w)/32)) (1) with csplit3|csplit3
      ·linarith only[bi,so,ii,cz,stepD,ax,bad,isrc,pn,au,ur,uk,nmin,tmin,tp,csplit2,csplit3]
      ·linarith only[bi,so,ii,cz,stepD,bad,we,isrc,pn,uv,nmin,tmin,tp,shape,csplit1,csplit3]
     ·linarith only[nv,au,shape,csplit2]
     ·linarith only[bi,so,nv,cz,ax,bad,we,isrc,pn,au,ur,nmin,tmin,tp,shape,csplit2]
     ·linarith only[uv,shape,csplit2]
     ·linarith only[bi,so,nv,en,cz,ax,bad,we,isrc,pn,au,ur,tmin,tp,shape,csplit2]
   ·linarith only[un,bi,so,ii,rn,en,cz,bad,we,isrc,pn,tu,nmin,tp,csplit0,csplit1]
 ·intro k r e w a H g c b v i p T u o f h lev div high nmin tmin tp mc shape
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
  have stepD:k-r+w=32*((k-r+w)/32):=by clear * - div;omega
  have ax:2*(a/2)≤a∧a≤2*(a/2)+1:=by clear * - an;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have gdiv:g=64*(g/64):=by clear * - hg;omega
  have cdiv:c=128*(c/128)∧c≤g:=by clear * - hg cg;omega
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
  have bad:0≤ -1-((43206060)*k+(51694242)*(r-u)+(-94900222)*e+(-56793956)*(w-u)+(100000128)*i+(-36317089)*b+(-117934611)*v+(2549873)*(2*(a/2)+2*T-2*u)+(18687691)*c+(148143878)*e+(-25234974)*T+(1601163)*p+3279010*o+40270536*f):=by clear * - contra;omega
  rcases lt_or_ge (((k-r+w)/32)) (2) with csplit0|csplit0
  ·linarith only[nb,so,nv,an,en,cz,stepD,ax,bad,gh,src,we,pn,au,nmin,tmin,tp,csplit0]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (k) (39) with csplit1|csplit1
    ·rcases lt_or_ge (i) (1) with csplit2|csplit2
     ·linarith only[nb,so,nv,an,stepD,gh,we,csplit0,csplit1,csplit2]
     ·rcases lt_or_ge (((k-r+w)/32)) (3) with csplit5|csplit5
      ·rcases lt_or_ge ((T/4)) (1) with csplit4|csplit4
       ·rcases lt_or_ge (w) (78) with csplit3|csplit3
        ·linarith only[bi,an,cz,stepD,ax,hv,bad,gh,src,we,pn,au,tu,nmin,tmin,csplit0,csplit2,csplit3,csplit4]
        ·rcases lt_or_ge (u) (1) with csplit7|csplit7
         ·linarith only[nb,so,nv,cz,stepD,ax,bad,src,we,cm,pn,tu,nmin,tmin,csplit2,csplit3,csplit5,csplit4,csplit7]
         ·rcases lt_or_ge (w) (79) with csplit8|csplit8
          ·linarith only[so,nv,cz,ax,bad,gh,src,we,pn,au,nmin,tmin,tp,csplit1,csplit2,csplit7,csplit8]
          ·linarith only[nb,so,nv,cz,stepD,ax,bad,src,we,cm,pn,uv,nmin,tmin,tp,csplit2,csplit5,csplit8]
       ·rcases lt_or_ge (w) (78) with csplit3|csplit3
        ·linarith only[un,bi,an,cz,stepD,ax,hv,bad,gh,src,we,pn,tu,nmin,tp,csplit0,csplit2,csplit3,csplit4]
        ·linarith only[un,nb,so,nv,cz,stepD,ax,bad,src,we,cm,pn,tu,nmin,tp,csplit2,csplit3,csplit5,csplit4]
      ·linarith only[nb,so,nv,hiv,an,stepD,gh,we,csplit1,csplit5]
    ·rcases lt_or_ge ((c/128)) (1) with csplit6|csplit6
     ·rcases lt_or_ge (((k-r+w)/32)) (3) with csplit5|csplit5
      ·rcases fixed with fixed|fixed
       ·linarith only[bi,ii,an,en,cz,stepD,ax,hv,bad,we,cm,pn,au,fixed,nmin,tmin,csplit1,csplit5]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[un,bi,so,ii,en,stepD,ax,bad,src,we,cm,cdiv,fixed,fixed67,nmin,tmin,csplit1,csplit5,csplit6]
        ·rcases lt_or_ge (i) (1) with csplit2|csplit2
         ·rcases mc with mc|mc
          ·linarith only[un,bi,so,ii,en,stepD,ax,bad,src,we,cm,cdiv,fixed,nmin,tmin,mc,csplit1,csplit5,csplit6]
          ·rcases lt_or_ge ((T/4)) (1) with csplit4|csplit4
           ·rcases lt_or_ge (k) (40) with csplit9|csplit9
            ·rcases lt_or_ge (u) (1) with csplit7|csplit7
             ·linarith only[bi,so,ii,en,stepD,ax,bad,src,we,cm,cdiv,tu,fixed,nmin,tmin,csplit1,csplit5,csplit6,csplit4,csplit7]
             ·rcases lt_or_ge (((r-e)/2)) (27) with csplit10|csplit10
              ·linarith only[nb,so,nv,stepR,gh,we,au,mc,csplit2,csplit9,csplit7,csplit10]
              ·linarith only[nb,so,nv,en,cz,stepR,ax,bad,src,we,cm,pn,ul,nmin,tmin,tp,csplit9,csplit10]
            ·linarith only[bi,so,ii,en,stepD,ax,hv,bad,we,cm,pn,tu,fixed67,nmin,tmin,tp,csplit5,csplit4,csplit9]
           ·linarith only[un,bi,ii,an,en,cz,stepD,ax,hv,bad,we,cm,pn,tu,nmin,tp,csplit1,csplit5,csplit4]
         ·linarith only[un,bi,so,stepD,ax,hv,bad,src,we,cm,pn,fixed67,nmin,tmin,tp,csplit1,csplit5,csplit2]
      ·rcases fixed with fixed|fixed
       ·rcases lit0 with lit0|lit0|lit0
        ·linarith only[fixed,lit0]
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases lt_or_ge (w) (86) with csplit12|csplit12
          ·linarith only[bi,ii,an,en,cz,stepD,ax,hv,bad,gh,we,au,fixed,lit0,nmin,tmin,csplit5,csplit12]
          ·rcases shape with shape|shape|shape|shape|shape
           ·rcases lit10 with lit10|lit10|lit10|lit10
            ·linarith only[fixed,lit10]
            ·linarith only[we,cm,cdiv,lit10,lit2,shape,csplit6,csplit12]
            ·linarith only[ut,bi,ii,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,nmin,tmin,shape,csplit5,csplit6,csplit12]
            ·linarith only[ut,bi,ii,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,nmin,tmin,shape,csplit5,csplit6,csplit12]
           ·linarith only[eu,we,cm,cdiv,lit2,shape,csplit6,csplit12]
           ·rcases lit10 with lit10|lit10|lit10|lit10
            ·linarith only[fixed,lit10]
            ·rcases lt_or_ge (p) (159) with csplit11|csplit11
             ·linarith only[nv,hiv,eu,stepD,we,cm,cdiv,lit0,lit10,lit2,csplit5,csplit6,csplit11]
             ·linarith only[ut,bi,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit2,nmin,tmin,shape,csplit5,csplit6,csplit11,csplit12]
            ·linarith only[ut,bi,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,nmin,tmin,shape,csplit5,csplit6,csplit12]
            ·linarith only[ut,bi,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,nmin,tmin,shape,csplit5,csplit6,csplit12]
           ·linarith only[hv,shape]
           ·rcases lt_or_ge (i) (1) with csplit2|csplit2
            ·rcases lt_or_ge (e) (1) with csplit13|csplit13
             ·linarith only[ut,bi,ii,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit0,lit2,tmin,shape,csplit5,csplit6,csplit12,csplit13]
             ·linarith only[ut,bi,stepD,ax,hv,bad,we,w5,cm,cdiv,fixed,lit0,tmin,shape,csplit5,csplit6,csplit12,csplit2,csplit13]
            ·linarith only[ut,bi,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit0,lit2,tmin,shape,csplit5,csplit6,csplit12,csplit2]
         ·rcases lt_or_ge (i) (1) with csplit2|csplit2
          ·rcases lt_or_ge (e) (1) with csplit13|csplit13
           ·linarith only[ii,hv,lit2,csplit13]
           ·rcases shape with shape|shape|shape|shape|shape
            ·linarith only[ii,hv,lit2,shape]
            ·linarith only[bi,stepD,ax,bad,we,w2,w5,cm,cdiv,au,fixed,lit0,nmin,tmin,shape,csplit5,csplit6,csplit2,csplit13]
            ·linarith only[eu,hv,lit2,shape]
            ·linarith only[hv,shape]
            ·linarith only[ut,bi,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,fixed,lit0,tmin,shape,csplit5,csplit6,csplit2,csplit13]
          ·linarith only[eu,hv,lit2,csplit2]
         ·linarith only[ut,bi,nv,en,stepD,ax,bad,src,we,w2,w5,cm,cdiv,fixed,lit2,nmin,tmin,csplit5,csplit6]
        ·rcases lt_or_ge (w) (86) with csplit12|csplit12
         ·linarith only[bi,ii,an,en,cz,stepD,ax,hv,bad,gh,we,au,lit0,nmin,tmin,tp,csplit5,csplit12]
         ·rcases lit10 with lit10|lit10|lit10|lit10
          ·linarith only[fixed,lit10]
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases shape with shape|shape|shape|shape|shape
            ·linarith only[we,cm,cdiv,lit10,lit2,shape,csplit6,csplit12]
            ·linarith only[eu,we,cm,cdiv,lit2,shape,csplit6,csplit12]
            ·rcases lt_or_ge (p) (159) with csplit11|csplit11
             ·linarith only[hiv,eu,stepD,hv,we,cm,cdiv,lit0,lit10,lit2,csplit5,csplit6,csplit11]
             ·linarith only[ut,bi,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit2,nmin,tmin,shape,csplit5,csplit6,csplit11,csplit12]
            ·linarith only[hv,shape]
            ·rcases lt_or_ge (i) (1) with csplit2|csplit2
             ·rcases lt_or_ge (e) (1) with csplit13|csplit13
              ·linarith only[we,cm,cdiv,lit10,lit2,csplit6,csplit13,csplit12]
              ·linarith only[ut,bi,stepD,ax,hv,bad,we,w5,cm,cdiv,fixed,lit0,lit10,tmin,shape,csplit5,csplit6,csplit2,csplit13]
             ·linarith only[ut,bi,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit0,lit2,tmin,shape,csplit5,csplit6,csplit2,csplit12]
           ·rcases lt_or_ge (e) (1) with csplit13|csplit13
            ·linarith only[ii,hv,lit2,csplit13]
            ·rcases lt_or_ge (i) (1) with csplit2|csplit2
             ·rcases shape with shape|shape|shape|shape|shape
              ·linarith only[ii,hv,lit2,shape]
              ·linarith only[we,w5,cm,cdiv,shape,csplit6,csplit2,csplit13,csplit12]
              ·linarith only[eu,hv,lit2,shape]
              ·linarith only[hv,shape]
              ·linarith only[ut,bi,stepD,ax,hv,bad,we,w5,cm,cdiv,fixed,lit0,lit10,tmin,shape,csplit5,csplit6,csplit2,csplit13]
             ·linarith only[eu,hv,lit2,csplit2]
           ·linarith only[bi,nv,en,stepD,ax,bad,src,we,w2,w5,cm,cdiv,au,lit2,nmin,tmin,tp,csplit5,csplit6]
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases shape with shape|shape|shape|shape|shape
            ·linarith only[ut,bi,ii,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit0,lit2,nmin,tmin,shape,csplit5,csplit6,csplit12]
            ·linarith only[eu,we,cm,cdiv,lit2,shape,csplit6,csplit12]
            ·linarith only[ut,bi,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,nmin,tmin,shape,csplit5,csplit6,csplit12]
            ·linarith only[hv,shape]
            ·rcases lt_or_ge (i) (1) with csplit2|csplit2
             ·rcases lt_or_ge (e) (1) with csplit13|csplit13
              ·linarith only[ut,bi,ii,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit0,lit2,tmin,shape,csplit5,csplit6,csplit12,csplit13]
              ·linarith only[ut,bi,stepD,ax,hv,bad,we,w5,cm,cdiv,fixed,lit10,tmin,shape,csplit5,csplit6,csplit12,csplit2,csplit13]
             ·linarith only[ut,bi,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,tmin,shape,csplit5,csplit6,csplit12,csplit2]
           ·rcases shape with shape|shape|shape|shape|shape
            ·linarith only[ii,hv,lit2,shape]
            ·linarith only[bi,nv,eu,stepD,ax,bad,we,w2,cm,cdiv,au,fixed,lit10,lit2,nmin,tmin,shape,csplit5,csplit6]
            ·linarith only[eu,hv,lit2,shape]
            ·linarith only[hv,shape]
            ·rcases lt_or_ge (i) (1) with csplit2|csplit2
             ·rcases lt_or_ge (e) (1) with csplit13|csplit13
              ·linarith only[ii,hv,lit2,csplit13]
              ·linarith only[ut,bi,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,fixed,lit10,tmin,shape,csplit5,csplit6,csplit2,csplit13]
             ·linarith only[eu,hv,lit2,csplit2]
           ·linarith only[ut,bi,nv,en,stepD,ax,bad,src,we,w2,w5,cm,cdiv,fixed,lit2,nmin,tmin,csplit5,csplit6]
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases shape with shape|shape|shape|shape|shape
            ·linarith only[ut,bi,ii,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,nmin,tmin,shape,csplit5,csplit6,csplit12]
            ·linarith only[eu,we,cm,cdiv,lit2,shape,csplit6,csplit12]
            ·linarith only[ut,bi,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,nmin,tmin,shape,csplit5,csplit6,csplit12]
            ·linarith only[hv,shape]
            ·rcases lt_or_ge (i) (1) with csplit2|csplit2
             ·rcases lt_or_ge (e) (1) with csplit13|csplit13
              ·linarith only[ut,bi,ii,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,tmin,shape,csplit5,csplit6,csplit13,csplit12]
              ·linarith only[ut,bi,stepD,ax,hv,bad,we,w5,cm,cdiv,fixed,lit10,lit2,tmin,shape,csplit5,csplit6,csplit2,csplit13]
             ·linarith only[ut,bi,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,tmin,shape,csplit5,csplit6,csplit2,csplit12]
           ·rcases lt_or_ge (e) (1) with csplit13|csplit13
            ·linarith only[ii,hv,lit2,csplit13]
            ·rcases lt_or_ge (i) (1) with csplit2|csplit2
             ·rcases shape with shape|shape|shape|shape|shape
              ·linarith only[ii,hv,lit2,shape]
              ·linarith only[bi,stepD,ax,bad,we,w2,w5,cm,cdiv,au,fixed,lit10,nmin,tmin,shape,csplit5,csplit6,csplit2,csplit13]
              ·linarith only[eu,hv,lit2,shape]
              ·linarith only[hv,shape]
              ·rcases lt_or_ge (k) (56) with csplit15|csplit15
               ·rcases lt_or_ge (p) (75) with csplit16|csplit16
                ·linarith only[stepD,hv,we,w5,cm,cdiv,lit10,csplit5,csplit6,csplit2,csplit13,csplit15,csplit16]
                ·rcases lt_or_ge (w) (92) with csplit17|csplit17
                 ·linarith only[ut,bi,stepD,ax,hv,bad,we,w5,cm,cdiv,fixed,lit10,tmin,shape,csplit5,csplit6,csplit2,csplit13,csplit17]
                 ·linarith only[ut,bi,stepD,ax,hv,bad,we,w5,cm,cdiv,fixed,tmin,shape,csplit5,csplit6,csplit2,csplit13,csplit16,csplit17]
               ·linarith only[bi,ax,hv,bad,we,w5,cm,cdiv,uv,floor,lit10,tmin,tp,shape,csplit6,csplit2,csplit13,csplit15]
             ·linarith only[eu,hv,lit2,csplit2]
           ·linarith only[bi,nv,en,stepD,ax,bad,src,we,w2,w5,cm,cdiv,au,lit2,nmin,tmin,tp,csplit5,csplit6]
       ·linarith only[un,bi,nv,en,stepD,ax,bad,src,we,w2,w5,cm,cdiv,floor,fixed,nmin,tp,csplit5,csplit6]
     ·rcases lt_or_ge (((k-r+w)/32)) (8) with csplit18|csplit18
      ·linarith only[bi,so,nv,an,en,stepD,ax,bad,src,w2,cdiv,pn,au,nmin,tmin,tp,csplit6,csplit18]
      ·rcases lt_or_ge ((g/64)) (3) with csplit20|csplit20
       ·rcases fixed with fixed|fixed
        ·linarith only[ut,bi,en,stepD,ax,bad,src,we,w2,w5,cm,gdiv,pn,floor,fixed,nmin,tmin,csplit18,csplit20]
        ·linarith only[un,bi,nv,en,stepD,ax,bad,src,we,w2,w5,cm,gdiv,pn,fixed,nmin,tp,csplit18,csplit20]
       ·rcases lt_or_ge ((a/2)) (0) with csplit21|csplit21
        ·linarith only[an,ax,csplit21]
        ·rcases lt_or_ge (((k-r+w)/32)) (9) with csplit19|csplit19
         ·rcases shape with shape|shape|shape|shape|shape
          ·rcases fixed with fixed|fixed
           ·linarith only[ut,bi,so,nv,en,stepD,bad,src,w2,cm,gdiv,pn,fixed,nmin,tmin,csplit19,csplit20,csplit21]
           ·rcases lt_or_ge (u) (1) with csplit7|csplit7
            ·rcases lt_or_ge ((T/4)) (1) with csplit4|csplit4
             ·linarith only[nb,so,nv,stepD,bad,src,we,w2,cm,cdiv,tu,fixed,nmin,tmin,shape,csplit6,csplit18,csplit7,csplit4,csplit21]
             ·linarith only[un,bi,so,nv,en,stepD,bad,src,w2,cm,gdiv,pn,tu,nmin,tp,csplit19,csplit4,csplit20,csplit21]
            ·linarith only[nb,so,nv,en,stepD,ax,bad,src,we,cm,gdiv,pn,au,nmin,tmin,tp,csplit19,csplit7,csplit20]
          ·rcases lt_or_ge ((T/4)) (1) with csplit4|csplit4
           ·linarith only[bi,so,nv,en,stepD,bad,src,we,w2,cm,pn,au,tu,nmin,tmin,shape,csplit18,csplit4,csplit21]
           ·linarith only[un,bi,so,nv,en,stepD,bad,src,we,w2,cm,pn,tu,nmin,tp,shape,csplit18,csplit4,csplit21]
          ·linarith only[bi,so,nv,stepD,ax,bad,src,we,w2,cm,cdiv,pn,au,nmin,tmin,tp,shape,csplit6,csplit19]
          ·linarith only[hv,shape]
          ·rcases lt_or_ge (i) (1) with csplit2|csplit2
           ·rcases fixed with fixed|fixed
            ·linarith only[ut,bi,so,nv,en,stepD,ax,bad,we,w2,cm,cdiv,pn,fixed,tmin,shape,csplit6,csplit2,csplit19]
            ·rcases lt_or_ge (u) (1) with csplit7|csplit7
             ·rcases lt_or_ge ((T/4)) (1) with csplit4|csplit4
              ·linarith only[nb,so,nv,stepD,ax,bad,src,we,w2,cm,pn,tu,fixed,tmin,shape,csplit18,csplit2,csplit7,csplit4]
              ·linarith only[un,bi,so,nv,en,stepD,ax,bad,src,we,w2,cm,cdiv,pn,tu,tp,shape,csplit6,csplit19,csplit4]
             ·linarith only[nb,so,nv,en,stepD,ax,bad,src,we,cm,gdiv,pn,au,tmin,tp,shape,csplit19,csplit7,csplit20]
           ·linarith only[bi,so,nv,ax,bad,src,we,w2,w5,cm,cdiv,pn,au,tmin,tp,shape,csplit6,csplit2]
         ·linarith only[bi,so,nv,en,stepD,ax,bad,src,we,w2,w5,cm,pn,au,nmin,tmin,tp,csplit19]
   ·rcases lt_or_ge (((k-r+w)/32)) (3) with csplit5|csplit5
    ·linarith only[bi,so,ii,cz,stepD,ax,hv,bad,gh,src,we,pn,au,nmin,tmin,tp,csplit5]
    ·rcases lt_or_ge ((c/128)) (1) with csplit6|csplit6
     ·rcases fixed with fixed|fixed
      ·rcases lit0 with lit0|lit0|lit0
       ·linarith only[fixed,lit0]
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·rcases lt_or_ge (p) (159) with csplit11|csplit11
         ·linarith only[nv,hiv,eu,stepD,hv,we,cm,cdiv,lit0,lit2,csplit5,csplit6,csplit11]
         ·rcases shape with shape|shape|shape|shape|shape
          ·rcases lt_or_ge (w) (86) with csplit12|csplit12
           ·linarith only[ut,bi,ii,cz,stepD,ax,hv,bad,gh,src,we,fixed,lit0,nmin,tmin,shape,csplit5,csplit12]
           ·linarith only[hv,we,cm,cdiv,lit2,shape,csplit6,csplit12]
          ·linarith only[hv,shape]
          ·linarith only[ut,bi,hiv,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit2,nmin,tmin,shape,csplit5,csplit6,csplit11]
          ·linarith only[ut,bi,ii,stepD,ax,hv,bad,src,we,w2,cm,cdiv,fixed,lit0,nmin,tmin,shape,csplit5,csplit6]
          ·rcases lt_or_ge (v) (1) with csplit23|csplit23
           ·rcases lt_or_ge (i) (1) with csplit2|csplit2
            ·rcases lt_or_ge (e) (1) with csplit13|csplit13
             ·rcases lt_or_ge (w) (86) with csplit12|csplit12
              ·linarith only[ut,bi,ii,en,cz,stepD,ax,hv,bad,gh,we,fixed,lit0,tmin,shape,csplit5,csplit23,csplit12]
              ·linarith only[hv,we,cm,cdiv,lit2,csplit6,csplit13,csplit12]
             ·linarith only[ut,bi,stepD,ax,hv,bad,we,w5,cm,cdiv,fixed,lit0,tmin,shape,csplit5,csplit6,csplit23,csplit2,csplit13]
            ·linarith only[ut,bi,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit2,tmin,shape,csplit5,csplit6,csplit11,csplit23,csplit2]
           ·linarith only[ut,bi,ii,stepD,ax,hv,bad,src,we,w2,cm,cdiv,fixed,lit0,tmin,shape,csplit5,csplit6,csplit23]
        ·rcases shape with shape|shape|shape|shape|shape
         ·linarith only[ii,src,lit2,shape]
         ·linarith only[hv,shape]
         ·linarith only[hiv,eu,lit2,shape]
         ·linarith only[bi,ii,stepD,ax,hv,bad,src,we,w2,cm,cdiv,au,lit0,nmin,tmin,tp,shape,csplit5,csplit6]
         ·rcases lt_or_ge (i) (1) with csplit2|csplit2
          ·rcases lt_or_ge (e) (1) with csplit13|csplit13
           ·linarith only[ii,src,lit2,csplit13]
           ·linarith only[ut,bi,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,fixed,lit0,tmin,shape,csplit5,csplit6,csplit2,csplit13]
          ·linarith only[hiv,eu,lit2,csplit2]
        ·linarith only[bi,nv,en,stepD,ax,bad,src,we,w2,w5,cm,cdiv,au,lit2,nmin,tmin,tp,csplit5,csplit6]
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·rcases shape with shape|shape|shape|shape|shape
         ·linarith only[ut,bi,ii,stepD,ax,hv,bad,src,we,cm,cdiv,fixed,lit0,lit2,nmin,tmin,shape,csplit5,csplit6]
         ·linarith only[hv,shape]
         ·rcases lt_or_ge (p) (159) with csplit11|csplit11
          ·linarith only[hiv,eu,stepD,hv,we,cm,cdiv,lit0,lit2,shape,csplit5,csplit6,csplit11]
          ·linarith only[ut,bi,hiv,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit2,nmin,tmin,shape,csplit5,csplit6,csplit11]
         ·linarith only[bi,hiv,stepD,ax,hv,bad,src,we,w2,cm,cdiv,au,lit0,nmin,tmin,tp,shape,csplit5,csplit6]
         ·rcases lt_or_ge (v) (1) with csplit23|csplit23
          ·rcases lt_or_ge (i) (1) with csplit2|csplit2
           ·rcases lt_or_ge (e) (1) with csplit13|csplit13
            ·linarith only[ut,bi,ii,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit0,lit2,tmin,shape,csplit5,csplit6,csplit23,csplit13]
            ·linarith only[ut,bi,stepD,ax,hv,bad,we,w5,cm,cdiv,fixed,lit0,tmin,shape,csplit5,csplit6,csplit23,csplit2,csplit13]
           ·linarith only[ut,bi,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit0,lit2,tmin,shape,csplit5,csplit6,csplit23,csplit2]
          ·linarith only[bi,hiv,stepD,ax,hv,bad,src,we,w2,cm,cdiv,au,lit0,tmin,tp,shape,csplit5,csplit6,csplit23]
        ·rcases shape with shape|shape|shape|shape|shape
         ·linarith only[ii,src,lit2,shape]
         ·linarith only[hv,shape]
         ·linarith only[hiv,eu,lit2,shape]
         ·linarith only[bi,hiv,stepD,ax,hv,bad,src,we,w2,cm,cdiv,au,lit0,nmin,tmin,tp,shape,csplit5,csplit6]
         ·rcases lt_or_ge (i) (1) with csplit2|csplit2
          ·rcases lt_or_ge (v) (1) with csplit23|csplit23
           ·rcases lt_or_ge (e) (1) with csplit13|csplit13
            ·linarith only[ii,lit2,csplit23,csplit13]
            ·linarith only[ut,bi,stepD,ax,hv,bad,we,w5,cm,cdiv,fixed,lit0,tmin,shape,csplit5,csplit6,csplit2,csplit23,csplit13]
           ·linarith only[bi,stepD,ax,hv,bad,src,we,w2,cm,cdiv,au,lit0,tmin,tp,shape,csplit5,csplit6,csplit2,csplit23]
          ·linarith only[hiv,eu,lit2,csplit2]
        ·linarith only[bi,nv,en,stepD,ax,bad,src,we,w2,w5,cm,cdiv,au,lit2,nmin,tmin,tp,csplit5,csplit6]
      ·linarith only[un,bi,nv,en,stepD,ax,hv,bad,src,w2,w5,cm,cdiv,floor,fixed,nmin,tp,csplit5,csplit6]
     ·linarith only[bi,ii,en,ax,hv,bad,src,we,w2,cm,cdiv,pn,au,nmin,tmin,tp,csplit6]
set_option maxHeartbeats 76000000 in
theorem cutPay64x1 : EligibleCut72 64 ⟨100000128,100000128,-115962914,39104878,58267781,-97372580,-59156008,6913072,20939436,144325431,2279217,-45085142,0,0,0,5254203,62518077⟩:=by
 refine ⟨by decide,by decide,by decide,by decide,by decide,rfl,rfl,?_,?_,?_⟩
 ·intro k r e w a H c b v i p T u o f h lev div zero cost nmin tmin tp no2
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
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have stepD:k-r+w=32*((k-r+w)/32):=by clear * - div;omega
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
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((39104878)*k+(58267781)*(r-u)+(-97372580)*e+(-59156008)*(w-u)+(100000128)*i+(-115962914)*v+(6913072)*(2*(a/2)+2*T-2*u)+(20939436)*c+(144325431)*0+(-45085142)*T+(2279217)*p+5254203*o+62518077*f):=by clear * - contra;omega
  rcases lt_or_ge ((a/2)) (0) with csplit2|csplit2
  ·linarith only[an,ax,csplit2]
  ·rcases gap with gap|gap
   ·rcases lt_or_ge ((T/4)) (1) with csplit0|csplit0
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (u) (1) with csplit3|csplit3
      ·linarith only[nb,so,rn,cz,hv,bad,hz,gap,pn,ur,tu,nmin,tmin,csplit0,csplit2,csplit3]
      ·rcases lt_or_ge (((k-r+w)/32)) (1) with csplit4|csplit4
       ·linarith only[ii,cz,stepD,ax,hv,bad,tight,gap,pn,au,uk,nmin,tmin,tp,csplit3,csplit4]
       ·linarith only[cz,stepD,ax,hv,bad,hz,tight,gap,pn,au,floor,nmin,tmin,tp,csplit2,csplit4]
     ·linarith only[nb,so,ii,cz,ax,hv,bad,tight,gap,pn,au,uv,tu,nmin,tmin,csplit0]
    ·rcases hv with hv|hv
     ·linarith only[un,nb,so,ii,rn,cz,hv,bad,hz,gap,pn,tu,nmin,tp,csplit0,csplit2]
     ·linarith only[un,nb,so,ii,hiv,cz,ax,hv,bad,tight,gap,pn,tu,nmin,tp,csplit0]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (e) (1) with csplit7|csplit7
     ·rcases lt_or_ge (((k-r+w)/32)) (0) with csplit8|csplit8
      ·linarith only[un,nb,so,ii,cz,stepD,ax,hv,bad,pn,au,uk,nmin,tmin,tp,csplit7,csplit8]
      ·linarith only[ii,an,cz,stepD,ax,hv,bad,tight,gap,pn,au,nmin,tmin,tp,csplit7,csplit8]
     ·rcases source with source|source
      ·rcases lt_or_ge (((k-r+w)/32)) (0) with csplit8|csplit8
       ·rcases neg with neg|neg
        ·linarith only[un,nb,so,an,eu,cz,stepD,ax,bad,source,neg,pn,uk,nmin,tmin,tp,csplit8]
        ·linarith only[nb,so,ii,nv,an,eu,cz,stepD,ax,bad,neg,pn,au,nmin,tmin,tp,csplit8]
       ·rcases fixed with fixed|fixed
        ·rcases lt_or_ge (w) (1) with csplit9|csplit9
         ·linarith only[ii,eu,cz,stepD,hv,bad,gap,pn,ue,fixed,nmin,tmin,csplit8,csplit2,csplit9]
         ·linarith only[ut,ii,eu,cz,stepD,ax,hv,bad,tight,gap,pn,fixed,nmin,tmin,csplit8,csplit9]
        ·rcases fixed67 with fixed67|fixed67
         ·linarith only[un,nb,so,ii,eu,cz,stepD,ax,hv,bad,tight,gap,fixed,fixed67,nmin,tmin,csplit8]
         ·rcases lt_or_ge ((T/4)) (1) with csplit0|csplit0
          ·rcases lt_or_ge (((k-r+w)/32)) (1) with csplit4|csplit4
           ·rcases lt_or_ge (((r-e)/2)) (1) with csplit10|csplit10
            ·linarith only[ii,eu,cz,stepR,stepD,ax,hv,bad,gap,au,ue,tu,fixed,nmin,tmin,csplit8,csplit0,csplit10]
            ·rcases no2 with no2|no2|no2|no2|no2|no2|no2|no2|no2|no2
             ·linarith only[nb,so,ii,eu,cz,stepD,ax,hv,bad,tight,gap,tu,fixed,nmin,tmin,no2,csplit8,csplit0]
             ·linarith only[ul,tu,no2,csplit0]
             ·linarith only[no2,csplit7]
             ·linarith only[stepD,gap,no2,csplit8]
             ·linarith only[nb,so,ii,eu,cz,ax,hv,bad,tight,gap,tu,fixed67,nmin,tmin,tp,no2,csplit0]
             ·linarith only[stepR,no2,csplit7,csplit10]
             ·rcases lt_or_ge (w) (3) with csplit11|csplit11
              ·linarith only[ii,eu,cz,stepD,ax,hv,bad,tight,tu,fixed67,nmin,tmin,tp,no2,csplit8,csplit0,csplit11]
              ·linarith only[nb,so,nv,eu,cz,stepD,ax,bad,tight,source,tu,fixed67,nmin,tmin,tp,csplit0,csplit11,csplit4]
             ·linarith only[ii,cz,stepR,stepD,ax,hv,bad,au,tu,fixed67,nmin,tmin,tp,no2,csplit7,csplit8,csplit0,csplit10]
             ·linarith only[nb,so,nv,eu,cz,stepD,ax,bad,tight,source,tu,fixed67,nmin,tmin,tp,no2,csplit0,csplit4]
             ·linarith only[source,no2]
           ·linarith only[un,nb,so,ii,eu,cz,stepD,ax,hv,bad,tight,gap,fixed67,nmin,tmin,tp,csplit4]
          ·rcases lt_or_ge (w) (1) with csplit9|csplit9
           ·linarith only[un,ii,eu,cz,stepD,hv,bad,tight,gap,tu,fixed67,nmin,tp,csplit8,csplit0,csplit9,csplit2]
           ·linarith only[un,ii,eu,cz,stepD,ax,hv,bad,tight,gap,pn,tu,nmin,tp,csplit8,csplit0,csplit9]
      ·linarith only[source,csplit7]
    ·rcases vc with vc|vc
     ·rcases fixed with fixed|fixed
      ·linarith only[un,ii,eu,cz,ax,hv,bad,gap,vc,pn,ue,fixed,nmin,tmin]
      ·linarith only[un,ii,eu,cz,ax,hv,bad,gap,vc,pn,ue,fixed,nmin,tp]
     ·linarith only[un,nb,so,ii,hiv,cz,ax,bad,vc,pn,au,nmin,tmin,tp]
 ·intro k r e w a H g c b v i p T u o f h lev div gh isrc hw nmin tmin tp mc shape
  norm_num[Level53] at lev
  subst H
  have bi:=h.bi
  have nb:=h.b0
  have so:=h.so
  obtain ⟨re,un,ul,ut,uv,au,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  obtain ⟨_,cz,_,_,⟨en,eu⟩,ii,⟨nv,hiv⟩,rn,an,ki,hs,hv1,he1,hp⟩:=h.q
  have lim:=h.limit
  have we:=hw
  have stepD:k-r+w=32*((k-r+w)/32):=by clear * - div;omega
  have ax:2*(a/2)≤a∧a≤2*(a/2)+1:=by clear * - an;omega
  have pn:=h.pay.pos
  have fl:=h.pay.floor
  have pl:=h.pay.pole
  have f0:=h.pay.fixed
  have f1:=h.pay.fixed67
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((39104878)*k+(58267781)*(r-u)+(-97372580)*e+(-59156008)*(w-u)+(100000128)*i+(-115962914)*v+(6913072)*(2*(a/2)+2*T-2*u)+(20939436)*c+(144325431)*e+(-45085142)*T+(2279217)*p+5254203*o+62518077*f):=by clear * - contra;omega
  rcases lt_or_ge ((T/4)) (1) with csplit0|csplit0
  ·rcases lt_or_ge ((a/2)) (0) with csplit1|csplit1
   ·linarith only[an,ax,csplit1]
   ·rcases lt_or_ge (u) (1) with csplit2|csplit2
    ·linarith only[nb,so,ii,en,cz,bad,we,isrc,pn,ur,tu,nmin,tmin,csplit0,csplit1,csplit2]
    ·rcases lt_or_ge (((k-r+w)/32)) (1) with csplit3|csplit3
     ·linarith only[nb,so,ii,cz,stepD,ax,bad,isrc,pn,au,uk,uv,nmin,tmin,tp,csplit2,csplit3]
     ·linarith only[nb,so,ii,cz,stepD,bad,we,isrc,pn,uv,nmin,tmin,tp,csplit1,csplit2,csplit3]
  ·rcases lt_or_ge ((a/2)) (0) with csplit1|csplit1
   ·linarith only[an,ax,csplit1]
   ·linarith only[un,nb,so,ii,rn,en,cz,bad,we,isrc,pn,tu,nmin,tp,csplit0,csplit1]
 ·intro k r e w a H g c b v i p T u o f h lev div high nmin tmin tp mc shape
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
  have stepD:k-r+w=32*((k-r+w)/32):=by clear * - div;omega
  have ax:2*(a/2)≤a∧a≤2*(a/2)+1:=by clear * - an;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have gdiv:g=64*(g/64):=by clear * - hg;omega
  have cdiv:c=128*(c/128)∧c≤g:=by clear * - hg cg;omega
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
  have bad:0≤ -1-((39104878)*k+(58267781)*(r-u)+(-97372580)*e+(-59156008)*(w-u)+(100000128)*i+(-115962914)*v+(6913072)*(2*(a/2)+2*T-2*u)+(20939436)*c+(144325431)*e+(-45085142)*T+(2279217)*p+5254203*o+62518077*f):=by clear * - contra;omega
  rcases lt_or_ge (((k-r+w)/32)) (2) with csplit0|csplit0
  ·linarith only[nb,so,nv,an,en,cz,stepD,ax,bad,gh,src,we,pn,au,nmin,tmin,tp,csplit0]
  ·rcases lt_or_ge (((k-r+w)/32)) (8) with csplit14|csplit14
   ·rcases lt_or_ge (((k-r+w)/32)) (3) with csplit4|csplit4
    ·rcases lt_or_ge ((c/128)) (1) with csplit6|csplit6
     ·rcases lt_or_ge (w) (78) with csplit1|csplit1
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (i) (1) with csplit2|csplit2
        ·rcases lt_or_ge (k) (39) with csplit3|csplit3
         ·linarith only[nb,so,nv,an,stepD,gh,we,csplit0,csplit2,csplit3]
         ·rcases fixed with fixed|fixed
          ·rcases lt_or_ge (w) (77) with csplit5|csplit5
           ·linarith only[ii,an,en,cz,ax,hv,bad,gh,we,pn,au,fixed,nmin,tmin,csplit3,csplit5]
           ·linarith only[ut,ii,en,cz,stepD,ax,hv,bad,we,cm,pn,fixed,nmin,tmin,csplit3,csplit4,csplit5]
          ·rcases lt_or_ge ((T/4)) (1) with csplit7|csplit7
           ·linarith only[ii,en,cz,stepD,ax,hv,bad,gh,we,au,tu,fixed,nmin,tmin,csplit1,csplit3,csplit4,csplit7]
           ·rcases lt_or_ge (w) (77) with csplit5|csplit5
            ·linarith only[un,ii,an,en,cz,ax,hv,bad,gh,we,pn,tu,nmin,tp,csplit3,csplit7,csplit5]
            ·linarith only[un,ii,en,cz,stepD,ax,hv,bad,we,cm,pn,tu,nmin,tp,csplit3,csplit4,csplit7,csplit5]
        ·rcases lt_or_ge ((T/4)) (1) with csplit7|csplit7
         ·linarith only[an,cz,stepD,ax,hv,bad,gh,src,we,pn,au,tu,nmin,tmin,csplit0,csplit1,csplit2,csplit7]
         ·linarith only[un,an,cz,stepD,ax,hv,bad,gh,src,we,pn,tu,nmin,tp,csplit0,csplit1,csplit2,csplit7]
       ·rcases fixed with fixed|fixed
        ·linarith only[nb,so,ii,cz,stepD,ax,hv,bad,gh,src,we,pn,au,fixed,nmin,tmin,csplit4]
        ·linarith only[un,nb,so,ii,cz,stepD,ax,hv,bad,gh,src,we,pn,fixed,nmin,tp,csplit4]
      ·rcases lt_or_ge ((T/4)) (1) with csplit7|csplit7
       ·rcases lt_or_ge (u) (1) with csplit9|csplit9
        ·linarith only[nb,so,nv,hiv,cz,stepD,ax,bad,src,we,cm,pn,tu,nmin,tmin,csplit1,csplit4,csplit7,csplit9]
        ·rcases lt_or_ge (w) (79) with csplit10|csplit10
         ·rcases lt_or_ge (((r-e)/2)) (27) with csplit12|csplit12
          ·rcases mc with mc|mc
           ·linarith only[ut,mc,csplit9]
           ·linarith only[nv,cz,stepR,stepD,ax,bad,gh,we,pn,au,nmin,tmin,tp,mc,csplit0,csplit9,csplit10,csplit12]
          ·linarith only[ii,en,cz,stepR,stepD,ax,bad,src,we,cm,pn,uv,nmin,tmin,tp,csplit0,csplit10,csplit12]
         ·rcases lt_or_ge ((a/2)) (2) with csplit13|csplit13
          ·linarith only[nb,so,nv,hiv,stepD,ax,we,cm,cdiv,csplit4,csplit6,csplit10,csplit13]
          ·rcases shape with shape|shape|shape|shape|shape
           ·linarith only[nb,so,nv,cz,stepD,ax,bad,src,we,cm,pn,ul,nmin,tmin,tp,shape,csplit4,csplit10]
           ·linarith only[ax,shape,csplit13]
           ·linarith only[nb,so,nv,cz,stepD,ax,bad,gh,src,we,pn,ul,nmin,tmin,tp,shape,csplit4,csplit13]
           ·linarith only[uv,shape,csplit9]
           ·linarith only[nb,so,nv,cz,stepD,ax,bad,src,we,cm,pn,ul,tmin,tp,shape,csplit4,csplit10,csplit13]
       ·linarith only[un,nb,so,nv,hiv,cz,stepD,ax,bad,src,we,cm,pn,tu,nmin,tp,csplit1,csplit4,csplit7]
     ·linarith only[nb,so,ii,nv,an,en,stepD,ax,bad,w2,cdiv,pn,au,nmin,tmin,tp,csplit6,csplit14]
    ·rcases lt_or_ge ((c/128)) (1) with csplit6|csplit6
     ·rcases fixed with fixed|fixed
      ·rcases lit0 with lit0|lit0|lit0
       ·linarith only[fixed,lit0]
       ·rcases hv with hv|hv
        ·rcases lt_or_ge (w) (86) with csplit20|csplit20
         ·linarith only[ii,an,en,cz,stepD,ax,hv,bad,gh,we,au,fixed,lit0,nmin,tmin,csplit4,csplit20]
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·rcases lit10 with lit10|lit10|lit10|lit10
           ·linarith only[fixed,lit10]
           ·rcases lt_or_ge (p) (159) with csplit19|csplit19
            ·linarith only[nv,hiv,eu,stepD,we,cm,cdiv,lit0,lit10,lit2,csplit4,csplit6,csplit19]
            ·rcases shape with shape|shape|shape|shape|shape
             ·linarith only[we,cm,cdiv,lit10,lit2,shape,csplit6,csplit20]
             ·linarith only[eu,we,cm,cdiv,lit2,shape,csplit6,csplit20]
             ·linarith only[ut,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit2,nmin,tmin,shape,csplit4,csplit6,csplit19,csplit20]
             ·linarith only[hv,shape]
             ·rcases lt_or_ge (i) (1) with csplit2|csplit2
              ·linarith only[we,w5,cm,cdiv,lit10,lit2,csplit6,csplit20,csplit2]
              ·linarith only[ut,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit2,tmin,shape,csplit4,csplit6,csplit19,csplit20,csplit2]
           ·rcases shape with shape|shape|shape|shape|shape
            ·linarith only[ut,ii,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,nmin,tmin,shape,csplit4,csplit6,csplit20]
            ·linarith only[eu,we,cm,cdiv,lit2,shape,csplit6,csplit20]
            ·linarith only[ut,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,nmin,tmin,shape,csplit4,csplit6,csplit20]
            ·linarith only[hv,shape]
            ·rcases lt_or_ge (i) (1) with csplit2|csplit2
             ·rcases lt_or_ge (e) (1) with csplit32|csplit32
              ·linarith only[ut,ii,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,tmin,shape,csplit4,csplit6,csplit20,csplit32]
              ·linarith only[ut,stepD,ax,hv,bad,we,w5,cm,cdiv,fixed,lit10,tmin,shape,csplit4,csplit6,csplit20,csplit2,csplit32]
             ·linarith only[ut,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,tmin,shape,csplit4,csplit6,csplit20,csplit2]
           ·rcases shape with shape|shape|shape|shape|shape
            ·linarith only[ut,ii,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,nmin,tmin,shape,csplit4,csplit6,csplit20]
            ·linarith only[eu,we,cm,cdiv,lit2,shape,csplit6,csplit20]
            ·linarith only[ut,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,nmin,tmin,shape,csplit4,csplit6,csplit20]
            ·linarith only[hv,shape]
            ·rcases lt_or_ge (e) (1) with csplit32|csplit32
             ·linarith only[ut,ii,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,tmin,shape,csplit4,csplit6,csplit32,csplit20]
             ·rcases lt_or_ge (i) (1) with csplit2|csplit2
              ·linarith only[ut,stepD,ax,hv,bad,we,w5,cm,cdiv,fixed,lit0,tmin,shape,csplit4,csplit6,csplit32,csplit2,csplit20]
              ·linarith only[ut,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,tmin,shape,csplit4,csplit6,csplit2,csplit20]
          ·rcases lt_or_ge (e) (1) with csplit32|csplit32
           ·linarith only[ii,hv,lit2,csplit32]
           ·rcases lt_or_ge (i) (1) with csplit2|csplit2
            ·rcases shape with shape|shape|shape|shape|shape
             ·linarith only[ii,hv,lit2,shape]
             ·linarith only[we,w5,cm,cdiv,shape,csplit6,csplit2,csplit32,csplit20]
             ·linarith only[eu,hv,lit2,shape]
             ·linarith only[hv,shape]
             ·linarith only[ut,stepD,ax,hv,bad,we,w5,cm,cdiv,fixed,lit0,tmin,shape,csplit4,csplit6,csplit32,csplit2,csplit20]
            ·linarith only[eu,hv,lit2,csplit2]
          ·linarith only[ut,nv,en,stepD,ax,bad,src,we,w2,w5,cm,cdiv,fixed,lit2,nmin,tmin,csplit4,csplit6]
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases lt_or_ge (p) (159) with csplit19|csplit19
          ·linarith only[nv,hiv,eu,stepD,hv,we,cm,cdiv,lit0,lit2,csplit4,csplit6,csplit19]
          ·rcases shape with shape|shape|shape|shape|shape
           ·rcases lt_or_ge (w) (86) with csplit20|csplit20
            ·linarith only[ut,ii,cz,stepD,ax,hv,bad,gh,src,we,fixed,lit0,nmin,tmin,shape,csplit4,csplit20]
            ·linarith only[hv,we,cm,cdiv,lit2,shape,csplit6,csplit20]
           ·linarith only[hv,shape]
           ·linarith only[ut,hiv,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit2,nmin,tmin,shape,csplit4,csplit6,csplit19]
           ·linarith only[ut,ii,stepD,ax,hv,bad,src,we,w2,cm,cdiv,fixed,lit0,nmin,tmin,shape,csplit4,csplit6]
           ·rcases lt_or_ge (v) (1) with csplit8|csplit8
            ·rcases lt_or_ge (i) (1) with csplit2|csplit2
             ·rcases lt_or_ge (e) (1) with csplit32|csplit32
              ·rcases lt_or_ge (w) (86) with csplit20|csplit20
               ·linarith only[ut,ii,en,cz,stepD,ax,hv,bad,gh,we,fixed,lit0,tmin,shape,csplit4,csplit8,csplit20]
               ·linarith only[hv,we,cm,cdiv,lit2,csplit6,csplit32,csplit20]
              ·linarith only[ut,stepD,ax,hv,bad,we,w5,cm,cdiv,fixed,lit0,tmin,shape,csplit4,csplit6,csplit8,csplit2,csplit32]
             ·linarith only[ut,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit2,tmin,shape,csplit4,csplit6,csplit19,csplit8,csplit2]
            ·linarith only[ut,ii,stepD,ax,hv,bad,src,we,w2,cm,cdiv,fixed,lit0,tmin,shape,csplit4,csplit6,csplit8]
         ·rcases shape with shape|shape|shape|shape|shape
          ·linarith only[ii,src,lit2,shape]
          ·linarith only[hv,shape]
          ·linarith only[hiv,eu,lit2,shape]
          ·linarith only[ut,ii,stepD,ax,hv,bad,src,we,w2,cm,cdiv,fixed,lit0,nmin,tmin,shape,csplit4,csplit6]
          ·rcases lt_or_ge (i) (1) with csplit2|csplit2
           ·rcases lt_or_ge (e) (1) with csplit32|csplit32
            ·linarith only[ii,src,lit2,csplit32]
            ·rcases lt_or_ge (v) (1) with csplit8|csplit8
             ·linarith only[ut,stepD,ax,hv,bad,we,w5,cm,cdiv,fixed,lit0,tmin,shape,csplit4,csplit6,csplit2,csplit32,csplit8]
             ·linarith only[ut,stepD,ax,hv,bad,src,we,w2,cm,cdiv,fixed,lit0,tmin,shape,csplit4,csplit6,csplit32,csplit8]
           ·linarith only[hiv,eu,lit2,csplit2]
         ·linarith only[ut,nv,en,stepD,ax,hv,bad,src,w2,w5,cm,cdiv,fixed,lit2,nmin,tmin,csplit4,csplit6]
       ·rcases edge with edge|edge|edge|edge|edge
        ·linarith only[fixed,edge]
        ·rcases lt_or_ge (w) (86) with csplit20|csplit20
         ·linarith only[un,an,cz,stepD,ax,bad,gh,src,we,au,lit0,edge,nmin,tmin,tp,csplit4,csplit20]
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·rcases lit10 with lit10|lit10|lit10|lit10
           ·linarith only[fixed,lit10]
           ·rcases lt_or_ge (p) (159) with csplit19|csplit19
            ·linarith only[hiv,eu,stepD,we,cm,cdiv,lit0,lit10,lit2,edge,csplit4,csplit6,csplit19]
            ·linarith only[ut,hiv,eu,stepD,ax,bad,we,cm,cdiv,fixed,lit2,edge,nmin,tmin,csplit4,csplit6,csplit19,csplit20]
           ·linarith only[ut,hiv,eu,stepD,ax,bad,we,cm,cdiv,fixed,lit10,lit2,edge,nmin,tmin,csplit4,csplit6,csplit20]
           ·linarith only[ut,hiv,eu,stepD,ax,bad,we,cm,cdiv,fixed,lit10,lit2,edge,nmin,tmin,csplit4,csplit6,csplit20]
          ·linarith only[hiv,eu,lit2,edge]
          ·linarith only[nv,stepD,ax,bad,src,we,w2,w5,cm,cdiv,au,lit2,edge,nmin,tmin,tp,csplit4,csplit6]
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases shape with shape|shape|shape|shape|shape
          ·linarith only[edge,shape]
          ·rcases lt_or_ge (w) (86) with csplit20|csplit20
           ·linarith only[un,ii,cz,stepD,ax,bad,gh,we,au,lit0,edge,nmin,tmin,tp,shape,csplit4,csplit20]
           ·linarith only[eu,we,cm,cdiv,lit2,shape,csplit6,csplit20]
          ·rcases lit10 with lit10|lit10|lit10|lit10
           ·linarith only[fixed,lit10]
           ·rcases lt_or_ge (p) (159) with csplit19|csplit19
            ·linarith only[hiv,eu,stepD,we,cm,cdiv,lit0,lit10,lit2,shape,csplit4,csplit6,csplit19]
            ·rcases lt_or_ge (w) (86) with csplit20|csplit20
             ·linarith only[un,an,cz,stepD,ax,bad,gh,src,we,au,lit0,nmin,tmin,tp,shape,csplit4,csplit20]
             ·linarith only[ut,hiv,eu,stepD,ax,bad,we,cm,cdiv,fixed,lit2,nmin,tmin,shape,csplit4,csplit6,csplit19,csplit20]
           ·rcases lt_or_ge (w) (86) with csplit20|csplit20
            ·linarith only[un,an,cz,stepD,ax,bad,gh,src,we,au,fixed,lit0,nmin,tmin,shape,csplit4,csplit20]
            ·linarith only[ut,hiv,eu,stepD,ax,bad,we,cm,cdiv,fixed,lit10,lit2,nmin,tmin,shape,csplit4,csplit6,csplit20]
           ·rcases hv with hv|hv
            ·rcases lt_or_ge (w) (86) with csplit20|csplit20
             ·linarith only[ii,an,cz,stepD,ax,hv,bad,gh,we,au,fixed,lit10,edge,nmin,tmin,csplit4,csplit20]
             ·linarith only[ut,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,nmin,tmin,shape,csplit4,csplit6,csplit20]
            ·linarith only[ut,hiv,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,nmin,tmin,shape,csplit4,csplit6]
          ·rcases hv with hv|hv
           ·linarith only[hv,shape]
           ·linarith only[ut,hiv,stepD,ax,hv,bad,src,we,w2,cm,cdiv,fixed,lit0,nmin,tmin,shape,csplit4,csplit6]
          ·rcases lit10 with lit10|lit10|lit10|lit10
           ·linarith only[fixed,lit10]
           ·rcases lt_or_ge (i) (1) with csplit2|csplit2
            ·rcases lt_or_ge (v) (1) with csplit8|csplit8
             ·rcases lt_or_ge (k) (54) with csplit21|csplit21
              ·linarith only[nv,stepD,w2,w5,cm,cdiv,edge,csplit4,csplit6,csplit2,csplit21]
              ·linarith only[ut,ii,ax,bad,we,w5,cm,cdiv,fixed,lit0,lit10,edge,tmin,shape,csplit6,csplit8,csplit21]
             ·linarith only[stepD,ax,bad,src,we,w2,cm,cdiv,au,lit0,lit10,tmin,tp,shape,csplit4,csplit6,csplit2,csplit8]
            ·rcases lt_or_ge (w) (86) with csplit20|csplit20
             ·linarith only[un,an,cz,stepD,ax,bad,gh,src,we,au,fixed,lit0,tmin,shape,csplit4,csplit2,csplit20]
             ·linarith only[ut,hiv,eu,stepD,ax,bad,we,cm,cdiv,fixed,lit0,lit2,tmin,shape,csplit4,csplit6,csplit2,csplit20]
           ·rcases lt_or_ge (v) (1) with csplit8|csplit8
            ·rcases lt_or_ge (w) (86) with csplit20|csplit20
             ·linarith only[un,ii,cz,stepD,ax,bad,gh,we,au,fixed,lit10,edge,tmin,shape,csplit4,csplit8,csplit20]
             ·rcases lt_or_ge (i) (1) with csplit2|csplit2
              ·linarith only[ut,stepD,ax,bad,we,w5,cm,cdiv,fixed,lit10,edge,tmin,shape,csplit4,csplit6,csplit8,csplit20,csplit2]
              ·linarith only[ut,eu,stepD,ax,bad,we,cm,cdiv,fixed,lit10,lit2,tmin,shape,csplit4,csplit6,csplit8,csplit20,csplit2]
            ·rcases hv with hv|hv
             ·linarith only[hv,csplit8]
             ·linarith only[ut,hiv,stepD,ax,hv,bad,src,we,w2,cm,cdiv,fixed,lit0,tmin,shape,csplit4,csplit6,csplit8]
           ·rcases hv with hv|hv
            ·rcases lt_or_ge (w) (86) with csplit20|csplit20
             ·linarith only[ii,an,cz,stepD,ax,hv,bad,gh,we,au,fixed,lit10,edge,nmin,tmin,csplit4,csplit20]
             ·rcases lt_or_ge (w) (87) with csplit22|csplit22
              ·rcases lt_or_ge (i) (1) with csplit2|csplit2
               ·rcases lt_or_ge (k) (54) with csplit21|csplit21
                ·linarith only[stepD,w5,cm,cdiv,edge,csplit4,csplit6,csplit20,csplit2,csplit21]
                ·linarith only[ut,ii,ax,hv,bad,we,w2,w5,cm,fixed,lit10,edge,tmin,shape,csplit22,csplit21]
               ·linarith only[ut,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,tmin,shape,csplit4,csplit6,csplit20,csplit2]
              ·linarith only[ut,ii,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,tmin,shape,csplit4,csplit6,csplit22]
            ·rcases lt_or_ge (i) (1) with csplit2|csplit2
             ·rcases lt_or_ge (v) (1) with csplit8|csplit8
              ·rcases lt_or_ge (k) (54) with csplit21|csplit21
               ·linarith only[stepD,hv,we,w5,cm,cdiv,edge,csplit4,csplit6,csplit2,csplit21]
               ·linarith only[ut,ii,ax,hv,bad,we,w5,cm,cdiv,fixed,lit10,edge,tmin,shape,csplit6,csplit8,csplit21]
              ·linarith only[ut,stepD,ax,hv,bad,src,we,w2,cm,cdiv,fixed,lit10,tmin,shape,csplit4,csplit6,csplit2,csplit8]
             ·linarith only[ut,hiv,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,tmin,shape,csplit4,csplit6,csplit2]
         ·rcases shape with shape|shape|shape|shape|shape
          ·linarith only[edge,shape]
          ·rcases lt_or_ge (i) (1) with csplit2|csplit2
           ·rcases lt_or_ge (w) (86) with csplit20|csplit20
            ·linarith only[un,ii,cz,stepD,ax,bad,gh,we,au,lit0,edge,nmin,tmin,tp,shape,csplit4,csplit20]
            ·linarith only[we,w5,cm,cdiv,edge,shape,csplit6,csplit2,csplit20]
           ·linarith only[hiv,eu,lit2,csplit2]
          ·linarith only[hiv,eu,lit2,shape]
          ·rcases hv with hv|hv
           ·linarith only[hv,shape]
           ·linarith only[ut,hiv,stepD,ax,hv,bad,src,we,w2,cm,cdiv,fixed,lit0,nmin,tmin,shape,csplit4,csplit6]
          ·rcases lit10 with lit10|lit10|lit10|lit10
           ·linarith only[fixed,lit10]
           ·rcases lt_or_ge (i) (1) with csplit2|csplit2
            ·rcases lt_or_ge (v) (1) with csplit8|csplit8
             ·rcases lt_or_ge (k) (54) with csplit21|csplit21
              ·linarith only[nv,stepD,w2,w5,cm,cdiv,edge,csplit4,csplit6,csplit2,csplit21]
              ·linarith only[ut,ii,ax,bad,we,w5,cm,cdiv,fixed,lit0,lit10,edge,tmin,shape,csplit6,csplit8,csplit21]
             ·linarith only[stepD,ax,bad,src,we,w2,cm,cdiv,au,lit0,lit10,tmin,tp,shape,csplit4,csplit6,csplit2,csplit8]
            ·linarith only[hiv,eu,lit2,csplit2]
           ·rcases lt_or_ge (i) (1) with csplit2|csplit2
            ·rcases hv with hv|hv
             ·linarith only[ut,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,fixed,lit10,edge,tmin,shape,csplit4,csplit6,csplit2]
             ·rcases lt_or_ge (v) (1) with csplit8|csplit8
              ·linarith only[ut,stepD,ax,hv,bad,we,w5,cm,cdiv,fixed,lit10,edge,tmin,shape,csplit4,csplit6,csplit2,csplit8]
              ·linarith only[ut,stepD,ax,hv,bad,src,we,w2,cm,cdiv,fixed,lit0,tmin,shape,csplit4,csplit6,csplit2,csplit8]
            ·linarith only[hiv,eu,lit2,csplit2]
           ·rcases lt_or_ge (i) (1) with csplit2|csplit2
            ·rcases hv with hv|hv
             ·rcases lt_or_ge (w) (86) with csplit20|csplit20
              ·linarith only[ii,an,cz,stepD,ax,hv,bad,gh,we,au,lit10,edge,nmin,tmin,tp,csplit4,csplit20]
              ·rcases lt_or_ge (w) (93) with csplit23|csplit23
               ·rcases lt_or_ge (k) (54) with csplit21|csplit21
                ·linarith only[stepD,w5,cm,cdiv,edge,csplit4,csplit6,csplit2,csplit20,csplit21]
                ·rcases lt_or_ge (p) (75) with csplit24|csplit24
                 ·linarith only[eu,stepD,hv,we,w5,cm,cdiv,lit10,csplit4,csplit6,csplit2,csplit23,csplit24]
                 ·rcases lt_or_ge (w) (92) with csplit25|csplit25
                  ·rcases lt_or_ge (k) (55) with csplit26|csplit26
                   ·rcases lt_or_ge (p) (140) with csplit27|csplit27
                    ·linarith only[stepD,hv,we,w5,cm,cdiv,lit10,edge,csplit4,csplit6,csplit2,csplit26,csplit27]
                    ·rcases lt_or_ge (((k-r+w)/32)) (4) with csplit28|csplit28
                     ·rcases lt_or_ge (w) (88) with csplit29|csplit29
                      ·linarith only[ut,ii,stepD,ax,hv,bad,we,w5,cm,fixed,lit10,edge,tmin,shape,csplit21,csplit28,csplit29]
                      ·rcases lt_or_ge ((a/2)) (3) with csplit30|csplit30
                       ·linarith only[stepD,ax,we,cm,cdiv,csplit6,csplit21,csplit28,csplit29,csplit30]
                       ·rcases lt_or_ge (((r-e)/2)) (23) with csplit31|csplit31
                        ·linarith only[eu,stepR,ax,we,w5,csplit2,csplit29,csplit30,csplit31]
                        ·linarith only[ut,ii,stepR,stepD,ax,hv,bad,we,w5,cm,fixed,edge,tmin,shape,csplit21,csplit27,csplit28,csplit31]
                     ·linarith only[nv,stepD,w2,csplit2,csplit25,csplit26,csplit28]
                   ·linarith only[ut,ii,ax,hv,bad,we,w5,cm,cdiv,fixed,lit10,edge,tmin,shape,csplit6,csplit25,csplit26]
                  ·linarith only[ut,stepD,ax,hv,bad,we,w5,cm,cdiv,fixed,edge,tmin,shape,csplit4,csplit6,csplit2,csplit24,csplit25]
               ·linarith only[ut,stepD,ax,hv,bad,we,w5,cm,cdiv,fixed,lit10,edge,tmin,shape,csplit4,csplit6,csplit2,csplit23]
             ·rcases lt_or_ge (v) (1) with csplit8|csplit8
              ·rcases lt_or_ge (k) (54) with csplit21|csplit21
               ·linarith only[stepD,hv,we,w5,cm,cdiv,edge,csplit4,csplit6,csplit2,csplit21]
               ·linarith only[ut,ii,ax,hv,bad,we,w5,cm,cdiv,fixed,lit10,edge,tmin,shape,csplit6,csplit8,csplit21]
              ·linarith only[stepD,ax,hv,bad,src,we,w2,cm,cdiv,au,lit10,tmin,tp,shape,csplit4,csplit6,csplit2,csplit8]
            ·linarith only[hiv,eu,lit2,csplit2]
         ·linarith only[nv,stepD,ax,bad,src,we,w2,w5,cm,cdiv,au,lit2,edge,nmin,tmin,tp,csplit4,csplit6]
        ·rcases hv with hv|hv
         ·rcases lt_or_ge (w) (86) with csplit20|csplit20
          ·linarith only[ii,an,en,cz,stepD,ax,hv,bad,gh,we,au,fixed,lit0,nmin,tmin,csplit4,csplit20]
          ·rcases shape with shape|shape|shape|shape|shape
           ·rcases lit2 with lit2|lit2|lit2|lit2
            ·linarith only[fixed,lit2]
            ·linarith only[ut,ii,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit0,lit2,nmin,tmin,shape,csplit4,csplit6,csplit20]
            ·linarith only[ii,hv,lit2,shape]
            ·linarith only[ut,ii,en,stepD,ax,hv,bad,we,w2,cm,cdiv,fixed,lit2,edge,nmin,tmin,csplit4,csplit6]
           ·linarith only[we,cm,cdiv,edge,shape,csplit6,csplit20]
           ·linarith only[ut,stepD,ax,hv,bad,src,we,cm,cdiv,au,fixed,lit0,edge,nmin,tmin,shape,csplit4,csplit6]
           ·linarith only[hv,shape]
           ·rcases lt_or_ge (e) (1) with csplit32|csplit32
            ·rcases lit2 with lit2|lit2|lit2|lit2
             ·linarith only[fixed,lit2]
             ·linarith only[ut,ii,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit0,lit2,tmin,shape,csplit4,csplit6,csplit32,csplit20]
             ·linarith only[ii,hv,lit2,csplit32]
             ·linarith only[ut,ii,en,stepD,ax,hv,bad,we,w2,cm,cdiv,fixed,lit2,edge,nmin,tmin,csplit4,csplit6]
            ·rcases lt_or_ge (k) (54) with csplit21|csplit21
             ·linarith only[an,stepD,we,cm,cdiv,edge,csplit4,csplit6,csplit21]
             ·rcases lit10 with lit10|lit10|lit10|lit10
              ·linarith only[fixed,lit10]
              ·linarith only[ut,ii,en,ax,hv,bad,we,cm,cdiv,fixed,lit0,lit10,edge,tmin,shape,csplit6,csplit21]
              ·linarith only[ut,ii,stepD,ax,hv,bad,we,w2,cm,cdiv,fixed,lit10,edge,tmin,shape,csplit4,csplit6,csplit32]
              ·rcases lt_or_ge (w) (93) with csplit23|csplit23
               ·rcases lt_or_ge (p) (75) with csplit24|csplit24
                ·linarith only[ut,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,edge,tmin,shape,csplit4,csplit6,csplit23,csplit24]
                ·rcases lt_or_ge (w) (92) with csplit25|csplit25
                 ·rcases lt_or_ge (k) (55) with csplit26|csplit26
                  ·rcases lt_or_ge (p) (140) with csplit27|csplit27
                   ·linarith only[ut,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,edge,tmin,shape,csplit4,csplit6,csplit26,csplit27]
                   ·rcases lt_or_ge (((k-r+w)/32)) (4) with csplit28|csplit28
                    ·rcases lt_or_ge (w) (88) with csplit29|csplit29
                     ·linarith only[ut,ii,stepD,ax,hv,bad,we,cm,fixed,lit10,edge,tmin,shape,csplit21,csplit28,csplit32,csplit29]
                     ·rcases lt_or_ge ((a/2)) (3) with csplit30|csplit30
                      ·linarith only[stepD,ax,we,cm,cdiv,csplit6,csplit21,csplit28,csplit29,csplit30]
                      ·rcases lt_or_ge (((r-e)/2)) (23) with csplit31|csplit31
                       ·linarith only[eu,stepR,ax,we,edge,csplit29,csplit30,csplit31]
                       ·linarith only[ut,ii,stepR,stepD,ax,hv,bad,we,cm,fixed,edge,tmin,shape,csplit21,csplit27,csplit28,csplit32,csplit31]
                    ·linarith only[an,stepD,we,edge,csplit25,csplit26,csplit28]
                  ·linarith only[ut,ii,en,ax,hv,bad,we,cm,cdiv,fixed,lit10,edge,tmin,shape,csplit6,csplit25,csplit26]
                 ·linarith only[ut,ii,stepD,ax,hv,bad,we,cm,cdiv,fixed,edge,tmin,shape,csplit4,csplit6,csplit24,csplit25,csplit32]
               ·rcases lit2 with lit2|lit2|lit2|lit2
                ·linarith only[fixed,lit2]
                ·linarith only[ut,ii,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,tmin,shape,csplit4,csplit6,csplit23]
                ·linarith only[ut,ii,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,edge,tmin,shape,csplit4,csplit6,csplit23]
                ·linarith only[ut,ii,en,stepD,ax,bad,src,we,cm,cdiv,fixed,lit2,edge,tmin,shape,csplit4,csplit6,csplit23]
         ·rcases fixed67 with fixed67|fixed67
          ·rcases shape with shape|shape|shape|shape|shape
           ·rcases lit2 with lit2|lit2|lit2|lit2
            ·linarith only[fixed67,lit2]
            ·linarith only[ut,ii,stepD,ax,hv,bad,src,we,cm,cdiv,fixed,lit0,lit2,nmin,tmin,shape,csplit4,csplit6]
            ·linarith only[ii,src,lit2,shape]
            ·linarith only[ii,en,stepD,ax,hv,bad,src,we,cm,cdiv,au,lit2,edge,nmin,tmin,tp,csplit4,csplit6]
           ·linarith only[hv,shape]
           ·linarith only[hiv,stepD,ax,hv,bad,src,we,cm,cdiv,au,lit0,edge,nmin,tmin,tp,shape,csplit4,csplit6]
           ·linarith only[hiv,stepD,ax,hv,bad,src,we,w2,cm,cdiv,au,lit0,nmin,tmin,tp,shape,csplit4,csplit6]
           ·rcases lt_or_ge (e) (1) with csplit32|csplit32
            ·rcases lit2 with lit2|lit2|lit2|lit2
             ·linarith only[fixed67,lit2]
             ·linarith only[ut,ii,stepD,ax,hv,bad,src,we,cm,cdiv,fixed,lit0,lit2,tmin,shape,csplit4,csplit32,csplit6]
             ·linarith only[ii,src,lit2,csplit32]
             ·linarith only[ii,en,stepD,ax,hv,bad,src,we,cm,cdiv,au,lit2,edge,tmin,tp,shape,csplit4,csplit6]
            ·rcases lt_or_ge (v) (1) with csplit8|csplit8
             ·rcases lt_or_ge (k) (54) with csplit21|csplit21
              ·linarith only[stepD,hv,we,cm,cdiv,edge,csplit4,csplit6,csplit21]
              ·linarith only[ut,ii,ax,hv,bad,we,cm,cdiv,fixed,lit0,edge,tmin,shape,csplit32,csplit6,csplit8,csplit21]
             ·linarith only[hiv,stepD,ax,hv,bad,src,we,w2,cm,cdiv,au,lit0,tmin,tp,shape,csplit4,csplit6,csplit8]
          ·linarith only[un,ii,stepD,ax,hv,bad,src,we,w2,cm,cdiv,fixed67,edge,nmin,tmin,tp,csplit4,csplit6]
        ·rcases lt_or_ge (w) (86) with csplit20|csplit20
         ·linarith only[un,ii,an,cz,stepD,ax,bad,gh,src,we,au,lit0,nmin,tmin,tp,csplit4,csplit20]
         ·rcases lit10 with lit10|lit10|lit10|lit10
          ·linarith only[fixed,lit10]
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases shape with shape|shape|shape|shape|shape
            ·linarith only[we,cm,cdiv,lit10,lit2,shape,csplit6,csplit20]
            ·linarith only[eu,we,cm,cdiv,lit2,shape,csplit6,csplit20]
            ·rcases lt_or_ge (p) (159) with csplit19|csplit19
             ·linarith only[hiv,eu,stepD,we,cm,cdiv,lit0,lit10,lit2,shape,csplit4,csplit6,csplit19]
             ·linarith only[ut,hiv,eu,stepD,ax,bad,we,cm,cdiv,fixed,lit2,nmin,tmin,shape,csplit4,csplit6,csplit19,csplit20]
            ·linarith only[hiv,stepD,ax,bad,src,we,w2,cm,cdiv,au,lit0,lit10,nmin,tmin,tp,shape,csplit4,csplit6]
            ·rcases lt_or_ge (i) (1) with csplit2|csplit2
             ·rcases lt_or_ge (v) (1) with csplit8|csplit8
              ·rcases lt_or_ge (k) (54) with csplit21|csplit21
               ·linarith only[nv,stepD,we,w2,w5,cm,cdiv,lit2,csplit4,csplit6,csplit2,csplit21]
               ·linarith only[ut,ii,ax,bad,we,w5,cm,cdiv,fixed,lit0,lit10,lit2,tmin,shape,csplit6,csplit8,csplit21]
              ·linarith only[stepD,ax,bad,src,we,w2,cm,cdiv,au,lit0,lit10,tmin,tp,shape,csplit4,csplit6,csplit2,csplit8]
             ·linarith only[ut,hiv,eu,stepD,ax,bad,we,cm,cdiv,fixed,lit0,lit2,tmin,shape,csplit4,csplit6,csplit2,csplit20]
           ·rcases lt_or_ge (i) (1) with csplit2|csplit2
            ·rcases shape with shape|shape|shape|shape|shape
             ·linarith only[ii,src,lit2,shape]
             ·linarith only[nv,we,w2,cm,cdiv,shape,csplit6,csplit2,csplit20]
             ·linarith only[hiv,eu,lit2,shape]
             ·linarith only[hiv,stepD,ax,bad,src,we,w2,cm,cdiv,au,lit0,lit10,nmin,tmin,tp,shape,csplit4,csplit6]
             ·rcases lt_or_ge (v) (1) with csplit8|csplit8
              ·rcases lt_or_ge (k) (54) with csplit21|csplit21
               ·linarith only[nv,stepD,w2,w5,cm,cdiv,lit2,csplit4,csplit6,csplit2,csplit21]
               ·linarith only[ut,ii,ax,bad,we,w5,cm,cdiv,fixed,lit0,lit10,lit2,tmin,shape,csplit6,csplit8,csplit21]
              ·linarith only[stepD,ax,bad,src,we,w2,cm,cdiv,au,lit0,lit10,tmin,tp,shape,csplit4,csplit6,csplit2,csplit8]
            ·linarith only[hiv,eu,lit2,csplit2]
           ·linarith only[nv,en,stepD,ax,bad,src,we,w2,w5,cm,cdiv,au,lit2,nmin,tmin,tp,csplit4,csplit6]
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases hv with hv|hv
            ·rcases shape with shape|shape|shape|shape|shape
             ·linarith only[ut,ii,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit0,lit2,nmin,tmin,shape,csplit4,csplit6,csplit20]
             ·linarith only[eu,we,cm,cdiv,lit2,shape,csplit6,csplit20]
             ·linarith only[ut,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,nmin,tmin,shape,csplit4,csplit6,csplit20]
             ·linarith only[hv,shape]
             ·rcases lt_or_ge (i) (1) with csplit2|csplit2
              ·rcases lt_or_ge (e) (1) with csplit32|csplit32
               ·linarith only[ut,ii,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit0,lit2,tmin,shape,csplit4,csplit6,csplit20,csplit32]
               ·linarith only[ut,stepD,ax,hv,bad,we,w5,cm,cdiv,fixed,lit10,tmin,shape,csplit4,csplit6,csplit20,csplit2,csplit32]
              ·linarith only[ut,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,tmin,shape,csplit4,csplit6,csplit20,csplit2]
            ·rcases shape with shape|shape|shape|shape|shape
             ·linarith only[ut,ii,stepD,ax,hv,bad,src,we,cm,cdiv,fixed,lit0,lit2,nmin,tmin,shape,csplit4,csplit6]
             ·linarith only[hv,shape]
             ·linarith only[ut,hiv,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,nmin,tmin,shape,csplit4,csplit6]
             ·linarith only[ut,hiv,stepD,ax,hv,bad,src,we,w2,cm,cdiv,fixed,lit0,nmin,tmin,shape,csplit4,csplit6]
             ·rcases lt_or_ge (e) (1) with csplit32|csplit32
              ·linarith only[ut,ii,stepD,ax,hv,bad,src,we,cm,cdiv,fixed,lit0,lit2,tmin,shape,csplit4,csplit6,csplit32]
              ·rcases lt_or_ge (v) (1) with csplit8|csplit8
               ·rcases lt_or_ge (i) (1) with csplit2|csplit2
                ·linarith only[ut,stepD,ax,hv,bad,we,w5,cm,cdiv,fixed,lit10,tmin,shape,csplit4,csplit6,csplit32,csplit8,csplit2]
                ·linarith only[ut,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,tmin,shape,csplit4,csplit6,csplit8,csplit2]
               ·linarith only[ut,hiv,stepD,ax,hv,bad,src,we,w2,cm,cdiv,fixed,lit0,tmin,shape,csplit4,csplit6,csplit8]
           ·rcases hv with hv|hv
            ·rcases lt_or_ge (e) (1) with csplit32|csplit32
             ·linarith only[ii,hv,lit2,csplit32]
             ·rcases lt_or_ge (i) (1) with csplit2|csplit2
              ·rcases shape with shape|shape|shape|shape|shape
               ·linarith only[ii,hv,lit2,shape]
               ·linarith only[stepD,ax,bad,we,w2,w5,cm,cdiv,au,fixed,lit10,nmin,tmin,shape,csplit4,csplit6,csplit2,csplit32]
               ·linarith only[eu,hv,lit2,shape]
               ·linarith only[hv,shape]
               ·linarith only[ut,stepD,ax,hv,bad,we,w2,w5,cm,cdiv,fixed,lit10,tmin,shape,csplit4,csplit6,csplit32,csplit2]
              ·linarith only[eu,hv,lit2,csplit2]
            ·rcases shape with shape|shape|shape|shape|shape
             ·linarith only[ii,src,lit2,shape]
             ·linarith only[hv,shape]
             ·linarith only[hiv,eu,lit2,shape]
             ·linarith only[ut,hiv,stepD,ax,hv,bad,src,we,w2,cm,cdiv,fixed,lit0,nmin,tmin,shape,csplit4,csplit6]
             ·rcases lt_or_ge (e) (1) with csplit32|csplit32
              ·linarith only[ii,src,lit2,csplit32]
              ·rcases lt_or_ge (i) (1) with csplit2|csplit2
               ·rcases lt_or_ge (v) (1) with csplit8|csplit8
                ·linarith only[ut,stepD,ax,hv,bad,we,w5,cm,cdiv,fixed,lit10,tmin,shape,csplit4,csplit6,csplit32,csplit2,csplit8]
                ·linarith only[ut,stepD,ax,hv,bad,src,we,w2,cm,cdiv,fixed,lit0,tmin,shape,csplit4,csplit6,csplit2,csplit8]
               ·linarith only[hiv,eu,lit2,csplit2]
           ·linarith only[ut,nv,en,stepD,ax,bad,src,we,w2,w5,cm,cdiv,fixed,lit2,nmin,tmin,csplit4,csplit6]
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases hv with hv|hv
            ·rcases shape with shape|shape|shape|shape|shape
             ·linarith only[ut,ii,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,nmin,tmin,shape,csplit4,csplit6,csplit20]
             ·linarith only[eu,we,cm,cdiv,lit2,shape,csplit6,csplit20]
             ·linarith only[ut,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,nmin,tmin,shape,csplit4,csplit6,csplit20]
             ·linarith only[hv,shape]
             ·rcases lt_or_ge (w) (87) with csplit22|csplit22
              ·rcases lt_or_ge (i) (1) with csplit2|csplit2
               ·rcases lt_or_ge (e) (1) with csplit32|csplit32
                ·linarith only[ut,ii,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,tmin,shape,csplit4,csplit6,csplit20,csplit32]
                ·rcases lt_or_ge (k) (54) with csplit21|csplit21
                 ·linarith only[stepD,w5,cm,cdiv,csplit4,csplit6,csplit20,csplit2,csplit32,csplit21]
                 ·linarith only[ut,ii,ax,hv,bad,we,w2,w5,cm,fixed,lit10,tmin,shape,csplit22,csplit32,csplit21]
               ·linarith only[ut,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,tmin,shape,csplit4,csplit6,csplit20,csplit2]
              ·linarith only[ut,ii,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,tmin,shape,csplit4,csplit6,csplit22]
            ·rcases shape with shape|shape|shape|shape|shape
             ·linarith only[ut,ii,stepD,ax,hv,bad,src,we,cm,cdiv,fixed,lit10,lit2,nmin,tmin,shape,csplit4,csplit6]
             ·linarith only[hv,shape]
             ·linarith only[ut,hiv,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,nmin,tmin,shape,csplit4,csplit6]
             ·linarith only[ut,hiv,stepD,ax,hv,bad,src,we,w2,cm,cdiv,fixed,lit10,nmin,tmin,shape,csplit4,csplit6]
             ·rcases lt_or_ge (i) (1) with csplit2|csplit2
              ·rcases lt_or_ge (e) (1) with csplit32|csplit32
               ·linarith only[ut,ii,stepD,ax,hv,bad,src,we,cm,cdiv,fixed,lit10,lit2,tmin,shape,csplit4,csplit6,csplit32]
               ·rcases lt_or_ge (v) (1) with csplit8|csplit8
                ·rcases lt_or_ge (k) (54) with csplit21|csplit21
                 ·linarith only[stepD,hv,we,w5,cm,cdiv,csplit4,csplit6,csplit2,csplit32,csplit21]
                 ·linarith only[ut,ii,ax,hv,bad,we,w5,cm,cdiv,fixed,lit10,tmin,shape,csplit6,csplit32,csplit8,csplit21]
                ·linarith only[ut,stepD,ax,hv,bad,src,we,w2,cm,cdiv,fixed,lit10,tmin,shape,csplit4,csplit6,csplit2,csplit8]
              ·linarith only[ut,hiv,eu,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,lit2,tmin,shape,csplit4,csplit6,csplit2]
           ·rcases lt_or_ge (e) (1) with csplit32|csplit32
            ·linarith only[ii,src,lit2,csplit32]
            ·rcases lt_or_ge (i) (1) with csplit2|csplit2
             ·rcases hv with hv|hv
              ·rcases shape with shape|shape|shape|shape|shape
               ·linarith only[ii,hv,lit2,shape]
               ·linarith only[nv,we,w2,cm,cdiv,shape,csplit6,csplit2,csplit20]
               ·linarith only[eu,hv,lit2,shape]
               ·linarith only[hv,shape]
               ·rcases lt_or_ge (w) (93) with csplit23|csplit23
                ·rcases lt_or_ge (k) (54) with csplit21|csplit21
                 ·linarith only[stepD,w5,cm,cdiv,csplit4,csplit6,csplit2,csplit32,csplit20,csplit21]
                 ·rcases lt_or_ge (p) (75) with csplit24|csplit24
                  ·linarith only[eu,stepD,hv,we,w5,cm,cdiv,lit10,csplit4,csplit6,csplit2,csplit23,csplit24]
                  ·rcases lt_or_ge (w) (92) with csplit25|csplit25
                   ·rcases lt_or_ge (k) (55) with csplit26|csplit26
                    ·rcases lt_or_ge (p) (140) with csplit27|csplit27
                     ·linarith only[stepD,hv,we,w5,cm,cdiv,lit10,csplit4,csplit6,csplit2,csplit32,csplit26,csplit27]
                     ·rcases lt_or_ge (((k-r+w)/32)) (4) with csplit28|csplit28
                      ·rcases lt_or_ge (w) (88) with csplit29|csplit29
                       ·linarith only[ut,ii,stepD,ax,hv,bad,we,w5,cm,fixed,lit10,tmin,shape,csplit32,csplit21,csplit28,csplit29]
                       ·rcases lt_or_ge ((a/4)) (2) with csplit33|csplit33
                        ·linarith only[ut,ii,stepD,ax,hv,bad,we,cm,cdiv,fixed,lit10,edge,tmin,shape,csplit6,csplit32,csplit21,csplit28,csplit33]
                        ·linarith only[ut,ii,stepD,ax,hv,bad,we,w5,cm,fixed,edge,tmin,shape,csplit32,csplit21,csplit27,csplit28,csplit33]
                      ·linarith only[nv,stepD,w2,csplit2,csplit25,csplit26,csplit28]
                    ·linarith only[ut,ii,ax,hv,bad,we,w5,cm,cdiv,fixed,lit10,tmin,shape,csplit6,csplit32,csplit25,csplit26]
                   ·linarith only[ut,stepD,ax,hv,bad,we,w5,cm,cdiv,fixed,tmin,shape,csplit4,csplit6,csplit2,csplit32,csplit24,csplit25]
                ·linarith only[ut,stepD,ax,hv,bad,we,w5,cm,cdiv,fixed,lit10,tmin,shape,csplit4,csplit6,csplit2,csplit32,csplit23]
              ·rcases shape with shape|shape|shape|shape|shape
               ·linarith only[ii,src,lit2,shape]
               ·linarith only[hv,shape]
               ·linarith only[hiv,eu,lit2,shape]
               ·linarith only[hiv,stepD,ax,hv,bad,src,we,w2,cm,cdiv,au,lit10,nmin,tmin,tp,shape,csplit4,csplit6]
               ·rcases lt_or_ge (v) (1) with csplit8|csplit8
                ·rcases lt_or_ge (k) (54) with csplit21|csplit21
                 ·linarith only[stepD,hv,we,w5,cm,cdiv,csplit4,csplit6,csplit2,csplit32,csplit21]
                 ·linarith only[ut,ii,ax,hv,bad,we,w5,cm,cdiv,fixed,lit10,tmin,shape,csplit6,csplit32,csplit8,csplit21]
                ·linarith only[stepD,ax,hv,bad,src,we,w2,cm,cdiv,au,lit10,tmin,tp,shape,csplit4,csplit6,csplit2,csplit8]
             ·linarith only[hiv,eu,lit2,csplit2]
           ·linarith only[nv,en,stepD,ax,bad,src,we,w2,w5,cm,cdiv,au,lit2,nmin,tmin,tp,csplit4,csplit6]
      ·linarith only[un,nv,en,stepD,ax,bad,src,we,w2,w5,cm,cdiv,floor,fixed,nmin,tp,csplit4,csplit6]
     ·linarith only[nb,so,ii,nv,an,en,stepD,ax,bad,w2,cdiv,pn,au,nmin,tmin,tp,csplit6,csplit14]
   ·rcases fixed with fixed|fixed
    ·rcases lt_or_ge (((k-r+w)/32)) (9) with csplit15|csplit15
     ·rcases lt_or_ge ((a/2)) (0) with csplit18|csplit18
      ·linarith only[an,ax,csplit18]
      ·rcases lt_or_ge ((g/64)) (3) with csplit16|csplit16
       ·linarith only[ut,en,stepD,ax,bad,src,we,w2,w5,cm,gdiv,pn,floor,fixed,nmin,tmin,csplit14,csplit16]
       ·linarith only[ut,nb,so,ii,nv,en,stepD,bad,w2,cm,gdiv,pn,fixed,nmin,tmin,csplit15,csplit16,csplit18]
     ·linarith only[nb,so,ii,nv,en,stepD,ax,bad,we,w2,w5,cm,pn,au,nmin,tmin,tp,csplit15]
    ·rcases lt_or_ge (((k-r+w)/32)) (9) with csplit15|csplit15
     ·rcases lt_or_ge ((a/2)) (0) with csplit18|csplit18
      ·linarith only[an,ax,csplit18]
      ·rcases lt_or_ge ((g/64)) (3) with csplit16|csplit16
       ·linarith only[un,nv,en,stepD,ax,bad,src,we,w2,w5,cm,gdiv,pn,fixed,nmin,tp,csplit14,csplit16]
       ·rcases lt_or_ge ((T/4)) (1) with csplit7|csplit7
        ·rcases shape with shape|shape|shape|shape|shape
         ·rcases lt_or_ge (u) (1) with csplit9|csplit9
          ·linarith only[nb,so,nv,stepD,bad,src,we,w2,cm,pn,tu,fixed,nmin,tmin,shape,csplit14,csplit7,csplit9,csplit18]
          ·rcases lt_or_ge (k) (129) with csplit17|csplit17
           ·linarith only[nb,so,nv,stepD,src,we,gdiv,au,shape,csplit14,csplit9,csplit16,csplit17]
           ·linarith only[ii,stepD,ax,bad,src,we,cm,pn,au,fixed,nmin,tmin,tp,shape,csplit15,csplit9,csplit17]
         ·linarith only[nb,so,ii,nv,en,stepD,bad,we,w2,cm,pn,au,tu,nmin,tmin,shape,csplit14,csplit7,csplit18]
         ·rcases lt_or_ge (u) (1) with csplit9|csplit9
          ·linarith only[nb,so,nv,stepD,ax,bad,src,we,w2,w5,cm,pn,tu,nmin,tmin,shape,csplit14,csplit9,csplit7]
          ·linarith only[nb,so,nv,stepD,ax,bad,src,we,w5,cm,pn,au,nmin,tmin,tp,shape,csplit14,csplit9]
         ·linarith only[un,nb,so,hiv,stepD,ax,bad,src,we,w2,cm,pn,au,fixed,nmin,tp,shape,csplit14]
         ·rcases lt_or_ge (u) (1) with csplit9|csplit9
          ·rcases lt_or_ge (i) (1) with csplit2|csplit2
           ·linarith only[nb,so,nv,stepD,bad,src,we,w2,cm,pn,tu,fixed,tmin,shape,csplit14,csplit2,csplit7,csplit9,csplit18]
           ·linarith only[nb,so,nv,stepD,ax,bad,src,we,w2,w5,cm,pn,tu,tmin,shape,csplit14,csplit2,csplit9,csplit7]
          ·linarith only[nb,so,nv,en,stepD,ax,bad,src,we,cm,gdiv,pn,au,tmin,tp,shape,csplit15,csplit9,csplit16]
        ·linarith only[un,nb,so,ii,nv,en,stepD,bad,w2,cm,gdiv,pn,tu,nmin,tp,csplit15,csplit7,csplit16,csplit18]
     ·linarith only[nb,so,ii,nv,en,stepD,ax,bad,we,w2,w5,cm,pn,au,nmin,tmin,tp,csplit15]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

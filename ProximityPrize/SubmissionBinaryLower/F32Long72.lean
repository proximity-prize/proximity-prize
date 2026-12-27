import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace
set_option autoImplicit false
set_option maxHeartbeats 85000000
set_option maxRecDepth 9000

private theorem longF32x72_zero:
 ∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 32 H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Mode53.f.zero H (k-r+w) z L xT yT →
  0≤Line53.price (⟨100000128,100000128,-118306678,27106132,67629202,-94735254,-7072103,0,21035360,144675969,2123299,10235286,-51147294,0,4022118,0,1168628⟩ : Line53) k r e w a 0 c b v i p T u z L xT yT 0:=by
  intro k r e w a H c b v i p T u z L xT yT h lev div zero cost
  norm_num[Level53] at lev
  subst H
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
  obtain ⟨ez,ezr,erz,kz,kwz,tight,ty⟩:=h.noG zero
  have payz:=h.noGPay
  obtain ⟨s0,hz,g0,n0,v0⟩:=zero
  have z0:=h.pay.zero rfl
  have za0:=h.pay.litZ rfl
  unfold Light54.SZ at za0
  change ZeroP45 _ _ _ _ _ at cost
  unfold ZeroP45 at cost
  have zero67:=h.zero67
  have zero67plus:=h.zero67plus
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have stepD:k-r+w=8*((k-r+w)/8):=by clear * - div;omega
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
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  have zeroC:k-r+w=0∧0≤L∧0≤xT∧0≤yT∨32≤4*(k-r+w)∧ -9*4*(k-r+w)≤yT∨4*(k-r+w)≤ -32∧11*4*(k-r+w)≤yT:=by clear * - cost;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((100000128)*(i-b)+(100000128)*b+(-118306678)*v+(27106132)*k+(67629202)*(r-u)+(-94735254)*e+(-7072103)*(w-u)+(21035360)*c+(2123299)*p+(10235286)*T+(4022118)*L+(1168628)*yT):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,ii,rn,hs,cz,gap,pn,bad,ezr,zeroC]
   ·linarith only[un,ut,ii,cz,gap,pn,ue,bad,ezr,erz,zeroC]
  ·rcases gap with gap|gap
   ·rcases fixed with fixed|fixed
    ·rcases payz with payz|payz|payz
     ·rcases za with za|za|za
      ·rcases fZ with fZ|fZ
       ·linarith only[fZ,za]
       ·linarith only[fixed,fZ]
      ·linarith only[ut,rn,en,lim,cz,pn,lf,bad,ez,ezr,payz,zeroC,za]
      ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
       ·linarith only[fixed,zero67plus]
       ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
        ·linarith only[fixed,zero67]
        ·linarith only[ut,rn,en,lim,cz,pn,lf,bad,ez,ezr,payz,zeroC,zero67]
        ·linarith only[ut,hiv,lim,cz,uv,lf,bad,ez,ezr,payz,zeroC,zero67plus,zero67]
        ·linarith only[un,ut,en,lim,cz,lf,bad,ez,ezr,payz,zeroC,zero67plus,zero67]
        ·linarith only[ut,hiv,rn,en,cz,hz,lf,bad,ezr,erz,zeroC,za,zero67]
        ·linarith only[un,ut,en,lim,cz,lf,bad,ez,ezr,payz,zeroC,zero67plus,zero67]
        ·linarith only[un,ut,en,lim,cz,lf,bad,ez,ezr,payz,zeroC,zero67plus,zero67]
       ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
        ·linarith only[fixed,zero67]
        ·linarith only[ut,rn,en,lim,cz,pn,lf,bad,ez,ezr,payz,zeroC,zero67]
        ·linarith only[ut,nv,rn,en,cz,lf,bad,ezr,erz,zeroC,za,zero67plus,zero67]
        ·linarith only[un,ut,nv,rn,cz,lf,bad,ezr,erz,payz,zeroC,zero67plus,zero67]
        ·linarith only[ut,hiv,rn,en,cz,hz,lf,bad,ezr,erz,zeroC,za,zero67]
        ·linarith only[ut,nv,rn,en,cz,lf,bad,ezr,erz,zeroC,za,zero67plus,zero67]
        ·linarith only[ut,nv,rn,en,cz,lf,bad,ezr,erz,zeroC,za,zero67plus,zero67]
       ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,bad,ezr,erz,zeroC,zero67plus]
       ·linarith only[ut,nv,rn,lim,cz,lf,bad,ez,ezr,erz,zeroC,zero67plus]
       ·linarith only[ut,hiv,rn,en,cz,hz,lf,bad,ezr,erz,zeroC,za,zero67plus]
       ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,ezr,erz,zeroC,zero67plus]
       ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,ezr,erz,zeroC,zero67plus]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[nv,hiv,rn,en,cz,tight,fixed67,lf,bad,ezr,erz,payz,zeroC]
      ·linarith only[ii,nv,rn,en,cz,tight,ur,fixed67,lf,bad,erz,payz,zeroC]
     ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
      ·linarith only[fixed,zero67plus]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,ii,lim,cz,gap,lf,bad,ez,ezr,payz,zeroC,zero67]
       ·linarith only[un,ut,ii,lim,cz,lf,bad,ez,ezr,payz,zeroC,zero67plus,zero67]
       ·linarith only[un,ut,ii,lim,cz,lf,bad,ez,ezr,payz,zeroC,zero67plus,zero67]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,hiv,en,lim,cz,lf,bad,ezr,erz,zeroC,za,zero67]
        ·linarith only[ut,hiv,rn,en,cz,hz,lf,bad,ezr,erz,zeroC,za,zero67]
       ·linarith only[un,ut,ii,lim,cz,lf,bad,ez,ezr,payz,zeroC,zero67plus,zero67]
       ·linarith only[un,ut,en,lim,cz,lf,bad,ez,ezr,erz,zeroC,zero67plus,zero67]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,ii,lim,cz,gap,lf,bad,ez,ezr,payz,zeroC,zero67]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·linarith only[ut,nv,rn,en,cz,lf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,hiv,en,lim,cz,lf,bad,ezr,erz,zeroC,za,zero67]
        ·linarith only[ut,hiv,rn,en,cz,hz,lf,bad,ezr,erz,zeroC,za,zero67]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,ezr,erz,zeroC,zero67plus,zero67]
      ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,bad,ezr,erz,zeroC,zero67plus]
      ·linarith only[ut,nv,rn,lim,cz,lf,bad,ez,ezr,erz,zeroC,zero67plus]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,ii,lim,cz,gap,lf,bad,ez,ezr,payz,zeroC,zero67]
       ·linarith only[ut,hiv,rn,en,cz,hz,lf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·linarith only[ut,hiv,rn,en,cz,hz,lf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,hiv,en,lim,cz,lf,bad,ezr,erz,zeroC,za,zero67]
        ·linarith only[ut,hiv,rn,en,cz,hz,lf,bad,ezr,erz,zeroC,za,zero67]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,bad,ezr,erz,zeroC,zero67plus,zero67]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,ezr,erz,zeroC,zero67plus]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,bad,ezr,erz,zeroC,zero67plus]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,bad,ezr,erz,zeroC]
     ·linarith only[ii,nv,rn,en,cz,tight,ur,fixed,fixed67,lf,bad,erz,zeroC]
   ·rcases fZ with fZ|fZ
    ·rcases hv with hv|hv
     ·rcases payz with payz|payz|payz
      ·linarith only[ut,nv,an,en,cz,gap,pn,au,lf,bad,ez,payz,zeroC]
      ·linarith only[ii,nv,rn,cz,tight,gap,lf,bad,ezr,erz,payz,zeroC,fZ]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fZ,zero67]
       ·linarith only[un,ut,ii,eu,lim,cz,lf,bad,ez,ezr,payz,zeroC,zero67]
       ·linarith only[ut,ii,lim,cz,hv,gap,lf,bad,ezr,erz,zeroC,fZ,zero67]
       ·linarith only[un,ut,ii,nv,lim,cz,gap,lf,bad,ezr,erz,zeroC,zero67]
       ·linarith only[ut,an,cz,hv,tight,gap,au,lf,bad,ez,erz,zeroC,zero67]
       ·linarith only[un,ut,ii,nv,lim,cz,gap,lf,bad,ezr,erz,zeroC,zero67]
       ·linarith only[un,ut,ii,nv,lim,cz,gap,lf,bad,ezr,erz,zeroC,zero67]
     ·rcases payz with payz|payz|payz
      ·linarith only[ut,nv,en,cz,hv,gap,pn,lf,bad,ez,payz,zeroC,fZ]
      ·linarith only[ii,nv,rn,cz,tight,gap,lf,bad,ezr,erz,payz,zeroC,fZ]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fZ,zero67]
       ·linarith only[un,ut,nv,rn,lim,cz,hv,lf,bad,ezr,payz,zeroC,zero67]
       ·rcases vc with vc|vc
        ·linarith only[un,ut,ii,cz,hv,gap,vc,lf,bad,ezr,erz,zeroC,zero67]
        ·linarith only[ut,ii,en,cz,hv,vc,lf,bad,ezr,erz,zeroC,zero67]
       ·linarith only[un,ut,ii,nv,cz,hv,gap,lf,bad,ezr,erz,zeroC,zero67]
       ·rcases vc with vc|vc
        ·linarith only[ut,cz,hv,tight,gap,vc,au,lf,bad,ez,erz,zeroC,zero67]
        ·linarith only[ut,ii,en,cz,hv,vc,au,lf,bad,erz,zeroC,zero67]
       ·linarith only[un,ut,ii,nv,cz,hv,gap,lf,bad,ezr,erz,zeroC,zero67]
       ·linarith only[un,ut,ii,nv,cz,hv,gap,lf,bad,ezr,erz,zeroC,zero67]
    ·rcases fixed with fixed|fixed
     ·linarith only[fixed,fZ]
     ·linarith only[un,ii,nv,an,cz,gap,floor,fixed,lf,bad,ezr,erz,zeroC]
  ·rcases fZ with fZ|fZ
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (((r-e)/2)) (4) with csplit0|csplit0
     ·linarith only[nv,stepR,ez,kwz,zeroC,csplit0]
     ·rcases lt_or_ge (w) (1) with csplit2|csplit2
      ·rcases lt_or_ge (e) (1) with csplit1|csplit1
       ·linarith only[ut,ii,cz,hv,pn,lf,bad,kz,kwz,zeroC,fZ,csplit1]
       ·rcases lt_or_ge (((k-r+w)/8)) (-1) with csplit3|csplit3
        ·linarith only[ut,ii,cz,stepD,pn,uk,lf,bad,ez,kz,kwz,zeroC,fZ,csplit3]
        ·linarith only[ut,ii,cz,stepR,stepD,hv,pn,lf,bad,zeroC,fZ,csplit0,csplit1,csplit2,csplit3]
      ·linarith only[ut,nb,so,ii,nv,cz,pn,lf,bad,ez,zeroC,fZ,csplit2]
    ·rcases vc with vc|vc
     ·rcases lt_or_ge (w) (-1) with csplit6|csplit6
      ·rcases neg with neg|neg
       ·linarith only[neg,csplit6]
       ·rcases lt_or_ge (((r-e)/2)) (4) with csplit0|csplit0
        ·linarith only[ii,nv,stepR,neg,ez,zeroC,csplit0]
        ·rcases lt_or_ge (e) (1) with csplit1|csplit1
         ·linarith only[ut,ii,cz,neg,vc,pn,lf,bad,zeroC,fZ,csplit6,csplit1]
         ·rcases lt_or_ge (((k-r+w)/8)) (-1) with csplit3|csplit3
          ·linarith only[ut,ii,cz,stepD,neg,vc,pn,lf,bad,ez,zeroC,fZ,csplit6,csplit3]
          ·linarith only[ut,ii,cz,stepR,stepD,vc,pn,lf,bad,zeroC,fZ,csplit6,csplit0,csplit1,csplit3]
      ·rcases lt_or_ge (k) (2) with csplit7|csplit7
       ·linarith only[hv,csplit6,csplit7]
       ·linarith only[ut,ii,cz,vc,pn,lf,bad,ez,zeroC,fZ,csplit6,csplit7]
     ·rcases neg with neg|neg
      ·linarith only[ut,nb,so,ii,cz,hv,neg,vc,pn,au,lf,bad,zeroC]
      ·rcases vc2 with vc2|vc2|vc2
       ·linarith only[ut,ii,cz,hv,neg,vc,vc2,pn,lf,bad,zeroC,fZ]
       ·linarith only[ut,nb,so,ii,cz,hv,vc,vc2,pn,au,lf,bad,zeroC]
       ·linarith only[ut,ii,cz,hv,vc,vc2,pn,au,lf,bad,ez,kz,zeroC]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (((r-e)/2)) (4) with csplit0|csplit0
     ·linarith only[nv,stepR,ez,kwz,zeroC,csplit0]
     ·rcases fixed with fixed|fixed
      ·linarith only[fixed,fZ]
      ·rcases lt_or_ge (u) (1) with csplit4|csplit4
       ·rcases lt_or_ge (((k-r+w)/8)) (-1) with csplit3|csplit3
        ·linarith only[nb,so,ii,cz,stepD,pn,uk,lf,bad,ez,kwz,zeroC,fZ,csplit4,csplit3]
        ·rcases lt_or_ge ((T/4)) (1) with csplit5|csplit5
         ·linarith only[tu,fZ,csplit4,csplit5]
         ·linarith only[nb,so,ii,cz,stepR,stepD,hv,pn,tu,lf,bad,ez,zeroC,csplit0,csplit4,csplit3,csplit5]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[fixed67,fZ]
        ·linarith only[ii,cz,stepR,hv,au,uk,fixed,fixed67,lf,bad,ez,kwz,zeroC,csplit0,csplit4]
    ·rcases fixed with fixed|fixed
     ·linarith only[fixed,fZ]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[fixed67,fZ]
      ·linarith only[ii,cz,hv,au,fixed,fixed67,lf,bad,ez,kz,kwz,zeroC]

private theorem longF32x72_far:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 32 H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  Mode53.f.far H (k-r+w) G a k r w i xT yT →
  0≤Line53.price (⟨100000128,100000128,-118306678,27106132,67629202,-94735254,-7072103,0,21035360,144675969,2123299,10235286,-51147294,0,4022118,0,1168628⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
  intro k r e w a H g c b v i p T u z L xT yT h lev div gh isrc we ff fx cost
  norm_num[Level53] at lev
  subst H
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
  obtain ⟨fyp,fzp⟩:=cost
  unfold FarP45 at fyp
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fy:4*(k-r+w)≤ -32∧11*4*(k-r+w)-480≤yT∨0≤4*(k-r+w)∧ -480≤yT:=by clear * - fyp;omega
  have fz:0≤k-r+w∨a+2*g≤k+2*w∨2*g+r-i≤2*k+2*w:=by clear * - fzp;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((100000128)*(i-b)+(100000128)*b+(-118306678)*v+(27106132)*k+(67629202)*(r-u)+(-94735254)*e+(-7072103)*(w-u)+(21035360)*c+(144675969)*e+(2123299)*p+(10235286)*T+(-51147294)*g+(4022118)*L+(1168628)*yT):=by clear * - contra;omega
  rcases fy with fy|fy
  ·rcases fz with fz|fz|fz
   ·linarith only[fy,fz]
   ·linarith only[ut,nb,so,ii,an,en,cz,pn,au,floor,lf,bad,gh,fy,fz]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,fy,fz]
  ·rcases ff with ff|ff
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,bad,gh,ff,fy]
   ·linarith only[un,ut,nb,so,ii,an,cz,we,isrc,pn,au,lf,bad,gh,ff,fy]

private theorem longF32x72_near:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 32 H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near Mode53.f.spec G H a r w i L xT yT → 0≤Line53.price (⟨100000128,100000128,-118306678,27106132,67629202,-94735254,-7072103,0,21035360,144675969,2123299,10235286,-51147294,0,4022118,0,1168628⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
  intro k r e w a H g c b v i p T u z L xT yT h lev gh isrc nk nw nr nl nx cost
  norm_num[Level53] at lev
  subst H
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
  obtain ⟨M,nm,ml,mx,mg0,my0,mz0⟩:=cost
  simp only[Mode53.spec,pSpec45] at my0 mz0
  have step:=h.step gh
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have gdiv:g=32*(g/32):=by clear * - hg;omega
  have cdiv:c=64*(c/64)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have mg:M≤4*g-32∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=32∨ -192+5*M≤yT:=by clear * - my0;omega
  have mz:64≤g∨M≤32∧ -320≤yT∨M≤64∧64≤L∧0≤xT∧ -64≤yT∨M≤96∧64≤L∧32≤xT∧192≤yT∨128≤L∧96≤xT∧960≤yT:=by
   rcases step with q|q
   ·exact .inr (mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((100000128)*(i-b)+(100000128)*b+(-118306678)*v+(27106132)*k+(67629202)*(r-u)+(-94735254)*e+(-7072103)*(w-u)+(21035360)*c+(144675969)*e+(2123299)*p+(10235286)*T+(-51147294)*g+(4022118)*L+(1168628)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,ii,rn,an,en,pn,au,bad,rb,cm,nw,nm,ml,my,mz]
   ·linarith only[ut,nb,so,ii,an,en,cz,pn,au,floor,bad,gh,nw,nm,ml,mz]
   ·linarith only[ut,nb,so,ii,an,en,cz,pn,au,floor,bad,gh,nw,nm,mz]
   ·rcases mg with mg|mg
    ·linarith only[ut,nb,so,ii,an,en,cz,pn,au,floor,bad,nw,nm,ml,mg,mz]
    ·linarith only[ut,nb,so,ii,an,en,cz,pn,au,floor,bad,gh,nw,nm,mg,mz]
   ·linarith only[ut,nb,so,rn,en,cz,isrc,pn,au,uv,bad,rb,cm,nw,nm,ml,mz]
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·rcases mg with mg|mg
     ·linarith only[ut,nb,so,ii,en,isrc,pn,uv,bad,cm,nk,nm,ml,mg,my,mz]
     ·rcases lt_or_ge ((c/64)) (1) with csplit0|csplit0
      ·linarith only[cm,cdiv,mz,csplit0]
      ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,cm,cdiv,nk,nm,mg,my,csplit0]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nk,nm,ml,mz]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nk,nm,mz]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (i) (1) with csplit1|csplit1
     ·rcases lt_or_ge (k) (6) with csplit2|csplit2
      ·linarith only[nb,so,nv,gh,nk,nm,mz,csplit1,csplit2]
      ·rcases fixed with fixed|fixed
       ·linarith only[ut,ii,cz,hv,isrc,pn,fixed,bad,gh,nk,nm,ml,mz,csplit2]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[ut,ii,cz,hv,isrc,au,fixed,fixed67,bad,nk,nw,nm,ml,mz,csplit2]
        ·linarith only[ii,en,cz,hv,au,uv,fixed,fixed67,bad,cm,nk,nm,ml,mz,csplit2]
     ·linarith only[ut,nb,so,nv,cz,isrc,pn,uv,bad,gh,nk,nm,ml,mz,csplit1]
    ·rcases lt_or_ge (w) (10) with csplit3|csplit3
     ·rcases fixed with fixed|fixed
      ·rcases lt_or_ge (v) (1) with csplit4|csplit4
       ·linarith only[ut,ii,cz,hv,isrc,pn,fixed,bad,gh,nk,nm,ml,mz,csplit4]
       ·rcases lt_or_ge (k) (8) with csplit5|csplit5
        ·rcases lt_or_ge ((c/64)) (1) with csplit0|csplit0
         ·rcases lt_or_ge (((r-e)/2)) (8) with csplit6|csplit6
          ·linarith only[hiv,eu,stepR,gh,nm,mz,csplit4,csplit6]
          ·linarith only[ii,stepR,isrc,nk,csplit3,csplit4,csplit5,csplit6]
         ·linarith only[ut,nb,so,ii,hv,isrc,pn,au,uv,bad,gh,cdiv,nk,nm,ml,mz,csplit0]
        ·linarith only[ut,ii,hiv,cz,isrc,pn,uv,bad,gh,nk,nm,ml,mz,csplit5]
      ·linarith only[nb,so,ii,cz,hv,isrc,pn,au,fixed,bad,gh,nk,nm,ml,mz,csplit3]
     ·linarith only[ut,ii,hv,isrc,pn,au,bad,cm,nk,nw,nm,ml,mz,csplit3]
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nk,nm,mg,my,mz]
     ·linarith only[ut,nb,so,ii,en,isrc,pn,uv,bad,cm,nk,nm,ml,mg,my,mz]
    ·rcases lt_or_ge ((g/32)) (2) with csplit7|csplit7
     ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,gdiv,cm,nk,mg,mz,csplit7]
     ·rcases my with my|my
      ·linarith only[gdiv,my,csplit7]
      ·rcases lt_or_ge (i) (1) with csplit1|csplit1
       ·rcases lt_or_ge ((c/64)) (1) with csplit0|csplit0
        ·linarith only[gdiv,cm,cdiv,csplit7,csplit0]
        ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,cm,cdiv,nk,nm,mg,my,csplit0]
       ·rcases lt_or_ge ((c/64)) (1) with csplit0|csplit0
        ·linarith only[gdiv,cm,cdiv,csplit7,csplit0]
        ·linarith only[ut,nb,so,rn,isrc,pn,uk,ue,bad,cm,cdiv,nk,mg,my,csplit1,csplit0]

private theorem longF32x72_main:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 32 H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → Mode53.f.main H (k-r+w) G L xT yT →
  0≤Line53.price (⟨100000128,100000128,-118306678,27106132,67629202,-94735254,-7072103,0,21035360,144675969,2123299,10235286,-51147294,0,4022118,0,1168628⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
  intro k r e w a H g c b v i p T u z L xT yT h lev div high cost
  norm_num[Level53] at lev
  subst H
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
  obtain ⟨gh,isrc,hw,we,w2,w5⟩:=high
  have lit:=h.pay.litH (by omega) hw we
  unfold Light54.SH Light54.HighLimit at lit
  have mp:=h.pay.mid (by omega)
  have dp:=h.pay.direct (by omega)
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  simp only[Mode53.spec,pSpec45] at rest
  change g=32 → 7*32≤4*(k-r+w) → (4*(k-r+w)=7*32 ∧ -9*32≤yT)∨8*32≤4*(k-r+w) at se
  unfold Main at one
  simp only[Mode53.spec,pSpec45] at one
  have step:=h.step gh
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have gdiv:g=32*(g/32):=by clear * - hg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  have first:g=32∨ -192≤yT:=by clear * - rest step;omega
  have ma:64≤g∨4*(k-r+w)=0∧0≤L∧ -32≤xT∧ -320≤yT∨4*(k-r+w)=32∧0≤xT∧ -96≤yT∨4*(k-r+w)=64∧0≤L∧0≤yT∨4*(k-r+w)=96∧ -416≤yT∨4*(k-r+w)=128∧0≤L∧ -32≤xT∧ -64≤yT∨4*(k-r+w)=160∧0≤xT∧ -96≤yT∨4*(k-r+w)=192∧0≤L∧ -384≤yT∨4*(k-r+w)=224∧ -288≤yT∨256≤4*(k-r+w)∧ -480≤yT:=by
   rcases step with q|q
   ·right
    have vals: 4*(k-r+w)=0∧0≤L∧ -32≤xT∧ -320≤yT ∨ 4*(k-r+w)=32∧0≤xT∧ -96≤yT ∨ 4*(k-r+w)=64∧0≤L∧0≤yT ∨ 4*(k-r+w)=96∧ -416≤yT ∨ 4*(k-r+w)=128∧0≤L∧ -32≤xT∧ -64≤yT ∨ 4*(k-r+w)=160∧0≤xT∧ -96≤yT ∨ 4*(k-r+w)=192∧0≤L∧ -384≤yT ∨ 7*32≤4*(k-r+w)∧ -15*32≤yT := by
     have hv := one q
     norm_num at hv ⊢
     exact hv
    rcases vals with h|h|h|h|h|h|h|h
    ·left;exact h
    ·right;left;exact h
    ·right;right;left;exact h
    ·right;right;right;left;exact h
    ·right;right;right;right;left;exact h
    ·right;right;right;right;right;left;exact h
    ·right;right;right;right;right;right;left;exact h
    right;right;right;right;right;right;right
    rcases se q h.1 with h7|h8
    ·exact .inl h7
    exact .inr ⟨h8,h.2⟩
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((100000128)*(i-b)+(100000128)*b+(-118306678)*v+(27106132)*k+(67629202)*(r-u)+(-94735254)*e+(-7072103)*(w-u)+(21035360)*c+(144675969)*e+(2123299)*p+(10235286)*T+(-51147294)*g+(4022118)*L+(1168628)*yT):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases first with first|first
   ·linarith only[first,ma]
   ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,first,ma]
  ·linarith only[ut,nb,so,nv,an,en,cz,wh,we,pn,au,bad,gh,ma]
  ·linarith only[ut,nb,so,ii,an,en,cz,wh,we,pn,au,lf,bad,gh,ma]
  ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,floor,bad,gh,ma]
  ·rcases lt_or_ge (k) (18) with csplit0|csplit0
   ·rcases lt_or_ge (i) (1) with csplit1|csplit1
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit0,csplit1]
    ·rcases lt_or_ge (k) (17) with csplit2|csplit2
     ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit2]
     ·linarith only[un,ut,hiv,cz,we,pn,au,lf,bad,gh,isrc,ma,csplit1,csplit2]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (u) (1) with csplit3|csplit3
     ·rcases lt_or_ge (((r-e)/2)) (15) with csplit4|csplit4
      ·linarith only[ut,ii,an,cz,stepR,hv,we,pn,au,lf,bad,gh,ma,csplit0,csplit4]
      ·rcases first with first|first
       ·linarith only[ut,nb,so,ii,en,stepR,hv,pn,lf,bad,cm,first,ma,csplit3,csplit4]
       ·linarith only[un,ut,nb,so,ii,an,en,cz,we,pn,au,lf,bad,gh,first,ma]
     ·linarith only[ut,nb,so,ii,nv,en,cz,we,pn,au,lf,bad,gh,ma,csplit3]
    ·linarith only[ut,nb,so,ii,cz,hv,we,pn,au,lf,bad,gh,isrc,ma]
  ·linarith only[ut,nb,so,ii,an,en,cz,we,pn,au,bad,gh,isrc,ma]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (w) (42) with csplit5|csplit5
    ·rcases lt_or_ge (((r-e)/2)) (12) with csplit6|csplit6
     ·linarith only[un,ut,ii,an,cz,stepR,we,pn,au,lf,bad,gh,ma,csplit5,csplit6]
     ·linarith only[ut,ii,an,en,stepR,hv,we,pn,au,lf,bad,cm,ma,csplit5,csplit6]
    ·rcases lt_or_ge ((g/32)) (2) with csplit7|csplit7
     ·rcases lt_or_ge (i) (1) with csplit1|csplit1
      ·rcases lt_or_ge (u) (1) with csplit3|csplit3
       ·rcases lt_or_ge (((r-e)/2)) (12) with csplit6|csplit6
        ·linarith only[ut,nb,so,nv,stepR,pn,lf,bad,gdiv,cm,ma,csplit5,csplit7,csplit1,csplit3,csplit6]
        ·linarith only[ut,nb,so,ii,en,stepR,hv,pn,lf,bad,gdiv,cm,ma,csplit7,csplit3,csplit6]
       ·rcases lt_or_ge (k) (22) with csplit8|csplit8
        ·linarith only[nb,so,nv,we,au,gh,ma,csplit1,csplit3,csplit8]
        ·linarith only[ut,ii,en,cz,hv,we,pn,au,lf,bad,gh,ma,csplit3,csplit8]
      ·rcases lt_or_ge (k) (20) with csplit9|csplit9
       ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit9]
       ·linarith only[ut,an,cz,hv,we,pn,au,lf,bad,gh,isrc,ma,csplit1,csplit9]
     ·linarith only[un,ut,nb,so,ii,an,en,we,pn,au,lf,bad,gdiv,cm,ma,csplit7]
   ·rcases lt_or_ge (k) (23) with csplit10|csplit10
    ·linarith only[hv,we,gh,ma,csplit10]
    ·linarith only[un,ut,ii,hiv,cz,we,pn,au,lf,bad,gh,isrc,ma,csplit10]
  ·rcases lt_or_ge ((g/32)) (2) with csplit7|csplit7
   ·rcases fixed with fixed|fixed
    ·rcases lit2 with lit2|lit2|lit2|lit2
     ·linarith only[fixed,lit2]
     ·rcases lit0 with lit0|lit0|lit0
      ·linarith only[fixed,lit0]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (w) (44) with csplit11|csplit11
        ·rcases lt_or_ge (w) (43) with csplit12|csplit12
         ·linarith only[un,ut,ii,en,cz,hv,we,au,lit0,bad,gh,ma,csplit12]
         ·rcases lt_or_ge (e) (1) with csplit13|csplit13
          ·rcases lt_or_ge (p) (80) with csplit14|csplit14
           ·linarith only[nv,we,lit0,lit2,gdiv,isrc,ma,csplit7,csplit11,csplit13,csplit14]
           ·linarith only[ut,ii,hv,we,fixed,lit2,bad,gdiv,cm,ma,csplit7,csplit12,csplit13,csplit14]
          ·rcases lt_or_ge (i) (1) with csplit1|csplit1
           ·linarith only[ut,hv,we,w5,fixed,lit0,bad,gdiv,cm,ma,csplit7,csplit12,csplit13,csplit1]
           ·rcases lt_or_ge (p) (54) with csplit15|csplit15
            ·linarith only[nv,hiv,an,lit0,ma,csplit11,csplit15]
            ·linarith only[ut,an,we,w2,au,lit2,bad,cm,ma,csplit11,csplit13,csplit1,csplit15]
        ·linarith only[ut,ii,hv,we,w5,fixed,lit0,lit2,bad,gdiv,cm,ma,csplit7,csplit11]
       ·rcases lt_or_ge (i) (1) with csplit1|csplit1
        ·rcases lt_or_ge (e) (1) with csplit13|csplit13
         ·rcases lt_or_ge (p) (80) with csplit14|csplit14
          ·linarith only[hv,we,lit0,lit2,gdiv,ma,csplit7,csplit1,csplit13,csplit14]
          ·linarith only[ut,ii,hv,we,fixed,lit2,bad,gdiv,cm,isrc,ma,csplit7,csplit13,csplit14]
         ·linarith only[ut,hv,we,w2,w5,fixed,lit0,bad,gdiv,cm,ma,csplit7,csplit1,csplit13]
        ·linarith only[ut,hiv,eu,hv,we,fixed,lit0,lit2,bad,gdiv,cm,ma,csplit7,csplit1]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (i) (1) with csplit1|csplit1
        ·rcases lt_or_ge (e) (1) with csplit13|csplit13
         ·rcases lt_or_ge (w) (43) with csplit12|csplit12
          ·linarith only[ut,ii,an,en,cz,we,w2,au,lit0,bad,gh,ma,csplit12]
          ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,bad,gdiv,cm,ma,csplit7,csplit13,csplit12]
         ·rcases lt_or_ge (k) (27) with csplit16|csplit16
          ·linarith only[nv,w2,w5,gdiv,ma,csplit7,csplit1,csplit13,csplit16]
          ·linarith only[ut,ii,cz,hv,we,au,fixed,lit0,bad,cm,ma,csplit13,csplit16]
        ·rcases lt_or_ge (w) (44) with csplit11|csplit11
         ·rcases lt_or_ge (p) (54) with csplit15|csplit15
          ·linarith only[hiv,an,eu,w2,lit0,lit2,ma,csplit11,csplit15]
          ·linarith only[ut,an,we,w2,au,lit2,bad,cm,isrc,ma,csplit1,csplit11,csplit15]
         ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,bad,gdiv,cm,ma,csplit7,csplit1,csplit11]
       ·rcases lt_or_ge (v) (1) with csplit17|csplit17
        ·rcases lt_or_ge (i) (1) with csplit1|csplit1
         ·rcases lt_or_ge (e) (1) with csplit13|csplit13
          ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,bad,gdiv,cm,ma,csplit7,csplit17,csplit13]
          ·linarith only[ut,hv,we,w5,fixed,lit0,bad,gdiv,cm,ma,csplit7,csplit1,csplit17,csplit13]
         ·linarith only[ut,hiv,eu,hv,we,fixed,lit0,lit2,bad,gdiv,cm,ma,csplit7,csplit1]
        ·linarith only[ut,ii,hv,we,w2,fixed,lit0,bad,gdiv,cm,isrc,ma,csplit7,csplit17]
     ·rcases lit0 with lit0|lit0|lit0
      ·linarith only[fixed,lit0]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (i) (1) with csplit1|csplit1
        ·rcases lt_or_ge (e) (1) with csplit13|csplit13
         ·linarith only[ii,hv,lit2,csplit13]
         ·linarith only[ut,nv,w2,w5,au,fixed,lit0,bad,gdiv,cm,ma,csplit7,csplit1,csplit13]
        ·linarith only[eu,hv,lit2,csplit1]
       ·rcases lt_or_ge (i) (1) with csplit1|csplit1
        ·rcases lt_or_ge (e) (1) with csplit13|csplit13
         ·linarith only[ii,lit2,isrc,csplit13]
         ·linarith only[ut,hv,we,w2,w5,fixed,lit0,bad,gdiv,cm,ma,csplit7,csplit1,csplit13]
        ·linarith only[hiv,eu,lit2,csplit1]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (i) (1) with csplit1|csplit1
        ·rcases lt_or_ge (e) (1) with csplit13|csplit13
         ·linarith only[ii,hv,lit2,csplit13]
         ·rcases lt_or_ge (k) (27) with csplit16|csplit16
          ·linarith only[nv,w2,w5,gdiv,ma,csplit7,csplit1,csplit13,csplit16]
          ·linarith only[ut,ii,cz,hv,we,au,fixed,lit0,bad,cm,ma,csplit13,csplit16]
        ·linarith only[eu,hv,lit2,csplit1]
       ·rcases lt_or_ge (v) (1) with csplit17|csplit17
        ·rcases lt_or_ge (i) (1) with csplit1|csplit1
         ·rcases lt_or_ge (e) (1) with csplit13|csplit13
          ·linarith only[ii,lit2,csplit17,csplit13]
          ·linarith only[ut,hv,we,w5,fixed,lit0,bad,gdiv,cm,ma,csplit7,csplit1,csplit17,csplit13]
         ·linarith only[hiv,eu,lit2,csplit1]
        ·linarith only[ut,ii,hv,we,w2,fixed,lit0,bad,gdiv,cm,isrc,ma,csplit7,csplit17]
     ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,bad,gdiv,cm,isrc,ma,csplit7]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,bad,gdiv,cm,isrc,ma,csplit7]
     ·linarith only[ii,nv,en,we,w2,w5,au,fixed,fixed67,bad,gdiv,cm,ma,csplit7]
   ·linarith only[un,ut,nb,so,ii,an,en,we,pn,au,bad,gdiv,cm,ma,csplit7]
  ·rcases lt_or_ge ((g/32)) (2) with csplit7|csplit7
   ·linarith only[ut,nv,en,we,w2,w5,au,floor,lf,bad,gdiv,cm,isrc,ma,csplit7]
   ·linarith only[un,ut,nb,so,ii,an,en,we,pn,au,lf,bad,gdiv,cm,ma,csplit7]
  ·rcases first with first|first
   ·linarith only[ut,nv,en,we,w2,w5,au,floor,lf,bad,cm,isrc,first,ma]
   ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,bad,cm,first,ma]

theorem longF32x72 : Eligible53 .f 32 ⟨100000128,100000128,-118306678,27106132,67629202,-94735254,-7072103,0,21035360,144675969,2123299,10235286,-51147294,0,4022118,0,1168628⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 rw[if_neg (by decide)]
 exact ⟨longF32x72_zero,longF32x72_far,longF32x72_near,longF32x72_main⟩

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

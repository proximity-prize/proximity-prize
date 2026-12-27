import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.F64Mid72

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace
set_option autoImplicit false
set_option maxHeartbeats 85000000
set_option maxRecDepth 9000

private theorem highF64x72_zero:
 ∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 64 H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Mode53.f.zero H (k-r+w) z L xT yT →
  0≤Line53.price (⟨100000128,100000128,-114212507,24428898,66735827,-91164646,-7454333,0,16423996,32,1981712,4927382,-45787993,0,3217336,1446635,952626⟩ : Line53) k r e w a 0 c b v i p T u z L xT yT 0:=by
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
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  have zeroC:k-r+w=0∧0≤L∧0≤xT∧0≤yT∨64≤4*(k-r+w)∧ -9*4*(k-r+w)≤yT∨4*(k-r+w)≤ -64∧11*4*(k-r+w)≤yT:=by clear * - cost;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((100000128)*(i-b)+(100000128)*b+(-114212507)*v+(24428898)*k+(66735827)*(r-u)+(-91164646)*e+(-7454333)*(w-u)+(16423996)*c+(1981712)*p+(4927382)*T+(3217336)*L+(1446635)*xT+(952626)*yT):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,ii,rn,hs,cz,gap,pn,bad,ezr,zeroC]
   ·linarith only[un,ut,ii,nv,cz,gap,pn,bad,ezr,erz,zeroC]
  ·rcases gap with gap|gap
   ·rcases fixed with fixed|fixed
    ·rcases payz with payz|payz|payz
     ·linarith only[ut,nv,en,cz,tight,pn,fixed,lf,xf,bad,ez,erz,payz,zeroC]
     ·linarith only[nv,hiv,rn,en,cz,tight,fixed,lf,xf,bad,ezr,erz,payz,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,ii,lim,cz,gap,lf,xf,bad,ez,ezr,payz,zeroC,zero67]
      ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
       ·linarith only[fixed,zero67plus]
       ·linarith only[ut,ii,en,lim,cz,uv,lf,xf,bad,ez,ezr,zeroC,zero67plus,zero67]
       ·linarith only[ut,ii,nv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,xf,bad,ezr,erz,zeroC,zero67plus]
       ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·linarith only[ut,rn,en,lim,cz,hz,lf,xf,bad,ez,ezr,erz,zeroC,zero67plus]
       ·linarith only[ut,rn,en,lim,cz,hz,lf,xf,bad,ez,ezr,erz,zeroC,zero67plus]
      ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
       ·linarith only[fixed,zero67plus]
       ·linarith only[un,ut,ii,lim,cz,lf,xf,bad,ez,ezr,payz,zeroC,zero67plus,zero67]
       ·linarith only[ut,ii,nv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,xf,bad,ezr,erz,zeroC,zero67plus]
       ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus]
       ·linarith only[ut,nv,rn,en,cz,tight,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus]
       ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,ut,hiv,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,za,zero67]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,ezr,erz,zeroC,za,zero67]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,zero67]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,zero67]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,ezr,erz,zeroC]
     ·linarith only[nv,rn,en,cz,tight,ur,floor,fixed67,lf,xf,bad,ezr,erz,zeroC]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases payz with payz|payz|payz
      ·linarith only[ut,nv,en,cz,tight,gap,pn,fixed,lf,xf,bad,ez,payz,zeroC]
      ·linarith only[ii,nv,rn,cz,tight,gap,fixed,lf,xf,bad,ezr,erz,payz,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,ii,eu,lim,cz,lf,xf,bad,ez,ezr,payz,zeroC,zero67]
       ·linarith only[ut,ii,lim,cz,hv,gap,fixed,lf,xf,bad,ezr,erz,zeroC,zero67]
       ·linarith only[un,ut,ii,nv,lim,cz,gap,lf,xf,bad,ezr,erz,zeroC,zero67]
       ·linarith only[un,ut,cz,hv,tight,gap,au,lf,xf,bad,ez,erz,zeroC,zero67]
       ·linarith only[un,ut,ii,nv,lim,cz,gap,lf,xf,bad,ezr,erz,zeroC,zero67]
       ·linarith only[un,ut,ii,nv,lim,cz,gap,lf,xf,bad,ezr,erz,zeroC,zero67]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[ii,nv,rn,cz,tight,gap,fixed,fixed67,lf,xf,bad,ezr,erz,zeroC]
      ·linarith only[ii,nv,rn,cz,tight,gap,floor,fixed67,lf,xf,bad,ezr,erz,zeroC]
    ·rcases fixed67 with fixed67|fixed67
     ·rcases fixed with fixed|fixed
      ·rcases payz with payz|payz|payz
       ·linarith only[nv,en,hv,tight,gap,ez,payz,zeroC]
       ·linarith only[ii,nv,rn,cz,tight,gap,fixed,lf,xf,bad,ezr,erz,payz,zeroC]
       ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
        ·linarith only[fixed,zero67]
        ·linarith only[un,ut,ii,nv,lim,cz,hv,lf,xf,bad,ezr,payz,zeroC,zero67]
        ·rcases vc with vc|vc
         ·linarith only[un,ut,ii,cz,hv,gap,vc,lf,xf,bad,ezr,erz,zeroC,zero67]
         ·linarith only[ut,ii,en,cz,hv,vc,lf,xf,bad,ezr,erz,zeroC,zero67]
        ·linarith only[un,ut,ii,nv,cz,hv,gap,lf,xf,bad,ezr,erz,zeroC,zero67]
        ·rcases vc with vc|vc
         ·linarith only[ut,cz,hv,tight,gap,vc,au,lf,xf,bad,ez,erz,zeroC,zero67]
         ·linarith only[ut,ii,en,cz,hv,vc,au,lf,xf,bad,erz,zeroC,zero67]
        ·linarith only[un,ut,ii,nv,cz,hv,gap,lf,xf,bad,ezr,erz,zeroC,zero67]
        ·linarith only[un,ut,ii,nv,cz,hv,gap,lf,xf,bad,ezr,erz,zeroC,zero67]
      ·linarith only[ii,nv,rn,cz,tight,gap,fixed,fixed67,lf,xf,bad,ezr,erz,zeroC]
     ·linarith only[ii,nv,rn,cz,tight,gap,floor,fixed67,lf,xf,bad,ezr,erz,zeroC]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (((r-e)/2)) (8) with csplit0|csplit0
    ·linarith only[nv,stepR,ez,kwz,zeroC,csplit0]
    ·rcases fZ with fZ|fZ
     ·rcases lt_or_ge (w) (1) with csplit2|csplit2
      ·rcases lt_or_ge (e) (1) with csplit1|csplit1
       ·linarith only[ut,ii,cz,hv,pn,lf,xf,bad,kz,kwz,zeroC,fZ,csplit1]
       ·rcases lt_or_ge (((k-r+w)/16)) (-1) with csplit3|csplit3
        ·linarith only[ut,ii,cz,stepD,pn,uk,lf,xf,bad,ez,kz,kwz,zeroC,fZ,csplit3]
        ·linarith only[ut,ii,cz,stepR,stepD,hv,pn,lf,xf,bad,zeroC,fZ,csplit0,csplit1,csplit2,csplit3]
      ·linarith only[ut,nb,so,ii,nv,cz,pn,lf,xf,bad,ez,zeroC,fZ,csplit2]
     ·rcases lt_or_ge (u) (1) with csplit4|csplit4
      ·rcases lt_or_ge (((k-r+w)/16)) (-1) with csplit3|csplit3
       ·linarith only[nb,so,ii,cz,stepD,pn,uk,lf,xf,bad,ez,kwz,zeroC,fZ,csplit4,csplit3]
       ·rcases lt_or_ge ((T/4)) (1) with csplit5|csplit5
        ·linarith only[tu,fZ,csplit4,csplit5]
        ·linarith only[nb,so,ii,cz,stepR,stepD,hv,pn,tu,lf,xf,bad,ez,zeroC,csplit0,csplit4,csplit3,csplit5]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[fixed67,fZ]
       ·rcases lt_or_ge ((T/4)) (3) with csplit6|csplit6
        ·linarith only[ii,cz,stepR,hv,au,uk,tu,fixed67,lf,xf,bad,ez,zeroC,csplit0,csplit4,csplit6]
        ·rcases lt_or_ge (((k-r+w)/16)) (-1) with csplit3|csplit3
         ·linarith only[ii,cz,stepD,pn,uk,uv,tu,lf,xf,bad,ez,kz,kwz,zeroC,csplit6,csplit3]
         ·linarith only[ii,cz,stepR,stepD,hv,pn,uk,uv,tu,lf,xf,bad,ez,zeroC,csplit0,csplit6,csplit3]
   ·rcases fixed67 with fixed67|fixed67
    ·rcases fZ with fZ|fZ
     ·rcases neg with neg|neg
      ·linarith only[ut,nb,so,ii,cz,hv,neg,pn,au,lf,xf,bad,ez,zeroC]
      ·rcases vc with vc|vc
       ·rcases lt_or_ge (w) (-1) with csplit7|csplit7
        ·rcases lt_or_ge (((r-e)/2)) (8) with csplit0|csplit0
         ·linarith only[ii,nv,stepR,neg,ez,zeroC,csplit0]
         ·linarith only[ut,ii,cz,stepR,neg,vc,pn,lf,xf,bad,ez,zeroC,fZ,csplit7,csplit0]
        ·rcases lt_or_ge (k) (2) with csplit8|csplit8
         ·linarith only[hv,csplit7,csplit8]
         ·linarith only[ut,ii,cz,vc,pn,lf,xf,bad,ez,zeroC,fZ,csplit7,csplit8]
       ·rcases vc2 with vc2|vc2|vc2
        ·linarith only[ut,ii,cz,hv,neg,vc,vc2,pn,lf,xf,bad,zeroC,fZ]
        ·linarith only[ut,nb,so,ii,cz,hv,vc2,pn,au,lf,xf,bad,ez,zeroC]
        ·linarith only[ut,ii,cz,hv,vc,vc2,pn,au,lf,xf,bad,ez,kz,zeroC]
     ·linarith only[fixed67,fZ]
    ·linarith only[ii,cz,hv,pn,au,fixed67,lf,xf,bad,ez,kz,kwz,zeroC]

private theorem highF64x72_far:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 64 H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  Mode53.f.far H (k-r+w) G a k r w i xT yT →
  0≤Line53.price (⟨100000128,100000128,-114212507,24428898,66735827,-91164646,-7454333,0,16423996,32,1981712,4927382,-45787993,0,3217336,1446635,952626⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have fy:4*(k-r+w)≤ -64∧11*4*(k-r+w)-960≤yT∨0≤4*(k-r+w)∧ -960≤yT:=by clear * - fyp;omega
  have fz:0≤k-r+w∨a+2*g≤k+2*w∨2*g+r-i≤2*k+2*w:=by clear * - fzp;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((100000128)*(i-b)+(100000128)*b+(-114212507)*v+(24428898)*k+(66735827)*(r-u)+(-91164646)*e+(-7454333)*(w-u)+(16423996)*c+(32)*e+(1981712)*p+(4927382)*T+(-45787993)*g+(3217336)*L+(1446635)*xT+(952626)*yT):=by clear * - contra;omega
  rcases fy with fy|fy
  ·rcases fz with fz|fz|fz
   ·linarith only[fy,fz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,lf,xf,bad,gh,fy,fz]
   ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,xf,bad,gh,fy,fz]
  ·rcases ff with ff|ff
   ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,xf,bad,gh,ff,fy]
   ·linarith only[un,ut,nb,so,ii,hiv,eu,cz,we,pn,au,lf,xf,bad,gh,ff,fy]

private theorem highF64x72_near:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 64 H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near Mode53.f.spec G H a r w i L xT yT → 0≤Line53.price (⟨100000128,100000128,-114212507,24428898,66735827,-91164646,-7454333,0,16423996,32,1981712,4927382,-45787993,0,3217336,1446635,952626⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have gdiv:g=64*(g/64):=by clear * - hg;omega
  have cdiv:c=128*(c/128)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have nv2:v≤0∨2≤r:=by clear * - nr nv hiv ii;omega
  have mg:M≤4*g-64∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=64∨ -384+5*M≤yT:=by clear * - my0;omega
  have mz:128≤g∨M≤64∧ -640≤yT∨M≤128∧128≤L∧0≤xT∧ -128≤yT∨M≤192∧128≤L∧64≤xT∧384≤yT∨256≤L∧192≤xT∧1920≤yT:=by
   rcases step with q|q
   ·exact .inr (mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((100000128)*(i-b)+(100000128)*b+(-114212507)*v+(24428898)*k+(66735827)*(r-u)+(-91164646)*e+(-7454333)*(w-u)+(16423996)*c+(32)*e+(1981712)*p+(4927382)*T+(-45787993)*g+(3217336)*L+(1446635)*xT+(952626)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,ii,an,eu,pn,au,ue,floor,bad,cm,nw,nm,ml,mx,my,mz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,bad,gh,nw,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,bad,gh,nw,nm,mx,mz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,bad,gh,nw,nm,ml,mx,mz]
   ·linarith only[nb,so,hiv,rn,an,eu,cz,pn,au,ue,bad,rb,cm,nw,nm,ml,mx,mz]
  ·rcases lt_or_ge (k) (0) with csplit6|csplit6
   ·rcases lt_or_ge (((r-e)/2)) (0) with csplit7|csplit7
    ·linarith only[rn,eu,stepR,csplit7]
    ·linarith only[nb,so,nv,hiv,stepR,isrc,nk,csplit6,csplit7]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·rcases mg with mg|mg
      ·linarith only[ut,nb,so,hiv,eu,pn,au,uv,floor,bad,cm,nk,nm,ml,mx,mg,my,mz]
      ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
       ·linarith only[cm,cdiv,mz,csplit0]
       ·rcases nv2 with nv2|nv2
        ·rcases lt_or_ge ((g/64)) (3) with csplit2|csplit2
         ·linarith only[un,ut,nb,so,hiv,eu,pn,ue,bad,gdiv,cdiv,nk,nv2,mx,mg,my,csplit0,csplit2]
         ·rcases lt_or_ge (i) (1) with csplit1|csplit1
          ·rcases lt_or_ge (e) (1) with csplit3|csplit3
           ·linarith only[ut,nb,so,ii,rn,pn,ue,bad,gdiv,cm,nk,nv2,mx,mg,my,csplit2,csplit3]
           ·rcases lt_or_ge (w) (1) with csplit4|csplit4
            ·linarith only[un,ut,ii,pn,ue,bad,gdiv,cm,nk,nv2,mx,mg,my,csplit2,csplit3,csplit4]
            ·rcases fixed with fixed|fixed
             ·linarith only[ut,nb,so,nv,eu,pn,fixed,bad,gdiv,cm,nw,mx,mg,my,csplit1,csplit2,csplit4]
             ·rcases lt_or_ge (u) (1) with csplit5|csplit5
              ·linarith only[nb,so,nv,eu,pn,au,fixed,bad,gdiv,cm,nw,mx,mg,my,csplit1,csplit2,csplit4,csplit5]
              ·linarith only[eu,pn,au,uk,ue,fixed,bad,gdiv,cm,nk,nv2,mx,mg,my,csplit1,csplit2,csplit5]
          ·rcases lt_or_ge (w) (1) with csplit4|csplit4
           ·linarith only[un,ut,rn,pn,ue,bad,gdiv,cm,nk,nv2,mx,mg,my,csplit1,csplit2,csplit4]
           ·linarith only[ut,eu,pn,ue,bad,gdiv,cm,nk,nv2,mx,mg,my,csplit1,csplit2,csplit4,csplit6]
        ·rcases lt_or_ge ((g/64)) (3) with csplit2|csplit2
         ·linarith only[ut,nb,so,ii,hiv,eu,pn,uv,bad,gdiv,cdiv,nk,nv2,mx,mg,my,csplit0,csplit2]
         ·rcases hv with hv|hv
          ·linarith only[ut,ii,eu,hv,pn,uk,ue,bad,gdiv,cm,nk,nv2,mx,mg,my,csplit2]
          ·rcases lt_or_ge (v) (1) with csplit8|csplit8
           ·linarith only[ut,ii,eu,hv,pn,au,bad,gdiv,cm,nk,nv2,mx,mg,my,csplit2,csplit8]
           ·rcases lt_or_ge (((r-e)/2)) (1) with csplit9|csplit9
            ·linarith only[eu,stepR,nv2,csplit9]
            ·linarith only[un,ut,nb,so,ii,eu,stepR,pn,uv,bad,gdiv,cm,nk,mx,mg,my,csplit2,csplit9]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nk,nm,ml,mx,mz]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nk,nm,mx,mz]
    ·linarith only[ut,nb,so,ii,hiv,eu,cz,pn,uv,bad,gh,nk,nm,ml,mx,mz]
    ·rcases mg with mg|mg
     ·rcases my with my|my
      ·linarith only[ut,nb,so,hiv,eu,pn,au,uv,floor,bad,cm,nk,nm,mg,my,mz]
      ·linarith only[ut,nb,so,hiv,eu,pn,au,uv,floor,bad,cm,nk,nm,ml,mx,mg,my,mz]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (e) (1) with csplit3|csplit3
       ·rcases lt_or_ge ((g/64)) (2) with csplit10|csplit10
        ·linarith only[ut,nb,so,ii,rn,hv,pn,ue,bad,gdiv,cm,nk,mg,mz,csplit3,csplit10]
        ·rcases my with my|my
         ·linarith only[gdiv,my,csplit10]
         ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
          ·linarith only[gdiv,cm,cdiv,csplit10,csplit0]
          ·linarith only[ut,nb,so,ii,rn,hv,pn,ue,bad,cm,cdiv,nk,mx,mg,my,csplit3,csplit0]
       ·rcases lt_or_ge (i) (1) with csplit1|csplit1
        ·rcases lt_or_ge (k) (1) with csplit11|csplit11
         ·linarith only[un,nb,so,nv,ue,nk,csplit3,csplit1,csplit11]
         ·rcases lt_or_ge ((g/64)) (2) with csplit10|csplit10
          ·linarith only[un,ut,ii,eu,hv,pn,ue,bad,gdiv,cm,nk,mg,mz,csplit11,csplit10]
          ·rcases my with my|my
           ·linarith only[gdiv,my,csplit10]
           ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
            ·linarith only[gdiv,cm,cdiv,csplit10,csplit0]
            ·linarith only[un,ut,ii,eu,hv,pn,ue,bad,cm,cdiv,nk,mx,mg,my,csplit11,csplit0]
        ·rcases lt_or_ge ((g/64)) (2) with csplit10|csplit10
         ·linarith only[un,ut,eu,hv,pn,ue,bad,gdiv,cm,nk,mg,mz,csplit1,csplit6,csplit10]
         ·rcases my with my|my
          ·linarith only[gdiv,my,csplit10]
          ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
           ·linarith only[gdiv,cm,cdiv,csplit10,csplit0]
           ·linarith only[un,ut,eu,hv,pn,ue,bad,cm,cdiv,nk,mx,mg,my,csplit1,csplit6,csplit0]
      ·rcases lt_or_ge (w) (1) with csplit4|csplit4
       ·rcases lt_or_ge (v) (1) with csplit8|csplit8
        ·rcases lt_or_ge ((g/64)) (2) with csplit10|csplit10
         ·linarith only[un,ut,ii,eu,hv,pn,ue,bad,gdiv,cm,nk,mg,mz,csplit8,csplit10]
         ·rcases my with my|my
          ·linarith only[gdiv,my,csplit10]
          ·rcases lt_or_ge (i) (1) with csplit1|csplit1
           ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
            ·linarith only[gdiv,cm,cdiv,csplit10,csplit0]
            ·linarith only[un,ut,ii,eu,hv,pn,ue,bad,cm,cdiv,nk,mx,mg,my,csplit8,csplit0]
           ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
            ·linarith only[gdiv,cm,cdiv,csplit10,csplit0]
            ·linarith only[ut,eu,hv,pn,au,bad,cm,cdiv,nk,mx,mg,my,csplit8,csplit1,csplit0]
        ·rcases nv2 with nv2|nv2
         ·linarith only[nv2,csplit8]
         ·rcases lt_or_ge (k) (3) with csplit15|csplit15
          ·rcases lt_or_ge (((r-e)/2)) (1) with csplit9|csplit9
           ·linarith only[eu,stepR,nv2,csplit9]
           ·linarith only[ii,stepR,isrc,nk,csplit4,csplit8,csplit15,csplit9]
          ·rcases lt_or_ge ((g/64)) (2) with csplit10|csplit10
           ·linarith only[ut,ii,hiv,eu,pn,uv,bad,gdiv,cm,nk,nv2,mg,mz,csplit15,csplit10]
           ·rcases my with my|my
            ·linarith only[gdiv,my,csplit10]
            ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
             ·linarith only[gdiv,cm,cdiv,csplit10,csplit0]
             ·linarith only[ut,ii,hiv,eu,pn,uv,bad,cm,cdiv,nk,nv2,mx,mg,my,csplit15,csplit0]
       ·rcases lt_or_ge ((g/64)) (2) with csplit10|csplit10
        ·linarith only[ut,ii,eu,hv,pn,au,bad,gdiv,cm,nk,nw,mg,mz,csplit4,csplit10]
        ·rcases my with my|my
         ·linarith only[gdiv,my,csplit10]
         ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
          ·linarith only[gdiv,cm,cdiv,csplit10,csplit0]
          ·linarith only[ut,ii,eu,hv,pn,au,bad,cm,cdiv,nk,nw,mx,mg,my,csplit4,csplit0]

private theorem highF64x72_main:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 64 H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → Mode53.f.main H (k-r+w) G L xT yT →
  0≤Line53.price (⟨100000128,100000128,-114212507,24428898,66735827,-91164646,-7454333,0,16423996,32,1981712,4927382,-45787993,0,3217336,1446635,952626⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  change g=64 → 7*64≤4*(k-r+w) → (4*(k-r+w)=7*64 ∧ -9*64≤yT)∨8*64≤4*(k-r+w) at se
  unfold Main at one
  simp only[Mode53.spec,pSpec45] at one
  have step:=h.step gh
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have gdiv:g=64*(g/64):=by clear * - hg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  have first:g=64∨ -384≤yT:=by clear * - rest step;omega
  have ma:128≤g∨4*(k-r+w)=0∧0≤L∧ -64≤xT∧ -640≤yT∨4*(k-r+w)=64∧0≤xT∧ -192≤yT∨4*(k-r+w)=128∧0≤L∧0≤yT∨4*(k-r+w)=192∧ -832≤yT∨4*(k-r+w)=256∧0≤L∧ -64≤xT∧ -128≤yT∨4*(k-r+w)=320∧0≤xT∧ -192≤yT∨4*(k-r+w)=384∧0≤L∧ -768≤yT∨4*(k-r+w)=448∧ -576≤yT∨512≤4*(k-r+w)∧ -960≤yT:=by
   rcases step with q|q
   ·right
    have vals: 4*(k-r+w)=0∧0≤L∧ -64≤xT∧ -640≤yT ∨ 4*(k-r+w)=64∧0≤xT∧ -192≤yT ∨ 4*(k-r+w)=128∧0≤L∧0≤yT ∨ 4*(k-r+w)=192∧ -832≤yT ∨ 4*(k-r+w)=256∧0≤L∧ -64≤xT∧ -128≤yT ∨ 4*(k-r+w)=320∧0≤xT∧ -192≤yT ∨ 4*(k-r+w)=384∧0≤L∧ -768≤yT ∨ 7*64≤4*(k-r+w)∧ -15*64≤yT := by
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
  have bad:0≤ -1-((100000128)*(i-b)+(100000128)*b+(-114212507)*v+(24428898)*k+(66735827)*(r-u)+(-91164646)*e+(-7454333)*(w-u)+(16423996)*c+(32)*e+(1981712)*p+(4927382)*T+(-45787993)*g+(3217336)*L+(1446635)*xT+(952626)*yT):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases first with first|first
   ·linarith only[first,ma]
   ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,cm,first,ma]
  ·linarith only[ut,nb,so,nv,an,eu,cz,wh,we,pn,au,bad,gh,ma]
  ·linarith only[ut,nb,so,ii,nv,an,eu,cz,we,pn,au,lf,bad,gh,ma]
  ·linarith only[ut,nb,so,ii,nv,an,eu,cz,we,pn,au,xf,bad,gh,ma]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (k) (36) with csplit5|csplit5
    ·rcases lt_or_ge (i) (1) with csplit6|csplit6
     ·linarith only[nb,so,nv,an,we,gh,ma,csplit5,csplit6]
     ·linarith only[ut,nb,so,nv,an,eu,cz,we,pn,au,lf,xf,bad,gh,ma,csplit6]
    ·linarith only[un,ut,ii,eu,cz,hv,we,pn,au,lf,xf,bad,gh,ma,csplit5]
   ·linarith only[ut,nb,so,ii,eu,cz,hv,we,pn,au,lf,xf,bad,gh,ma]
  ·linarith only[ut,nb,so,ii,nv,an,eu,cz,we,pn,au,bad,gh,ma]
  ·rcases lt_or_ge (k) (42) with csplit3|csplit3
   ·rcases lt_or_ge (i) (1) with csplit6|csplit6
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit3,csplit6]
    ·linarith only[ut,nb,so,nv,an,eu,cz,we,pn,au,lf,bad,gh,ma,csplit6]
   ·rcases hv with hv|hv
    ·linarith only[ut,ii,an,eu,cz,hv,we,pn,au,lf,bad,gh,ma,csplit3]
    ·linarith only[ut,nb,so,ii,eu,cz,hv,we,pn,au,lf,bad,gh,ma]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·rcases lt_or_ge ((g/64)) (2) with csplit4|csplit4
     ·linarith only[ii,an,eu,we,w2,w5,au,floor,fixed67,xf,bad,gdiv,cm,ma,csplit4]
     ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,lit0,xf,bad,gdiv,cm,ma,csplit4]
   ·rcases lt_or_ge ((g/64)) (2) with csplit4|csplit4
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (k) (54) with csplit11|csplit11
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (w) (86) with csplit8|csplit8
        ·rcases hv with hv|hv
         ·linarith only[un,ut,ii,eu,cz,hv,we,au,lit0,xf,bad,gh,ma,csplit8]
         ·linarith only[ut,ii,eu,cz,hv,we,w2,fixed,lit0,xf,bad,gh,ma,csplit8]
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·linarith only[fixed,lit10]
         ·rcases lt_or_ge (p) (159) with csplit7|csplit7
          ·linarith only[nv,hiv,eu,we,lit0,lit10,lit2,gdiv,ma,csplit4,csplit7]
          ·rcases lt_or_ge (v) (1) with csplit9|csplit9
           ·rcases lt_or_ge (i) (1) with csplit6|csplit6
            ·linarith only[we,w5,lit10,lit2,gdiv,csplit4,csplit8,csplit6]
            ·linarith only[ut,eu,we,fixed,lit2,xf,bad,gdiv,cm,ma,csplit4,csplit7,csplit8,csplit9,csplit6]
           ·linarith only[hiv,we,w2,lit10,gdiv,csplit4,csplit8,csplit9]
         ·rcases lt_or_ge (v) (1) with csplit9|csplit9
          ·rcases lt_or_ge (i) (1) with csplit6|csplit6
           ·linarith only[ut,eu,we,w5,fixed,lit10,xf,bad,gdiv,cm,ma,csplit4,csplit8,csplit9,csplit6]
           ·linarith only[ut,eu,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit4,csplit8,csplit9,csplit6]
          ·linarith only[ut,ii,eu,we,w2,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit4,csplit9]
         ·rcases lt_or_ge (e) (1) with csplit10|csplit10
          ·linarith only[ut,ii,nv,we,w2,au,lit10,lit2,xf,bad,gdiv,cm,ma,csplit4,csplit10]
          ·rcases hv with hv|hv
           ·rcases lt_or_ge (i) (1) with csplit6|csplit6
            ·linarith only[nv,w2,w5,gdiv,ma,csplit4,csplit6,csplit10,csplit11]
            ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit4,csplit6,csplit8]
           ·rcases lt_or_ge (v) (1) with csplit9|csplit9
            ·rcases lt_or_ge (i) (1) with csplit6|csplit6
             ·linarith only[hv,we,w5,gdiv,csplit4,csplit6,csplit10,csplit8]
             ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit4,csplit9,csplit6]
            ·linarith only[ut,ii,eu,hv,we,w2,au,lit10,xf,bad,gdiv,cm,ma,csplit4,csplit9]
       ·rcases lt_or_ge (e) (1) with csplit10|csplit10
        ·linarith only[ii,lit2,isrc,csplit10]
        ·rcases lt_or_ge (i) (1) with csplit6|csplit6
         ·linarith only[nv,w2,w5,gdiv,ma,csplit4,csplit6,csplit10,csplit11]
         ·linarith only[hiv,eu,lit2,csplit6]
       ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit4]
      ·rcases hv with hv|hv
       ·linarith only[ut,ii,an,eu,hv,we,au,lit0,xf,bad,gdiv,cm,ma,csplit4,csplit11]
       ·rcases lt_or_ge (v) (1) with csplit9|csplit9
        ·linarith only[ut,ii,eu,hv,we,fixed,lit0,xf,bad,gdiv,cm,ma,csplit4,csplit9,csplit11]
        ·linarith only[ut,ii,eu,hv,we,w2,au,lit0,xf,bad,gdiv,cm,ma,csplit4,csplit9]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,fixed67,xf,bad,gdiv,cm,ma,csplit4]
      ·linarith only[ii,an,eu,we,w2,w5,au,fixed67,lit0,xf,bad,gdiv,cm,ma,csplit4]
    ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,xf,bad,gdiv,cm,ma,csplit4]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lit10 with lit10|lit10|lit10|lit10
      ·linarith only[fixed,lit10]
      ·rcases lt_or_ge ((g/64)) (2) with csplit4|csplit4
       ·rcases lt_or_ge (k) (54) with csplit11|csplit11
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases lt_or_ge (i) (1) with csplit6|csplit6
          ·linarith only[nv,we,w2,w5,lit2,gdiv,ma,csplit4,csplit6,csplit11]
          ·rcases lt_or_ge (p) (159) with csplit7|csplit7
           ·linarith only[hiv,eu,hv,we,lit0,lit10,lit2,gdiv,ma,csplit4,csplit7]
           ·rcases lt_or_ge (w) (86) with csplit8|csplit8
            ·linarith only[un,ut,eu,cz,hv,we,au,lit0,xf,bad,gh,ma,csplit6,csplit8]
            ·linarith only[ut,eu,hv,we,fixed,lit2,xf,bad,gdiv,cm,ma,csplit4,csplit6,csplit7,csplit8]
         ·rcases lt_or_ge (i) (1) with csplit6|csplit6
          ·linarith only[nv,w2,w5,lit2,gdiv,ma,csplit4,csplit6,csplit11]
          ·linarith only[eu,hv,lit2,csplit6]
         ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit4]
        ·linarith only[ut,ii,eu,cz,hv,we,au,fixed,lit0,xf,bad,cm,ma,csplit11]
       ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,xf,bad,gdiv,cm,ma,csplit4]
      ·rcases lt_or_ge ((g/64)) (2) with csplit4|csplit4
       ·rcases lt_or_ge (w) (86) with csplit8|csplit8
        ·linarith only[un,ut,ii,eu,cz,hv,we,au,lit10,xf,bad,gh,ma,csplit8]
        ·rcases lt_or_ge (i) (1) with csplit6|csplit6
         ·linarith only[ut,eu,hv,we,w5,fixed,lit10,xf,bad,gdiv,cm,ma,csplit4,csplit8,csplit6]
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit4,csplit8,csplit6]
          ·linarith only[eu,hv,lit2,csplit6]
          ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit4]
       ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,xf,bad,gdiv,cm,ma,csplit4]
      ·rcases lt_or_ge ((g/64)) (2) with csplit4|csplit4
       ·rcases lt_or_ge (w) (86) with csplit8|csplit8
        ·linarith only[un,ut,ii,eu,cz,hv,we,au,lit10,xf,bad,gh,ma,csplit8]
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases lt_or_ge (i) (1) with csplit6|csplit6
          ·rcases lt_or_ge (w) (87) with csplit12|csplit12
           ·rcases lt_or_ge (e) (1) with csplit10|csplit10
            ·linarith only[ut,ii,nv,we,w2,au,lit10,lit2,xf,bad,cm,ma,csplit12,csplit10]
            ·rcases lt_or_ge (k) (54) with csplit11|csplit11
             ·linarith only[w5,gdiv,ma,csplit4,csplit6,csplit8,csplit10,csplit11]
             ·linarith only[ut,ii,eu,hv,we,au,fixed,lit10,xf,bad,cm,ma,csplit8,csplit11]
           ·linarith only[ut,ii,eu,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit4,csplit12]
          ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit4,csplit6,csplit8]
         ·rcases lt_or_ge (i) (1) with csplit6|csplit6
          ·rcases lt_or_ge (e) (1) with csplit10|csplit10
           ·linarith only[ii,hv,lit2,csplit10]
           ·rcases lt_or_ge (k) (54) with csplit11|csplit11
            ·linarith only[w5,gdiv,ma,csplit4,csplit6,csplit8,csplit10,csplit11]
            ·linarith only[ut,ii,eu,hv,we,au,fixed,lit10,xf,bad,cm,ma,csplit8,csplit11]
          ·linarith only[eu,hv,lit2,csplit6]
         ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit4]
       ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,xf,bad,gdiv,cm,ma,csplit4]
     ·rcases lt_or_ge ((g/64)) (2) with csplit4|csplit4
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,fixed67,xf,bad,gdiv,cm,ma,csplit4]
       ·linarith only[ii,eu,hv,we,w2,w5,au,fixed67,lit0,xf,bad,gdiv,cm,ma,csplit4]
      ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,fixed,xf,bad,gdiv,cm,ma,csplit4]
    ·rcases lt_or_ge ((g/64)) (2) with csplit4|csplit4
     ·rcases fixed with fixed|fixed
      ·rcases lt_or_ge (v) (1) with csplit9|csplit9
       ·rcases lt_or_ge (k) (54) with csplit11|csplit11
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases lt_or_ge (i) (1) with csplit6|csplit6
          ·linarith only[hv,we,w5,lit2,gdiv,ma,csplit4,csplit6,csplit11]
          ·rcases lt_or_ge (p) (159) with csplit7|csplit7
           ·linarith only[hiv,eu,hv,we,lit0,lit2,gdiv,ma,csplit9,csplit4,csplit7]
           ·linarith only[ut,eu,hv,we,fixed,lit2,xf,bad,gdiv,cm,ma,csplit9,csplit4,csplit6,csplit7]
         ·rcases lt_or_ge (i) (1) with csplit6|csplit6
          ·linarith only[hv,we,w5,lit2,gdiv,ma,csplit9,csplit4,csplit6,csplit11]
          ·linarith only[eu,lit2,csplit9,csplit6]
         ·linarith only[ut,nv,hiv,hv,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit4]
        ·linarith only[ut,ii,eu,cz,hv,we,fixed,lit0,xf,bad,cm,ma,csplit9,csplit11]
       ·linarith only[ut,ii,eu,hv,we,w2,au,lit0,xf,bad,gdiv,cm,ma,csplit9,csplit4]
      ·rcases first with first|first
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[nv,hiv,eu,we,w2,w5,au,fixed,fixed67,xf,bad,cm,first,ma]
        ·linarith only[ii,eu,hv,we,w2,w5,au,fixed67,lit0,xf,bad,cm,first,ma]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[ut,ii,eu,hv,we,w2,w5,fixed,fixed67,xf,bad,cm,first,ma]
        ·rcases tv with tv|tv
         ·linarith only[ut,ii,eu,hv,we,w2,w5,tv,fixed,xf,bad,cm,first,ma]
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·linarith only[ii,eu,hv,we,w5,tv,fixed67,lit0,xf,bad,gdiv,cm,first,ma,csplit0,csplit4]
          ·linarith only[nv,hv,au,csplit0]
     ·linarith only[ut,nb,so,ii,eu,hv,we,pn,au,xf,bad,gdiv,cm,ma,csplit4]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·rcases lt_or_ge ((g/64)) (2) with csplit4|csplit4
     ·linarith only[nv,hiv,eu,we,w2,w5,au,floor,fixed,lf,xf,bad,gdiv,cm,ma,csplit4]
     ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,lit0,lf,xf,bad,gdiv,cm,ma,csplit4]
   ·rcases lt_or_ge ((g/64)) (2) with csplit4|csplit4
    ·linarith only[ut,hiv,eu,we,w2,w5,au,uv,lit0,lf,xf,bad,gdiv,cm,ma,csplit4]
    ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,xf,bad,gdiv,cm,ma,csplit4]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge ((g/64)) (2) with csplit4|csplit4
      ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,ma,csplit4]
      ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,xf,bad,gdiv,cm,ma,csplit4]
     ·rcases lt_or_ge ((g/64)) (2) with csplit4|csplit4
      ·linarith only[hiv,eu,hv,we,w2,w5,au,fixed,lit0,lf,xf,bad,gdiv,cm,ma,csplit4]
      ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,fixed,lf,xf,bad,gdiv,cm,ma,csplit4]
    ·rcases lt_or_ge ((g/64)) (2) with csplit4|csplit4
     ·rcases fixed with fixed|fixed
      ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,ma,csplit4]
      ·rcases fixed67 with fixed67|fixed67
       ·rcases first with first|first
        ·linarith only[nv,hiv,eu,we,w2,w5,au,fixed,fixed67,lf,xf,bad,cm,first,ma]
        ·linarith only[ii,eu,hv,we,w2,w5,au,fixed,fixed67,lf,xf,bad,cm,first,ma]
       ·rcases first with first|first
        ·linarith only[ii,eu,hv,we,w2,w5,au,fixed67,lit0,lf,xf,bad,cm,first,ma]
        ·linarith only[ii,eu,hv,we,w2,w5,pn,au,fixed67,lf,xf,bad,cm,first,ma]
     ·linarith only[ut,nb,so,ii,eu,hv,we,pn,au,lf,xf,bad,gdiv,cm,ma,csplit4]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·rcases first with first|first
     ·linarith only[nv,hiv,eu,we,w2,w5,au,floor,fixed,lf,xf,bad,cm,first,ma]
     ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,lf,xf,bad,cm,first,ma]
   ·rcases first with first|first
    ·linarith only[ut,hiv,eu,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,first,ma]
    ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,cm,first,ma]
   ·rcases fixed with fixed|fixed
    ·rcases lit10 with lit10|lit10|lit10|lit10
     ·linarith only[fixed,lit10]
     ·rcases first with first|first
      ·linarith only[ut,hiv,eu,we,w2,w5,au,lit0,lit10,lf,xf,bad,cm,first,ma]
      ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,cm,first,ma]
     ·rcases first with first|first
      ·linarith only[ut,hiv,eu,we,w2,w5,au,uv,lit10,lf,xf,bad,cm,first,ma]
      ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,cm,first,ma]
     ·rcases first with first|first
      ·linarith only[ut,hiv,eu,we,w2,w5,au,uv,lit10,lf,xf,bad,cm,first,ma]
      ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,cm,first,ma]
    ·rcases first with first|first
     ·linarith only[hiv,eu,we,w2,w5,au,uv,fixed,lit0,lf,xf,bad,cm,first,ma]
     ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,lf,xf,bad,cm,first,ma]

theorem highF64x72 : Eligible53 .f 64 ⟨100000128,100000128,-114212507,24428898,66735827,-91164646,-7454333,0,16423996,32,1981712,4927382,-45787993,0,3217336,1446635,952626⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 rw[if_neg (by decide)]
 exact ⟨highF64x72_zero,highF64x72_far,highF64x72_near,highF64x72_main⟩

private theorem lowF64x72_zero:
 ∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 64 H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Mode53.f.zero H (k-r+w) z L xT yT →
  0≤Line53.price (⟨100000128,100000128,-121817883,24809895,72049582,-96859397,-8677538,0,19029699,160231474,2145583,3680798,-49919357,0,3494984,1101748,1087807⟩ : Line53) k r e w a 0 c b v i p T u z L xT yT 0:=by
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
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  have zeroC:k-r+w=0∧0≤L∧0≤xT∧0≤yT∨64≤4*(k-r+w)∧ -9*4*(k-r+w)≤yT∨4*(k-r+w)≤ -64∧11*4*(k-r+w)≤yT:=by clear * - cost;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((100000128)*(i-b)+(100000128)*b+(-121817883)*v+(24809895)*k+(72049582)*(r-u)+(-96859397)*e+(-8677538)*(w-u)+(19029699)*c+(2145583)*p+(3680798)*T+(3494984)*L+(1101748)*xT+(1087807)*yT):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,ii,rn,hs,cz,gap,pn,bad,ezr,zeroC]
   ·linarith only[un,ut,ii,nv,cz,gap,pn,bad,ezr,erz,zeroC]
  ·rcases gap with gap|gap
   ·rcases fixed with fixed|fixed
    ·rcases payz with payz|payz|payz
     ·linarith only[ut,nv,en,cz,tight,pn,fixed,lf,xf,bad,ez,erz,payz,zeroC]
     ·linarith only[nv,hiv,rn,en,cz,tight,fixed,lf,xf,bad,ezr,erz,payz,zeroC]
     ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
      ·linarith only[fixed,zero67plus]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,ii,lim,cz,gap,lf,xf,bad,ez,ezr,payz,zeroC,zero67]
       ·linarith only[ut,ii,hiv,lim,cz,uv,lf,xf,bad,ez,ezr,zeroC,zero67plus,zero67]
       ·linarith only[un,ut,ii,lim,cz,lf,xf,bad,ez,ezr,payz,zeroC,zero67plus,zero67]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,hiv,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,za,zero67]
        ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,ezr,erz,zeroC,za,zero67]
       ·linarith only[un,ut,ii,lim,cz,lf,xf,bad,ez,ezr,payz,zeroC,zero67plus,zero67]
       ·linarith only[un,ut,ii,en,lim,cz,lf,xf,bad,ez,ezr,zeroC,zero67plus,zero67]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,ii,lim,cz,gap,lf,xf,bad,ez,ezr,payz,zeroC,zero67]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·linarith only[ut,nv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,hiv,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,za,zero67]
        ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,ezr,erz,zeroC,za,zero67]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
      ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,xf,bad,ezr,erz,zeroC,zero67plus]
      ·linarith only[ut,nv,rn,lim,cz,lf,xf,bad,ez,ezr,erz,zeroC,zero67plus]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,ii,lim,cz,gap,lf,xf,bad,ez,ezr,payz,zeroC,zero67]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,hiv,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,za,zero67]
        ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,ezr,erz,zeroC,za,zero67]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
      ·linarith only[ut,rn,en,lim,cz,hz,lf,xf,bad,ez,ezr,erz,zeroC,zero67plus]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,ezr,erz,zeroC]
     ·linarith only[nv,rn,en,cz,tight,ur,floor,fixed67,lf,xf,bad,ezr,erz,zeroC]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases payz with payz|payz|payz
      ·linarith only[ut,nv,en,cz,tight,gap,pn,fixed,lf,xf,bad,ez,payz,zeroC]
      ·linarith only[ii,nv,rn,cz,tight,gap,fixed,lf,xf,bad,ezr,erz,payz,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,ii,eu,lim,cz,lf,xf,bad,ez,ezr,payz,zeroC,zero67]
       ·linarith only[ut,ii,lim,cz,hv,gap,fixed,lf,xf,bad,ezr,erz,zeroC,zero67]
       ·linarith only[un,ut,ii,nv,lim,cz,gap,lf,xf,bad,ezr,erz,zeroC,zero67]
       ·linarith only[un,ut,cz,hv,tight,gap,au,lf,xf,bad,ez,erz,zeroC,zero67]
       ·linarith only[un,ut,ii,nv,lim,cz,gap,lf,xf,bad,ezr,erz,zeroC,zero67]
       ·linarith only[un,ut,ii,nv,lim,cz,gap,lf,xf,bad,ezr,erz,zeroC,zero67]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[ii,nv,rn,cz,tight,gap,fixed,fixed67,lf,xf,bad,ezr,erz,zeroC]
      ·linarith only[un,ii,nv,an,cz,gap,floor,fixed67,lf,xf,bad,ezr,erz,zeroC]
    ·rcases fixed67 with fixed67|fixed67
     ·rcases fixed with fixed|fixed
      ·rcases payz with payz|payz|payz
       ·linarith only[nv,en,hv,tight,gap,ez,payz,zeroC]
       ·linarith only[ii,nv,rn,cz,tight,gap,fixed,lf,xf,bad,ezr,erz,payz,zeroC]
       ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
        ·linarith only[fixed,zero67]
        ·linarith only[un,ut,nv,rn,lim,cz,hv,lf,xf,bad,ezr,payz,zeroC,zero67]
        ·rcases vc with vc|vc
         ·linarith only[un,ut,ii,cz,hv,gap,vc,lf,xf,bad,ezr,erz,zeroC,zero67]
         ·linarith only[ut,ii,en,cz,hv,vc,lf,xf,bad,ezr,erz,zeroC,zero67]
        ·linarith only[un,ut,ii,nv,cz,hv,gap,lf,xf,bad,ezr,erz,zeroC,zero67]
        ·rcases vc with vc|vc
         ·linarith only[ut,cz,hv,tight,gap,vc,au,lf,xf,bad,ez,erz,zeroC,zero67]
         ·linarith only[ut,ii,en,cz,hv,vc,au,lf,xf,bad,erz,zeroC,zero67]
        ·linarith only[un,ut,ii,nv,cz,hv,gap,lf,xf,bad,ezr,erz,zeroC,zero67]
        ·linarith only[un,ut,ii,nv,cz,hv,gap,lf,xf,bad,ezr,erz,zeroC,zero67]
      ·linarith only[ii,nv,rn,cz,tight,gap,fixed,fixed67,lf,xf,bad,ezr,erz,zeroC]
     ·linarith only[un,ii,nv,cz,hv,gap,floor,fixed67,lf,xf,bad,ezr,erz,zeroC]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (((r-e)/2)) (8) with csplit0|csplit0
    ·linarith only[nv,stepR,ez,kwz,zeroC,csplit0]
    ·rcases fZ with fZ|fZ
     ·rcases lt_or_ge (w) (1) with csplit2|csplit2
      ·rcases lt_or_ge (e) (1) with csplit1|csplit1
       ·linarith only[ut,ii,cz,hv,pn,lf,xf,bad,kz,kwz,zeroC,fZ,csplit1]
       ·rcases lt_or_ge (((k-r+w)/16)) (-1) with csplit3|csplit3
        ·linarith only[ut,ii,cz,stepD,pn,uk,lf,xf,bad,ez,kz,kwz,zeroC,fZ,csplit3]
        ·linarith only[ut,ii,cz,stepR,stepD,hv,pn,lf,xf,bad,zeroC,fZ,csplit0,csplit1,csplit2,csplit3]
      ·linarith only[ut,nb,so,ii,nv,cz,pn,lf,xf,bad,ez,zeroC,fZ,csplit2]
     ·rcases lt_or_ge (u) (1) with csplit4|csplit4
      ·rcases lt_or_ge (((k-r+w)/16)) (-1) with csplit3|csplit3
       ·linarith only[nb,so,ii,cz,stepD,pn,uk,lf,xf,bad,ez,kwz,zeroC,fZ,csplit4,csplit3]
       ·linarith only[nb,so,ii,cz,stepR,stepD,hv,pn,lf,xf,bad,ez,zeroC,fZ,csplit0,csplit4,csplit3]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[fixed67,fZ]
       ·rcases lt_or_ge ((T/4)) (3) with csplit5|csplit5
        ·linarith only[ii,cz,stepR,hv,au,uk,tu,fixed67,lf,xf,bad,ez,zeroC,csplit0,csplit4,csplit5]
        ·rcases lt_or_ge (((k-r+w)/16)) (-1) with csplit3|csplit3
         ·linarith only[ii,cz,stepD,pn,uk,uv,tu,lf,xf,bad,ez,kz,kwz,zeroC,csplit5,csplit3]
         ·linarith only[ii,cz,stepR,stepD,hv,pn,uk,uv,tu,lf,xf,bad,ez,zeroC,csplit0,csplit5,csplit3]
   ·rcases fixed67 with fixed67|fixed67
    ·rcases fZ with fZ|fZ
     ·rcases neg with neg|neg
      ·linarith only[ut,nb,so,ii,cz,hv,neg,pn,au,lf,xf,bad,ez,zeroC]
      ·rcases vc with vc|vc
       ·rcases lt_or_ge (w) (-1) with csplit6|csplit6
        ·rcases lt_or_ge (((r-e)/2)) (8) with csplit0|csplit0
         ·linarith only[ii,nv,stepR,neg,ez,zeroC,csplit0]
         ·linarith only[ut,ii,cz,stepR,neg,vc,pn,lf,xf,bad,ez,zeroC,fZ,csplit6,csplit0]
        ·linarith only[ut,ii,cz,hv,vc,pn,lf,xf,bad,ez,zeroC,fZ,csplit6]
       ·rcases vc2 with vc2|vc2|vc2
        ·linarith only[ut,ii,cz,hv,neg,vc,vc2,pn,lf,xf,bad,zeroC,fZ]
        ·linarith only[ut,nb,so,ii,cz,hv,vc2,pn,au,lf,xf,bad,ez,zeroC]
        ·linarith only[ut,ii,cz,hv,vc,vc2,pn,au,lf,xf,bad,ez,kz,zeroC]
     ·linarith only[fixed67,fZ]
    ·linarith only[ii,cz,hv,pn,au,fixed67,lf,xf,bad,ez,kz,kwz,zeroC]

private theorem lowF64x72_far:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 64 H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  Mode53.f.far H (k-r+w) G a k r w i xT yT →
  0≤Line53.price (⟨100000128,100000128,-121817883,24809895,72049582,-96859397,-8677538,0,19029699,160231474,2145583,3680798,-49919357,0,3494984,1101748,1087807⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have fy:4*(k-r+w)≤ -64∧11*4*(k-r+w)-960≤yT∨0≤4*(k-r+w)∧ -960≤yT:=by clear * - fyp;omega
  have fz:0≤k-r+w∨a+2*g≤k+2*w∨2*g+r-i≤2*k+2*w:=by clear * - fzp;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((100000128)*(i-b)+(100000128)*b+(-121817883)*v+(24809895)*k+(72049582)*(r-u)+(-96859397)*e+(-8677538)*(w-u)+(19029699)*c+(160231474)*e+(2145583)*p+(3680798)*T+(-49919357)*g+(3494984)*L+(1101748)*xT+(1087807)*yT):=by clear * - contra;omega
  rcases fy with fy|fy
  ·rcases fz with fz|fz|fz
   ·linarith only[fy,fz]
   ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,xf,bad,gh,fy,fz]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,fy,fz]
  ·rcases ff with ff|ff
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,fy]
   ·linarith only[ut,nb,so,ii,an,en,cz,we,isrc,pn,au,lf,xf,bad,gh,ff,fy]

private theorem lowF64x72_near:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 64 H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near Mode53.f.spec G H a r w i L xT yT → 0≤Line53.price (⟨100000128,100000128,-121817883,24809895,72049582,-96859397,-8677538,0,19029699,160231474,2145583,3680798,-49919357,0,3494984,1101748,1087807⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have gdiv:g=64*(g/64):=by clear * - hg;omega
  have cdiv:c=128*(c/128)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have mg:M≤4*g-64∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=64∨ -384+5*M≤yT:=by clear * - my0;omega
  have mz:128≤g∨M≤64∧ -640≤yT∨M≤128∧128≤L∧0≤xT∧ -128≤yT∨M≤192∧128≤L∧64≤xT∧384≤yT∨256≤L∧192≤xT∧1920≤yT:=by
   rcases step with q|q
   ·exact .inr (mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((100000128)*(i-b)+(100000128)*b+(-121817883)*v+(24809895)*k+(72049582)*(r-u)+(-96859397)*e+(-8677538)*(w-u)+(19029699)*c+(160231474)*e+(2145583)*p+(3680798)*T+(-49919357)*g+(3494984)*L+(1101748)*xT+(1087807)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,ii,rn,an,en,cz,pn,au,bad,rb,nw,nm,ml,mx,my,mz]
   ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,bad,gh,nw,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,bad,gh,nw,nm,mx,mz]
   ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,bad,gh,nw,nm,ml,mx,mz]
   ·linarith only[nb,so,rn,en,cz,isrc,pn,au,uv,floor,bad,rb,cm,nw,nm,ml,mx,mz]
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·rcases mg with mg|mg
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nk,nm,ml,mx,mg,my,mz]
     ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
      ·linarith only[cm,cdiv,mz,csplit0]
      ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,cm,cdiv,nk,nm,mx,mg,my,csplit0]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nk,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nk,nm,mx,mz]
   ·linarith only[ut,nb,so,ii,en,cz,isrc,pn,uv,bad,gh,nk,nm,ml,mx,mz]
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nk,nm,mg,my,mz]
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nk,nm,ml,mx,mg,my,mz]
    ·rcases lt_or_ge ((g/64)) (2) with csplit1|csplit1
     ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,gdiv,cm,nk,mg,mz,csplit1]
     ·rcases my with my|my
      ·linarith only[gdiv,my,csplit1]
      ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
       ·linarith only[gdiv,cm,cdiv,csplit1,csplit0]
       ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,cm,cdiv,nk,nm,mx,mg,my,csplit0]

private theorem lowF64x72_main:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 64 H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → Mode53.f.main H (k-r+w) G L xT yT →
  0≤Line53.price (⟨100000128,100000128,-121817883,24809895,72049582,-96859397,-8677538,0,19029699,160231474,2145583,3680798,-49919357,0,3494984,1101748,1087807⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  change g=64 → 7*64≤4*(k-r+w) → (4*(k-r+w)=7*64 ∧ -9*64≤yT)∨8*64≤4*(k-r+w) at se
  unfold Main at one
  simp only[Mode53.spec,pSpec45] at one
  have step:=h.step gh
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have gdiv:g=64*(g/64):=by clear * - hg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  have first:g=64∨ -384≤yT:=by clear * - rest step;omega
  have ma:128≤g∨4*(k-r+w)=0∧0≤L∧ -64≤xT∧ -640≤yT∨4*(k-r+w)=64∧0≤xT∧ -192≤yT∨4*(k-r+w)=128∧0≤L∧0≤yT∨4*(k-r+w)=192∧ -832≤yT∨4*(k-r+w)=256∧0≤L∧ -64≤xT∧ -128≤yT∨4*(k-r+w)=320∧0≤xT∧ -192≤yT∨4*(k-r+w)=384∧0≤L∧ -768≤yT∨4*(k-r+w)=448∧ -576≤yT∨512≤4*(k-r+w)∧ -960≤yT:=by
   rcases step with q|q
   ·right
    have vals: 4*(k-r+w)=0∧0≤L∧ -64≤xT∧ -640≤yT ∨ 4*(k-r+w)=64∧0≤xT∧ -192≤yT ∨ 4*(k-r+w)=128∧0≤L∧0≤yT ∨ 4*(k-r+w)=192∧ -832≤yT ∨ 4*(k-r+w)=256∧0≤L∧ -64≤xT∧ -128≤yT ∨ 4*(k-r+w)=320∧0≤xT∧ -192≤yT ∨ 4*(k-r+w)=384∧0≤L∧ -768≤yT ∨ 7*64≤4*(k-r+w)∧ -15*64≤yT := by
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
  have bad:0≤ -1-((100000128)*(i-b)+(100000128)*b+(-121817883)*v+(24809895)*k+(72049582)*(r-u)+(-96859397)*e+(-8677538)*(w-u)+(19029699)*c+(160231474)*e+(2145583)*p+(3680798)*T+(-49919357)*g+(3494984)*L+(1101748)*xT+(1087807)*yT):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases first with first|first
   ·linarith only[first,ma]
   ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,cm,first,ma]
  ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,bad,gh,ma]
  ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,lf,bad,gh,ma]
  ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,xf,bad,gh,ma]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (k) (36) with csplit0|csplit0
    ·rcases lt_or_ge (e) (1) with csplit1|csplit1
     ·linarith only[nb,so,nv,an,we,gh,isrc,ma,csplit0,csplit1]
     ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,lf,xf,bad,gh,ma,csplit0,csplit1]
    ·linarith only[un,ut,ii,en,cz,hv,we,pn,au,lf,xf,bad,gh,ma,csplit0]
   ·linarith only[ut,nb,so,ii,cz,hv,we,pn,au,lf,xf,bad,gh,isrc,ma]
  ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,bad,gh,ma]
  ·rcases lt_or_ge (i) (1) with csplit3|csplit3
   ·rcases lt_or_ge (k) (42) with csplit2|csplit2
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit2,csplit3]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (u) (1) with csplit5|csplit5
      ·rcases lt_or_ge (((r-e)/2)) (23) with csplit6|csplit6
       ·linarith only[ut,ii,an,cz,stepR,hv,we,pn,au,lf,bad,gh,ma,csplit2,csplit6]
       ·rcases lt_or_ge ((g/64)) (2) with csplit7|csplit7
        ·linarith only[ut,nb,so,ii,en,stepR,hv,pn,lf,bad,gdiv,cm,ma,csplit5,csplit6,csplit7]
        ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,bad,gdiv,cm,ma,csplit7]
      ·rcases lt_or_ge (w) (85) with csplit8|csplit8
       ·linarith only[ut,ii,en,cz,hv,we,pn,au,lf,bad,gh,ma,csplit5,csplit8]
       ·linarith only[ut,nb,so,nv,en,we,pn,ul,au,lf,bad,cm,isrc,ma,csplit8]
     ·linarith only[ut,nb,so,ii,cz,hv,we,pn,au,lf,bad,gh,isrc,ma]
   ·rcases lt_or_ge (k) (41) with csplit4|csplit4
    ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit4]
    ·linarith only[un,ut,hiv,cz,we,pn,au,lf,bad,gh,isrc,ma,csplit3,csplit4]
  ·rcases lt_or_ge ((g/64)) (2) with csplit7|csplit7
   ·rcases fixed with fixed|fixed
    ·rcases lit0 with lit0|lit0|lit0
     ·linarith only[fixed,lit0]
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (w) (86) with csplit10|csplit10
       ·rcases lt_or_ge (p) (195) with csplit11|csplit11
        ·rcases lt_or_ge (i) (1) with csplit3|csplit3
         ·linarith only[an,lit0,ma,csplit10,csplit11,csplit3]
         ·linarith only[un,ut,an,cz,we,au,lit0,xf,bad,gh,isrc,ma,csplit10,csplit3]
        ·rcases hv with hv|hv
         ·rcases lt_or_ge (k) (55) with csplit12|csplit12
          ·rcases lt_or_ge (((r-e)/2)) (22) with csplit13|csplit13
           ·linarith only[un,ut,ii,an,cz,stepR,we,au,xf,bad,gh,ma,csplit10,csplit11,csplit13]
           ·linarith only[en,stepR,ma,csplit10,csplit12,csplit13]
          ·linarith only[un,ut,ii,en,hv,we,au,lit0,xf,bad,cm,ma,csplit11,csplit12]
         ·linarith only[ut,ii,cz,hv,we,w2,fixed,lit0,xf,bad,gh,isrc,ma,csplit10]
       ·rcases lit10 with lit10|lit10|lit10|lit10
        ·linarith only[fixed,lit10]
        ·rcases lt_or_ge (p) (159) with csplit9|csplit9
         ·linarith only[nv,hiv,eu,we,lit0,lit10,lit2,gdiv,ma,csplit7,csplit9]
         ·rcases lt_or_ge (v) (1) with csplit14|csplit14
          ·rcases lt_or_ge (i) (1) with csplit3|csplit3
           ·linarith only[we,w5,lit10,lit2,gdiv,csplit7,csplit10,csplit3]
           ·linarith only[ut,eu,we,fixed,lit2,xf,bad,gdiv,cm,ma,csplit7,csplit9,csplit10,csplit14,csplit3]
          ·linarith only[hiv,we,w2,lit10,gdiv,csplit7,csplit10,csplit14]
        ·rcases lt_or_ge (v) (1) with csplit14|csplit14
         ·rcases lt_or_ge (i) (1) with csplit3|csplit3
          ·rcases lt_or_ge (e) (1) with csplit1|csplit1
           ·rcases lt_or_ge (w) (87) with csplit16|csplit16
            ·rcases lt_or_ge (p) (190) with csplit17|csplit17
             ·linarith only[we,lit10,lit2,gdiv,ma,csplit7,csplit3,csplit1,csplit16,csplit17]
             ·linarith only[ut,ii,we,fixed,lit2,xf,bad,gdiv,cm,ma,csplit7,csplit10,csplit14,csplit1,csplit17]
            ·linarith only[ut,ii,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit7,csplit14,csplit1,csplit16]
           ·linarith only[ut,we,w5,fixed,lit10,xf,bad,gdiv,cm,ma,csplit7,csplit10,csplit14,csplit3,csplit1]
          ·linarith only[ut,eu,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit7,csplit10,csplit14,csplit3]
         ·linarith only[ut,ii,we,w2,fixed,lit10,lit2,xf,bad,gdiv,cm,isrc,ma,csplit7,csplit14]
        ·rcases hv with hv|hv
         ·rcases lt_or_ge (i) (1) with csplit3|csplit3
          ·rcases lt_or_ge (e) (1) with csplit1|csplit1
           ·linarith only[ut,ii,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit7,csplit1,csplit10]
           ·rcases lt_or_ge (k) (54) with csplit19|csplit19
            ·linarith only[w5,gdiv,ma,csplit7,csplit3,csplit1,csplit10,csplit19]
            ·linarith only[ut,ii,hv,we,au,fixed,lit10,xf,bad,cm,ma,csplit1,csplit10,csplit19]
          ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit7,csplit3,csplit10]
         ·rcases lt_or_ge (v) (1) with csplit14|csplit14
          ·rcases lt_or_ge (i) (1) with csplit3|csplit3
           ·rcases lt_or_ge (e) (1) with csplit1|csplit1
            ·linarith only[hv,we,lit2,gdiv,csplit7,csplit1,csplit10]
            ·rcases lt_or_ge (k) (54) with csplit19|csplit19
             ·linarith only[hv,we,w5,gdiv,ma,csplit7,csplit3,csplit1,csplit19]
             ·linarith only[ut,ii,cz,hv,we,fixed,lit10,xf,bad,cm,ma,csplit14,csplit1,csplit19]
           ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit7,csplit14,csplit3]
          ·linarith only[ut,ii,hv,we,w2,fixed,lit10,xf,bad,gdiv,cm,isrc,ma,csplit7,csplit14]
      ·rcases lt_or_ge (e) (1) with csplit1|csplit1
       ·linarith only[ii,lit2,isrc,csplit1]
       ·rcases lt_or_ge (i) (1) with csplit3|csplit3
        ·rcases hv with hv|hv
         ·rcases lt_or_ge (k) (54) with csplit19|csplit19
          ·linarith only[nv,w2,w5,gdiv,ma,csplit7,csplit3,csplit1,csplit19]
          ·linarith only[ut,ii,an,hv,we,au,lit0,xf,bad,gdiv,cm,ma,csplit7,csplit1,csplit19]
         ·rcases lt_or_ge (v) (1) with csplit14|csplit14
          ·rcases lt_or_ge (k) (54) with csplit19|csplit19
           ·linarith only[hv,we,w5,gdiv,ma,csplit7,csplit3,csplit1,csplit19]
           ·linarith only[ut,ii,hv,we,fixed,lit0,xf,bad,gdiv,cm,ma,csplit7,csplit1,csplit14,csplit19]
          ·linarith only[ut,hv,we,w2,au,lit0,xf,bad,gdiv,cm,isrc,ma,csplit7,csplit1,csplit14]
        ·linarith only[hiv,eu,lit2,csplit3]
      ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit7]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (w) (86) with csplit10|csplit10
       ·rcases lt_or_ge (i) (1) with csplit3|csplit3
        ·rcases lt_or_ge (k) (54) with csplit19|csplit19
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·linarith only[nv,we,w2,w5,lit2,gdiv,ma,csplit7,csplit3,csplit19]
          ·linarith only[nv,w2,w5,lit2,gdiv,ma,csplit7,csplit3,csplit19]
          ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit7]
         ·rcases lt_or_ge (e) (1) with csplit1|csplit1
          ·rcases lt_or_ge (p) (215) with csplit20|csplit20
           ·linarith only[hv,we,lit0,gh,isrc,ma,csplit19,csplit1,csplit10,csplit20]
           ·rcases lt_or_ge (k) (55) with csplit12|csplit12
            ·rcases lt_or_ge (((r-e)/2)) (22) with csplit13|csplit13
             ·linarith only[an,stepR,we,gh,ma,csplit19,csplit1,csplit13]
             ·linarith only[en,stepR,ma,csplit10,csplit12,csplit13]
            ·linarith only[ut,ii,en,cz,hv,we,au,fixed,lit0,xf,bad,ma,csplit10,csplit12]
          ·linarith only[ut,ii,cz,hv,we,au,fixed,lit0,xf,bad,cm,ma,csplit19,csplit1]
        ·linarith only[un,ut,an,cz,we,au,lit0,xf,bad,gh,isrc,ma,csplit3,csplit10]
       ·rcases lt_or_ge (i) (1) with csplit3|csplit3
        ·rcases lt_or_ge (k) (54) with csplit19|csplit19
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·linarith only[nv,we,w2,w5,lit2,gdiv,ma,csplit7,csplit3,csplit19]
          ·linarith only[nv,w2,w5,lit2,gdiv,ma,csplit7,csplit3,csplit19]
          ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit7]
         ·linarith only[ut,ii,en,hv,we,fixed,lit0,xf,bad,gdiv,cm,ma,csplit7,csplit19,csplit10]
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·linarith only[fixed,lit10]
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·rcases lt_or_ge (p) (159) with csplit9|csplit9
           ·linarith only[hiv,eu,hv,we,lit0,lit10,lit2,gdiv,ma,csplit7,csplit9]
           ·linarith only[ut,eu,hv,we,fixed,lit2,xf,bad,gdiv,cm,ma,csplit7,csplit3,csplit9,csplit10]
          ·linarith only[eu,hv,lit2,csplit3]
          ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit7]
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit7,csplit10,csplit3]
          ·linarith only[eu,hv,lit2,csplit3]
          ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit7]
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit7,csplit3,csplit10]
          ·linarith only[eu,hv,lit2,csplit3]
          ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit7]
      ·rcases lt_or_ge (v) (1) with csplit14|csplit14
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·rcases lt_or_ge (i) (1) with csplit3|csplit3
         ·rcases lt_or_ge (k) (54) with csplit19|csplit19
          ·linarith only[hv,we,w5,lit2,gdiv,ma,csplit7,csplit3,csplit19]
          ·rcases lt_or_ge (e) (1) with csplit1|csplit1
           ·rcases lt_or_ge (w) (86) with csplit10|csplit10
            ·linarith only[ut,ii,cz,hv,we,fixed,lit0,xf,bad,gh,isrc,ma,csplit14,csplit10]
            ·linarith only[ut,ii,en,hv,we,fixed,lit0,xf,bad,cm,ma,csplit14,csplit19,csplit10]
           ·linarith only[ut,ii,cz,hv,we,fixed,lit0,xf,bad,cm,ma,csplit14,csplit19,csplit1]
         ·rcases lt_or_ge (p) (159) with csplit9|csplit9
          ·linarith only[hiv,eu,hv,we,lit0,lit2,gdiv,ma,csplit7,csplit3,csplit9]
          ·linarith only[ut,hiv,hv,we,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit7,csplit3,csplit9]
        ·rcases lt_or_ge (i) (1) with csplit3|csplit3
         ·rcases lt_or_ge (k) (54) with csplit19|csplit19
          ·linarith only[hv,we,w5,lit2,gdiv,ma,csplit7,csplit3,csplit14,csplit19]
          ·linarith only[ut,ii,cz,hv,we,fixed,lit0,lit2,xf,bad,cm,ma,csplit14,csplit19]
         ·linarith only[hiv,eu,lit2,csplit3]
        ·linarith only[ut,nv,en,hv,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit7]
       ·linarith only[ut,ii,hv,we,w2,fixed,lit0,xf,bad,gdiv,cm,isrc,ma,csplit7,csplit14]
    ·rcases lt_or_ge (u) (1) with csplit5|csplit5
     ·rcases lt_or_ge (i) (1) with csplit3|csplit3
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,xf,bad,gdiv,cm,ma,csplit3,csplit7]
       ·rcases lt_or_ge (w) (86) with csplit10|csplit10
        ·rcases hv with hv|hv
         ·rcases lt_or_ge ((T/4)) (24) with csplit23|csplit23
          ·linarith only[un,ii,an,en,cz,we,au,tu,fixed67,xf,bad,gh,ma,csplit10,csplit23]
          ·linarith only[un,ii,en,cz,hv,we,au,tu,floor,xf,bad,gh,ma,csplit10,csplit23]
         ·linarith only[ii,cz,hv,we,w2,floor,fixed67,xf,bad,gh,isrc,ma,csplit5,csplit10]
        ·rcases hv with hv|hv
         ·rcases lt_or_ge (k) (54) with csplit19|csplit19
          ·rcases lt_or_ge (((r-e)/2)) (22) with csplit13|csplit13
           ·linarith only[stepR,w5,gdiv,ma,csplit3,csplit7,csplit10,csplit19,csplit13]
           ·linarith only[en,stepR,w5,gdiv,ma,csplit3,csplit7,csplit19,csplit13]
          ·linarith only[un,ii,en,hv,we,au,floor,fixed67,xf,bad,cm,ma,csplit10,csplit19]
         ·rcases lt_or_ge (((r-e)/2)) (22) with csplit13|csplit13
          ·linarith only[eu,stepR,hv,we,w5,csplit3,csplit10,csplit13]
          ·linarith only[ii,en,stepR,hv,we,floor,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit5,csplit7,csplit13]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[ut,nv,we,w2,w5,fixed,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit7]
       ·rcases lt_or_ge ((T/4)) (25) with csplit24|csplit24
        ·rcases lt_or_ge (w) (87) with csplit16|csplit16
         ·linarith only[nv,we,w2,tu,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit5,csplit3,csplit7,csplit24,csplit16]
         ·linarith only[nv,we,w5,floor,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit5,csplit3,csplit7,csplit16]
        ·linarith only[nv,we,w2,au,tu,floor,xf,bad,gdiv,cm,isrc,ma,csplit5,csplit3,csplit7,csplit24]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[ut,fixed67,csplit5]
      ·rcases lt_or_ge (i) (1) with csplit3|csplit3
       ·rcases lt_or_ge ((T/4)) (21) with csplit22|csplit22
        ·rcases lt_or_ge (k) (54) with csplit19|csplit19
         ·linarith only[nv,we,w5,au,gdiv,isrc,ma,csplit5,csplit7,csplit3,csplit19]
         ·linarith only[ii,we,au,uv,tu,floor,fixed67,xf,bad,cm,isrc,ma,csplit5,csplit22,csplit19]
        ·rcases lt_or_ge (e) (1) with csplit1|csplit1
         ·rcases lt_or_ge (k) (54) with csplit19|csplit19
          ·linarith only[nv,en,we,w5,au,gdiv,ma,csplit5,csplit7,csplit3,csplit19]
          ·linarith only[ii,cz,we,au,floor,fixed67,xf,bad,cm,isrc,ma,csplit5,csplit1,csplit19]
         ·linarith only[we,w5,au,uv,tu,floor,xf,bad,gdiv,cm,ma,csplit5,csplit7,csplit3,csplit22,csplit1]
       ·linarith only[nv,we,w5,au,floor,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit5,csplit7,csplit3]
   ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,xf,bad,gdiv,cm,ma,csplit7]
  ·rcases lt_or_ge ((g/64)) (2) with csplit7|csplit7
   ·rcases fixed with fixed|fixed
    ·rcases lit0 with lit0|lit0|lit0
     ·linarith only[fixed,lit0]
     ·linarith only[ut,nv,en,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit7]
     ·linarith only[ut,nv,en,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit7]
    ·rcases lt_or_ge (u) (1) with csplit5|csplit5
     ·linarith only[nv,en,we,w2,w5,floor,fixed,lf,xf,bad,gdiv,cm,isrc,ma,csplit5,csplit7]
     ·linarith only[ii,en,we,w5,au,floor,fixed,lf,xf,bad,gdiv,cm,isrc,ma,csplit5,csplit7]
   ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,xf,bad,gdiv,cm,ma,csplit7]
  ·rcases first with first|first
   ·linarith only[ut,nv,en,we,w2,w5,au,floor,lf,xf,bad,cm,isrc,first,ma]
   ·linarith only[ut,nb,so,ii,nv,en,we,w2,w5,pn,au,lf,xf,bad,cm,first,ma]

theorem lowF64x72 : Eligible53 .f 64 ⟨100000128,100000128,-121817883,24809895,72049582,-96859397,-8677538,0,19029699,160231474,2145583,3680798,-49919357,0,3494984,1101748,1087807⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 rw[if_neg (by decide)]
 exact ⟨lowF64x72_zero,lowF64x72_far,lowF64x72_near,lowF64x72_main⟩

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

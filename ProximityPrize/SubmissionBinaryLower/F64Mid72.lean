import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace
set_option autoImplicit false
set_option maxHeartbeats 85000000
set_option maxRecDepth 9000

private theorem middleF64x72_zero:
 ∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 64 H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Mode53.f.zero H (k-r+w) z L xT yT →
  0≤Line53.price (⟨100000128,100000128,-114786647,24557144,66954154,-91511218,-7918825,0,17487100,98587966,1984353,5506694,-46778253,0,3239078,1220056,1005393⟩ : Line53) k r e w a 0 c b v i p T u z L xT yT 0:=by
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
  have bad:0≤ -1-((100000128)*(i-b)+(100000128)*b+(-114786647)*v+(24557144)*k+(66954154)*(r-u)+(-91511218)*e+(-7918825)*(w-u)+(17487100)*c+(1984353)*p+(5506694)*T+(3239078)*L+(1220056)*xT+(1005393)*yT):=by clear * - contra;omega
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
       ·linarith only[ut,hiv,rn,en,cz,hz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·linarith only[ut,rn,en,lim,cz,hz,lf,xf,bad,ez,ezr,erz,zeroC,zero67plus]
       ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus]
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
       ·linarith only[ut,hiv,rn,en,cz,hz,lf,xf,bad,ezr,erz,zeroC,za,zero67]
      ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
       ·linarith only[fixed,zero67plus]
       ·linarith only[un,ut,ii,lim,cz,lf,xf,bad,ez,ezr,payz,zeroC,zero67plus,zero67]
       ·linarith only[ut,ii,nv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·linarith only[ut,en,lim,cz,hz,fixed,lf,xf,bad,ez,ezr,erz,zeroC,zero67plus]
       ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus]
       ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,zero67]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,ezr,erz,zeroC]
     ·linarith only[ii,nv,rn,en,cz,tight,ur,floor,fixed67,lf,xf,bad,erz,zeroC]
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
   ·rcases lt_or_ge (((r-e)/2)) (8) with csplit1|csplit1
    ·linarith only[nv,stepR,ez,kwz,zeroC,csplit1]
    ·rcases fZ with fZ|fZ
     ·rcases lt_or_ge (w) (1) with csplit3|csplit3
      ·rcases lt_or_ge (e) (1) with csplit2|csplit2
       ·linarith only[ut,ii,cz,hv,pn,lf,xf,bad,kz,kwz,zeroC,fZ,csplit2]
       ·rcases lt_or_ge (((k-r+w)/16)) (-1) with csplit4|csplit4
        ·linarith only[ut,ii,cz,stepD,pn,uk,lf,xf,bad,ez,kz,kwz,zeroC,fZ,csplit4]
        ·linarith only[ut,ii,cz,stepR,stepD,hv,pn,lf,xf,bad,zeroC,fZ,csplit1,csplit2,csplit3,csplit4]
      ·linarith only[ut,nb,so,ii,nv,cz,pn,lf,xf,bad,ez,zeroC,fZ,csplit3]
     ·rcases lt_or_ge (u) (1) with csplit0|csplit0
      ·rcases lt_or_ge (e) (1) with csplit2|csplit2
       ·linarith only[ii,cz,hv,pn,lf,xf,bad,kz,kwz,zeroC,fZ,csplit0,csplit2]
       ·rcases lt_or_ge (((k-r+w)/16)) (-1) with csplit4|csplit4
        ·linarith only[nb,so,ii,cz,stepD,pn,uk,lf,xf,bad,ez,kwz,zeroC,fZ,csplit0,csplit4]
        ·rcases lt_or_ge ((T/4)) (1) with csplit5|csplit5
         ·linarith only[tu,fZ,csplit0,csplit5]
         ·linarith only[nb,so,ii,cz,stepR,stepD,hv,pn,tu,lf,xf,bad,ez,zeroC,csplit1,csplit0,csplit4,csplit5]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[fixed67,fZ]
       ·rcases lt_or_ge ((T/4)) (3) with csplit6|csplit6
        ·linarith only[ii,cz,stepR,hv,au,uk,tu,fixed67,lf,xf,bad,ez,zeroC,csplit1,csplit0,csplit6]
        ·rcases lt_or_ge (((k-r+w)/16)) (-1) with csplit4|csplit4
         ·linarith only[ii,cz,stepD,pn,uk,uv,tu,lf,xf,bad,ez,kz,kwz,zeroC,csplit6,csplit4]
         ·linarith only[ii,cz,stepR,stepD,hv,pn,uk,uv,tu,lf,xf,bad,ez,zeroC,csplit1,csplit6,csplit4]
   ·rcases fixed67 with fixed67|fixed67
    ·rcases fZ with fZ|fZ
     ·rcases neg with neg|neg
      ·linarith only[ut,nb,so,ii,cz,hv,neg,pn,au,lf,xf,bad,ez,zeroC]
      ·rcases vc with vc|vc
       ·rcases lt_or_ge (w) (-1) with csplit7|csplit7
        ·rcases lt_or_ge (((r-e)/2)) (8) with csplit1|csplit1
         ·linarith only[ii,nv,stepR,neg,ez,zeroC,csplit1]
         ·rcases lt_or_ge (e) (1) with csplit2|csplit2
          ·linarith only[ut,ii,cz,neg,vc,pn,lf,xf,bad,zeroC,fZ,csplit7,csplit2]
          ·rcases lt_or_ge (((k-r+w)/16)) (-1) with csplit4|csplit4
           ·linarith only[ut,ii,cz,stepD,neg,vc,pn,lf,xf,bad,ez,zeroC,fZ,csplit7,csplit4]
           ·linarith only[ut,ii,cz,stepR,stepD,vc,pn,lf,xf,bad,zeroC,fZ,csplit7,csplit1,csplit2,csplit4]
        ·rcases lt_or_ge (k) (2) with csplit8|csplit8
         ·linarith only[hv,csplit7,csplit8]
         ·linarith only[ut,ii,cz,vc,pn,lf,xf,bad,ez,zeroC,fZ,csplit7,csplit8]
       ·rcases vc2 with vc2|vc2|vc2
        ·linarith only[ut,ii,cz,hv,neg,vc,vc2,pn,lf,xf,bad,zeroC,fZ]
        ·linarith only[ut,nb,so,ii,cz,hv,vc2,pn,au,lf,xf,bad,ez,zeroC]
        ·linarith only[ut,ii,cz,hv,vc,vc2,pn,au,lf,xf,bad,ez,kz,zeroC]
     ·linarith only[fixed67,fZ]
    ·linarith only[ii,cz,hv,pn,au,fixed67,lf,xf,bad,ez,kz,kwz,zeroC]

private theorem middleF64x72_far:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 64 H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  Mode53.f.far H (k-r+w) G a k r w i xT yT →
  0≤Line53.price (⟨100000128,100000128,-114786647,24557144,66954154,-91511218,-7918825,0,17487100,98587966,1984353,5506694,-46778253,0,3239078,1220056,1005393⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have bad:0≤ -1-((100000128)*(i-b)+(100000128)*b+(-114786647)*v+(24557144)*k+(66954154)*(r-u)+(-91511218)*e+(-7918825)*(w-u)+(17487100)*c+(98587966)*e+(1984353)*p+(5506694)*T+(-46778253)*g+(3239078)*L+(1220056)*xT+(1005393)*yT):=by clear * - contra;omega
  rcases fy with fy|fy
  ·rcases fz with fz|fz|fz
   ·linarith only[fy,fz]
   ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,xf,bad,gh,fy,fz]
   ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,fy,fz]
  ·rcases ff with ff|ff
   ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,fy]
   ·linarith only[un,ut,nb,so,ii,hiv,cz,we,isrc,pn,au,lf,xf,bad,gh,ff,fy]

private theorem middleF64x72_near:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 64 H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near Mode53.f.spec G H a r w i L xT yT → 0≤Line53.price (⟨100000128,100000128,-114786647,24557144,66954154,-91511218,-7918825,0,17487100,98587966,1984353,5506694,-46778253,0,3239078,1220056,1005393⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have bad:0≤ -1-((100000128)*(i-b)+(100000128)*b+(-114786647)*v+(24557144)*k+(66954154)*(r-u)+(-91511218)*e+(-7918825)*(w-u)+(17487100)*c+(98587966)*e+(1984353)*p+(5506694)*T+(-46778253)*g+(3239078)*L+(1220056)*xT+(1005393)*yT):=by clear * - contra;omega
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
     ·linarith only[ut,nb,so,hiv,isrc,pn,au,uv,floor,bad,cm,nk,nm,ml,mx,mg,my,mz]
     ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
      ·linarith only[cm,cdiv,mz,csplit0]
      ·linarith only[un,ut,nb,so,ii,isrc,pn,ue,bad,cm,cdiv,nk,nm,mx,mg,my,csplit0]
   ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,bad,gh,nk,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,hiv,cz,isrc,pn,au,uv,floor,bad,gh,nk,nm,mx,mz]
   ·linarith only[ut,nb,so,ii,hiv,cz,isrc,pn,uv,bad,gh,nk,nm,ml,mx,mz]
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[ut,nb,so,hiv,isrc,pn,au,uv,floor,bad,cm,nk,nm,mg,my,mz]
     ·linarith only[ut,nb,so,hiv,isrc,pn,au,uv,floor,bad,cm,nk,nm,ml,mx,mg,my,mz]
    ·rcases lt_or_ge ((g/64)) (2) with csplit1|csplit1
     ·linarith only[un,ut,nb,so,ii,rn,isrc,pn,ue,bad,gdiv,cm,nk,mg,mz,csplit1]
     ·rcases my with my|my
      ·linarith only[gdiv,my,csplit1]
      ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
       ·linarith only[gdiv,cm,cdiv,csplit1,csplit0]
       ·linarith only[un,ut,nb,so,ii,rn,isrc,pn,ue,bad,cm,cdiv,nk,mx,mg,my,csplit0]

private theorem middleF64x72_main:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 64 H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → Mode53.f.main H (k-r+w) G L xT yT →
  0≤Line53.price (⟨100000128,100000128,-114786647,24557144,66954154,-91511218,-7918825,0,17487100,98587966,1984353,5506694,-46778253,0,3239078,1220056,1005393⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have bad:0≤ -1-((100000128)*(i-b)+(100000128)*b+(-114786647)*v+(24557144)*k+(66954154)*(r-u)+(-91511218)*e+(-7918825)*(w-u)+(17487100)*c+(98587966)*e+(1984353)*p+(5506694)*T+(-46778253)*g+(3239078)*L+(1220056)*xT+(1005393)*yT):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases first with first|first
   ·linarith only[first,ma]
   ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,cm,first,ma]
  ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,bad,gh,ma]
  ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,lf,bad,gh,ma]
  ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,xf,bad,gh,ma]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (k) (36) with csplit0|csplit0
    ·rcases lt_or_ge (i) (1) with csplit1|csplit1
     ·linarith only[nb,so,nv,an,we,gh,ma,csplit0,csplit1]
     ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,lf,xf,bad,gh,isrc,ma,csplit1]
    ·linarith only[un,ut,ii,en,cz,hv,we,pn,au,lf,xf,bad,gh,ma,csplit0]
   ·linarith only[ut,nb,so,ii,cz,hv,we,pn,au,lf,xf,bad,gh,isrc,ma]
  ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,bad,gh,ma]
  ·rcases lt_or_ge (k) (42) with csplit2|csplit2
   ·rcases lt_or_ge (i) (1) with csplit1|csplit1
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit2,csplit1]
    ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,lf,bad,gh,isrc,ma,csplit1]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (((r-e)/2)) (23) with csplit3|csplit3
      ·linarith only[ut,ii,an,cz,stepR,hv,we,pn,au,lf,bad,gh,ma,csplit2,csplit3]
      ·linarith only[ut,nb,so,ii,en,stepR,hv,we,pn,au,fixed,lf,bad,cm,ma,csplit3]
     ·rcases lt_or_ge (u) (1) with csplit4|csplit4
      ·rcases lt_or_ge ((T/4)) (1) with csplit5|csplit5
       ·linarith only[ii,en,hv,we,pn,au,tu,fixed,lf,bad,cm,ma,csplit2,csplit4,csplit5]
       ·linarith only[un,ii,en,cz,hv,we,pn,au,tu,lf,bad,gh,ma,csplit2,csplit5]
      ·linarith only[ut,nb,so,ii,nv,en,cz,we,pn,au,lf,bad,gh,ma,csplit4]
    ·linarith only[ut,nb,so,ii,cz,hv,we,pn,au,lf,bad,gh,isrc,ma]
  ·rcases lt_or_ge ((g/64)) (2) with csplit6|csplit6
   ·rcases lt_or_ge (u) (1) with csplit4|csplit4
    ·rcases fixed67 with fixed67|fixed67
     ·rcases lit0 with lit0|lit0|lit0
      ·linarith only[fixed67,lit0]
      ·rcases fixed with fixed|fixed
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·rcases lt_or_ge (w) (86) with csplit8|csplit8
         ·rcases hv with hv|hv
          ·rcases lt_or_ge (p) (195) with csplit9|csplit9
           ·rcases lt_or_ge (i) (1) with csplit1|csplit1
            ·linarith only[an,lit0,ma,csplit8,csplit9,csplit1]
            ·linarith only[un,ut,cz,hv,we,au,lit0,xf,bad,gh,isrc,ma,csplit8,csplit1]
           ·rcases lt_or_ge (k) (55) with csplit10|csplit10
            ·rcases lt_or_ge (((r-e)/2)) (22) with csplit11|csplit11
             ·linarith only[un,ut,ii,cz,stepR,hv,we,au,xf,bad,gh,ma,csplit8,csplit9,csplit11]
             ·linarith only[en,stepR,ma,csplit8,csplit10,csplit11]
            ·linarith only[un,ut,ii,en,hv,we,au,lit0,xf,bad,cm,ma,csplit9,csplit10]
          ·linarith only[ut,ii,cz,hv,we,w2,lit0,xf,bad,gh,isrc,ma,csplit4,csplit8]
         ·rcases lit10 with lit10|lit10|lit10|lit10
          ·linarith only[fixed,lit10]
          ·rcases lt_or_ge (p) (159) with csplit7|csplit7
           ·linarith only[nv,hiv,eu,we,lit0,lit10,lit2,gdiv,ma,csplit6,csplit7]
           ·rcases lt_or_ge (v) (1) with csplit12|csplit12
            ·rcases lt_or_ge (i) (1) with csplit1|csplit1
             ·linarith only[we,w5,lit10,lit2,gdiv,csplit6,csplit8,csplit1]
             ·linarith only[ut,eu,we,lit2,xf,bad,gdiv,cm,ma,csplit4,csplit6,csplit7,csplit8,csplit12,csplit1]
            ·linarith only[hiv,we,w2,lit10,gdiv,csplit6,csplit8,csplit12]
          ·rcases lt_or_ge (v) (1) with csplit12|csplit12
           ·rcases lt_or_ge (i) (1) with csplit1|csplit1
            ·rcases lt_or_ge (e) (1) with csplit13|csplit13
             ·linarith only[ut,ii,we,lit10,lit2,xf,bad,gdiv,cm,ma,csplit4,csplit6,csplit8,csplit12,csplit13]
             ·linarith only[ut,we,w5,lit10,xf,bad,gdiv,cm,ma,csplit4,csplit6,csplit8,csplit12,csplit1,csplit13]
            ·linarith only[ut,eu,we,lit10,lit2,xf,bad,gdiv,cm,ma,csplit4,csplit6,csplit8,csplit12,csplit1]
           ·linarith only[ut,ii,eu,we,w2,lit10,lit2,xf,bad,gdiv,cm,ma,csplit4,csplit6,csplit12]
          ·rcases hv with hv|hv
           ·rcases lt_or_ge (i) (1) with csplit1|csplit1
            ·rcases lt_or_ge (e) (1) with csplit13|csplit13
             ·linarith only[ut,ii,hv,we,lit10,lit2,xf,bad,gdiv,cm,ma,csplit4,csplit6,csplit13,csplit8]
             ·rcases lt_or_ge (k) (54) with csplit14|csplit14
              ·linarith only[w5,gdiv,ma,csplit6,csplit1,csplit13,csplit8,csplit14]
              ·linarith only[ut,ii,eu,hv,we,au,lit10,xf,bad,cm,ma,csplit4,csplit8,csplit14]
            ·linarith only[ut,eu,hv,we,lit10,lit2,xf,bad,gdiv,cm,ma,csplit4,csplit6,csplit1,csplit8]
           ·rcases lt_or_ge (v) (1) with csplit12|csplit12
            ·rcases lt_or_ge (i) (1) with csplit1|csplit1
             ·rcases lt_or_ge (e) (1) with csplit13|csplit13
              ·linarith only[ut,ii,hv,we,lit10,lit2,xf,bad,gdiv,cm,ma,csplit4,csplit6,csplit12,csplit13]
              ·linarith only[hv,we,w5,gdiv,csplit6,csplit1,csplit13,csplit8]
             ·linarith only[ut,eu,hv,we,lit10,lit2,xf,bad,gdiv,cm,ma,csplit4,csplit6,csplit12,csplit1]
            ·linarith only[ut,ii,eu,hv,we,w2,au,lit10,xf,bad,gdiv,cm,ma,csplit6,csplit12]
        ·rcases lt_or_ge (e) (1) with csplit13|csplit13
         ·linarith only[ii,lit2,isrc,csplit13]
         ·rcases lt_or_ge (i) (1) with csplit1|csplit1
          ·rcases hv with hv|hv
           ·rcases lt_or_ge (k) (54) with csplit14|csplit14
            ·linarith only[nv,w2,w5,gdiv,ma,csplit6,csplit1,csplit13,csplit14]
            ·linarith only[ut,ii,an,hv,we,au,lit0,xf,bad,gdiv,cm,ma,csplit6,csplit13,csplit14]
           ·rcases lt_or_ge (v) (1) with csplit12|csplit12
            ·rcases lt_or_ge (k) (54) with csplit14|csplit14
             ·linarith only[hv,we,w5,gdiv,ma,csplit6,csplit1,csplit13,csplit14]
             ·linarith only[ut,ii,hv,we,lit0,xf,bad,gdiv,cm,ma,csplit4,csplit6,csplit13,csplit12,csplit14]
            ·linarith only[ut,ii,hv,we,w2,au,lit0,xf,bad,gdiv,cm,ma,csplit6,csplit13,csplit12]
          ·linarith only[hiv,eu,lit2,csplit1]
        ·linarith only[ut,nv,en,we,w2,w5,lit2,xf,bad,gdiv,cm,isrc,ma,csplit4,csplit6]
       ·linarith only[nv,en,we,w2,w5,fixed,lit0,xf,bad,gdiv,cm,isrc,ma,csplit4,csplit6]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (k) (54) with csplit14|csplit14
        ·rcases lt_or_ge (i) (1) with csplit1|csplit1
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed67,lit2]
          ·linarith only[nv,we,w2,w5,lit2,gdiv,ma,csplit6,csplit1,csplit14]
          ·linarith only[nv,w2,w5,lit2,gdiv,ma,csplit6,csplit1,csplit14]
          ·linarith only[ut,nv,en,we,w2,w5,lit2,xf,bad,gdiv,cm,isrc,ma,csplit4,csplit6]
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed67,lit2]
          ·rcases lit10 with lit10|lit10|lit10|lit10
           ·linarith only[fixed67,lit10]
           ·rcases lt_or_ge (p) (159) with csplit7|csplit7
            ·linarith only[hiv,eu,hv,we,lit0,lit10,lit2,gdiv,ma,csplit6,csplit7]
            ·rcases lt_or_ge (w) (86) with csplit8|csplit8
             ·linarith only[un,ut,eu,cz,hv,we,au,lit0,xf,bad,gh,ma,csplit1,csplit8]
             ·linarith only[ut,eu,hv,we,lit2,xf,bad,gdiv,cm,ma,csplit4,csplit6,csplit1,csplit7,csplit8]
           ·rcases lt_or_ge (w) (86) with csplit8|csplit8
            ·linarith only[un,ut,ii,cz,hv,we,au,lit0,lit10,xf,bad,gh,ma,csplit8]
            ·linarith only[ut,eu,hv,we,lit10,lit2,xf,bad,gdiv,cm,ma,csplit4,csplit6,csplit8,csplit1]
           ·rcases lt_or_ge (w) (86) with csplit8|csplit8
            ·linarith only[un,ut,ii,eu,cz,hv,we,au,lit10,xf,bad,gh,ma,csplit8]
            ·linarith only[ut,eu,hv,we,lit10,lit2,xf,bad,gdiv,cm,ma,csplit4,csplit6,csplit1,csplit8]
          ·linarith only[eu,hv,lit2,csplit1]
          ·linarith only[ut,nv,en,we,w2,w5,lit2,xf,bad,gdiv,cm,isrc,ma,csplit4,csplit6]
        ·linarith only[ut,ii,eu,cz,hv,we,au,lit0,xf,bad,cm,ma,csplit4,csplit14]
       ·rcases lt_or_ge (v) (1) with csplit12|csplit12
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed67,lit2]
         ·rcases lt_or_ge (i) (1) with csplit1|csplit1
          ·rcases lt_or_ge (k) (54) with csplit14|csplit14
           ·linarith only[hv,we,w5,lit2,gdiv,ma,csplit6,csplit1,csplit14]
           ·linarith only[ut,ii,eu,cz,hv,we,lit0,xf,bad,cm,ma,csplit4,csplit12,csplit14]
          ·rcases lt_or_ge (p) (159) with csplit7|csplit7
           ·linarith only[hiv,eu,hv,we,lit0,lit2,gdiv,ma,csplit6,csplit1,csplit7]
           ·linarith only[ut,hiv,eu,hv,we,lit2,xf,bad,gdiv,cm,ma,csplit4,csplit6,csplit1,csplit7]
         ·rcases lt_or_ge (i) (1) with csplit1|csplit1
          ·rcases lt_or_ge (k) (54) with csplit14|csplit14
           ·linarith only[hv,we,w5,lit2,gdiv,ma,csplit6,csplit1,csplit12,csplit14]
           ·linarith only[ut,ii,eu,cz,hv,we,lit0,xf,bad,cm,ma,csplit4,csplit12,csplit14]
          ·linarith only[hiv,eu,lit2,csplit1]
         ·linarith only[ut,nv,en,hv,w2,w5,lit2,xf,bad,gdiv,cm,isrc,ma,csplit4,csplit6]
        ·linarith only[ut,ii,eu,hv,we,w2,au,lit0,xf,bad,gdiv,cm,ma,csplit6,csplit12]
     ·linarith only[ii,nv,en,we,w2,w5,floor,fixed67,xf,bad,gdiv,cm,ma,csplit4,csplit6]
    ·rcases fixed with fixed|fixed
     ·linarith only[ut,fixed,csplit4]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[ut,fixed67,csplit4]
      ·linarith only[ii,we,w5,au,uv,floor,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit4,csplit6]
   ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,xf,bad,gdiv,cm,ma,csplit6]
  ·rcases lt_or_ge (u) (1) with csplit4|csplit4
   ·rcases lt_or_ge ((g/64)) (2) with csplit6|csplit6
    ·linarith only[ut,nv,hiv,we,w2,au,floor,lf,xf,bad,gdiv,cm,isrc,ma,csplit4,csplit6]
    ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,xf,bad,gdiv,cm,ma,csplit6]
   ·rcases lt_or_ge ((g/64)) (2) with csplit6|csplit6
    ·linarith only[ut,hiv,we,w5,au,uv,floor,lf,xf,bad,gdiv,cm,isrc,ma,csplit4,csplit6]
    ·linarith only[ut,nb,so,ii,nv,en,we,pn,au,lf,xf,bad,gdiv,cm,ma,csplit4,csplit6]
  ·rcases first with first|first
   ·linarith only[ut,nv,hiv,we,w2,w5,au,floor,lf,xf,bad,cm,isrc,first,ma]
   ·linarith only[ut,nb,so,ii,nv,en,we,w2,w5,pn,au,lf,xf,bad,cm,first,ma]

theorem middleF64x72 : Eligible53 .f 64 ⟨100000128,100000128,-114786647,24557144,66954154,-91511218,-7918825,0,17487100,98587966,1984353,5506694,-46778253,0,3239078,1220056,1005393⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 rw[if_neg (by decide)]
 exact ⟨middleF64x72_zero,middleF64x72_far,middleF64x72_near,middleF64x72_main⟩

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

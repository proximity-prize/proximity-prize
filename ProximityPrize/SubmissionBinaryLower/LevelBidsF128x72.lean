import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.PoleRules72

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace
set_option autoImplicit false
set_option maxHeartbeats 85000000
set_option maxRecDepth 9000


private theorem fresh128v2_zero:
 ∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 128 H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Mode53.f.zero H (k-r+w) z L xT yT →
  (4*(k-r+w)= -H → -H≤xT ∨ 0≤yT) →
  0≤Line53.price (⟨1000001000,1000001000,-1168806147,239870309,709926899,-949796928,-74696315,0,157801632,1474473855,22110835,32789365,-493699534,0,37999374,20530391,9337038⟩ : Line53) k r e w a 0 c b v i p T u z L xT yT 0:=by
  intro k r e w a H c b v i p T u z L xT yT h lev div zero cost pole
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
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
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
  have pole72:4*(k-r+w)≤ -256∨0≤4*(k-r+w)∨ -128≤xT∨0≤yT:=by clear * - div pole;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  have zeroC:k-r+w=0∧0≤L∧0≤xT∧0≤yT∨128≤4*(k-r+w)∧ -9*4*(k-r+w)≤yT∨4*(k-r+w)≤ -128∧11*4*(k-r+w)≤yT:=by clear * - cost;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-1168806147)*v+(239870309)*k+(709926899)*(r-u)+(-949796928)*e+(-74696315)*(w-u)+(157801632)*c+(22110835)*p+(32789365)*T+(37999374)*L+(20530391)*xT+(9337038)*yT):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,ii,rn,hs,cz,gap,pn,bad,ezr,zeroC]
   ·linarith only[un,ut,ii,nv,cz,gap,pn,bad,ezr,erz,zeroC]
  ·rcases gap with gap|gap
   ·rcases fixed with fixed|fixed
    ·rcases payz with payz|payz|payz
     ·linarith only[ut,nv,en,cz,hz,tight,pn,fixed,lf,xf,bad,ez,payz,zeroC]
     ·linarith only[nv,hiv,rn,en,cz,tight,fixed,lf,xf,bad,ezr,erz,payz,zeroC]
     ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
      ·linarith only[fixed,zero67plus]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,ii,lim,cz,gap,lf,xf,bad,ez,ezr,payz,zeroC,zero67]
       ·linarith only[ut,ii,en,lim,cz,uv,lf,xf,bad,ez,ezr,zeroC,zero67plus,zero67]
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
      ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,ez,ezr,erz,zeroC,zero67plus]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,ez,ezr,erz,zeroC,zero67plus]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,ezr,erz,zeroC]
     ·linarith only[nv,hiv,rn,en,cz,tight,floor,fixed67,lf,xf,bad,ezr,erz,zeroC]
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
       ·linarith only[un,ut,ii,lim,cz,hv,gap,lf,xf,bad,ezr,erz,zeroC,zero67]
       ·linarith only[un,ut,ii,lim,cz,hv,gap,lf,xf,bad,ezr,erz,zeroC,zero67]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[ii,nv,rn,cz,tight,gap,fixed,fixed67,lf,xf,bad,ezr,erz,zeroC]
      ·linarith only[un,ii,nv,an,cz,gap,floor,fixed67,lf,xf,bad,ezr,erz,zeroC]
    ·rcases fixed with fixed|fixed
     ·rcases large with large|large
      ·linarith only[nv,en,hv,tight,gap,large,ez,zeroC]
      ·rcases payz with payz|payz|payz
       ·linarith only[nv,en,hv,tight,gap,ez,payz,zeroC]
       ·linarith only[ii,nv,rn,cz,tight,gap,fixed,lf,xf,bad,ezr,erz,payz,zeroC]
       ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
        ·linarith only[fixed,zero67]
        ·linarith only[un,ii,nv,rn,cz,hv,lf,xf,bad,large,ezr,payz,zeroC,zero67]
        ·rcases vc with vc|vc
         ·linarith only[un,ut,ii,cz,hv,gap,vc,lf,xf,bad,ezr,zeroC,zero67]
         ·linarith only[ut,ii,en,cz,hv,vc,lf,xf,bad,ezr,erz,zeroC,zero67]
        ·linarith only[un,ut,ii,nv,cz,hv,gap,lf,xf,bad,ezr,zeroC,zero67]
        ·rcases vc with vc|vc
         ·linarith only[ut,cz,hv,tight,gap,vc,au,lf,xf,bad,ez,erz,zeroC,zero67]
         ·linarith only[ut,ii,en,cz,hv,vc,au,lf,xf,bad,erz,zeroC,zero67]
        ·rcases vc with vc|vc
         ·linarith only[un,ut,ii,cz,hv,gap,vc,lf,xf,bad,ezr,erz,zeroC,zero67]
         ·linarith only[ut,ii,en,cz,hv,vc,lf,xf,bad,ezr,erz,zeroC,zero67]
        ·rcases vc with vc|vc
         ·linarith only[un,ut,ii,cz,hv,gap,vc,lf,xf,bad,ezr,erz,zeroC,zero67]
         ·linarith only[ut,ii,en,cz,hv,vc,lf,xf,bad,ezr,erz,zeroC,zero67]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[ii,nv,rn,cz,tight,gap,fixed,fixed67,lf,xf,bad,ezr,erz,zeroC]
      ·linarith only[un,ii,nv,cz,hv,gap,floor,fixed67,lf,xf,bad,ezr,erz,zeroC]
  ·rcases pole72 with pole72|pole72|pole72|pole72
   ·linarith only[ut,ii,cz,pn,au,uk,uv,floor,lf,xf,bad,pole72,ez,kwz,zeroC]
   ·linarith only[pole72,zeroC]
   ·linarith only[ut,ii,nv,cz,pn,uk,uv,lf,bad,pole72,ez,kwz,zeroC]
   ·linarith only[ut,ii,cz,pn,au,uk,uv,floor,lf,xf,bad,pole72,ez,kwz,zeroC]

private theorem fresh128v2_far:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 128 H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  Mode53.f.far H (k-r+w) G a k r w i xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-1168806147,239870309,709926899,-949796928,-74696315,0,157801632,1474473855,22110835,32789365,-493699534,0,37999374,20530391,9337038⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have fy:4*(k-r+w)≤ -128∧11*4*(k-r+w)-1920≤yT∨0≤4*(k-r+w)∧ -1920≤yT:=by clear * - fyp;omega
  have fz:0≤k-r+w∨a+2*g≤k+2*w∨2*g+r-i≤2*k+2*w:=by clear * - fzp;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-1168806147)*v+(239870309)*k+(709926899)*(r-u)+(-949796928)*e+(-74696315)*(w-u)+(157801632)*c+(1474473855)*e+(22110835)*p+(32789365)*T+(-493699534)*g+(37999374)*L+(20530391)*xT+(9337038)*yT):=by clear * - contra;omega
  rcases fy with fy|fy
  ·rcases fz with fz|fz|fz
   ·linarith only[fy,fz]
   ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,xf,bad,gh,fy,fz]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,fy,fz]
  ·rcases ff with ff|ff
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,fy]
   ·linarith only[ut,nb,so,ii,an,en,cz,we,isrc,pn,au,lf,xf,bad,gh,ff,fy]

private theorem fresh128v2_near:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 128 H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near Mode53.f.spec G H a r w i L xT yT → 0≤Line53.price (⟨1000001000,1000001000,-1168806147,239870309,709926899,-949796928,-74696315,0,157801632,1474473855,22110835,32789365,-493699534,0,37999374,20530391,9337038⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have gdiv:g=128*(g/128):=by clear * - hg;omega
  have cdiv:c=256*(c/256)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have mg:M≤4*g-128∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=128∨ -768+5*M≤yT:=by clear * - my0;omega
  have mz:256≤g∨M≤128∧ -1280≤yT∨M≤256∧256≤L∧0≤xT∧ -256≤yT∨M≤384∧256≤L∧128≤xT∧768≤yT∨512≤L∧384≤xT∧3840≤yT:=by
   rcases step with q|q
   ·exact .inr (mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-1168806147)*v+(239870309)*k+(709926899)*(r-u)+(-949796928)*e+(-74696315)*(w-u)+(157801632)*c+(1474473855)*e+(22110835)*p+(32789365)*T+(-493699534)*g+(37999374)*L+(20530391)*xT+(9337038)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,ii,rn,hs,an,en,cz,pn,au,bad,nw,nm,ml,mx,my,mz]
   ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,bad,gh,nw,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,bad,gh,nw,nm,mx,mz]
   ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,bad,gh,nw,nm,ml,mx,mz]
   ·linarith only[nb,so,rn,an,en,cz,isrc,pn,au,floor,bad,rb,cm,nw,nm,ml,mx,mz]
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·rcases mg with mg|mg
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nk,nm,ml,mx,mg,my,mz]
     ·rcases lt_or_ge ((c/256)) (1) with csplit0|csplit0
      ·linarith only[cm,cdiv,mz,csplit0]
      ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,cm,cdiv,nk,nm,mx,mg,my,csplit0]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nk,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nk,nm,mx,mz]
   ·linarith only[ut,nb,so,ii,en,cz,isrc,pn,uv,bad,gh,nk,nm,ml,mx,mz]
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nk,nm,mg,my,mz]
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nk,nm,ml,mx,mg,my,mz]
    ·rcases lt_or_ge ((g/128)) (2) with csplit1|csplit1
     ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,gdiv,cm,nk,mg,mz,csplit1]
     ·rcases my with my|my
      ·linarith only[gdiv,my,csplit1]
      ·rcases lt_or_ge ((c/256)) (1) with csplit0|csplit0
       ·linarith only[gdiv,cm,cdiv,csplit1,csplit0]
       ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,cm,cdiv,nk,nm,mx,mg,my,csplit0]

private theorem fresh128v2_main:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 128 H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → Mode53.f.main H (k-r+w) G L xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-1168806147,239870309,709926899,-949796928,-74696315,0,157801632,1474473855,22110835,32789365,-493699534,0,37999374,20530391,9337038⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  change g=128 → 7*128≤4*(k-r+w) → (4*(k-r+w)=7*128 ∧ -9*128≤yT)∨8*128≤4*(k-r+w) at se
  simp only[Mode53.spec,pSpec45] at rest
  unfold Main at one
  simp only[Mode53.spec,pSpec45] at one
  have step:=h.step gh
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have gdiv:g=128*(g/128):=by clear * - hg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  have first:g=128∨ -768≤yT:=by clear * - rest step;omega
  have ma:256≤g∨4*(k-r+w)=0∧0≤L∧ -128≤xT∧ -1280≤yT∨4*(k-r+w)=128∧0≤xT∧ -384≤yT∨4*(k-r+w)=256∧0≤L∧0≤yT∨4*(k-r+w)=384∧ -1664≤yT∨4*(k-r+w)=512∧0≤L∧ -128≤xT∧ -256≤yT∨4*(k-r+w)=640∧0≤xT∧ -384≤yT∨4*(k-r+w)=768∧0≤L∧ -1536≤yT∨4*(k-r+w)=896∧ -1152≤yT∨1024≤4*(k-r+w)∧ -1920≤yT:=by
   rcases step with q|q
   ·right
    have vals: 4*(k-r+w)=0∧0≤L∧ -128≤xT∧ -1280≤yT ∨ 4*(k-r+w)=128∧0≤xT∧ -384≤yT ∨ 4*(k-r+w)=256∧0≤L∧0≤yT ∨ 4*(k-r+w)=384∧ -1664≤yT ∨ 4*(k-r+w)=512∧0≤L∧ -128≤xT∧ -256≤yT ∨ 4*(k-r+w)=640∧0≤xT∧ -384≤yT ∨ 4*(k-r+w)=768∧0≤L∧ -1536≤yT ∨ 7*128≤4*(k-r+w)∧ -15*128≤yT := by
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
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-1168806147)*v+(239870309)*k+(709926899)*(r-u)+(-949796928)*e+(-74696315)*(w-u)+(157801632)*c+(1474473855)*e+(22110835)*p+(32789365)*T+(-493699534)*g+(37999374)*L+(20530391)*xT+(9337038)*yT):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases first with first|first
   ·linarith only[first,ma]
   ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,cm,first,ma]
  ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,bad,gh,ma]
  ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,lf,bad,gh,ma]
  ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,xf,bad,gh,ma]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (k) (72) with csplit0|csplit0
    ·rcases lt_or_ge (w) (141) with csplit1|csplit1
     ·linarith only[an,we,gh,ma,csplit0,csplit1]
     ·rcases first with first|first
      ·rcases lt_or_ge (i) (1) with csplit2|csplit2
       ·rcases lt_or_ge (u) (1) with csplit3|csplit3
        ·rcases lt_or_ge (k) (71) with csplit4|csplit4
         ·linarith only[nb,so,nv,csplit1,csplit2,csplit4]
         ·linarith only[ut,ii,en,hv,pn,lf,xf,bad,cm,first,ma,csplit1,csplit3,csplit4]
        ·linarith only[ut,nb,so,ii,nv,en,cz,we,pn,au,lf,xf,bad,gh,ma,csplit3]
       ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,lf,xf,bad,gh,isrc,ma,csplit2]
      ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,lf,xf,bad,gh,first,ma]
    ·linarith only[un,ut,ii,en,cz,hv,we,pn,au,lf,xf,bad,gh,ma,csplit0]
   ·linarith only[ut,nb,so,ii,cz,hv,we,pn,au,lf,xf,bad,gh,isrc,ma]
  ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,bad,gh,ma]
  ·rcases lt_or_ge (w) (167) with csplit5|csplit5
   ·linarith only[un,ut,ii,an,cz,we,pn,au,lf,bad,gh,isrc,ma,csplit5]
   ·rcases lt_or_ge ((g/128)) (2) with csplit6|csplit6
    ·rcases lt_or_ge (u) (1) with csplit3|csplit3
     ·linarith only[ut,nb,so,nv,en,pn,lf,bad,gdiv,cm,isrc,ma,csplit5,csplit6,csplit3]
     ·linarith only[ut,nb,so,ii,nv,en,cz,we,pn,au,lf,bad,gh,ma,csplit3]
    ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,bad,gdiv,cm,ma,csplit6]
  ·rcases lt_or_ge ((g/128)) (2) with csplit6|csplit6
   ·rcases lt_or_ge (u) (1) with csplit3|csplit3
    ·rcases lit0 with lit0|lit0|lit0
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[fixed67,lit0]
      ·rcases lt_or_ge (k) (107) with csplit11|csplit11
       ·rcases lt_or_ge (i) (1) with csplit2|csplit2
        ·linarith only[nv,w2,w5,gdiv,isrc,ma,csplit6,csplit11,csplit2]
        ·rcases lt_or_ge ((T/4)) (46) with csplit12|csplit12
         ·linarith only[nv,we,w2,w5,tu,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit6,csplit2,csplit12]
         ·rcases lt_or_ge (w) (172) with csplit9|csplit9
          ·linarith only[nv,an,we,w2,au,floor,fixed67,xf,bad,cm,isrc,ma,csplit2,csplit9]
          ·linarith only[hiv,we,w5,tu,floor,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit6,csplit2,csplit12,csplit9]
       ·rcases lt_or_ge ((T/4)) (42) with csplit8|csplit8
        ·rcases lt_or_ge (w) (172) with csplit9|csplit9
         ·linarith only[un,ii,we,w2,au,tu,fixed67,xf,bad,cm,isrc,ma,csplit8,csplit9,csplit11]
         ·linarith only[ii,we,w2,tu,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit6,csplit8,csplit9,csplit11]
        ·rcases lt_or_ge (w) (171) with csplit10|csplit10
         ·linarith only[un,ii,an,en,cz,we,au,floor,fixed67,xf,bad,gh,ma,csplit10]
         ·rcases hv with hv|hv
          ·rcases lt_or_ge ((T/4)) (44) with csplit15|csplit15
           ·linarith only[ii,en,hv,we,tu,fixed67,xf,bad,gdiv,cm,ma,csplit3,csplit6,csplit11,csplit10,csplit15]
           ·linarith only[ii,en,hv,we,tu,floor,xf,bad,gdiv,cm,ma,csplit3,csplit6,csplit11,csplit10,csplit15]
          ·rcases tv with tv|tv
           ·linarith only[un,tu,tv,csplit8]
           ·rcases lt_or_ge ((T/4)) (44) with csplit15|csplit15
            ·linarith only[ii,en,hv,we,tu,tv,fixed67,xf,bad,gdiv,cm,ma,csplit3,csplit6,csplit11,csplit15]
            ·linarith only[ii,en,cz,hv,we,tu,tv,floor,xf,bad,gh,ma,csplit3,csplit11,csplit15]
     ·rcases fixed with fixed|fixed
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases hv with hv|hv
        ·rcases lt_or_ge (e) (1) with csplit13|csplit13
         ·rcases lt_or_ge (w) (171) with csplit10|csplit10
          ·linarith only[un,ut,ii,en,cz,we,au,lit0,xf,bad,gh,isrc,ma,csplit10]
          ·rcases lit10 with lit10|lit10|lit10|lit10
           ·linarith only[fixed,lit10]
           ·rcases lt_or_ge (p) (400) with csplit16|csplit16
            ·linarith only[nv,we,lit0,lit10,lit2,gdiv,isrc,ma,csplit6,csplit13,csplit16]
            ·linarith only[ut,ii,hv,we,lit2,xf,bad,gdiv,cm,ma,csplit3,csplit6,csplit13,csplit16,csplit10]
           ·linarith only[ut,ii,hv,we,lit10,lit2,xf,bad,gdiv,cm,ma,csplit3,csplit6,csplit13,csplit10]
           ·linarith only[ut,ii,hv,we,lit10,lit2,xf,bad,gdiv,cm,ma,csplit3,csplit6,csplit13,csplit10]
         ·rcases lt_or_ge (i) (1) with csplit2|csplit2
          ·linarith only[ut,nv,w2,w5,au,lit0,xf,bad,gdiv,cm,ma,csplit3,csplit6,csplit13,csplit2]
          ·rcases lt_or_ge (w) (172) with csplit9|csplit9
           ·rcases lt_or_ge (p) (374) with csplit17|csplit17
            ·linarith only[nv,hiv,an,lit0,ma,csplit9,csplit17]
            ·linarith only[ut,nv,we,w2,au,lit2,xf,bad,cm,ma,csplit13,csplit2,csplit9,csplit17]
           ·linarith only[ut,eu,hv,we,lit0,lit2,xf,bad,gdiv,cm,ma,csplit3,csplit6,csplit2,csplit9]
        ·rcases lt_or_ge (i) (1) with csplit2|csplit2
         ·rcases lt_or_ge (e) (1) with csplit13|csplit13
          ·rcases lt_or_ge (p) (400) with csplit16|csplit16
           ·linarith only[hv,we,lit0,lit2,gdiv,ma,csplit6,csplit2,csplit13,csplit16]
           ·linarith only[ut,ii,hv,we,lit2,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit6,csplit13,csplit16]
          ·linarith only[ut,hv,we,w2,w5,lit0,xf,bad,gdiv,cm,ma,csplit3,csplit6,csplit2,csplit13]
         ·linarith only[ut,hiv,eu,hv,we,lit0,lit2,xf,bad,gdiv,cm,ma,csplit3,csplit6,csplit2]
       ·rcases hv with hv|hv
        ·rcases lt_or_ge (i) (1) with csplit2|csplit2
         ·rcases lt_or_ge (e) (1) with csplit13|csplit13
          ·linarith only[ii,hv,lit2,csplit13]
          ·linarith only[ut,nv,w2,w5,au,lit0,xf,bad,gdiv,cm,ma,csplit3,csplit6,csplit2,csplit13]
         ·linarith only[eu,hv,lit2,csplit2]
        ·rcases lt_or_ge (i) (1) with csplit2|csplit2
         ·rcases lt_or_ge (e) (1) with csplit13|csplit13
          ·linarith only[ii,lit2,isrc,csplit13]
          ·linarith only[ut,hv,we,w2,w5,lit0,xf,bad,gdiv,cm,ma,csplit3,csplit6,csplit2,csplit13]
         ·linarith only[hiv,eu,lit2,csplit2]
       ·linarith only[ut,nv,en,we,w2,w5,lit2,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit6]
      ·linarith only[nv,en,we,w2,w5,fixed,lit0,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit6]
     ·rcases fixed with fixed|fixed
      ·rcases hv with hv|hv
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·rcases lt_or_ge (i) (1) with csplit2|csplit2
         ·rcases lt_or_ge (e) (1) with csplit13|csplit13
          ·rcases lt_or_ge (w) (171) with csplit10|csplit10
           ·linarith only[ut,ii,an,en,cz,we,w2,au,lit0,xf,bad,gh,ma,csplit10]
           ·linarith only[ut,ii,hv,we,lit0,lit2,xf,bad,gdiv,cm,ma,csplit3,csplit6,csplit13,csplit10]
          ·rcases lt_or_ge (k) (107) with csplit11|csplit11
           ·linarith only[nv,w2,w5,gdiv,ma,csplit6,csplit2,csplit13,csplit11]
           ·linarith only[ut,ii,cz,hv,we,au,lit0,xf,bad,cm,ma,csplit3,csplit13,csplit11]
         ·rcases lt_or_ge (w) (172) with csplit9|csplit9
          ·rcases lt_or_ge (p) (374) with csplit17|csplit17
           ·linarith only[hiv,an,eu,w2,lit0,lit2,ma,csplit9,csplit17]
           ·linarith only[ut,an,we,w2,au,lit2,xf,bad,cm,isrc,ma,csplit2,csplit9,csplit17]
          ·linarith only[ut,eu,hv,we,lit0,lit2,xf,bad,gdiv,cm,ma,csplit3,csplit6,csplit2,csplit9]
        ·rcases lt_or_ge (i) (1) with csplit2|csplit2
         ·rcases lt_or_ge (e) (1) with csplit13|csplit13
          ·linarith only[ii,hv,lit2,csplit13]
          ·rcases lt_or_ge (k) (107) with csplit11|csplit11
           ·linarith only[nv,w2,w5,gdiv,ma,csplit6,csplit2,csplit13,csplit11]
           ·linarith only[ut,ii,cz,hv,we,au,lit0,xf,bad,cm,ma,csplit3,csplit13,csplit11]
         ·linarith only[eu,hv,lit2,csplit2]
        ·linarith only[ut,nv,en,we,w2,w5,lit2,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit6]
       ·rcases lt_or_ge (v) (1) with csplit18|csplit18
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases lt_or_ge (i) (1) with csplit2|csplit2
          ·rcases lt_or_ge (e) (1) with csplit13|csplit13
           ·linarith only[ut,ii,hv,we,lit0,lit2,xf,bad,gdiv,cm,ma,csplit3,csplit6,csplit18,csplit13]
           ·linarith only[ut,hv,we,w5,lit0,xf,bad,gdiv,cm,ma,csplit3,csplit6,csplit2,csplit18,csplit13]
          ·linarith only[ut,hiv,eu,hv,we,lit0,lit2,xf,bad,gdiv,cm,ma,csplit3,csplit6,csplit2]
         ·rcases lt_or_ge (i) (1) with csplit2|csplit2
          ·rcases lt_or_ge (e) (1) with csplit13|csplit13
           ·linarith only[ii,lit2,csplit18,csplit13]
           ·linarith only[ut,hv,we,w5,lit0,xf,bad,gdiv,cm,ma,csplit3,csplit6,csplit2,csplit18,csplit13]
          ·linarith only[hiv,eu,lit2,csplit2]
         ·linarith only[ut,nv,en,hv,w2,w5,lit2,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit6]
        ·linarith only[ut,ii,hv,we,w2,lit0,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit6,csplit18]
      ·linarith only[nv,en,we,w2,w5,fixed,lit0,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit6]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[ut,fixed67,csplit3]
     ·rcases lt_or_ge ((T/4)) (43) with csplit20|csplit20
      ·rcases lt_or_ge (k) (107) with csplit11|csplit11
       ·linarith only[nv,we,w5,au,tu,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit6,csplit20,csplit11]
       ·linarith only[ii,we,au,uv,tu,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit6,csplit20,csplit11]
      ·rcases lt_or_ge (i) (1) with csplit2|csplit2
       ·rcases lt_or_ge (e) (1) with csplit13|csplit13
        ·rcases lt_or_ge (k) (107) with csplit11|csplit11
         ·linarith only[nv,en,we,w5,au,gdiv,ma,csplit3,csplit6,csplit2,csplit11]
         ·rcases lt_or_ge ((T/4)) (44) with csplit15|csplit15
          ·rcases lt_or_ge (w) (173) with csplit21|csplit21
           ·rcases lt_or_ge (((r-e)/2)) (44) with csplit22|csplit22
            ·linarith only[nv,stepR,we,au,gh,ma,csplit3,csplit13,csplit11,csplit22]
            ·linarith only[ii,en,stepR,we,au,tu,fixed67,xf,bad,cm,isrc,ma,csplit3,csplit15,csplit21,csplit22]
           ·linarith only[ii,we,au,tu,floor,xf,bad,cm,isrc,ma,csplit3,csplit20,csplit13,csplit11,csplit21]
          ·linarith only[ii,cz,we,au,tu,floor,xf,bad,gh,isrc,ma,csplit3,csplit13,csplit11,csplit15]
        ·linarith only[we,w5,au,uv,tu,floor,xf,bad,gdiv,cm,ma,csplit3,csplit6,csplit20,csplit2,csplit13]
       ·linarith only[nv,we,w5,au,floor,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit6,csplit2]
   ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,xf,bad,gdiv,cm,ma,csplit6]
  ·rcases lt_or_ge (u) (1) with csplit3|csplit3
   ·rcases lt_or_ge ((g/128)) (2) with csplit6|csplit6
    ·linarith only[ut,nv,en,we,w2,au,floor,lf,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit6]
    ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,xf,bad,gdiv,cm,ma,csplit6]
   ·rcases lt_or_ge ((g/128)) (2) with csplit6|csplit6
    ·linarith only[ut,ii,en,we,w5,au,floor,lf,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit6]
    ·linarith only[ut,nb,so,ii,nv,en,we,pn,au,lf,xf,bad,gdiv,cm,ma,csplit3,csplit6]
  ·rcases first with first|first
   ·linarith only[ut,nv,en,we,w2,w5,au,floor,lf,xf,bad,cm,isrc,first,ma]
   ·linarith only[ut,nb,so,ii,nv,en,we,w2,w5,pn,au,lf,xf,bad,cm,first,ma]

theorem fresh128v2 : EligibleF72 128 ⟨1000001000,1000001000,-1168806147,239870309,709926899,-949796928,-74696315,0,157801632,1474473855,22110835,32789365,-493699534,0,37999374,20530391,9337038⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 exact ⟨fresh128v2_zero,fresh128v2_far,fresh128v2_near,fresh128v2_main⟩

private theorem fresh128v8_zero:
 ∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 128 H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Mode53.f.zero H (k-r+w) z L xT yT →
  (4*(k-r+w)= -H → -H≤xT ∨ 0≤yT) →
  0≤Line53.price (⟨1000001000,1000001000,-1108867145,233904400,668098695,-902002815,-70957416,0,150118653,1108867765,20388997,29715881,-468044020,0,36617918,18619593,8857128⟩ : Line53) k r e w a 0 c b v i p T u z L xT yT 0:=by
  intro k r e w a H c b v i p T u z L xT yT h lev div zero cost pole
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
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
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
  have pole72:4*(k-r+w)≤ -256∨0≤4*(k-r+w)∨ -128≤xT∨0≤yT:=by clear * - div pole;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  have zeroC:k-r+w=0∧0≤L∧0≤xT∧0≤yT∨128≤4*(k-r+w)∧ -9*4*(k-r+w)≤yT∨4*(k-r+w)≤ -128∧11*4*(k-r+w)≤yT:=by clear * - cost;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-1108867145)*v+(233904400)*k+(668098695)*(r-u)+(-902002815)*e+(-70957416)*(w-u)+(150118653)*c+(20388997)*p+(29715881)*T+(36617918)*L+(18619593)*xT+(8857128)*yT):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,ii,rn,hs,cz,gap,pn,bad,ezr,zeroC]
   ·linarith only[un,ut,ii,nv,cz,gap,pn,bad,ezr,erz,zeroC]
  ·rcases gap with gap|gap
   ·rcases fixed with fixed|fixed
    ·rcases payz with payz|payz|payz
     ·linarith only[ut,nv,en,cz,hz,tight,pn,fixed,lf,xf,bad,ez,payz,zeroC]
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
    ·rcases fixed with fixed|fixed
     ·rcases large with large|large
      ·linarith only[nv,en,hv,tight,gap,large,ez,zeroC]
      ·rcases payz with payz|payz|payz
       ·linarith only[nv,en,hv,tight,gap,ez,payz,zeroC]
       ·linarith only[ii,nv,rn,cz,tight,gap,fixed,lf,xf,bad,ezr,erz,payz,zeroC]
       ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
        ·linarith only[fixed,zero67]
        ·linarith only[un,ii,nv,rn,cz,hv,lf,xf,bad,large,ezr,payz,zeroC,zero67]
        ·rcases vc with vc|vc
         ·linarith only[un,ut,ii,cz,hv,gap,vc,lf,xf,bad,ezr,zeroC,zero67]
         ·linarith only[ut,ii,en,cz,hv,vc,lf,xf,bad,ezr,erz,zeroC,zero67]
        ·linarith only[un,ut,ii,nv,cz,hv,gap,lf,xf,bad,ezr,zeroC,zero67]
        ·rcases vc with vc|vc
         ·linarith only[ut,cz,hv,tight,gap,vc,au,lf,xf,bad,ez,erz,zeroC,zero67]
         ·linarith only[ut,ii,en,cz,hv,vc,au,lf,xf,bad,erz,zeroC,zero67]
        ·linarith only[un,ut,ii,nv,cz,hv,gap,lf,xf,bad,ezr,erz,zeroC,zero67]
        ·linarith only[un,ut,ii,nv,cz,hv,gap,lf,xf,bad,ezr,erz,zeroC,zero67]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[ii,nv,rn,cz,tight,gap,fixed,fixed67,lf,xf,bad,ezr,erz,zeroC]
      ·linarith only[un,ii,nv,cz,hv,gap,floor,fixed67,lf,xf,bad,ezr,erz,zeroC]
  ·rcases pole72 with pole72|pole72|pole72|pole72
   ·linarith only[ut,ii,cz,pn,au,uk,uv,floor,lf,xf,bad,pole72,ez,kwz,zeroC]
   ·linarith only[pole72,zeroC]
   ·linarith only[ut,ii,nv,cz,pn,uk,uv,lf,bad,pole72,ez,kwz,zeroC]
   ·linarith only[ut,ii,cz,pn,au,uk,uv,floor,lf,xf,bad,pole72,ez,kwz,zeroC]

private theorem fresh128v8_far:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 128 H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  Mode53.f.far H (k-r+w) G a k r w i xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-1108867145,233904400,668098695,-902002815,-70957416,0,150118653,1108867765,20388997,29715881,-468044020,0,36617918,18619593,8857128⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have fy:4*(k-r+w)≤ -128∧11*4*(k-r+w)-1920≤yT∨0≤4*(k-r+w)∧ -1920≤yT:=by clear * - fyp;omega
  have fz:0≤k-r+w∨a+2*g≤k+2*w∨2*g+r-i≤2*k+2*w:=by clear * - fzp;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-1108867145)*v+(233904400)*k+(668098695)*(r-u)+(-902002815)*e+(-70957416)*(w-u)+(150118653)*c+(1108867765)*e+(20388997)*p+(29715881)*T+(-468044020)*g+(36617918)*L+(18619593)*xT+(8857128)*yT):=by clear * - contra;omega
  rcases fy with fy|fy
  ·rcases fz with fz|fz|fz
   ·linarith only[fy,fz]
   ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,lf,xf,bad,gh,fy,fz]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,fy,fz]
  ·rcases ff with ff|ff
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,fy]
   ·linarith only[un,ut,nb,so,ii,cz,we,isrc,pn,au,floor,lf,xf,bad,gh,ff,fy]

private theorem fresh128v8_near:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 128 H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near Mode53.f.spec G H a r w i L xT yT → 0≤Line53.price (⟨1000001000,1000001000,-1108867145,233904400,668098695,-902002815,-70957416,0,150118653,1108867765,20388997,29715881,-468044020,0,36617918,18619593,8857128⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have gdiv:g=128*(g/128):=by clear * - hg;omega
  have cdiv:c=256*(c/256)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have mg:M≤4*g-128∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=128∨ -768+5*M≤yT:=by clear * - my0;omega
  have mz:256≤g∨M≤128∧ -1280≤yT∨M≤256∧256≤L∧0≤xT∧ -256≤yT∨M≤384∧256≤L∧128≤xT∧768≤yT∨512≤L∧384≤xT∧3840≤yT:=by
   rcases step with q|q
   ·exact .inr (mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-1108867145)*v+(233904400)*k+(668098695)*(r-u)+(-902002815)*e+(-70957416)*(w-u)+(150118653)*c+(1108867765)*e+(20388997)*p+(29715881)*T+(-468044020)*g+(36617918)*L+(18619593)*xT+(8857128)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,ii,rn,hs,an,en,cz,pn,au,bad,nw,nm,ml,mx,my,mz]
   ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,bad,gh,nw,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,bad,gh,nw,nm,mx,mz]
   ·linarith only[ut,nb,so,ii,nv,an,en,cz,pn,au,bad,gh,nw,nm,ml,mx,mz]
   ·linarith only[nb,so,rn,an,en,cz,isrc,pn,au,floor,bad,rb,cm,nw,nm,ml,mx,mz]
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·rcases mg with mg|mg
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nk,nm,ml,mx,mg,my,mz]
     ·rcases lt_or_ge ((c/256)) (1) with csplit0|csplit0
      ·linarith only[cm,cdiv,mz,csplit0]
      ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,cm,cdiv,nk,nm,mx,mg,my,csplit0]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nk,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nk,nm,mx,mz]
   ·linarith only[ut,nb,so,ii,en,cz,isrc,pn,uv,bad,gh,nk,nm,ml,mx,mz]
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nk,nm,mg,my,mz]
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nk,nm,ml,mx,mg,my,mz]
    ·rcases lt_or_ge ((g/128)) (2) with csplit1|csplit1
     ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,gdiv,cm,nk,mg,mz,csplit1]
     ·rcases my with my|my
      ·linarith only[gdiv,my,csplit1]
      ·rcases lt_or_ge ((c/256)) (1) with csplit0|csplit0
       ·linarith only[gdiv,cm,cdiv,csplit1,csplit0]
       ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,cm,cdiv,nk,mx,mg,my,csplit0]

private theorem fresh128v8_main:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 128 H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → Mode53.f.main H (k-r+w) G L xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-1108867145,233904400,668098695,-902002815,-70957416,0,150118653,1108867765,20388997,29715881,-468044020,0,36617918,18619593,8857128⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  change g=128 → 7*128≤4*(k-r+w) → (4*(k-r+w)=7*128 ∧ -9*128≤yT)∨8*128≤4*(k-r+w) at se
  simp only[Mode53.spec,pSpec45] at rest
  unfold Main at one
  simp only[Mode53.spec,pSpec45] at one
  have step:=h.step gh
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have gdiv:g=128*(g/128):=by clear * - hg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  have first:g=128∨ -768≤yT:=by clear * - rest step;omega
  have ma:256≤g∨4*(k-r+w)=0∧0≤L∧ -128≤xT∧ -1280≤yT∨4*(k-r+w)=128∧0≤xT∧ -384≤yT∨4*(k-r+w)=256∧0≤L∧0≤yT∨4*(k-r+w)=384∧ -1664≤yT∨4*(k-r+w)=512∧0≤L∧ -128≤xT∧ -256≤yT∨4*(k-r+w)=640∧0≤xT∧ -384≤yT∨4*(k-r+w)=768∧0≤L∧ -1536≤yT∨4*(k-r+w)=896∧ -1152≤yT∨1024≤4*(k-r+w)∧ -1920≤yT:=by
   rcases step with q|q
   ·right
    have vals: 4*(k-r+w)=0∧0≤L∧ -128≤xT∧ -1280≤yT ∨ 4*(k-r+w)=128∧0≤xT∧ -384≤yT ∨ 4*(k-r+w)=256∧0≤L∧0≤yT ∨ 4*(k-r+w)=384∧ -1664≤yT ∨ 4*(k-r+w)=512∧0≤L∧ -128≤xT∧ -256≤yT ∨ 4*(k-r+w)=640∧0≤xT∧ -384≤yT ∨ 4*(k-r+w)=768∧0≤L∧ -1536≤yT ∨ 7*128≤4*(k-r+w)∧ -15*128≤yT := by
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
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-1108867145)*v+(233904400)*k+(668098695)*(r-u)+(-902002815)*e+(-70957416)*(w-u)+(150118653)*c+(1108867765)*e+(20388997)*p+(29715881)*T+(-468044020)*g+(36617918)*L+(18619593)*xT+(8857128)*yT):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases first with first|first
   ·linarith only[first,ma]
   ·linarith only[ut,nb,so,ii,nv,an,en,we,w2,pn,au,lf,xf,bad,cm,first,ma]
  ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,bad,gh,ma]
  ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,lf,bad,gh,ma]
  ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,xf,bad,gh,ma]
  ·rcases lt_or_ge (k) (73) with csplit0|csplit0
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (w) (141) with csplit1|csplit1
     ·linarith only[un,ut,ii,en,cz,hv,we,pn,au,lf,xf,bad,gh,ma,csplit1]
     ·rcases first with first|first
      ·rcases lt_or_ge (i) (1) with csplit2|csplit2
       ·rcases lt_or_ge (u) (1) with csplit3|csplit3
        ·rcases lt_or_ge (k) (71) with csplit4|csplit4
         ·linarith only[nb,so,nv,csplit1,csplit2,csplit4]
         ·linarith only[ut,ii,en,hv,pn,lf,xf,bad,cm,first,ma,csplit1,csplit3,csplit4]
        ·linarith only[ut,nb,so,ii,nv,en,cz,we,pn,au,lf,xf,bad,gh,ma,csplit3]
       ·rcases lt_or_ge (w) (142) with csplit5|csplit5
        ·linarith only[un,ut,an,cz,we,pn,au,lf,xf,bad,gh,isrc,ma,csplit2,csplit5]
        ·linarith only[ut,nb,so,nv,cz,we,pn,au,lf,xf,bad,cm,isrc,ma,csplit2,csplit5]
      ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,lf,xf,bad,gh,first,ma]
    ·linarith only[hv,we,gh,ma,csplit0]
   ·linarith only[un,ut,ii,hiv,cz,we,pn,au,lf,xf,bad,gh,isrc,ma,csplit0]
  ·linarith only[ut,nb,so,ii,nv,an,en,cz,we,pn,au,bad,gh,ma]
  ·rcases lt_or_ge (w) (167) with csplit6|csplit6
   ·linarith only[un,ut,ii,an,cz,we,pn,au,lf,bad,gh,isrc,ma,csplit6]
   ·rcases lt_or_ge ((g/128)) (2) with csplit7|csplit7
    ·rcases lt_or_ge (i) (1) with csplit2|csplit2
     ·rcases lt_or_ge (u) (1) with csplit3|csplit3
      ·linarith only[ut,nb,so,nv,pn,lf,bad,gdiv,cm,isrc,ma,csplit6,csplit7,csplit2,csplit3]
      ·linarith only[ut,nb,so,ii,nv,en,cz,we,pn,au,lf,bad,gh,ma,csplit3]
     ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,lf,bad,isrc,ma,csplit6,csplit2]
    ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,bad,gdiv,cm,ma,csplit7]
  ·rcases lt_or_ge ((g/128)) (2) with csplit7|csplit7
   ·rcases lt_or_ge (u) (1) with csplit3|csplit3
    ·rcases lit0 with lit0|lit0|lit0
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[fixed67,lit0]
      ·rcases lt_or_ge (k) (107) with csplit12|csplit12
       ·rcases lt_or_ge (i) (1) with csplit2|csplit2
        ·linarith only[nv,w2,w5,gdiv,isrc,ma,csplit7,csplit12,csplit2]
        ·rcases lt_or_ge ((T/4)) (46) with csplit13|csplit13
         ·rcases lt_or_ge (w) (172) with csplit10|csplit10
          ·linarith only[nv,an,we,w2,au,tu,fixed67,xf,bad,cm,isrc,ma,csplit2,csplit13,csplit10]
          ·linarith only[nv,we,w5,tu,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit7,csplit2,csplit13,csplit10]
         ·rcases lt_or_ge (w) (172) with csplit10|csplit10
          ·rcases lt_or_ge ((T/4)) (47) with csplit14|csplit14
           ·linarith only[nv,an,we,w2,au,tu,fixed67,xf,bad,cm,isrc,ma,csplit2,csplit10,csplit14]
           ·linarith only[nv,an,we,w2,au,tu,floor,xf,bad,cm,isrc,ma,csplit2,csplit10,csplit14]
          ·linarith only[hiv,we,w5,tu,floor,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit7,csplit2,csplit13,csplit10]
       ·rcases lt_or_ge ((T/4)) (42) with csplit9|csplit9
        ·rcases lt_or_ge (w) (172) with csplit10|csplit10
         ·linarith only[un,ii,we,w2,au,tu,fixed67,xf,bad,cm,isrc,ma,csplit9,csplit10,csplit12]
         ·linarith only[ii,en,we,w5,tu,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit7,csplit9,csplit10]
        ·rcases lt_or_ge (w) (171) with csplit11|csplit11
         ·rcases lt_or_ge ((T/4)) (45) with csplit15|csplit15
          ·linarith only[un,ii,an,cz,we,au,tu,fixed67,xf,bad,gh,isrc,ma,csplit15,csplit11]
          ·rcases hv with hv|hv
           ·linarith only[un,ii,en,cz,hv,we,au,tu,floor,xf,bad,gh,ma,csplit15,csplit11]
           ·linarith only[ii,hv,we,w2,tu,floor,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit7,csplit12,csplit15]
         ·rcases tv with tv|tv
          ·linarith only[un,tu,tv,csplit9]
          ·linarith only[ii,en,we,tv,floor,fixed67,xf,bad,gdiv,cm,ma,csplit3,csplit7,csplit12,csplit11]
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·rcases fixed with fixed|fixed
       ·linarith only[fixed,lit2]
       ·linarith only[nv,en,we,w2,w5,fixed,lit0,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit7]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (e) (1) with csplit16|csplit16
        ·rcases lt_or_ge (w) (171) with csplit11|csplit11
         ·linarith only[un,ut,ii,en,cz,hv,we,au,lit0,xf,bad,gh,ma,csplit11]
         ·linarith only[ut,ii,hv,we,lit0,lit2,xf,bad,gdiv,cm,ma,csplit3,csplit7,csplit16,csplit11]
        ·rcases lt_or_ge (i) (1) with csplit2|csplit2
         ·rcases lt_or_ge (k) (107) with csplit12|csplit12
          ·linarith only[nv,w2,w5,gdiv,ma,csplit7,csplit16,csplit2,csplit12]
          ·linarith only[ut,ii,an,hv,we,au,lit0,xf,bad,gdiv,cm,ma,csplit7,csplit16,csplit12]
         ·rcases lt_or_ge (w) (172) with csplit10|csplit10
          ·rcases lt_or_ge (p) (374) with csplit17|csplit17
           ·linarith only[nv,hiv,an,lit0,ma,csplit10,csplit17]
           ·linarith only[ut,nv,we,w2,au,lit2,xf,bad,cm,ma,csplit16,csplit2,csplit10,csplit17]
          ·linarith only[ut,eu,hv,we,lit0,lit2,xf,bad,gdiv,cm,ma,csplit3,csplit7,csplit2,csplit10]
       ·rcases lt_or_ge (i) (1) with csplit2|csplit2
        ·rcases lt_or_ge (e) (1) with csplit16|csplit16
         ·linarith only[ut,ii,hv,we,lit0,lit2,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit7,csplit16]
         ·linarith only[ut,hv,we,w2,w5,lit0,xf,bad,gdiv,cm,ma,csplit3,csplit7,csplit2,csplit16]
        ·linarith only[ut,hiv,eu,hv,we,lit0,lit2,xf,bad,gdiv,cm,ma,csplit3,csplit7,csplit2]
      ·rcases lt_or_ge (e) (1) with csplit16|csplit16
       ·linarith only[ii,lit2,isrc,csplit16]
       ·rcases lt_or_ge (i) (1) with csplit2|csplit2
        ·rcases hv with hv|hv
         ·rcases lt_or_ge (k) (107) with csplit12|csplit12
          ·linarith only[nv,w2,w5,gdiv,ma,csplit7,csplit2,csplit16,csplit12]
          ·linarith only[ut,ii,an,hv,we,au,lit0,xf,bad,gdiv,cm,ma,csplit7,csplit16,csplit12]
         ·linarith only[ut,hv,we,w2,w5,lit0,xf,bad,gdiv,cm,ma,csplit3,csplit7,csplit2,csplit16]
        ·linarith only[hiv,eu,lit2,csplit2]
      ·linarith only[ut,nv,en,we,w2,w5,lit2,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit7]
     ·rcases fixed with fixed|fixed
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (k) (107) with csplit12|csplit12
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases lt_or_ge (i) (1) with csplit2|csplit2
          ·linarith only[nv,we,w2,w5,lit2,gdiv,ma,csplit7,csplit2,csplit12]
          ·rcases lt_or_ge (w) (172) with csplit10|csplit10
           ·rcases lt_or_ge (p) (374) with csplit17|csplit17
            ·linarith only[hiv,an,eu,w2,lit0,lit2,ma,csplit10,csplit17]
            ·linarith only[ut,an,we,w2,au,lit2,xf,bad,cm,isrc,ma,csplit2,csplit10,csplit17]
           ·linarith only[ut,eu,hv,we,lit0,lit2,xf,bad,gdiv,cm,ma,csplit3,csplit7,csplit2,csplit10]
         ·rcases lt_or_ge (i) (1) with csplit2|csplit2
          ·linarith only[nv,w2,w5,lit2,gdiv,ma,csplit7,csplit2,csplit12]
          ·linarith only[eu,hv,lit2,csplit2]
         ·linarith only[ut,nv,en,we,w2,w5,lit2,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit7]
        ·linarith only[ut,ii,eu,cz,hv,we,au,lit0,xf,bad,cm,ma,csplit3,csplit12]
       ·rcases lt_or_ge (v) (1) with csplit18|csplit18
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases lt_or_ge (i) (1) with csplit2|csplit2
          ·rcases lt_or_ge (k) (107) with csplit12|csplit12
           ·linarith only[hv,we,w5,lit2,gdiv,ma,csplit7,csplit2,csplit12]
           ·linarith only[ut,ii,eu,cz,hv,we,lit0,xf,bad,cm,ma,csplit3,csplit18,csplit12]
          ·linarith only[ut,hiv,eu,hv,we,lit0,lit2,xf,bad,gdiv,cm,ma,csplit3,csplit7,csplit2]
         ·rcases lt_or_ge (i) (1) with csplit2|csplit2
          ·rcases lt_or_ge (k) (107) with csplit12|csplit12
           ·linarith only[hv,we,w5,lit2,gdiv,ma,csplit7,csplit2,csplit18,csplit12]
           ·linarith only[ut,ii,eu,cz,hv,we,lit0,xf,bad,cm,ma,csplit3,csplit18,csplit12]
          ·linarith only[hiv,eu,lit2,csplit2]
         ·linarith only[ut,nv,en,hv,w2,w5,lit2,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit7]
        ·linarith only[ut,ii,eu,hv,we,w2,au,lit0,xf,bad,gdiv,cm,ma,csplit7,csplit18]
      ·linarith only[nv,en,we,w2,w5,fixed,lit0,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit7]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[ut,fixed67,csplit3]
     ·rcases lt_or_ge ((T/4)) (43) with csplit20|csplit20
      ·rcases lt_or_ge (k) (107) with csplit12|csplit12
       ·linarith only[nv,we,w5,au,tu,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit7,csplit20,csplit12]
       ·linarith only[ii,we,au,uv,tu,floor,fixed67,xf,bad,cm,isrc,ma,csplit3,csplit20,csplit12]
      ·rcases lt_or_ge (i) (1) with csplit2|csplit2
       ·rcases lt_or_ge (e) (1) with csplit16|csplit16
        ·rcases lt_or_ge (k) (107) with csplit12|csplit12
         ·linarith only[nv,en,we,w5,au,gdiv,ma,csplit3,csplit7,csplit2,csplit12]
         ·linarith only[ii,cz,we,au,floor,fixed67,xf,bad,cm,isrc,ma,csplit3,csplit16,csplit12]
        ·linarith only[we,w5,au,uv,tu,floor,xf,bad,gdiv,cm,ma,csplit3,csplit7,csplit20,csplit2,csplit16]
       ·linarith only[nv,we,w5,au,floor,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit7,csplit2]
   ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,xf,bad,gdiv,cm,ma,csplit7]
  ·rcases lt_or_ge (u) (1) with csplit3|csplit3
   ·rcases lt_or_ge ((g/128)) (2) with csplit7|csplit7
    ·linarith only[ut,nv,en,we,w2,au,floor,lf,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit7]
    ·linarith only[ut,nb,so,ii,nv,an,en,we,pn,au,lf,xf,bad,gdiv,cm,ma,csplit7]
   ·rcases lt_or_ge ((g/128)) (2) with csplit7|csplit7
    ·linarith only[ut,ii,we,w5,au,uv,floor,lf,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit7]
    ·linarith only[ut,nb,so,ii,nv,en,we,pn,au,lf,xf,bad,gdiv,cm,ma,csplit3,csplit7]
  ·rcases first with first|first
   ·linarith only[ut,nv,en,we,w2,w5,au,floor,lf,xf,bad,cm,isrc,first,ma]
   ·linarith only[ut,nb,so,ii,nv,en,we,w2,w5,pn,au,lf,xf,bad,cm,first,ma]

theorem fresh128v8 : EligibleF72 128 ⟨1000001000,1000001000,-1108867145,233904400,668098695,-902002815,-70957416,0,150118653,1108867765,20388997,29715881,-468044020,0,36617918,18619593,8857128⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 exact ⟨fresh128v8_zero,fresh128v8_far,fresh128v8_near,fresh128v8_main⟩

private theorem fresh128v10_zero:
 ∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 128 H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Mode53.f.zero H (k-r+w) z L xT yT →
  (4*(k-r+w)= -H → -H≤xT ∨ 0≤yT) →
  0≤Line53.price (⟨1000001000,986142325,-1097277484,237802266,657805803,-895607790,-68259939,0,142353587,120,20034542,45266828,-459789488,0,36282124,20192746,8469435⟩ : Line53) k r e w a 0 c b v i p T u z L xT yT 0:=by
  intro k r e w a H c b v i p T u z L xT yT h lev div zero cost pole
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
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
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
  have pole72:4*(k-r+w)≤ -256∨0≤4*(k-r+w)∨ -128≤xT∨0≤yT:=by clear * - div pole;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  have zeroC:k-r+w=0∧0≤L∧0≤xT∧0≤yT∨128≤4*(k-r+w)∧ -9*4*(k-r+w)≤yT∨4*(k-r+w)≤ -128∧11*4*(k-r+w)≤yT:=by clear * - cost;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(986142325)*b+(-1097277484)*v+(237802266)*k+(657805803)*(r-u)+(-895607790)*e+(-68259939)*(w-u)+(142353587)*c+(20034542)*p+(45266828)*T+(36282124)*L+(20192746)*xT+(8469435)*yT):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,so,ii,rn,hs,cz,gap,pn,bad,ezr,zeroC]
   ·linarith only[un,ut,bi,ii,nv,cz,gap,pn,bad,ezr,erz,zeroC]
  ·rcases gap with gap|gap
   ·rcases fixed with fixed|fixed
    ·rcases payz with payz|payz|payz
     ·linarith only[ut,bi,nv,en,cz,hz,tight,pn,fixed,lf,xf,bad,ez,payz,zeroC]
     ·linarith only[bi,nv,hiv,rn,en,cz,tight,fixed,lf,xf,bad,ezr,erz,payz,zeroC]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[un,ut,bi,ii,lim,cz,gap,lf,xf,bad,ez,ezr,payz,zeroC,zero67]
      ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
       ·linarith only[fixed,zero67plus]
       ·linarith only[ut,bi,ii,en,lim,cz,uv,lf,xf,bad,ez,ezr,zeroC,zero67plus,zero67]
       ·linarith only[ut,bi,ii,nv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·linarith only[ut,bi,nv,hiv,en,lim,cz,fixed,lf,xf,bad,ezr,erz,zeroC,zero67plus]
       ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus]
       ·linarith only[ut,bi,hiv,en,cz,hz,fixed,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·linarith only[ut,bi,rn,en,lim,cz,hz,lf,xf,bad,ez,ezr,erz,zeroC,zero67plus]
       ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,xf,bad,ez,ezr,erz,zeroC,zero67plus]
      ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
       ·linarith only[fixed,zero67plus]
       ·linarith only[un,ut,bi,ii,lim,cz,lf,xf,bad,ez,ezr,payz,zeroC,zero67plus,zero67]
       ·linarith only[ut,bi,ii,nv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·linarith only[ut,bi,nv,hiv,en,lim,cz,fixed,lf,xf,bad,ezr,erz,zeroC,zero67plus]
       ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus]
       ·linarith only[ut,bi,nv,rn,en,cz,tight,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·linarith only[ut,bi,nv,hiv,rn,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus]
       ·linarith only[ut,bi,nv,hiv,rn,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,ut,bi,hiv,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,za,zero67]
       ·linarith only[ut,bi,hiv,en,cz,hz,fixed,lf,xf,bad,ezr,erz,zeroC,za,zero67]
      ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
       ·linarith only[fixed,zero67plus]
       ·linarith only[un,ut,bi,ii,lim,cz,lf,xf,bad,ez,ezr,payz,zeroC,zero67plus,zero67]
       ·linarith only[ut,bi,ii,nv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·linarith only[ut,bi,en,lim,cz,hz,fixed,lf,xf,bad,ez,ezr,erz,zeroC,zero67plus]
       ·linarith only[ut,bi,nv,rn,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus]
       ·linarith only[ut,bi,nv,hiv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·linarith only[ut,bi,nv,hiv,rn,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus]
       ·linarith only[ut,bi,nv,hiv,rn,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus]
      ·linarith only[ut,bi,nv,hiv,rn,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,zero67]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[bi,nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,ezr,erz,zeroC]
     ·linarith only[bi,nv,rn,en,cz,tight,ur,floor,fixed67,lf,xf,bad,ezr,erz,zeroC]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases payz with payz|payz|payz
      ·linarith only[ut,bi,nv,en,cz,tight,gap,pn,fixed,lf,xf,bad,ez,payz,zeroC]
      ·linarith only[bi,ii,nv,rn,cz,tight,gap,fixed,lf,xf,bad,ezr,erz,payz,zeroC]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,bi,ii,eu,lim,cz,lf,xf,bad,ez,ezr,payz,zeroC,zero67]
       ·linarith only[ut,bi,ii,lim,cz,hv,gap,fixed,lf,xf,bad,ezr,erz,zeroC,zero67]
       ·linarith only[un,ut,bi,ii,nv,lim,cz,gap,lf,xf,bad,ezr,erz,zeroC,zero67]
       ·linarith only[un,ut,bi,cz,hv,tight,gap,au,lf,xf,bad,ez,erz,zeroC,zero67]
       ·linarith only[un,ut,bi,ii,nv,lim,cz,gap,lf,xf,bad,ezr,erz,zeroC,zero67]
       ·linarith only[un,ut,bi,ii,nv,lim,cz,gap,lf,xf,bad,ezr,erz,zeroC,zero67]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[bi,ii,nv,rn,cz,tight,gap,fixed,fixed67,lf,xf,bad,ezr,erz,zeroC]
      ·linarith only[bi,ii,nv,rn,cz,tight,gap,floor,fixed67,lf,xf,bad,ezr,erz,zeroC]
    ·rcases fixed with fixed|fixed
     ·rcases large with large|large
      ·linarith only[nv,en,hv,tight,gap,large,ez,zeroC]
      ·rcases payz with payz|payz|payz
       ·linarith only[nv,en,hv,tight,gap,ez,payz,zeroC]
       ·linarith only[bi,ii,nv,rn,cz,tight,gap,fixed,lf,xf,bad,ezr,erz,payz,zeroC]
       ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
        ·linarith only[fixed,zero67]
        ·linarith only[un,bi,ii,nv,rn,cz,hv,lf,xf,bad,large,ezr,payz,zeroC,zero67]
        ·rcases vc with vc|vc
         ·linarith only[un,ut,bi,ii,cz,hv,gap,vc,lf,xf,bad,ezr,erz,zeroC,zero67]
         ·linarith only[ut,bi,ii,en,cz,hv,vc,lf,xf,bad,ezr,erz,zeroC,zero67]
        ·linarith only[un,ut,bi,ii,nv,cz,hv,gap,lf,xf,bad,ezr,erz,zeroC,zero67]
        ·rcases vc with vc|vc
         ·linarith only[ut,bi,cz,hv,tight,gap,vc,au,lf,xf,bad,ez,erz,zeroC,zero67]
         ·linarith only[ut,bi,ii,en,cz,hv,vc,au,lf,xf,bad,erz,zeroC,zero67]
        ·linarith only[un,ut,bi,ii,nv,cz,hv,gap,lf,xf,bad,ezr,erz,zeroC,zero67]
        ·linarith only[un,ut,bi,ii,nv,cz,hv,gap,lf,xf,bad,ezr,erz,zeroC,zero67]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[bi,ii,nv,rn,cz,tight,gap,fixed,fixed67,lf,xf,bad,ezr,erz,zeroC]
      ·linarith only[bi,ii,nv,rn,cz,tight,gap,floor,fixed67,lf,xf,bad,ezr,erz,zeroC]
  ·rcases hv with hv|hv
   ·rcases pole72 with pole72|pole72|pole72|pole72
    ·linarith only[ut,bi,so,ii,cz,pn,uk,uv,lf,xf,bad,pole72,ez,kwz,zeroC]
    ·linarith only[pole72,zeroC]
    ·linarith only[ut,bi,ii,cz,hv,pn,uk,uv,lf,bad,pole72,ez,kwz,zeroC]
    ·linarith only[ut,bi,so,ii,cz,pn,uk,uv,lf,xf,bad,pole72,ez,kwz,zeroC]
   ·rcases pole72 with pole72|pole72|pole72|pole72
    ·linarith only[ut,so,ii,cz,hv,pn,au,uk,lf,xf,bad,pole72,ez,kwz,zeroC]
    ·linarith only[pole72,zeroC]
    ·rcases vc with vc|vc
     ·linarith only[ut,bi,ii,cz,hv,vc,pn,au,lf,bad,pole72,ez,kwz,zeroC]
     ·rcases neg with neg|neg
      ·linarith only[ut,so,ii,cz,hv,neg,vc,pn,au,lf,xf,bad,ez,zeroC]
      ·rcases vc2 with vc2|vc2|vc2
       ·linarith only[ut,bi,ii,cz,hv,neg,vc,vc2,pn,au,lf,bad,pole72,zeroC]
       ·linarith only[ut,so,ii,cz,hv,vc,vc2,pn,au,lf,xf,bad,ez,zeroC]
       ·linarith only[ut,so,ii,cz,hv,vc,vc2,pn,au,lf,bad,pole72,ez,kz,zeroC]
    ·linarith only[ut,nb,so,ii,cz,hv,pn,au,uk,lf,xf,bad,pole72,ez,kwz,zeroC]

private theorem fresh128v10_far:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 128 H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  Mode53.f.far H (k-r+w) G a k r w i xT yT →
  0≤Line53.price (⟨1000001000,986142325,-1097277484,237802266,657805803,-895607790,-68259939,0,142353587,120,20034542,45266828,-459789488,0,36282124,20192746,8469435⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have fy:4*(k-r+w)≤ -128∧11*4*(k-r+w)-1920≤yT∨0≤4*(k-r+w)∧ -1920≤yT:=by clear * - fyp;omega
  have fz:0≤k-r+w∨a+2*g≤k+2*w∨2*g+r-i≤2*k+2*w:=by clear * - fzp;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(986142325)*b+(-1097277484)*v+(237802266)*k+(657805803)*(r-u)+(-895607790)*e+(-68259939)*(w-u)+(142353587)*c+(120)*e+(20034542)*p+(45266828)*T+(-459789488)*g+(36282124)*L+(20192746)*xT+(8469435)*yT):=by clear * - contra;omega
  rcases fy with fy|fy
  ·rcases fz with fz|fz|fz
   ·linarith only[fy,fz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,lf,xf,bad,gh,fy,fz]
   ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,xf,bad,gh,fy,fz]
  ·rcases ff with ff|ff
   ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,xf,bad,gh,ff,fy]
   ·linarith only[un,ut,nb,so,hiv,eu,cz,we,pn,au,floor,lf,xf,bad,gh,ff,fy]

private theorem fresh128v10_near:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 128 H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near Mode53.f.spec G H a r w i L xT yT → 0≤Line53.price (⟨1000001000,986142325,-1097277484,237802266,657805803,-895607790,-68259939,0,142353587,120,20034542,45266828,-459789488,0,36282124,20192746,8469435⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have gdiv:g=128*(g/128):=by clear * - hg;omega
  have cdiv:c=256*(c/256)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have nv2:v≤0∨2≤r:=by clear * - nr nv hiv ii;omega
  have mg:M≤4*g-128∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=128∨ -768+5*M≤yT:=by clear * - my0;omega
  have mz:256≤g∨M≤128∧ -1280≤yT∨M≤256∧256≤L∧0≤xT∧ -256≤yT∨M≤384∧256≤L∧128≤xT∧768≤yT∨512≤L∧384≤xT∧3840≤yT:=by
   rcases step with q|q
   ·exact .inr (mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(986142325)*b+(-1097277484)*v+(237802266)*k+(657805803)*(r-u)+(-895607790)*e+(-68259939)*(w-u)+(142353587)*c+(120)*e+(20034542)*p+(45266828)*T+(-459789488)*g+(36282124)*L+(20192746)*xT+(8469435)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,ii,an,eu,pn,au,ue,floor,bad,cm,nw,nm,ml,mx,my,mz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,bad,gh,nw,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,bad,gh,nw,nm,mx,mz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,bad,gh,nw,nm,ml,mx,mz]
   ·linarith only[nb,so,hiv,rn,an,eu,cz,pn,au,floor,bad,rb,cm,nw,nm,ml,mx,mz]
  ·rcases lt_or_ge (k) (0) with csplit6|csplit6
   ·rcases lt_or_ge (((r-e)/2)) (0) with csplit7|csplit7
    ·linarith only[rn,eu,stepR,csplit7]
    ·linarith only[nb,so,nv,hiv,stepR,isrc,nk,csplit6,csplit7]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·rcases mg with mg|mg
      ·linarith only[ut,nb,so,hiv,eu,pn,au,uv,floor,bad,cm,nk,nm,ml,mx,mg,my,mz]
      ·rcases lt_or_ge ((c/256)) (1) with csplit0|csplit0
       ·linarith only[cm,cdiv,mz,csplit0]
       ·rcases nv2 with nv2|nv2
        ·rcases lt_or_ge ((g/128)) (3) with csplit2|csplit2
         ·linarith only[un,ut,nb,so,ii,eu,pn,ue,bad,gdiv,cdiv,nk,nv2,mx,mg,my,csplit0,csplit2]
         ·rcases lt_or_ge (i) (1) with csplit1|csplit1
          ·rcases lt_or_ge (e) (1) with csplit3|csplit3
           ·linarith only[ut,nb,so,ii,rn,pn,ue,bad,gdiv,cm,nk,nv2,mx,mg,my,csplit2,csplit3]
           ·rcases lt_or_ge (w) (1) with csplit4|csplit4
            ·linarith only[un,ut,bi,ii,pn,ue,bad,gdiv,cm,nk,nv2,mx,mg,my,csplit2,csplit3,csplit4]
            ·rcases fixed with fixed|fixed
             ·linarith only[ut,nb,so,nv,eu,pn,fixed,bad,gdiv,cm,nw,mx,mg,my,csplit1,csplit2,csplit4]
             ·rcases lt_or_ge (u) (1) with csplit5|csplit5
              ·linarith only[nb,so,nv,eu,pn,au,fixed,bad,gdiv,cm,nw,mx,mg,my,csplit1,csplit2,csplit4,csplit5]
              ·linarith only[bi,eu,pn,au,uk,ue,fixed,bad,gdiv,cm,nk,nv2,mx,mg,my,csplit1,csplit2,csplit5]
          ·rcases lt_or_ge (w) (1) with csplit4|csplit4
           ·linarith only[un,ut,bi,rn,pn,ue,bad,gdiv,cm,nk,nv2,mx,mg,my,csplit1,csplit2,csplit4]
           ·linarith only[ut,bi,eu,pn,ue,bad,gdiv,cm,nk,nv2,mx,mg,my,csplit1,csplit2,csplit4,csplit6]
        ·rcases lt_or_ge ((g/128)) (3) with csplit2|csplit2
         ·linarith only[ut,nb,so,ii,hiv,eu,pn,uv,bad,gdiv,cdiv,nk,nv2,mx,mg,my,csplit0,csplit2]
         ·rcases hv with hv|hv
          ·linarith only[ut,bi,ii,eu,hv,pn,uk,ue,bad,gdiv,cm,nk,nv2,mx,mg,my,csplit2]
          ·rcases lt_or_ge (v) (1) with csplit8|csplit8
           ·linarith only[ut,bi,ii,eu,hv,pn,au,bad,gdiv,cm,nk,nv2,mx,mg,my,csplit2,csplit8]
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
       ·rcases lt_or_ge ((g/128)) (2) with csplit10|csplit10
        ·linarith only[ut,nb,so,ii,rn,hv,pn,ue,bad,gdiv,cm,nk,mg,mz,csplit3,csplit10]
        ·rcases my with my|my
         ·linarith only[gdiv,my,csplit10]
         ·rcases lt_or_ge ((c/256)) (1) with csplit0|csplit0
          ·linarith only[gdiv,cm,cdiv,csplit10,csplit0]
          ·linarith only[un,ut,nb,so,ii,hv,pn,ue,bad,cm,cdiv,nk,mx,mg,my,csplit3,csplit0]
       ·rcases lt_or_ge (i) (1) with csplit1|csplit1
        ·rcases lt_or_ge (k) (1) with csplit11|csplit11
         ·linarith only[un,nb,so,nv,ue,nk,csplit3,csplit1,csplit11]
         ·rcases lt_or_ge ((g/128)) (2) with csplit10|csplit10
          ·linarith only[un,ut,bi,ii,eu,hv,pn,ue,bad,gdiv,cm,nk,mg,mz,csplit11,csplit10]
          ·rcases my with my|my
           ·linarith only[gdiv,my,csplit10]
           ·rcases lt_or_ge ((c/256)) (1) with csplit0|csplit0
            ·linarith only[gdiv,cm,cdiv,csplit10,csplit0]
            ·linarith only[un,ut,bi,ii,eu,hv,pn,ue,bad,cm,cdiv,nk,mx,mg,my,csplit11,csplit0]
        ·rcases lt_or_ge ((g/128)) (2) with csplit10|csplit10
         ·linarith only[un,ut,bi,eu,hv,pn,ue,bad,gdiv,cm,nk,mg,mz,csplit1,csplit6,csplit10]
         ·rcases my with my|my
          ·linarith only[gdiv,my,csplit10]
          ·rcases lt_or_ge ((c/256)) (1) with csplit0|csplit0
           ·linarith only[gdiv,cm,cdiv,csplit10,csplit0]
           ·linarith only[un,ut,bi,eu,hv,pn,ue,bad,cm,cdiv,nk,mx,mg,my,csplit1,csplit6,csplit0]
      ·rcases lt_or_ge (w) (1) with csplit4|csplit4
       ·rcases lt_or_ge (v) (1) with csplit8|csplit8
        ·rcases lt_or_ge ((g/128)) (2) with csplit10|csplit10
         ·linarith only[un,ut,bi,ii,eu,hv,pn,ue,bad,gdiv,cm,nk,mg,mz,csplit8,csplit10]
         ·rcases my with my|my
          ·linarith only[gdiv,my,csplit10]
          ·rcases lt_or_ge ((c/256)) (1) with csplit0|csplit0
           ·linarith only[gdiv,cm,cdiv,csplit10,csplit0]
           ·linarith only[un,ut,bi,ii,eu,hv,pn,ue,bad,cm,cdiv,nk,mx,mg,my,csplit8,csplit0]
        ·rcases nv2 with nv2|nv2
         ·linarith only[nv2,csplit8]
         ·rcases lt_or_ge (k) (3) with csplit14|csplit14
          ·rcases lt_or_ge (((r-e)/2)) (1) with csplit9|csplit9
           ·linarith only[eu,stepR,nv2,csplit9]
           ·linarith only[ii,stepR,isrc,nk,csplit4,csplit8,csplit14,csplit9]
          ·rcases lt_or_ge ((g/128)) (2) with csplit10|csplit10
           ·linarith only[ut,bi,ii,hiv,eu,pn,uv,bad,gdiv,cm,nk,nv2,mg,mz,csplit14,csplit10]
           ·rcases my with my|my
            ·linarith only[gdiv,my,csplit10]
            ·rcases lt_or_ge ((c/256)) (1) with csplit0|csplit0
             ·linarith only[gdiv,cm,cdiv,csplit10,csplit0]
             ·linarith only[ut,bi,ii,hiv,eu,pn,uv,bad,cm,cdiv,nk,nv2,mx,mg,my,csplit14,csplit0]
       ·rcases lt_or_ge ((g/128)) (2) with csplit10|csplit10
        ·linarith only[ut,bi,ii,eu,hv,pn,au,bad,gdiv,cm,nk,nw,mg,mz,csplit4,csplit10]
        ·rcases my with my|my
         ·linarith only[gdiv,my,csplit10]
         ·rcases lt_or_ge ((c/256)) (1) with csplit0|csplit0
          ·linarith only[gdiv,cm,cdiv,csplit10,csplit0]
          ·linarith only[ut,bi,ii,eu,hv,pn,au,bad,cm,cdiv,nk,nw,mx,mg,my,csplit4,csplit0]

private theorem fresh128v10_main:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 128 H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → Mode53.f.main H (k-r+w) G L xT yT →
  0≤Line53.price (⟨1000001000,986142325,-1097277484,237802266,657805803,-895607790,-68259939,0,142353587,120,20034542,45266828,-459789488,0,36282124,20192746,8469435⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  change g=128 → 7*128≤4*(k-r+w) → (4*(k-r+w)=7*128 ∧ -9*128≤yT)∨8*128≤4*(k-r+w) at se
  simp only[Mode53.spec,pSpec45] at rest
  unfold Main at one
  simp only[Mode53.spec,pSpec45] at one
  have step:=h.step gh
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have gdiv:g=128*(g/128):=by clear * - hg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  have first:g=128∨ -768≤yT:=by clear * - rest step;omega
  have ma:256≤g∨4*(k-r+w)=0∧0≤L∧ -128≤xT∧ -1280≤yT∨4*(k-r+w)=128∧0≤xT∧ -384≤yT∨4*(k-r+w)=256∧0≤L∧0≤yT∨4*(k-r+w)=384∧ -1664≤yT∨4*(k-r+w)=512∧0≤L∧ -128≤xT∧ -256≤yT∨4*(k-r+w)=640∧0≤xT∧ -384≤yT∨4*(k-r+w)=768∧0≤L∧ -1536≤yT∨4*(k-r+w)=896∧ -1152≤yT∨1024≤4*(k-r+w)∧ -1920≤yT:=by
   rcases step with q|q
   ·right
    have vals: 4*(k-r+w)=0∧0≤L∧ -128≤xT∧ -1280≤yT ∨ 4*(k-r+w)=128∧0≤xT∧ -384≤yT ∨ 4*(k-r+w)=256∧0≤L∧0≤yT ∨ 4*(k-r+w)=384∧ -1664≤yT ∨ 4*(k-r+w)=512∧0≤L∧ -128≤xT∧ -256≤yT ∨ 4*(k-r+w)=640∧0≤xT∧ -384≤yT ∨ 4*(k-r+w)=768∧0≤L∧ -1536≤yT ∨ 7*128≤4*(k-r+w)∧ -15*128≤yT := by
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
  have bad:0≤ -1-((1000001000)*(i-b)+(986142325)*b+(-1097277484)*v+(237802266)*k+(657805803)*(r-u)+(-895607790)*e+(-68259939)*(w-u)+(142353587)*c+(120)*e+(20034542)*p+(45266828)*T+(-459789488)*g+(36282124)*L+(20192746)*xT+(8469435)*yT):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases first with first|first
   ·linarith only[first,ma]
   ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,cm,first,ma]
  ·linarith only[ut,nb,so,nv,an,eu,cz,wh,we,pn,au,bad,gh,ma]
  ·linarith only[ut,nb,so,ii,nv,an,eu,cz,we,pn,au,lf,bad,gh,ma]
  ·linarith only[ut,nb,so,ii,nv,an,eu,cz,we,pn,au,xf,bad,gh,ma]
  ·rcases lt_or_ge (k) (73) with csplit8|csplit8
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (k) (72) with csplit9|csplit9
     ·rcases lt_or_ge (w) (141) with csplit2|csplit2
      ·linarith only[an,we,gh,ma,csplit9,csplit2]
      ·rcases first with first|first
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases lt_or_ge (i) (1) with csplit4|csplit4
         ·rcases lt_or_ge (k) (71) with csplit3|csplit3
          ·linarith only[nb,so,nv,csplit2,csplit4,csplit3]
          ·rcases fixed with fixed|fixed
           ·rcases lt_or_ge (((r-e)/2)) (58) with csplit10|csplit10
            ·linarith only[eu,stepR,ma,csplit2,csplit3,csplit10]
            ·linarith only[ut,nb,so,ii,eu,stepR,hv,pn,fixed,lf,xf,bad,cm,first,ma,csplit10]
           ·rcases lt_or_ge ((T/4)) (1) with csplit1|csplit1
            ·linarith only[bi,ii,eu,hv,we,tu,fixed,lf,xf,bad,cm,first,ma,csplit2,csplit0,csplit1,csplit3]
            ·linarith only[bi,ii,eu,hv,pn,tu,lf,xf,bad,cm,first,ma,csplit2,csplit0,csplit1,csplit3]
         ·rcases lt_or_ge (w) (142) with csplit12|csplit12
          ·linarith only[un,ut,bi,eu,cz,hv,we,pn,au,lf,xf,bad,gh,ma,csplit4,csplit12]
          ·linarith only[ut,nb,so,nv,hiv,eu,pn,lf,xf,bad,cm,first,ma,csplit12,csplit0]
        ·linarith only[ut,nb,so,ii,nv,eu,cz,we,pn,au,lf,xf,bad,gh,ma,csplit0]
       ·linarith only[ut,nb,so,ii,nv,an,eu,cz,we,pn,au,lf,xf,bad,gh,first,ma]
     ·linarith only[un,ut,bi,ii,eu,cz,hv,we,pn,au,lf,xf,bad,gh,ma,csplit9]
    ·linarith only[hv,we,gh,ma,csplit8]
   ·linarith only[un,ut,bi,ii,hiv,eu,cz,we,pn,au,lf,xf,bad,gh,ma,csplit8]
  ·linarith only[ut,nb,so,ii,nv,an,eu,cz,we,pn,au,bad,gh,ma]
  ·rcases lt_or_ge (w) (167) with csplit13|csplit13
   ·linarith only[un,ut,nb,so,ii,eu,cz,we,pn,au,lf,bad,gh,ma,csplit13]
   ·linarith only[ut,nb,so,nv,an,eu,cz,we,pn,au,lf,bad,cm,ma,csplit13]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·rcases lt_or_ge ((g/128)) (2) with csplit7|csplit7
     ·linarith only[bi,ii,an,eu,we,w2,w5,au,floor,fixed67,xf,bad,gdiv,cm,ma,csplit7]
     ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,lit0,xf,bad,gdiv,cm,ma,csplit7]
   ·rcases lt_or_ge ((g/128)) (2) with csplit7|csplit7
    ·rcases fixed with fixed|fixed
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·rcases lt_or_ge (e) (1) with csplit11|csplit11
         ·linarith only[ut,bi,ii,nv,we,w2,au,lit0,lit2,xf,bad,gdiv,cm,ma,csplit7,csplit11]
         ·rcases lt_or_ge (k) (107) with csplit14|csplit14
          ·linarith only[nv,w2,w5,gdiv,ma,csplit7,csplit4,csplit11,csplit14]
          ·linarith only[ut,bi,ii,an,eu,hv,we,au,lit0,xf,bad,gdiv,cm,ma,csplit7,csplit14]
        ·rcases lt_or_ge (w) (172) with csplit15|csplit15
         ·rcases lt_or_ge (p) (374) with csplit16|csplit16
          ·linarith only[nv,hiv,an,lit0,ma,csplit15,csplit16]
          ·linarith only[ut,bi,nv,eu,cz,we,w2,au,xf,bad,cm,ma,csplit4,csplit15,csplit16]
         ·linarith only[ut,bi,eu,hv,we,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit7,csplit4,csplit15]
       ·linarith only[ut,bi,eu,hv,we,w2,w5,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit7]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (k) (107) with csplit14|csplit14
        ·linarith only[nv,eu,w2,w5,lit2,gdiv,ma,csplit7,csplit14]
        ·linarith only[ut,bi,ii,an,eu,hv,we,au,lit0,xf,bad,gdiv,cm,ma,csplit7,csplit14]
       ·rcases lt_or_ge (i) (1) with csplit4|csplit4
        ·linarith only[ut,bi,eu,hv,we,w2,w5,fixed,lit0,xf,bad,gdiv,cm,ma,csplit7,csplit4]
        ·linarith only[hiv,eu,lit2,csplit4]
      ·linarith only[ut,bi,nv,hiv,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit7]
     ·linarith only[bi,nv,hiv,eu,we,w2,w5,au,fixed,lit0,xf,bad,gdiv,cm,ma,csplit7]
    ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,xf,bad,gdiv,cm,ma,csplit7]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge ((g/128)) (2) with csplit7|csplit7
      ·rcases lt_or_ge (k) (107) with csplit14|csplit14
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·rcases lt_or_ge (i) (1) with csplit4|csplit4
         ·linarith only[nv,we,w2,w5,lit2,gdiv,ma,csplit7,csplit4,csplit14]
         ·rcases lt_or_ge (w) (172) with csplit15|csplit15
          ·rcases lt_or_ge (p) (374) with csplit16|csplit16
           ·linarith only[hiv,an,eu,w2,lit0,lit2,ma,csplit15,csplit16]
           ·linarith only[ut,bi,nv,eu,cz,we,w2,au,xf,bad,cm,ma,csplit4,csplit15,csplit16]
          ·linarith only[ut,bi,eu,hv,we,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit7,csplit4,csplit15]
        ·rcases lt_or_ge (i) (1) with csplit4|csplit4
         ·linarith only[nv,w2,w5,lit2,gdiv,ma,csplit7,csplit4,csplit14]
         ·linarith only[eu,hv,lit2,csplit4]
        ·linarith only[ut,bi,nv,hiv,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit7]
       ·linarith only[ut,bi,ii,eu,cz,hv,we,au,fixed,lit0,xf,bad,cm,ma,csplit14]
      ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,xf,bad,gdiv,cm,ma,csplit7]
     ·rcases lt_or_ge ((g/128)) (2) with csplit7|csplit7
      ·linarith only[bi,hiv,eu,hv,we,w2,w5,au,fixed,lit0,xf,bad,gdiv,cm,ma,csplit7]
      ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,fixed,xf,bad,gdiv,cm,ma,csplit7]
    ·rcases lt_or_ge (u) (1) with csplit0|csplit0
     ·rcases lt_or_ge ((g/128)) (2) with csplit7|csplit7
      ·rcases fixed with fixed|fixed
       ·rcases lt_or_ge (v) (1) with csplit17|csplit17
        ·rcases lt_or_ge (k) (107) with csplit14|csplit14
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·rcases lt_or_ge (i) (1) with csplit4|csplit4
           ·linarith only[hv,we,w5,lit2,gdiv,ma,csplit7,csplit4,csplit14]
           ·linarith only[ut,bi,eu,hv,we,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit17,csplit7,csplit4]
          ·rcases lt_or_ge (i) (1) with csplit4|csplit4
           ·linarith only[hv,we,w5,lit2,gdiv,ma,csplit17,csplit7,csplit4,csplit14]
           ·linarith only[eu,lit2,csplit17,csplit4]
          ·linarith only[ut,bi,nv,hiv,hv,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit7]
         ·linarith only[ut,bi,ii,eu,cz,hv,we,fixed,lit0,xf,bad,cm,ma,csplit17,csplit14]
        ·linarith only[ut,bi,ii,eu,hv,we,w2,au,lit0,xf,bad,gdiv,cm,ma,csplit17,csplit7]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[ut,bi,nv,hiv,eu,hv,w2,w5,fixed,fixed67,xf,bad,gdiv,cm,ma,csplit7]
        ·rcases tv with tv|tv
         ·rcases lt_or_ge (v) (1) with csplit17|csplit17
          ·linarith only[ut,bi,eu,hv,we,w5,tv,fixed,fixed67,xf,bad,gdiv,cm,ma,csplit17,csplit7]
          ·linarith only[ut,bi,hiv,eu,hv,we,w2,tv,fixed,xf,bad,gdiv,cm,ma,csplit17,csplit7]
         ·linarith only[bi,eu,hv,we,w2,w5,tv,fixed67,lit0,xf,bad,gdiv,cm,ma,csplit0,csplit7]
      ·linarith only[ut,nb,so,ii,eu,hv,we,pn,au,xf,bad,gdiv,cm,ma,csplit7]
     ·linarith only[nv,hv,au,csplit0]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·rcases lt_or_ge ((g/128)) (2) with csplit7|csplit7
     ·linarith only[bi,nv,hiv,eu,we,w2,w5,au,floor,fixed,lf,xf,bad,gdiv,cm,ma,csplit7]
     ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,lit0,lf,xf,bad,gdiv,cm,ma,csplit7]
   ·rcases lt_or_ge ((g/128)) (2) with csplit7|csplit7
    ·linarith only[ut,bi,hiv,eu,we,w2,w5,au,uv,lit0,lf,xf,bad,gdiv,cm,ma,csplit7]
    ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,xf,bad,gdiv,cm,ma,csplit7]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge ((g/128)) (2) with csplit7|csplit7
      ·linarith only[ut,bi,nv,hiv,eu,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,ma,csplit7]
      ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,xf,bad,gdiv,cm,ma,csplit7]
     ·rcases lt_or_ge ((g/128)) (2) with csplit7|csplit7
      ·linarith only[bi,hiv,eu,hv,we,w2,w5,au,fixed,lit0,lf,xf,bad,gdiv,cm,ma,csplit7]
      ·linarith only[nb,so,ii,nv,an,eu,we,pn,au,fixed,lf,xf,bad,gdiv,cm,ma,csplit7]
    ·rcases lt_or_ge (u) (1) with csplit0|csplit0
     ·rcases lt_or_ge ((g/128)) (2) with csplit7|csplit7
      ·rcases fixed with fixed|fixed
       ·linarith only[ut,bi,nv,hiv,eu,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,ma,csplit7]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[ut,bi,nv,hiv,eu,hv,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,ma,csplit7]
        ·linarith only[bi,ii,eu,hv,we,w2,w5,fixed67,lit0,lf,xf,bad,gdiv,cm,ma,csplit0,csplit7]
      ·linarith only[ut,nb,so,ii,eu,hv,we,pn,au,lf,xf,bad,gdiv,cm,ma,csplit7]
     ·linarith only[nv,hv,au,csplit0]
  ·rcases lit0 with lit0|lit0|lit0
   ·rcases fixed with fixed|fixed
    ·linarith only[fixed,lit0]
    ·rcases first with first|first
     ·linarith only[bi,nv,hiv,eu,we,w2,w5,au,floor,fixed,lf,xf,bad,cm,first,ma]
     ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,lit0,lf,xf,bad,cm,first,ma]
   ·rcases first with first|first
    ·linarith only[ut,bi,hiv,eu,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,first,ma]
    ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,cm,first,ma]
   ·rcases fixed with fixed|fixed
    ·rcases lit10 with lit10|lit10|lit10|lit10
     ·linarith only[fixed,lit10]
     ·rcases first with first|first
      ·linarith only[ut,bi,hiv,eu,cz,we,w2,w5,au,lit0,lit10,lf,xf,bad,first,ma]
      ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,cm,first,ma]
     ·rcases first with first|first
      ·linarith only[ut,bi,hiv,eu,we,w2,w5,au,uv,lit10,lf,xf,bad,cm,first,ma]
      ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,cm,first,ma]
     ·rcases first with first|first
      ·linarith only[ut,bi,hiv,eu,we,w2,w5,au,uv,lit10,lf,xf,bad,cm,first,ma]
      ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,cm,first,ma]
    ·rcases first with first|first
     ·linarith only[bi,hiv,eu,we,w2,w5,au,uv,fixed,lit0,lf,xf,bad,cm,first,ma]
     ·linarith only[nb,so,ii,an,eu,we,w2,w5,pn,au,fixed,lf,xf,bad,cm,first,ma]

theorem fresh128v10 : EligibleF72 128 ⟨1000001000,986142325,-1097277484,237802266,657805803,-895607790,-68259939,0,142353587,120,20034542,45266828,-459789488,0,36282124,20192746,8469435⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 exact ⟨fresh128v10_zero,fresh128v10_far,fresh128v10_near,fresh128v10_main⟩

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

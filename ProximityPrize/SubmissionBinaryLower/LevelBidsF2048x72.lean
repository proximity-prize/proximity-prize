import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.PoleRules72

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace
set_option autoImplicit false
set_option maxHeartbeats 85000000
set_option maxRecDepth 9000



private theorem fresh2048v0_zero:
 ∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 2048 H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Mode53.f.zero H (k-r+w) z L xT yT →
  (4*(k-r+w)= -H → -H≤xT ∨ 0≤yT) →
  0≤Line53.price (⟨1000001000,1000001000,-1993167134,-76308793,1500000120,-1423691047,-76308833,0,1500000000,120,100000080,150007877,-822992727,0,48893763,113753318,9538600⟩ : Line53) k r e w a 0 c b v i p T u z L xT yT 0:=by
  intro k r e w a H c b v i p T u z L xT yT h lev div zero cost pole
  norm_num[Level53] at lev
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
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have source:i≤0∨e=0:=by clear * - s0 hiv nv ii;omega
  have neg:0≤w∨0≤k+w:=by clear * - n0;omega
  have vc2:v≤0∨0≤w∨1≤k+w:=by clear * - v0 hiv nv ii;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have large:8*k-4*w-34-31*i≤0∨5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u):=by clear * - f2;omega
  have pole72:4*(k-r+w)≤ -2*H∨0≤4*(k-r+w)∨ -1*H≤xT∨0≤yT:=by clear * - cost pole lev;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  have zeroC:k-r+w=0∧0≤L∧0≤xT∧0≤yT∨1*H≤4*(k-r+w)∧ -9*4*(k-r+w)≤yT∨4*(k-r+w)≤ -1*H∧11*4*(k-r+w)≤yT:=by clear * - cost lev;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-1993167134)*v+(-76308793)*k+(1500000120)*(r-u)+(-1423691047)*e+(-76308833)*(w-u)+(1500000000)*c+(100000080)*p+(150007877)*T+(48893763)*L+(113753318)*xT+(9538600)*yT):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC
  ·linarith only[un,ut,ii,nv,rn,cz,pn,bad,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases payz with payz|payz|payz
    ·linarith only[ut,nv,hiv,cz,hz,tight,pn,fixed,lf,xf,bad,ez,payz,zeroC,lev]
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,lf,xf,bad,ezr,erz,payz,zeroC,lev]
    ·rcases za with za|za|za
     ·linarith only[fixed,za]
     ·linarith only[ut,nv,hiv,lim,cz,fixed,lf,xf,bad,ez,ezr,payz,zeroC,za,lev]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[ut,nv,hiv,lim,cz,fixed,lf,xf,bad,ez,ezr,payz,zeroC,zero67,lev]
      ·linarith only[ut,nv,hiv,en,cz,floor,fixed,lf,xf,bad,erz,payz,zeroC,zero67,lev]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,ezr,zeroC,zero67,lev]
      ·linarith only[ut,nv,hiv,en,cz,hz,tight,fixed,lf,xf,bad,zeroC,za,zero67,lev]
      ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,xf,bad,ezr,erz,zeroC,zero67,lev]
      ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,xf,bad,ezr,erz,zeroC,zero67,lev]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,ezr,erz,zeroC,lev]
    ·linarith only[nv,hiv,rn,cz,hz,tight,floor,fixed67,lf,xf,bad,ezr,erz,zeroC,lev]
  ·rcases fixed with fixed|fixed
   ·rcases pole72 with pole72|pole72|pole72|pole72
    ·linarith only[ut,cz,pn,au,uk,uv,floor,fixed,lf,xf,bad,pole72,ez,kwz,zeroC,lev]
    ·linarith only[pole72,zeroC,lev]
    ·linarith only[ut,cz,pn,au,uk,uv,floor,fixed,lf,bad,pole72,ez,kwz,zeroC,lev]
    ·linarith only[ut,cz,pn,au,uk,uv,floor,fixed,lf,xf,bad,pole72,ez,kwz,zeroC,lev]
   ·rcases pole72 with pole72|pole72|pole72|pole72
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nb,so,cz,pn,au,uk,uv,fixed,fixed67,lf,xf,bad,pole72,ez,kwz,zeroC,lev]
     ·linarith only[nb,so,ii,cz,pn,au,uk,fixed,fixed67,lf,xf,bad,pole72,ez,kwz,zeroC,lev]
    ·linarith only[pole72,zeroC,lev]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nb,so,cz,pn,au,uk,uv,fixed,fixed67,lf,bad,pole72,ez,kwz,zeroC,lev]
     ·linarith only[nb,so,ii,cz,pn,au,uk,fixed,fixed67,lf,bad,pole72,ez,kwz,zeroC,lev]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nb,so,cz,pn,au,uk,uv,fixed,fixed67,lf,xf,bad,pole72,ez,kwz,zeroC,lev]
     ·linarith only[nb,so,ii,cz,pn,au,uk,fixed,fixed67,lf,xf,bad,pole72,ez,kwz,zeroC,lev]

private theorem fresh2048v0_far:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 2048 H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  Mode53.f.far H (k-r+w) G a k r w i xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-1993167134,-76308793,1500000120,-1423691047,-76308833,0,1500000000,120,100000080,150007877,-822992727,0,48893763,113753318,9538600⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
  intro k r e w a H g c b v i p T u z L xT yT h lev div gh isrc we ff fx cost
  norm_num[Level53] at lev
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
  have fy:4*(k-r+w)≤ -1*H∧11*4*(k-r+w)-15*H≤yT∨0≤4*(k-r+w)∧ -15*H≤yT:=by clear * - fyp;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-1993167134)*v+(-76308793)*k+(1500000120)*(r-u)+(-1423691047)*e+(-76308833)*(w-u)+(1500000000)*c+(120)*e+(100000080)*p+(150007877)*T+(-822992727)*g+(48893763)*L+(113753318)*xT+(9538600)*yT):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fy with fy|fy
   ·linarith only[ut,nv,hiv,an,eu,cz,pn,au,uk,floor,lf,xf,bad,gh,ff,fy,lev]
   ·linarith only[ut,nb,so,hiv,eu,cz,we,pn,au,uv,floor,lf,xf,bad,gh,ff,fy,lev]
  ·rcases fy with fy|fy
   ·linarith only[ut,nb,so,hiv,an,eu,cz,pn,au,floor,lf,xf,bad,gh,ff,fy,lev]
   ·linarith only[ut,nb,so,hiv,an,eu,cz,we,pn,au,floor,lf,xf,bad,gh,ff,fy,lev]

private theorem fresh2048v0_near:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 2048 H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near Mode53.f.spec G H a r w i L xT yT → 0≤Line53.price (⟨1000001000,1000001000,-1993167134,-76308793,1500000120,-1423691047,-76308833,0,1500000000,120,100000080,150007877,-822992727,0,48893763,113753318,9538600⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
  intro k r e w a H g c b v i p T u z L xT yT h lev gh isrc nk nw nr nl nx cost
  norm_num[Level53] at lev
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
  have buck:=h.bucket gh
  have cmin:g=H∨2*H≤c:=by clear * - lev buck;omega
  have cmax:c≤g:=by
   rw[cg]
   exact sub_le_self _ (mul_nonneg (by omega) (Int.emod_nonneg _ (by decide)))
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have large:8*k-4*w-34-31*i≤0∨5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u):=by clear * - f2;omega
  have nv2:v≤0∨2≤r:=by clear * - nr nv hiv ii;omega
  have mg:M≤4*g-1*H∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=1*H∨ -6*H+5*M≤yT:=by clear * - my0;omega
  have mz:2*H≤g∨M≤1*H∧ -10*H≤yT∨M≤2*H∧2*H≤L∧0≤xT∧ -2*H≤yT∨M≤3*H∧2*H≤L∧1*H≤xT∧6*H≤yT∨4*H≤L∧3*H≤xT∧30*H≤yT:=by
   rcases step with q|q
   ·exact .inr (by simpa only [one_mul] using mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-1993167134)*v+(-76308793)*k+(1500000120)*(r-u)+(-1423691047)*e+(-76308833)*(w-u)+(1500000000)*c+(120)*e+(100000080)*p+(150007877)*T+(-822992727)*g+(48893763)*L+(113753318)*xT+(9538600)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases cmin with cmin|cmin
    ·linarith only[mz,cmin,lev]
    ·rcases my with my|my
     ·linarith only[my,mz,lev]
     ·linarith only[ut,nb,so,hiv,an,eu,pn,au,floor,bad,rb,nw,nm,ml,mx,my,mz,cmin,lev]
   ·linarith only[ut,nb,so,hiv,an,eu,cz,pn,au,floor,bad,gh,nw,nm,ml,mx,mz,lev]
   ·linarith only[ut,nb,so,hiv,an,eu,cz,pn,au,floor,bad,gh,nw,nm,mx,mz,lev]
   ·linarith only[ut,nb,so,hiv,an,eu,cz,pn,au,floor,bad,gh,nw,nm,ml,mx,mz,lev]
   ·linarith only[ut,nb,so,hiv,rn,an,eu,cz,pn,au,bad,rb,gh,nw,nm,ml,mx,mz,lev]
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases cmin with cmin|cmin
    ·linarith only[mz,cmin,lev]
    ·rcases large with large|large
     ·rcases my with my|my
      ·linarith only[my,mz,lev]
      ·linarith only[ut,nb,so,hiv,eu,pn,uv,ue,bad,rb,nw,nm,ml,mx,my,mz,cmin,lev]
     ·rcases my with my|my
      ·linarith only[my,mz,lev]
      ·linarith only[ut,nb,so,hiv,eu,pn,uv,ue,bad,large,nw,nm,ml,mx,my,mz,cmin,lev]
   ·linarith only[ut,hiv,eu,cz,pn,au,uv,floor,bad,gh,nk,nw,nm,ml,mx,mz,lev]
   ·linarith only[ut,hiv,eu,cz,pn,au,uv,floor,bad,gh,nk,nw,nm,mx,mz,lev]
   ·rcases mg with mg|mg
    ·linarith only[ut,hiv,eu,cz,pn,au,uv,floor,bad,nk,nw,nm,ml,mx,mg,mz,lev]
    ·linarith only[gh,mg,mz,lev]
   ·rcases mg with mg|mg
    ·linarith only[ut,hiv,eu,cz,pn,au,uv,floor,bad,cm,nk,nw,nm,mg,mz,lev]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (i) (1) with csplit0|csplit0
      ·linarith only[un,ut,rn,cz,hv,pn,ue,bad,cm,nk,nw,mg,mz,lev,csplit0]
      ·rcases lt_or_ge (w) (2) with csplit1|csplit1
       ·rcases lt_or_ge (((r-e)/2)) (0) with csplit2|csplit2
        ·linarith only[rn,eu,stepR,csplit2]
        ·rcases fixed67 with fixed67|fixed67
         ·linarith only[ut,cz,stepR,hv,isrc,pn,fixed67,bad,cm,nk,mg,mz,lev,csplit0,csplit1,csplit2]
         ·linarith only[cz,stepR,hv,isrc,pn,au,uk,fixed67,bad,cm,nk,mg,mz,lev,csplit0,csplit1,csplit2]
       ·linarith only[ut,hiv,eu,cz,hv,pn,uk,bad,cm,nk,nw,mg,mz,lev,csplit1]
     ·rcases nv2 with nv2|nv2
      ·rcases fixed with fixed|fixed
       ·linarith only[ut,eu,cz,hv,pn,ue,fixed,bad,cm,nk,nv2,mg,mz,lev]
       ·linarith only[eu,cz,hv,pn,au,ue,fixed,bad,cm,nk,nv2,mg,mz,lev]
      ·rcases lt_or_ge (((r-e)/2)) (1) with csplit3|csplit3
       ·linarith only[eu,stepR,nv2,csplit3]
       ·linarith only[un,ut,ii,cz,stepR,isrc,pn,uv,bad,cm,nk,nw,mg,mz,lev,csplit3]

private theorem fresh2048v0_main:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 2048 H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → Mode53.f.main H (k-r+w) G L xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-1993167134,-76308793,1500000120,-1423691047,-76308833,0,1500000000,120,100000080,150007877,-822992727,0,48893763,113753318,9538600⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
  intro k r e w a H g c b v i p T u z L xT yT h lev div high cost
  norm_num[Level53] at lev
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
  change g=H → 7*H≤4*(k-r+w) → (4*(k-r+w)=7*H ∧ -9*H≤yT)∨8*H≤4*(k-r+w) at se
  simp only[Mode53.spec,pSpec45] at rest
  unfold Main at one
  simp only[Mode53.spec,pSpec45] at one
  have step:=h.step gh
  have buck:=h.bucket gh
  have cmin:g=H∨2*H≤c:=by clear * - lev buck;omega
  have cmax:c≤g:=by
   rw[cg]
   exact sub_le_self _ (mul_nonneg (by omega) (Int.emod_nonneg _ (by decide)))
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  have first:g=1*H∨ -6*H≤yT:=by clear * - rest step;omega
  have ma:2*H≤g∨4*(k-r+w)=0∧0≤L∧ -1*H≤xT∧ -10*H≤yT∨4*(k-r+w)=1*H∧0≤xT∧ -3*H≤yT∨4*(k-r+w)=2*H∧0≤L∧0≤yT∨4*(k-r+w)=3*H∧ -13*H≤yT∨4*(k-r+w)=4*H∧0≤L∧ -1*H≤xT∧ -2*H≤yT∨4*(k-r+w)=5*H∧0≤xT∧ -3*H≤yT∨4*(k-r+w)=6*H∧0≤L∧ -12*H≤yT∨4*(k-r+w)=7*H∧ -9*H≤yT∨8*H≤4*(k-r+w)∧ -15*H≤yT:=by
   rcases step with q|q
   ·right
    have vals: 4*(k-r+w)=0∧0≤L∧ -1*H≤xT∧ -10*H≤yT ∨ 4*(k-r+w)=1*H∧0≤xT∧ -3*H≤yT ∨ 4*(k-r+w)=2*H∧0≤L∧0≤yT ∨ 4*(k-r+w)=3*H∧ -13*H≤yT ∨ 4*(k-r+w)=4*H∧0≤L∧ -1*H≤xT∧ -2*H≤yT ∨ 4*(k-r+w)=5*H∧0≤xT∧ -3*H≤yT ∨ 4*(k-r+w)=6*H∧0≤L∧ -12*H≤yT ∨ 7*H≤4*(k-r+w)∧ -15*H≤yT := by
     simpa only [and_true,one_mul,zero_mul,neg_one_mul] using one q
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
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-1993167134)*v+(-76308793)*k+(1500000120)*(r-u)+(-1423691047)*e+(-76308833)*(w-u)+(1500000000)*c+(120)*e+(100000080)*p+(150007877)*T+(-822992727)*g+(48893763)*L+(113753318)*xT+(9538600)*yT):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases cmin with cmin|cmin
   ·linarith only[ma,cmin,lev]
   ·rcases first with first|first
    ·linarith only[first,ma,lev]
    ·linarith only[ut,ii,an,eu,we,w2,w5,pn,au,floor,lf,xf,bad,first,ma,cmin,lev]
  ·linarith only[ut,nb,so,hiv,an,eu,cz,wh,we,pn,au,bad,gh,ma,lev]
  ·linarith only[ut,nb,so,hiv,an,eu,cz,wh,we,pn,au,lf,bad,gh,ma,lev]
  ·linarith only[ut,nb,so,hiv,an,eu,cz,we,pn,au,floor,xf,bad,gh,ma,lev]
  ·linarith only[un,ut,nb,so,ii,an,eu,cz,we,pn,au,lf,xf,bad,gh,ma,lev]
  ·linarith only[ut,nb,so,hiv,an,eu,cz,we,pn,au,floor,bad,gh,ma,lev]
  ·linarith only[un,ut,nb,so,ii,an,eu,cz,we,pn,au,lf,bad,gh,ma,lev]
  ·rcases fixed with fixed|fixed
   ·rcases lit0 with lit0|lit0|lit0
    ·linarith only[fixed,lit0]
    ·rcases cmin with cmin|cmin
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·linarith only[ut,hiv,an,eu,we,w2,au,lit0,lit2,xf,bad,cm,ma,cmin,lev]
      ·linarith only[ut,hiv,eu,cz,we,w2,w5,fixed,lit0,lit2,xf,bad,ma,cmin,lev]
      ·linarith only[ut,nv,hiv,an,w2,w5,au,lit2,xf,bad,cm,isrc,ma,cmin,lev]
     ·linarith only[ut,ii,an,eu,we,w2,w5,pn,au,lit0,xf,bad,ma,cmin,lev]
    ·rcases hv with hv|hv
     ·rcases cmin with cmin|cmin
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit1|csplit1
        ·linarith only[ut,eu,cz,hv,we,w2,w5,fixed,lit0,xf,bad,ma,cmin,lev,csplit1]
        ·linarith only[ut,nv,eu,cz,we,w2,fixed,lit0,lit2,xf,bad,ma,cmin,lev,csplit1]
       ·rcases lt_or_ge (i) (1) with csplit1|csplit1
        ·linarith only[ut,eu,cz,hv,we,w2,w5,fixed,lit0,xf,bad,ma,cmin,lev,csplit1]
        ·linarith only[eu,hv,lit2,csplit1]
       ·linarith only[ut,nv,hiv,an,cz,w2,w5,au,lit2,xf,bad,isrc,ma,cmin,lev]
      ·linarith only[ut,an,eu,we,w2,w5,pn,au,floor,xf,bad,ma,cmax,cmin,lev]
     ·rcases cmin with cmin|cmin
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit1|csplit1
        ·linarith only[ut,eu,cz,hv,we,w2,w5,fixed,lit0,xf,bad,ma,cmin,lev,csplit1]
        ·linarith only[ut,hiv,eu,cz,hv,we,fixed,lit0,lit2,xf,bad,ma,cmin,lev,csplit1]
       ·rcases lt_or_ge (i) (1) with csplit1|csplit1
        ·linarith only[ut,eu,cz,hv,we,w2,w5,fixed,lit0,xf,bad,ma,cmin,lev,csplit1]
        ·linarith only[hiv,eu,lit2,csplit1]
       ·linarith only[ut,nv,hiv,an,cz,w2,w5,au,lit2,xf,bad,isrc,ma,cmin,lev]
      ·linarith only[ut,an,eu,we,w2,w5,pn,au,floor,xf,bad,ma,cmax,cmin,lev]
   ·rcases lit0 with lit0|lit0|lit0
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[fixed67,lit0]
     ·rcases cmin with cmin|cmin
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·linarith only[nv,hiv,eu,we,w2,w5,floor,fixed67,xf,bad,cm,ma,cmin,lev,csplit0]
       ·linarith only[nv,hiv,we,w5,au,floor,fixed67,xf,bad,cm,isrc,ma,cmin,lev,csplit0]
      ·linarith only[ut,nb,so,an,eu,we,w2,w5,pn,au,fixed,xf,bad,ma,cmin,lev]
    ·rcases cmin with cmin|cmin
     ·linarith only[nv,hiv,eu,we,w5,ul,au,fixed,lit0,xf,bad,cm,ma,cmin,lev]
     ·linarith only[ut,ii,an,eu,we,w2,w5,pn,au,lit0,xf,bad,ma,cmin,lev]
    ·rcases cmin with cmin|cmin
     ·linarith only[nv,hiv,eu,we,w5,ul,au,fixed,lit0,xf,bad,cm,ma,cmin,lev]
     ·linarith only[ut,nb,so,an,eu,we,w2,w5,pn,au,fixed,xf,bad,ma,cmin,lev]
  ·rcases fixed with fixed|fixed
   ·rcases lit0 with lit0|lit0|lit0
    ·linarith only[fixed,lit0]
    ·linarith only[ut,nv,hiv,eu,we,w2,w5,pn,au,lit0,lf,xf,bad,cm,ma,lev]
    ·rcases lit10 with lit10|lit10|lit10|lit10
     ·linarith only[fixed,lit10]
     ·linarith only[ut,hiv,eu,we,w2,w5,pn,au,lit0,lit10,lf,xf,bad,cm,ma,lev]
     ·linarith only[ut,nv,hiv,eu,we,w2,w5,pn,au,lit10,lf,xf,bad,cm,ma,lev]
     ·linarith only[ut,hiv,eu,we,w2,w5,pn,au,uv,lit10,lf,xf,bad,cm,ma,lev]
   ·linarith only[nv,hiv,eu,cz,we,w2,w5,au,floor,fixed,lf,xf,bad,cm,ma,lev]
  ·rcases fixed with fixed|fixed
   ·rcases lit0 with lit0|lit0|lit0
    ·linarith only[fixed,lit0]
    ·linarith only[ut,nv,hiv,eu,we,w2,w5,pn,au,lit0,lf,xf,bad,cm,ma,lev]
    ·rcases lit10 with lit10|lit10|lit10|lit10
     ·linarith only[fixed,lit10]
     ·linarith only[ut,hiv,eu,we,w2,w5,pn,au,lit0,lit10,lf,xf,bad,cm,ma,lev]
     ·linarith only[ut,nv,hiv,eu,we,w2,w5,pn,au,lit10,lf,xf,bad,cm,ma,lev]
     ·linarith only[ut,hiv,eu,we,w2,w5,pn,au,uv,lit10,lf,xf,bad,cm,ma,lev]
   ·linarith only[nv,hiv,eu,cz,we,w2,w5,au,floor,fixed,lf,xf,bad,cm,ma,lev]

theorem fresh2048v0 : EligibleF72 2048 ⟨1000001000,1000001000,-1993167134,-76308793,1500000120,-1423691047,-76308833,0,1500000000,120,100000080,150007877,-822992727,0,48893763,113753318,9538600⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 exact ⟨fresh2048v0_zero,fresh2048v0_far,fresh2048v0_near,fresh2048v0_main⟩

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

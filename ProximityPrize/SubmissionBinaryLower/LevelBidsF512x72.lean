import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.PoleRules72

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace
set_option autoImplicit false
set_option maxHeartbeats 85000000
set_option maxRecDepth 9000


private theorem fresh512v0_zero:
 ∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 512 H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Mode53.f.zero H (k-r+w) z L xT yT →
  (4*(k-r+w)= -H → -H≤xT ∨ 0≤yT) →
  0≤Line53.price (⟨1000001000,1000001000,-2999999500,115437832,1384562328,-1499999880,-61904998,0,100595650,3000000120,66132940,98443607,-862214773,0,82871117,99529029,7738117⟩ : Line53) k r e w a 0 c b v i p T u z L xT yT 0:=by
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
  have source:i≤0∨e=0:=by clear * - s0 hiv nv ii;omega
  have vc2:v≤0∨0≤w∨1≤k+w:=by clear * - v0 hiv nv ii;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have large:8*k-4*w-34-31*i≤0∨5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u):=by clear * - f2;omega
  have fZ:T≤0∨2≤T:=by clear * - pl;omega
  have pole72:4*(k-r+w)≤ -1024∨0≤4*(k-r+w)∨ -512≤xT∨0≤yT:=by clear * - div pole;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  have zeroC:k-r+w=0∧0≤L∧0≤xT∧0≤yT∨512≤4*(k-r+w)∧ -9*4*(k-r+w)≤yT∨4*(k-r+w)≤ -512∧11*4*(k-r+w)≤yT:=by clear * - cost;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2999999500)*v+(115437832)*k+(1384562328)*(r-u)+(-1499999880)*e+(-61904998)*(w-u)+(100595650)*c+(66132940)*p+(98443607)*T+(82871117)*L+(99529029)*xT+(7738117)*yT):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC
  ·linarith only[un,ut,ii,nv,hs,cz,pn,bad,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases payz with payz|payz|payz
    ·linarith only[ut,nv,hiv,en,cz,tight,pn,fixed,lf,xf,bad,erz,payz,zeroC]
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,lf,xf,bad,ezr,erz,payz,zeroC]
    ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
     ·linarith only[fixed,zero67plus]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[ut,nv,hiv,rn,lim,cz,lf,xf,bad,ez,ezr,payz,zeroC,zero67]
      ·linarith only[ut,ii,hiv,en,lim,cz,uv,lf,xf,bad,payz,zeroC,zero67plus,zero67]
      ·linarith only[ut,hiv,rn,lim,cz,lf,xf,bad,ez,ezr,payz,zeroC,zero67plus,zero67]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,ut,hiv,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,za,zero67]
       ·linarith only[ut,nv,hiv,en,cz,fixed,lf,xf,bad,ezr,erz,zeroC,za,zero67]
      ·linarith only[ut,hiv,rn,lim,cz,lf,xf,bad,ez,ezr,payz,zeroC,zero67plus,zero67]
      ·linarith only[un,ut,ii,hiv,en,lim,cz,lf,xf,bad,ezr,zeroC,zero67plus,zero67]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[ut,nv,hiv,rn,lim,cz,lf,xf,bad,ez,ezr,payz,zeroC,zero67]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
      ·linarith only[un,ut,hiv,rn,en,cz,lf,xf,bad,ezr,zeroC,zero67plus,zero67]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,ut,hiv,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,za,zero67]
       ·linarith only[ut,nv,hiv,en,cz,fixed,lf,xf,bad,ezr,erz,zeroC,za,zero67]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
     ·linarith only[ut,nv,hiv,en,lim,cz,floor,fixed,lf,xf,bad,erz,zeroC,zero67plus]
     ·linarith only[ut,hiv,rn,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[ut,nv,hiv,rn,lim,cz,lf,xf,bad,ez,ezr,payz,zeroC,zero67]
      ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[un,ut,hiv,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,za,zero67]
       ·linarith only[ut,nv,hiv,en,cz,fixed,lf,xf,bad,ezr,erz,zeroC,za,zero67]
      ·linarith only[ut,hiv,rn,en,cz,hz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
     ·linarith only[ut,hiv,rn,en,lim,cz,hz,lf,xf,bad,ezr,erz,zeroC,zero67plus]
     ·linarith only[ut,hiv,rn,en,lim,cz,hz,lf,xf,bad,ezr,erz,zeroC,zero67plus]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,ezr,erz,zeroC]
    ·rcases lt_or_ge ((T/4)) (259) with csplit0|csplit0
     ·linarith only[rn,en,cz,hz,tight,tu,floor,fixed67,lf,xf,bad,ezr,erz,zeroC,csplit0]
     ·linarith only[nv,hiv,rn,cz,hz,tight,tu,floor,lf,xf,bad,ez,ezr,zeroC,csplit0]
  ·rcases pole72 with pole72|pole72|pole72|pole72
   ·linarith only[ut,nb,so,cz,pn,au,uk,uv,floor,lf,xf,bad,pole72,ez,kwz,zeroC]
   ·linarith only[pole72,zeroC]
   ·linarith only[ut,nb,so,ii,cz,pn,au,uv,floor,lf,bad,pole72,ez,kwz,zeroC]
   ·linarith only[ut,ii,cz,pn,au,uv,floor,lf,xf,bad,pole72,ez,kz,kwz,zeroC]

private theorem fresh512v0_far:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 512 H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  Mode53.f.far H (k-r+w) G a k r w i xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-2999999500,115437832,1384562328,-1499999880,-61904998,0,100595650,3000000120,66132940,98443607,-862214773,0,82871117,99529029,7738117⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have fy:4*(k-r+w)≤ -512∧11*4*(k-r+w)-7680≤yT∨0≤4*(k-r+w)∧ -7680≤yT:=by clear * - fyp;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2999999500)*v+(115437832)*k+(1384562328)*(r-u)+(-1499999880)*e+(-61904998)*(w-u)+(100595650)*c+(3000000120)*e+(66132940)*p+(98443607)*T+(-862214773)*g+(82871117)*L+(99529029)*xT+(7738117)*yT):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fy with fy|fy
   ·linarith only[ut,nv,hiv,cz,isrc,ul,au,uk,floor,lf,xf,bad,rb,gh,ff,fy]
   ·linarith only[ut,nb,so,en,cz,we,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,fy]
  ·rcases fy with fy|fy
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,xf,bad,gh,ff,fy]
   ·linarith only[ut,nb,so,an,en,cz,we,isrc,pn,au,floor,lf,xf,bad,gh,ff,fy]

private theorem fresh512v0_near:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 512 H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near Mode53.f.spec G H a r w i L xT yT → 0≤Line53.price (⟨1000001000,1000001000,-2999999500,115437832,1384562328,-1499999880,-61904998,0,100595650,3000000120,66132940,98443607,-862214773,0,82871117,99529029,7738117⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have gdiv:g=512*(g/512):=by clear * - hg;omega
  have cdiv:c=1024*(c/1024)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have mg:M≤4*g-512∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=512∨ -3072+5*M≤yT:=by clear * - my0;omega
  have mz:1024≤g∨M≤512∧ -5120≤yT∨M≤1024∧1024≤L∧0≤xT∧ -1024≤yT∨M≤1536∧1024≤L∧512≤xT∧3072≤yT∨2048≤L∧1536≤xT∧15360≤yT:=by
   rcases step with q|q
   ·exact .inr (mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2999999500)*v+(115437832)*k+(1384562328)*(r-u)+(-1499999880)*e+(-61904998)*(w-u)+(100595650)*c+(3000000120)*e+(66132940)*p+(98443607)*T+(-862214773)*g+(82871117)*L+(99529029)*xT+(7738117)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,an,en,isrc,pn,au,floor,bad,cm,nw,nl,nm,ml,mx,my,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,nm,mx,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,nm,ml,mx,mz]
   ·linarith only[nb,so,rn,an,en,cz,isrc,pn,au,floor,bad,rb,gh,nw,nm,ml,mx,mz]
  ·rcases mg with mg|mg
   ·rcases my with my|my
    ·rcases mz with mz|mz|mz|mz|mz
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nw,nm,ml,mx,mz]
     ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nw,nm,mx,mz]
     ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,nw,nm,ml,mx,mg,mz]
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nw,nm,mg,my,mz]
    ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nw,nm,ml,mx,mg,my]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·rcases lt_or_ge ((c/1024)) (1) with csplit0|csplit0
      ·linarith only[cm,cdiv,mz,csplit0]
      ·linarith only[un,ut,nb,so,ii,isrc,pn,ue,bad,cdiv,nw,nm,mx,mg,my,mz,csplit0]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·rcases lt_or_ge ((g/512)) (2) with csplit1|csplit1
     ·linarith only[un,ut,nb,so,ii,rn,isrc,pn,ue,bad,gdiv,cm,nw,mg,mz,csplit1]
     ·rcases my with my|my
      ·linarith only[gdiv,my,csplit1]
      ·rcases lt_or_ge ((c/1024)) (1) with csplit0|csplit0
       ·linarith only[gdiv,cm,cdiv,csplit1,csplit0]
       ·linarith only[un,ut,nb,so,ii,rn,isrc,pn,ue,bad,gdiv,cdiv,nw,mx,mg,my,csplit1,csplit0]

private theorem fresh512v0_main:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 512 H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → Mode53.f.main H (k-r+w) G L xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-2999999500,115437832,1384562328,-1499999880,-61904998,0,100595650,3000000120,66132940,98443607,-862214773,0,82871117,99529029,7738117⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  change g=512 → 7*512≤4*(k-r+w) → (4*(k-r+w)=7*512 ∧ -9*512≤yT)∨8*512≤4*(k-r+w) at se
  simp only[Mode53.spec,pSpec45] at rest
  unfold Main at one
  simp only[Mode53.spec,pSpec45] at one
  have step:=h.step gh
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have gdiv:g=512*(g/512):=by clear * - hg;omega
  have cdiv:c=1024*(c/1024)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  have first:g=512∨ -3072≤yT:=by clear * - rest step;omega
  have dbl:g≤512∨1536≤g∨4*(k-r+w)≤4608∨4*(k-r+w)=5120∧0≤L∨5632≤4*(k-r+w):=by clear * - hb2 hg;omega
  have ma:1024≤g∨4*(k-r+w)=0∧0≤L∧ -512≤xT∧ -5120≤yT∨4*(k-r+w)=512∧0≤xT∧ -1536≤yT∨4*(k-r+w)=1024∧0≤L∧0≤yT∨4*(k-r+w)=1536∧ -6656≤yT∨4*(k-r+w)=2048∧0≤L∧ -512≤xT∧ -1024≤yT∨4*(k-r+w)=2560∧0≤xT∧ -1536≤yT∨4*(k-r+w)=3072∧0≤L∧ -6144≤yT∨4*(k-r+w)=3584∧ -4608≤yT∨4096≤4*(k-r+w)∧ -7680≤yT:=by
   rcases step with q|q
   ·right
    have vals: 4*(k-r+w)=0∧0≤L∧ -512≤xT∧ -5120≤yT ∨ 4*(k-r+w)=512∧0≤xT∧ -1536≤yT ∨ 4*(k-r+w)=1024∧0≤L∧0≤yT ∨ 4*(k-r+w)=1536∧ -6656≤yT ∨ 4*(k-r+w)=2048∧0≤L∧ -512≤xT∧ -1024≤yT ∨ 4*(k-r+w)=2560∧0≤xT∧ -1536≤yT ∨ 4*(k-r+w)=3072∧0≤L∧ -6144≤yT ∨ 7*512≤4*(k-r+w)∧ -15*512≤yT := by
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
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2999999500)*v+(115437832)*k+(1384562328)*(r-u)+(-1499999880)*e+(-61904998)*(w-u)+(100595650)*c+(3000000120)*e+(66132940)*p+(98443607)*T+(-862214773)*g+(82871117)*L+(99529029)*xT+(7738117)*yT):=by clear * - contra;omega
  rcases lit0 with lit0|lit0|lit0
  ·rcases fixed with fixed|fixed
   ·linarith only[fixed,lit0]
   ·rcases tv with tv|tv
    ·linarith only[tv,lit0]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[fixed67,lit0]
     ·rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
      ·rcases first with first|first
       ·linarith only[first,ma]
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[dbl,ma]
        ·linarith only[nb,so,an,en,we,w2,pn,au,floor,fixed,lf,xf,bad,cm,isrc,first,dbl]
        ·linarith only[nb,so,an,en,we,pn,au,floor,fixed,lf,xf,bad,cm,isrc,first,dbl,ma]
        ·linarith only[nb,so,an,en,we,pn,au,floor,fixed,xf,bad,cm,isrc,first,dbl,ma]
        ·rcases lt_or_ge ((c/1024)) (1) with csplit2|csplit2
         ·linarith only[cm,cdiv,ma,csplit2]
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
           ·linarith only[nv,en,we,w2,w5,floor,fixed67,lf,xf,bad,gdiv,cdiv,isrc,first,dbl,csplit0,csplit1,csplit2]
           ·linarith only[nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,first,csplit1]
          ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
           ·linarith only[ii,en,we,w5,au,floor,fixed67,lf,xf,bad,gdiv,cdiv,isrc,first,dbl,csplit0,csplit1,csplit2]
           ·linarith only[nb,so,ii,en,we,w2,w5,pn,au,fixed,lf,xf,bad,gdiv,cm,first,csplit0,csplit1]
      ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,bad,gh,isrc,ma]
      ·linarith only[nb,so,an,en,cz,wh,we,pn,au,fixed,lf,bad,gh,isrc,ma]
      ·linarith only[nb,so,an,en,cz,we,pn,au,floor,fixed,xf,bad,gh,isrc,ma]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (k) (283) with csplit5|csplit5
        ·rcases lt_or_ge (u) (1) with csplit0|csplit0
         ·rcases lt_or_ge ((T/4)) (1) with csplit4|csplit4
          ·linarith only[tu,lit0,csplit0,csplit4]
          ·rcases lt_or_ge (i) (1) with csplit3|csplit3
           ·rcases lt_or_ge (e) (1) with csplit6|csplit6
            ·rcases lt_or_ge (((r-e)/2)) (231) with csplit7|csplit7
             ·linarith only[nb,so,nv,an,stepR,we,gh,ma,csplit3,csplit6,csplit7]
             ·rcases first with first|first
              ·linarith only[nb,so,ii,en,stepR,pn,tu,lf,xf,bad,cm,isrc,first,ma,csplit0,csplit4,csplit7]
              ·linarith only[ut,nb,so,an,en,cz,we,pn,au,fixed67,lf,xf,bad,gh,isrc,first,ma]
            ·linarith only[nb,so,an,cz,hv,we,pn,au,tu,lf,xf,bad,gh,ma,csplit3,csplit4,csplit6]
           ·linarith only[nb,so,nv,an,cz,we,pn,au,tu,lf,xf,bad,gh,isrc,ma,csplit3,csplit4]
         ·rcases lt_or_ge (i) (1) with csplit3|csplit3
          ·linarith only[nb,so,nv,we,au,gh,ma,csplit0,csplit5,csplit3]
          ·linarith only[ut,nb,so,nv,cz,we,pn,au,lf,xf,bad,gh,isrc,ma,csplit0,csplit3]
        ·linarith only[ii,an,en,cz,hv,we,pn,au,fixed67,lf,xf,bad,cm,ma,csplit5]
       ·linarith only[ii,en,cz,hv,we,pn,au,tv,fixed67,lf,xf,bad,gh,ma]
      ·linarith only[nb,so,an,en,cz,we,pn,au,floor,fixed,bad,gh,isrc,ma]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases lt_or_ge ((T/4)) (1) with csplit4|csplit4
         ·linarith only[tu,lit0,csplit0,csplit4]
         ·rcases lt_or_ge (k) (334) with csplit9|csplit9
          ·rcases lt_or_ge (i) (1) with csplit3|csplit3
           ·rcases lt_or_ge (w) (666) with csplit10|csplit10
            ·linarith only[an,we,gh,ma,csplit9,csplit10]
            ·rcases lt_or_ge (e) (1) with csplit6|csplit6
             ·rcases lt_or_ge (((r-e)/2)) (180) with csplit11|csplit11
              ·linarith only[nb,so,nv,stepR,ma,csplit3,csplit10,csplit6,csplit11]
              ·linarith only[nb,so,nv,en,stepR,ma,csplit9,csplit3,csplit11]
             ·linarith only[nb,so,an,hv,we,pn,au,tu,lf,bad,cm,ma,csplit4,csplit3,csplit10,csplit6]
           ·rcases lt_or_ge (k) (333) with csplit12|csplit12
            ·rcases lt_or_ge ((T/4)) (2) with csplit14|csplit14
             ·rcases lt_or_ge (w) (667) with csplit15|csplit15
              ·rcases lt_or_ge ((c/1024)) (1) with csplit2|csplit2
               ·rcases lt_or_ge (((r-e)/2)) (179) with csplit16|csplit16
                ·linarith only[an,eu,stepR,we,gh,csplit15,csplit16]
                ·linarith only[nv,stepR,isrc,ma,csplit3,csplit12,csplit15,csplit16]
               ·linarith only[nb,so,an,en,we,pn,au,fixed,fixed67,lf,bad,gh,cdiv,isrc,ma,csplit2]
              ·linarith only[nb,so,nv,an,we,pn,au,tu,lf,bad,cm,isrc,ma,csplit4,csplit3,csplit15]
             ·rcases lt_or_ge (k) (332) with csplit17|csplit17
              ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit17]
              ·linarith only[un,cz,hv,we,pn,au,tu,lf,bad,gh,isrc,ma,csplit3,csplit14,csplit17]
            ·linarith only[an,cz,hv,we,pn,au,fixed67,lf,bad,cm,isrc,ma,csplit3,csplit12]
          ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
           ·rcases lt_or_ge (((r-e)/2)) (180) with csplit11|csplit11
            ·linarith only[ii,an,cz,stepR,hv,we,pn,au,fixed67,lf,bad,gh,ma,csplit9,csplit11]
            ·linarith only[ii,en,stepR,hv,we,pn,fixed67,lf,bad,gdiv,cm,ma,csplit0,csplit9,csplit13,csplit11]
           ·linarith only[nb,so,an,en,we,pn,au,fixed,fixed67,lf,bad,gdiv,cm,isrc,ma,csplit13]
        ·rcases lt_or_ge (k) (334) with csplit9|csplit9
         ·rcases lt_or_ge (e) (1) with csplit6|csplit6
          ·linarith only[nb,so,nv,we,au,gh,isrc,ma,csplit0,csplit9,csplit6]
          ·linarith only[ut,nb,so,cz,hv,we,pn,au,lf,bad,gh,isrc,ma,csplit0,csplit6]
         ·linarith only[ii,en,cz,hv,we,pn,au,fixed67,lf,bad,cm,ma,csplit0,csplit9]
       ·linarith only[ii,en,cz,hv,we,pn,au,tv,fixed67,lf,bad,gh,ma]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
        ·rcases lt_or_ge (u) (1) with csplit0|csplit0
         ·rcases lt_or_ge (i) (1) with csplit3|csplit3
          ·rcases lt_or_ge (k) (427) with csplit20|csplit20
           ·linarith only[nv,en,w2,w5,gdiv,ma,csplit13,csplit20,csplit3]
           ·rcases lt_or_ge ((T/4)) (172) with csplit23|csplit23
            ·linarith only[ii,hv,we,au,tu,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit13,csplit20,csplit23]
            ·rcases lt_or_ge (w) (683) with csplit24|csplit24
             ·linarith only[un,ii,en,cz,hv,we,au,floor,fixed67,xf,bad,gh,ma,csplit24]
             ·linarith only[en,hv,we,tu,floor,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit13,csplit20,csplit23,csplit24]
          ·rcases lt_or_ge ((T/4)) (174) with csplit21|csplit21
           ·rcases lt_or_ge (w) (684) with csplit19|csplit19
            ·linarith only[nv,an,we,w2,au,tu,fixed67,xf,bad,cm,isrc,ma,csplit3,csplit21,csplit19]
            ·linarith only[nv,we,w5,tu,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit13,csplit3,csplit21,csplit19]
           ·rcases lt_or_ge (w) (684) with csplit19|csplit19
            ·rcases lt_or_ge ((T/4)) (175) with csplit22|csplit22
             ·linarith only[nv,an,we,w2,au,tu,fixed67,xf,bad,cm,isrc,ma,csplit3,csplit19,csplit22]
             ·linarith only[nv,hiv,an,cz,we,w2,au,tu,floor,xf,bad,isrc,ma,csplit19,csplit22]
            ·linarith only[nv,hiv,we,w5,tu,floor,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit13,csplit21,csplit19]
         ·rcases lt_or_ge (k) (427) with csplit20|csplit20
          ·rcases lt_or_ge (i) (1) with csplit3|csplit3
           ·linarith only[nv,en,we,w5,au,gdiv,ma,csplit0,csplit13,csplit3,csplit20]
           ·rcases lt_or_ge ((T/4)) (174) with csplit21|csplit21
            ·linarith only[nv,we,w5,au,tu,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit13,csplit3,csplit21]
            ·linarith only[nv,hiv,we,w5,au,tu,floor,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit13,csplit21]
          ·linarith only[ii,en,hv,we,au,floor,fixed67,xf,bad,gdiv,cm,ma,csplit0,csplit13,csplit20]
        ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,xf,bad,gdiv,cm,isrc,ma,csplit13]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
         ·rcases lt_or_ge (w) (684) with csplit19|csplit19
          ·linarith only[ii,cz,hv,we,tv,floor,fixed67,xf,bad,gh,isrc,ma,csplit0,csplit19]
          ·linarith only[nv,hiv,hv,we,w5,gdiv,isrc,csplit13,csplit19]
         ·linarith only[ii,en,hv,we,pn,au,tv,fixed67,xf,bad,gdiv,cm,ma,csplit13]
        ·linarith only[nv,hv,au,csplit0]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
        ·linarith only[nv,hiv,we,w2,au,floor,fixed,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit13]
        ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,ma,csplit13]
       ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
        ·linarith only[nv,hiv,we,w5,au,floor,fixed,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit13]
        ·linarith only[nb,so,ii,en,we,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit13]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
         ·linarith only[nv,hiv,we,w2,au,floor,fixed,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit13]
         ·rcases dbl with dbl|dbl|dbl|dbl|dbl
          ·linarith only[nv,hiv,we,w2,w5,au,floor,fixed,lf,xf,bad,cm,isrc,dbl,ma]
          ·rcases first with first|first
           ·linarith only[first,dbl]
           ·linarith only[nb,so,an,en,we,w2,pn,au,floor,fixed,lf,xf,bad,cm,isrc,first,dbl]
          ·linarith only[nb,so,ii,an,en,we,pn,au,lit0,lf,xf,bad,gdiv,cm,isrc,dbl,ma,csplit13]
          ·rcases first with first|first
           ·linarith only[nv,hiv,we,w2,w5,au,floor,fixed,xf,bad,cm,isrc,first,dbl,ma]
           ·linarith only[nb,so,an,en,hv,we,pn,au,lit0,xf,bad,gdiv,cm,isrc,first,dbl,csplit13]
          ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
           ·rcases lt_or_ge ((c/1024)) (1) with csplit2|csplit2
            ·linarith only[nv,en,w2,w5,au,floor,fixed67,lf,xf,bad,cm,cdiv,isrc,dbl,ma,csplit0,csplit2]
            ·linarith only[nv,en,we,w2,w5,floor,fixed67,lf,xf,bad,gdiv,cdiv,isrc,dbl,ma,csplit0,csplit1,csplit2]
           ·rcases first with first|first
            ·linarith only[nv,hiv,we,w2,w5,au,floor,fixed,lf,xf,bad,cm,isrc,first,dbl,ma]
            ·linarith only[nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,first,csplit1]
        ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
         ·linarith only[nv,hiv,we,w5,au,floor,fixed,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit13]
         ·rcases dbl with dbl|dbl|dbl|dbl|dbl
          ·linarith only[nv,hiv,we,w2,w5,au,floor,fixed,lf,xf,bad,cm,isrc,dbl,ma]
          ·rcases first with first|first
           ·linarith only[first,dbl]
           ·linarith only[nb,so,an,en,we,w2,pn,au,floor,fixed,lf,xf,bad,cm,isrc,first,dbl]
          ·linarith only[ut,nb,so,ii,en,we,pn,au,lf,xf,bad,gdiv,cm,isrc,dbl,ma,csplit0,csplit13]
          ·rcases first with first|first
           ·linarith only[nv,hiv,we,w2,w5,au,floor,fixed,xf,bad,cm,isrc,first,dbl,ma]
           ·linarith only[ut,nb,so,en,hv,we,pn,au,xf,bad,gdiv,cm,isrc,first,dbl,csplit0,csplit13]
          ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
           ·rcases lt_or_ge ((c/1024)) (1) with csplit2|csplit2
            ·linarith only[nv,en,we,w2,w5,au,floor,fixed67,lf,xf,bad,cm,cdiv,isrc,dbl,ma,csplit2]
            ·linarith only[ii,en,we,w5,au,floor,fixed67,lf,xf,bad,gdiv,cdiv,isrc,dbl,ma,csplit0,csplit1,csplit2]
           ·rcases first with first|first
            ·linarith only[nv,hiv,we,w2,w5,au,floor,fixed,lf,xf,bad,cm,isrc,first,dbl,ma]
            ·linarith only[nb,so,ii,en,we,w2,w5,pn,au,fixed,lf,xf,bad,gdiv,cm,first,csplit0,csplit1]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
         ·linarith only[nv,en,hv,w2,w5,au,floor,fixed67,lf,xf,bad,gdiv,cm,isrc,ma,csplit13]
         ·rcases dbl with dbl|dbl|dbl|dbl|dbl
          ·linarith only[en,hv,we,w2,w5,pn,au,floor,fixed67,lf,xf,bad,cm,dbl,ma]
          ·rcases first with first|first
           ·linarith only[first,dbl]
           ·linarith only[nb,so,ii,an,en,we,w2,pn,au,fixed,fixed67,lf,xf,bad,cm,first,dbl]
          ·linarith only[ii,en,hv,we,pn,au,tv,fixed67,lf,xf,bad,gdiv,cm,dbl,ma,csplit13]
          ·rcases first with first|first
           ·linarith only[en,hv,we,w2,w5,pn,au,floor,fixed67,xf,bad,cm,first,dbl,ma]
           ·linarith only[ii,en,hv,we,pn,au,tv,fixed67,xf,bad,gdiv,cm,first,dbl,csplit13]
          ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
           ·rcases lt_or_ge ((c/1024)) (1) with csplit2|csplit2
            ·linarith only[nv,en,w2,w5,au,floor,fixed67,lf,xf,bad,cm,cdiv,isrc,dbl,ma,csplit0,csplit2]
            ·linarith only[nv,en,we,w2,w5,floor,fixed67,lf,xf,bad,gdiv,cdiv,isrc,dbl,ma,csplit1,csplit0,csplit2]
           ·rcases first with first|first
            ·linarith only[en,hv,we,w2,w5,pn,au,floor,fixed67,lf,xf,bad,cm,first,dbl,ma]
            ·linarith only[ii,en,hv,we,w2,pn,au,tv,fixed67,lf,xf,bad,gdiv,cm,first,csplit1]
        ·linarith only[nv,hv,au,csplit0]
  ·rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
   ·rcases first with first|first
    ·linarith only[first,ma]
    ·rcases dbl with dbl|dbl|dbl|dbl|dbl
     ·linarith only[dbl,ma]
     ·linarith only[ut,nb,so,an,en,we,w2,pn,au,floor,lf,xf,bad,cm,isrc,first,dbl]
     ·linarith only[ut,nb,so,an,en,we,pn,au,floor,lf,xf,bad,cm,isrc,first,dbl,ma]
     ·linarith only[ut,nb,so,an,en,we,pn,au,floor,xf,bad,cm,isrc,first,dbl,ma]
     ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
      ·rcases fixed with fixed|fixed
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·rcases lt_or_ge ((c/1024)) (1) with csplit2|csplit2
         ·linarith only[cm,cdiv,ma,csplit2]
         ·linarith only[ut,an,en,we,w2,au,lit0,lit2,lf,xf,bad,gdiv,cdiv,isrc,first,dbl,csplit1,csplit2]
        ·linarith only[ut,hiv,we,w2,w5,fixed,lit0,lit2,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit1]
        ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit1]
       ·linarith only[nv,en,we,w2,w5,au,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit1]
      ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,lf,xf,bad,gdiv,cm,isrc,first,csplit1]
   ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,bad,gh,isrc,ma]
   ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,lf,bad,gh,isrc,ma]
   ·linarith only[ut,nb,so,an,en,cz,we,pn,au,floor,xf,bad,gh,isrc,ma]
   ·rcases lt_or_ge (w) (563) with csplit27|csplit27
    ·linarith only[un,ut,ii,an,cz,we,pn,au,lf,xf,bad,gh,isrc,ma,csplit27]
    ·rcases first with first|first
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (k) (282) with csplit28|csplit28
       ·rcases lt_or_ge (i) (1) with csplit3|csplit3
        ·linarith only[nb,so,nv,an,we,gh,ma,csplit28,csplit3]
        ·rcases lt_or_ge (k) (281) with csplit29|csplit29
         ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit29]
         ·linarith only[ut,an,cz,hv,we,pn,au,lf,xf,bad,gh,isrc,ma,csplit3,csplit29]
       ·rcases fixed with fixed|fixed
        ·rcases lt_or_ge (e) (1) with csplit6|csplit6
         ·rcases lt_or_ge (((r-e)/2)) (231) with csplit7|csplit7
          ·linarith only[an,stepR,we,gh,ma,csplit6,csplit28,csplit7]
          ·linarith only[ut,nb,so,ii,en,stepR,hv,pn,fixed,lf,xf,bad,cm,first,ma,csplit7]
         ·linarith only[ut,ii,an,cz,hv,we,pn,au,lf,xf,bad,gh,ma,csplit6,csplit28]
        ·rcases lt_or_ge (e) (1) with csplit6|csplit6
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·rcases lt_or_ge ((T/4)) (1) with csplit4|csplit4
           ·linarith only[ii,hv,we,au,tu,fixed,lf,xf,bad,cm,isrc,first,ma,csplit28,csplit0,csplit4]
           ·rcases lt_or_ge (((r-e)/2)) (231) with csplit7|csplit7
            ·linarith only[an,stepR,we,gh,ma,csplit28,csplit6,csplit7]
            ·linarith only[nb,so,ii,en,stepR,pn,tu,lf,xf,bad,cm,isrc,first,ma,csplit0,csplit4,csplit7]
          ·rcases lt_or_ge (k) (283) with csplit5|csplit5
           ·linarith only[nb,so,nv,we,au,gh,isrc,ma,csplit0,csplit5,csplit6]
           ·linarith only[ii,cz,hv,we,pn,au,fixed,lf,xf,bad,gh,isrc,ma,csplit0,csplit5]
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·rcases lt_or_ge ((T/4)) (1) with csplit4|csplit4
           ·linarith only[ii,hv,we,au,tu,fixed,lf,xf,bad,cm,isrc,first,ma,csplit28,csplit0,csplit4]
           ·linarith only[ii,an,cz,hv,we,pn,au,tu,lf,xf,bad,gh,ma,csplit28,csplit4,csplit6]
          ·linarith only[ut,nb,so,cz,hv,we,pn,au,lf,xf,bad,gh,ma,csplit28,csplit0,csplit6]
      ·linarith only[hv,we,first,ma,csplit27]
     ·linarith only[ut,nb,so,an,en,cz,we,pn,au,lf,xf,bad,gh,isrc,first,ma,csplit27]
   ·linarith only[ut,nb,so,an,en,cz,we,pn,au,floor,bad,gh,isrc,ma]
   ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
    ·rcases lt_or_ge (w) (666) with csplit10|csplit10
     ·rcases lt_or_ge (((r-e)/2)) (180) with csplit11|csplit11
      ·linarith only[un,ut,ii,an,cz,stepR,we,pn,au,lf,bad,gh,ma,csplit10,csplit11]
      ·rcases fixed with fixed|fixed
       ·linarith only[ut,ii,en,stepR,pn,fixed,lf,bad,gdiv,cm,isrc,ma,csplit10,csplit11,csplit13]
       ·linarith only[ii,en,cz,stepR,we,pn,au,fixed,lf,bad,cm,isrc,ma,csplit10,csplit11]
     ·rcases lt_or_ge (i) (1) with csplit3|csplit3
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·rcases lt_or_ge (((r-e)/2)) (180) with csplit11|csplit11
        ·linarith only[ut,nb,so,nv,stepR,pn,lf,bad,gdiv,cm,ma,csplit10,csplit13,csplit3,csplit0,csplit11]
        ·rcases lt_or_ge (w) (667) with csplit15|csplit15
         ·linarith only[ut,ii,en,stepR,pn,lf,bad,gdiv,cm,isrc,ma,csplit13,csplit0,csplit11,csplit15]
         ·linarith only[ut,nb,so,nv,en,pn,lf,bad,gdiv,cm,isrc,ma,csplit13,csplit0,csplit15]
       ·rcases lt_or_ge (k) (334) with csplit9|csplit9
        ·linarith only[nb,so,nv,we,au,gh,ma,csplit3,csplit0,csplit9]
        ·rcases fixed with fixed|fixed
         ·linarith only[ut,fixed,csplit0]
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[ut,fixed67,csplit0]
          ·linarith only[ii,cz,we,pn,au,uv,fixed67,lf,bad,cm,isrc,ma,csplit0,csplit9]
      ·rcases lt_or_ge (k) (332) with csplit17|csplit17
       ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit17]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases lt_or_ge (((r-e)/2)) (179) with csplit16|csplit16
         ·linarith only[an,eu,stepR,we,gh,ma,csplit17,csplit16]
         ·linarith only[ut,nb,so,nv,an,stepR,we,pn,au,lf,bad,cm,isrc,ma,csplit3,csplit16]
        ·linarith only[ut,nb,so,nv,cz,we,pn,au,lf,bad,gh,isrc,ma,csplit3,csplit0]
    ·linarith only[ut,nb,so,ii,an,en,we,pn,au,lf,bad,gdiv,cm,isrc,ma,csplit13]
   ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
    ·rcases fixed with fixed|fixed
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (w) (683) with csplit24|csplit24
       ·linarith only[ut,an,en,cz,we,w2,au,lit0,xf,bad,gh,isrc,ma,csplit24]
       ·rcases hv with hv|hv
        ·rcases lt_or_ge (i) (1) with csplit3|csplit3
         ·linarith only[ut,hv,we,w2,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit13,csplit24,csplit3]
         ·rcases lt_or_ge (p) (1654) with csplit30|csplit30
          ·linarith only[ut,nv,hiv,eu,we,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit13,csplit30]
          ·linarith only[ut,an,cz,we,w2,au,lit2,xf,bad,cm,isrc,ma,csplit3,csplit30]
        ·linarith only[ut,ii,hv,we,w2,fixed,lit0,lit2,xf,bad,gdiv,cm,isrc,ma,csplit13]
      ·linarith only[ut,hiv,we,w2,w5,fixed,lit0,lit2,xf,bad,gdiv,cm,isrc,ma,csplit13]
      ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit13]
     ·rcases fixed67 with fixed67|fixed67
      ·rcases lt_or_ge (i) (1) with csplit3|csplit3
       ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,xf,bad,gdiv,cm,ma,csplit3,csplit13]
       ·linarith only[ut,nv,we,w2,w5,fixed,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit13]
      ·linarith only[nv,en,we,w2,w5,au,fixed67,lit0,xf,bad,gdiv,cm,isrc,ma,csplit13]
    ·linarith only[ut,nb,so,ii,an,en,we,pn,au,xf,bad,gdiv,cm,isrc,ma,csplit13]
   ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
    ·rcases fixed with fixed|fixed
     ·linarith only[ut,nv,en,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit13]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,ma,csplit13]
      ·linarith only[nv,en,we,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit13]
    ·linarith only[ut,nb,so,ii,an,en,we,pn,au,lf,xf,bad,gdiv,cm,isrc,ma,csplit13]
   ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
    ·rcases fixed with fixed|fixed
     ·linarith only[ut,nv,en,w2,w5,au,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit13]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[nv,en,we,w2,w5,au,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,ma,csplit13]
      ·linarith only[nv,en,we,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit13]
    ·rcases dbl with dbl|dbl|dbl|dbl|dbl
     ·linarith only[ut,nv,en,we,w2,w5,au,lit0,lf,xf,bad,cm,isrc,dbl,ma]
     ·rcases first with first|first
      ·linarith only[first,dbl]
      ·linarith only[ut,nb,so,an,en,we,w2,pn,au,floor,lf,xf,bad,cm,isrc,first,dbl]
     ·linarith only[ut,nb,so,ii,an,en,we,pn,au,lf,xf,bad,gdiv,cm,isrc,dbl,ma,csplit13]
     ·rcases first with first|first
      ·linarith only[ut,nv,en,we,w2,w5,au,lit0,xf,bad,cm,isrc,first,dbl,ma]
      ·linarith only[ut,nb,so,ii,an,en,we,pn,au,xf,bad,gdiv,cm,isrc,first,dbl,csplit13]
     ·rcases fixed with fixed|fixed
      ·rcases first with first|first
       ·linarith only[ut,nv,en,we,w2,w5,au,lit0,lf,xf,bad,cm,isrc,first,dbl,ma]
       ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases lt_or_ge ((c/1024)) (1) with csplit2|csplit2
          ·linarith only[ut,an,en,we,w2,au,lit0,lit2,lf,xf,bad,cm,cdiv,isrc,dbl,ma,csplit2]
          ·linarith only[ut,an,en,we,w2,au,lit0,lit2,lf,xf,bad,gdiv,cdiv,isrc,dbl,ma,csplit1,csplit2]
         ·linarith only[ut,hiv,we,w2,w5,fixed,lit0,lit2,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit1]
         ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,ma,csplit1]
        ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,lf,xf,bad,gdiv,cm,isrc,first,csplit1]
      ·rcases fixed67 with fixed67|fixed67
       ·rcases first with first|first
        ·linarith only[nv,an,en,w2,w5,au,fixed,fixed67,lf,xf,bad,cm,isrc,first,dbl,ma]
        ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
         ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,ma,csplit1]
         ·linarith only[nb,so,an,en,we,w2,pn,au,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,first,csplit1]
       ·rcases first with first|first
        ·linarith only[nv,en,we,w2,w5,au,fixed67,lit0,lf,xf,bad,cm,isrc,first,dbl,ma]
        ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
         ·linarith only[nv,en,we,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit1]
         ·linarith only[nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,first,csplit1]
  ·rcases hv with hv|hv
   ·rcases fixed with fixed|fixed
    ·rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
     ·rcases first with first|first
      ·linarith only[first,ma]
      ·rcases dbl with dbl|dbl|dbl|dbl|dbl
       ·linarith only[dbl,ma]
       ·linarith only[ut,nb,so,an,en,we,w2,pn,au,lit0,lf,xf,bad,cm,isrc,first,dbl]
       ·linarith only[ut,nb,so,an,en,we,pn,au,lit0,lf,xf,bad,cm,isrc,first,dbl,ma]
       ·linarith only[ut,nb,so,an,en,we,pn,au,lit0,xf,bad,cm,isrc,first,dbl,ma]
       ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases lt_or_ge (i) (1) with csplit3|csplit3
          ·rcases lt_or_ge (e) (1) with csplit6|csplit6
           ·linarith only[ut,ii,hv,we,w2,fixed,lit0,lit2,lf,xf,bad,gdiv,cm,first,dbl,csplit1,csplit6]
           ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,first,dbl,csplit1,csplit3,csplit6]
          ·rcases lt_or_ge ((c/1024)) (1) with csplit2|csplit2
           ·linarith only[cm,cdiv,ma,csplit2]
           ·linarith only[ut,eu,hv,we,w2,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,first,dbl,csplit1,csplit3,csplit2]
         ·rcases lt_or_ge (i) (1) with csplit3|csplit3
          ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lit2,lf,xf,bad,gdiv,cm,first,dbl,csplit1,csplit3]
          ·linarith only[eu,hv,lit2,csplit3]
         ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit1]
        ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,lf,xf,bad,gdiv,cm,isrc,first,csplit1]
     ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,bad,gh,isrc,ma]
     ·linarith only[ut,nb,so,an,en,cz,we,pn,au,lit0,lf,bad,gh,isrc,ma]
     ·linarith only[ut,nb,so,an,en,cz,we,pn,au,lit0,xf,bad,gh,isrc,ma]
     ·rcases lt_or_ge (((r-e)/2)) (231) with csplit7|csplit7
      ·rcases lt_or_ge (e) (1) with csplit6|csplit6
       ·linarith only[nb,so,nv,an,stepR,we,gh,isrc,ma,csplit7,csplit6]
       ·rcases lt_or_ge (k) (282) with csplit28|csplit28
        ·rcases lt_or_ge (i) (1) with csplit3|csplit3
         ·linarith only[nb,so,nv,an,we,gh,ma,csplit28,csplit3]
         ·rcases lt_or_ge (k) (281) with csplit29|csplit29
          ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit29]
          ·linarith only[un,ut,cz,hv,we,pn,au,lf,xf,bad,gh,ma,csplit6,csplit3,csplit29]
        ·linarith only[un,ut,ii,cz,hv,we,pn,au,lf,xf,bad,gh,ma,csplit6,csplit28]
      ·rcases first with first|first
       ·linarith only[ut,nb,so,ii,en,stepR,hv,pn,fixed,lf,xf,bad,cm,first,ma,csplit7]
       ·linarith only[ut,nb,so,an,en,cz,we,pn,au,lit0,lf,xf,bad,gh,isrc,first,ma]
     ·linarith only[ut,nb,so,an,en,cz,we,pn,au,lit0,bad,gh,isrc,ma]
     ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
      ·rcases lt_or_ge (k) (334) with csplit9|csplit9
       ·rcases lt_or_ge (w) (666) with csplit10|csplit10
        ·linarith only[an,we,gh,ma,csplit9,csplit10]
        ·rcases lt_or_ge (((r-e)/2)) (180) with csplit11|csplit11
         ·rcases lt_or_ge (i) (1) with csplit3|csplit3
          ·linarith only[ut,nb,so,nv,stepR,pn,fixed,lf,bad,gdiv,cm,ma,csplit10,csplit13,csplit11,csplit3]
          ·rcases lt_or_ge (k) (333) with csplit12|csplit12
           ·rcases lt_or_ge (((r-e)/2)) (179) with csplit16|csplit16
            ·linarith only[nb,so,nv,hiv,an,eu,stepR,we,gh,ma,csplit16]
            ·linarith only[ut,nb,so,nv,an,stepR,we,pn,au,lf,bad,cm,isrc,ma,csplit3,csplit16]
           ·linarith only[un,ut,hv,we,pn,au,lf,bad,cm,isrc,ma,csplit10,csplit3,csplit12]
         ·linarith only[ut,nb,so,nv,an,stepR,we,pn,au,lf,bad,cm,isrc,ma,csplit9,csplit11]
       ·rcases lt_or_ge (e) (1) with csplit6|csplit6
        ·rcases lt_or_ge (w) (666) with csplit10|csplit10
         ·rcases lt_or_ge (p) (15) with csplit31|csplit31
          ·linarith only[hv,we,lit0,gh,isrc,ma,csplit9,csplit6,csplit10,csplit31]
          ·rcases lt_or_ge (k) (335) with csplit32|csplit32
           ·rcases lt_or_ge (((r-e)/2)) (180) with csplit11|csplit11
            ·linarith only[an,stepR,we,gh,ma,csplit9,csplit6,csplit11]
            ·linarith only[en,stepR,ma,csplit10,csplit32,csplit11]
           ·linarith only[ut,ii,en,hv,we,au,fixed,lit0,lf,bad,cm,ma,csplit10,csplit32]
         ·linarith only[ut,ii,en,hv,pn,fixed,lf,bad,gdiv,cm,ma,csplit9,csplit10,csplit13]
        ·linarith only[un,ut,ii,cz,hv,we,pn,au,lf,bad,gh,ma,csplit9,csplit6]
      ·linarith only[ut,nb,so,an,en,we,pn,au,lit0,lf,bad,gdiv,cm,isrc,ma,csplit13]
     ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit3|csplit3
        ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit13,csplit3]
        ·rcases lt_or_ge (p) (1654) with csplit30|csplit30
         ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit13,csplit3,csplit30]
         ·linarith only[ut,an,cz,we,w2,au,lit2,xf,bad,cm,isrc,ma,csplit3,csplit30]
       ·rcases lt_or_ge (i) (1) with csplit3|csplit3
        ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit13,csplit3]
        ·linarith only[eu,hv,lit2,csplit3]
       ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit13]
      ·linarith only[un,ut,nb,so,ii,en,we,pn,au,xf,bad,gdiv,cm,isrc,ma,csplit13]
     ·rcases lit10 with lit10|lit10|lit10|lit10
      ·linarith only[fixed,lit10]
      ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
       ·linarith only[ut,nv,hiv,w2,w5,fixed,lit0,lit10,lf,xf,bad,gdiv,cm,isrc,ma,csplit13]
       ·linarith only[un,ut,nb,so,en,hv,we,pn,au,lf,xf,bad,gdiv,cm,isrc,ma,csplit13]
      ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
       ·rcases lt_or_ge (e) (1) with csplit6|csplit6
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·linarith only[ut,we,w2,fixed,lit0,lit10,lit2,lf,xf,bad,gdiv,cm,isrc,ma,csplit6,csplit13]
         ·linarith only[ii,hv,lit2,csplit6]
         ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,ma,csplit13]
        ·linarith only[ut,nv,we,w2,w5,fixed,lit10,lf,xf,bad,gdiv,cm,isrc,ma,csplit6,csplit13]
       ·linarith only[un,ut,nb,so,en,hv,we,pn,au,lf,xf,bad,gdiv,cm,isrc,ma,csplit13]
      ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
       ·linarith only[ut,hiv,hv,we,w2,w5,fixed,lit10,lf,xf,bad,gdiv,cm,isrc,ma,csplit13]
       ·linarith only[ut,nb,so,ii,an,en,we,pn,au,lf,xf,bad,gdiv,cm,isrc,ma,csplit13]
     ·rcases lit10 with lit10|lit10|lit10|lit10
      ·linarith only[fixed,lit10]
      ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
       ·linarith only[ut,nv,hiv,w2,w5,fixed,lit0,lit10,lf,xf,bad,gdiv,cm,isrc,ma,csplit13]
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[ut,nv,hiv,w2,w5,au,lit0,lit10,lf,xf,bad,cm,isrc,dbl,ma]
        ·rcases first with first|first
         ·linarith only[first,dbl]
         ·linarith only[ut,nb,so,an,en,we,w2,pn,au,lit0,lf,xf,bad,cm,isrc,first,dbl]
        ·linarith only[un,ut,nb,so,en,hv,we,pn,au,lf,xf,bad,gdiv,cm,isrc,dbl,ma,csplit13]
        ·rcases first with first|first
         ·linarith only[ut,nv,hiv,w2,w5,au,lit0,lit10,xf,bad,cm,isrc,first,dbl,ma]
         ·linarith only[ut,nb,so,an,en,hv,we,pn,au,xf,bad,gdiv,cm,isrc,first,dbl,csplit13]
        ·rcases first with first|first
         ·linarith only[ut,nv,hiv,w2,w5,au,lit0,lit10,lf,xf,bad,cm,isrc,first,dbl,ma]
         ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases lt_or_ge (i) (1) with csplit3|csplit3
            ·rcases lt_or_ge (e) (1) with csplit6|csplit6
             ·linarith only[ut,ii,hv,we,w2,fixed,lit0,lit2,lf,xf,bad,gdiv,cm,first,dbl,csplit1,csplit6]
             ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,first,dbl,csplit1,csplit3,csplit6]
            ·rcases lt_or_ge ((c/1024)) (1) with csplit2|csplit2
             ·linarith only[ut,eu,we,w2,w5,fixed,lit0,lit10,lit2,lf,xf,bad,cm,cdiv,dbl,ma,csplit2]
             ·linarith only[ut,eu,hv,we,w2,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,ma,csplit1,csplit3,csplit2]
           ·rcases lt_or_ge (i) (1) with csplit3|csplit3
            ·linarith only[ut,hv,we,w2,w5,fixed,lit0,lit2,lf,xf,bad,gdiv,cm,first,dbl,csplit1,csplit3]
            ·linarith only[eu,hv,lit2,csplit3]
           ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,ma,csplit1]
          ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,lf,xf,bad,gdiv,cm,isrc,first,csplit1]
      ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
       ·linarith only[ut,nv,en,w2,w5,au,fixed,lit10,lf,xf,bad,gdiv,cm,isrc,ma,csplit13]
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·linarith only[ut,en,we,w2,au,lit0,lit10,lit2,lf,xf,bad,cm,isrc,dbl,ma]
         ·linarith only[ut,hiv,w2,w5,au,uv,lit10,lit2,lf,xf,bad,cm,isrc,dbl,ma]
         ·linarith only[ut,nv,en,we,w2,w5,au,lit2,lf,xf,bad,cm,isrc,dbl,ma]
        ·rcases first with first|first
         ·linarith only[first,dbl]
         ·linarith only[ut,nb,so,an,en,we,w2,pn,au,lit0,lf,xf,bad,cm,isrc,first,dbl]
        ·linarith only[un,ut,nb,so,en,hv,we,pn,au,lf,xf,bad,gdiv,cm,isrc,dbl,ma,csplit13]
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases first with first|first
          ·linarith only[ut,en,we,w2,au,lit0,lit10,lit2,xf,bad,cm,isrc,first,dbl,ma]
          ·linarith only[ut,nb,so,an,en,hv,we,pn,au,xf,bad,gdiv,cm,isrc,first,dbl,csplit13]
         ·rcases first with first|first
          ·linarith only[ut,hiv,w2,w5,au,uv,lit10,lit2,xf,bad,cm,isrc,first,dbl,ma]
          ·linarith only[ut,nb,so,ii,an,hv,we,pn,au,lit2,xf,bad,gdiv,cm,first,dbl,csplit13]
         ·rcases first with first|first
          ·linarith only[ut,nv,en,we,w2,w5,au,lit2,xf,bad,cm,isrc,first,dbl,ma]
          ·linarith only[un,ut,nb,so,en,hv,we,pn,au,xf,bad,gdiv,cm,isrc,first,dbl,csplit13]
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases first with first|first
          ·linarith only[ut,en,we,w2,au,lit0,lit10,lit2,lf,xf,bad,cm,isrc,first,dbl,ma]
          ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
           ·linarith only[ut,we,w2,au,fixed,lit0,lit10,lit2,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit1]
           ·linarith only[ut,nb,so,ii,an,en,hv,we,w2,pn,au,lf,xf,bad,gdiv,cm,first,csplit1]
         ·rcases first with first|first
          ·linarith only[ut,hiv,w2,w5,au,uv,lit10,lit2,lf,xf,bad,cm,isrc,first,dbl,ma]
          ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
           ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit10,lit2,lf,xf,bad,gdiv,cm,first,dbl,csplit1]
           ·linarith only[ut,nb,so,ii,an,hv,we,w2,pn,au,lit2,lf,xf,bad,gdiv,cm,first,csplit1]
         ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
          ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,ma,csplit1]
          ·rcases first with first|first
           ·linarith only[ut,nv,en,we,w2,w5,au,lit2,lf,xf,bad,cm,isrc,first,dbl,ma]
           ·linarith only[un,ut,nb,so,ii,en,hv,we,w2,pn,au,lf,xf,bad,gdiv,cm,first,csplit1]
      ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
       ·linarith only[ut,hiv,hv,we,w2,w5,fixed,lit10,lf,xf,bad,gdiv,cm,isrc,ma,csplit13]
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[ut,hiv,we,w2,w5,au,uv,lit10,lf,xf,bad,cm,isrc,dbl,ma]
        ·rcases first with first|first
         ·linarith only[first,dbl]
         ·linarith only[ut,nb,so,an,en,we,w2,pn,au,lit10,lf,xf,bad,cm,isrc,first,dbl]
        ·linarith only[ut,nb,so,an,en,hv,we,pn,au,lf,xf,bad,gdiv,cm,isrc,dbl,ma,csplit13]
        ·rcases first with first|first
         ·linarith only[ut,hiv,we,w2,w5,au,uv,lit10,xf,bad,cm,isrc,first,dbl,ma]
         ·linarith only[ut,nb,so,an,en,hv,we,pn,au,xf,bad,gdiv,cm,isrc,first,dbl,csplit13]
        ·rcases first with first|first
         ·linarith only[ut,hiv,we,w2,w5,au,uv,lit10,lf,xf,bad,cm,isrc,first,dbl,ma]
         ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit10,lit2,lf,xf,bad,gdiv,cm,first,dbl,csplit1]
           ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit10,lit2,lf,xf,bad,gdiv,cm,first,dbl,csplit1]
           ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,ma,csplit1]
          ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,lf,xf,bad,gdiv,cm,isrc,first,csplit1]
    ·rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
     ·rcases first with first|first
      ·linarith only[first,ma]
      ·rcases dbl with dbl|dbl|dbl|dbl|dbl
       ·linarith only[dbl,ma]
       ·linarith only[nb,so,an,en,we,w2,pn,au,fixed,lit0,lf,xf,bad,cm,isrc,first,dbl]
       ·linarith only[nb,so,an,en,we,pn,au,fixed,lit0,lf,xf,bad,cm,isrc,first,dbl,ma]
       ·linarith only[nb,so,an,en,we,pn,au,fixed,lit0,xf,bad,cm,isrc,first,dbl,ma]
       ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
        ·linarith only[hiv,hv,we,w5,au,uv,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit1]
        ·linarith only[nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,first,csplit1]
     ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,bad,gh,isrc,ma]
     ·linarith only[nb,so,an,en,cz,we,pn,au,fixed,lit0,lf,bad,gh,isrc,ma]
     ·linarith only[nb,so,an,en,cz,we,pn,au,fixed,lit0,xf,bad,gh,isrc,ma]
     ·rcases lt_or_ge (i) (1) with csplit3|csplit3
      ·rcases first with first|first
       ·rcases lt_or_ge ((T/4)) (1) with csplit4|csplit4
        ·rcases lt_or_ge (k) (282) with csplit28|csplit28
         ·linarith only[nb,so,nv,an,we,gh,ma,csplit28,csplit3]
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·linarith only[ii,hv,we,au,tu,fixed,lf,xf,bad,cm,isrc,first,ma,csplit4,csplit28,csplit0]
          ·rcases lt_or_ge (k) (283) with csplit5|csplit5
           ·linarith only[nb,so,nv,we,au,gh,ma,csplit0,csplit5,csplit3]
           ·linarith only[ii,en,hv,we,au,uv,tu,fixed,lf,xf,bad,cm,first,ma,csplit4,csplit5]
        ·rcases lt_or_ge (e) (1) with csplit6|csplit6
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·rcases lt_or_ge (((r-e)/2)) (231) with csplit7|csplit7
           ·linarith only[nb,so,nv,an,stepR,we,gh,ma,csplit3,csplit6,csplit7]
           ·linarith only[nb,so,ii,en,stepR,pn,tu,lf,xf,bad,cm,isrc,first,ma,csplit4,csplit0,csplit7]
          ·linarith only[nb,so,en,cz,hv,we,pn,au,tu,lf,xf,bad,gh,isrc,ma,csplit4,csplit0]
         ·linarith only[nb,so,an,cz,hv,we,pn,au,tu,lf,xf,bad,gh,ma,csplit4,csplit3,csplit6]
       ·linarith only[nb,so,an,en,cz,we,pn,au,fixed,lit0,lf,xf,bad,gh,isrc,first,ma]
      ·rcases lt_or_ge (k) (281) with csplit29|csplit29
       ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit29]
       ·linarith only[un,ut,cz,hv,we,pn,au,lf,xf,bad,gh,isrc,ma,csplit3,csplit29]
     ·linarith only[nb,so,an,en,cz,we,pn,au,fixed,lit0,bad,gh,isrc,ma]
     ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
      ·rcases lt_or_ge (i) (1) with csplit3|csplit3
       ·rcases lt_or_ge ((T/4)) (1) with csplit4|csplit4
        ·rcases lt_or_ge (w) (666) with csplit10|csplit10
         ·linarith only[un,ii,an,en,cz,we,au,tu,fixed,lf,bad,gh,ma,csplit4,csplit10]
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·rcases lt_or_ge (((r-e)/2)) (180) with csplit11|csplit11
           ·linarith only[nb,so,nv,stepR,we,tu,fixed,lf,bad,gdiv,cm,ma,csplit4,csplit10,csplit13,csplit0,csplit3,csplit11]
           ·linarith only[nb,so,nv,en,stepR,we,tu,fixed,lf,bad,gdiv,cm,isrc,ma,csplit4,csplit13,csplit0,csplit11]
          ·rcases lt_or_ge (k) (334) with csplit9|csplit9
           ·rcases lt_or_ge (e) (1) with csplit6|csplit6
            ·linarith only[nb,so,nv,we,au,gh,isrc,ma,csplit0,csplit9,csplit6]
            ·linarith only[ut,nb,so,cz,hv,we,pn,au,lf,bad,gh,isrc,ma,csplit0,csplit6]
           ·linarith only[ii,hv,we,pn,au,uv,tu,fixed,lf,bad,cm,isrc,ma,csplit4,csplit9]
        ·rcases fixed67 with fixed67|fixed67
         ·linarith only[un,tu,fixed67,csplit4]
         ·rcases lt_or_ge (w) (666) with csplit10|csplit10
          ·linarith only[ii,an,en,cz,hv,we,au,fixed67,lit0,lf,bad,gh,ma,csplit10]
          ·rcases lt_or_ge (e) (1) with csplit6|csplit6
           ·rcases lt_or_ge (k) (334) with csplit9|csplit9
            ·rcases lt_or_ge (((r-e)/2)) (180) with csplit11|csplit11
             ·linarith only[nb,so,nv,stepR,ma,csplit3,csplit6,csplit10,csplit11]
             ·linarith only[nb,so,nv,en,stepR,ma,csplit3,csplit9,csplit11]
            ·rcases lt_or_ge (u) (1) with csplit0|csplit0
             ·linarith only[ii,en,hv,we,pn,fixed67,lf,bad,gdiv,cm,ma,csplit10,csplit13,csplit0,csplit9]
             ·rcases lt_or_ge (w) (667) with csplit15|csplit15
              ·linarith only[ii,en,cz,hv,we,pn,au,fixed67,lf,bad,gh,ma,csplit0,csplit15]
              ·linarith only[ii,en,hv,we,pn,au,tu,lf,bad,cm,ma,csplit4,csplit0,csplit15,csplit9]
           ·linarith only[nb,so,an,hv,we,pn,au,tu,lf,bad,cm,ma,csplit4,csplit3,csplit6,csplit10]
       ·rcases lt_or_ge (((r-e)/2)) (179) with csplit16|csplit16
        ·rcases lt_or_ge (k) (332) with csplit17|csplit17
         ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit17]
         ·linarith only[an,eu,stepR,we,gh,ma,csplit17,csplit16]
        ·linarith only[ut,nb,so,nv,an,stepR,we,pn,au,lf,bad,cm,isrc,ma,csplit3,csplit16]
      ·linarith only[nb,so,an,en,we,pn,au,fixed,lit0,lf,bad,gdiv,cm,isrc,ma,csplit13]
     ·rcases lt_or_ge (u) (1) with csplit0|csplit0
      ·rcases lt_or_ge (i) (1) with csplit3|csplit3
       ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
        ·linarith only[hv,we,w2,w5,fixed,lit0,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit3,csplit13]
        ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,xf,bad,gdiv,cm,isrc,ma,csplit13]
       ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
        ·linarith only[hiv,hv,we,w2,w5,fixed,lit0,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit13]
        ·linarith only[ut,nb,so,an,en,we,pn,au,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit13]
      ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
       ·linarith only[hiv,hv,we,w5,au,uv,fixed,lit0,xf,bad,gdiv,cm,isrc,ma,csplit13]
       ·linarith only[nb,so,ii,en,we,pn,au,fixed,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit13]
     ·rcases lt_or_ge (u) (1) with csplit0|csplit0
      ·rcases lt_or_ge (i) (1) with csplit3|csplit3
       ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
        ·linarith only[hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit3,csplit13]
        ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,ma,csplit13]
       ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
        ·linarith only[hiv,hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit13]
        ·linarith only[ut,nb,so,nv,an,we,pn,au,lf,xf,bad,gdiv,cm,isrc,ma,csplit3,csplit13]
      ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
       ·linarith only[hiv,hv,we,w5,au,uv,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit13]
       ·linarith only[nb,so,ii,en,we,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit13]
     ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
      ·linarith only[hiv,we,w2,w5,au,uv,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit13]
      ·rcases first with first|first
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[hiv,we,w2,w5,au,uv,fixed,lit0,lf,xf,bad,cm,isrc,dbl,ma]
        ·linarith only[first,dbl]
        ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,dbl,ma,csplit13]
        ·linarith only[hiv,we,w2,w5,au,uv,fixed,lit0,xf,bad,cm,isrc,first,dbl,ma]
        ·linarith only[hiv,we,w2,w5,au,uv,fixed,lit0,lf,xf,bad,cm,isrc,first,dbl,ma]
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[hiv,we,w2,w5,au,uv,fixed,lit0,lf,xf,bad,cm,isrc,dbl,ma]
        ·linarith only[nb,so,an,en,we,w2,pn,au,fixed,lit0,lf,xf,bad,cm,isrc,first,dbl]
        ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,dbl,ma,csplit13]
        ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,xf,bad,gdiv,cm,isrc,first,dbl,csplit13]
        ·rcases lt_or_ge (u) (1) with csplit0|csplit0
         ·rcases lt_or_ge (i) (1) with csplit3|csplit3
          ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
           ·linarith only[hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit0,csplit3,csplit1]
           ·linarith only[nb,so,ii,an,en,we,w2,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,first,csplit1]
          ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
           ·linarith only[hiv,hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit0,csplit1]
           ·linarith only[ut,nb,so,nv,an,we,w2,pn,au,lf,xf,bad,gdiv,cm,isrc,first,csplit3,csplit1]
         ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
          ·linarith only[hiv,hv,we,w5,au,uv,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit1]
          ·linarith only[nb,so,ii,en,we,w2,w5,pn,au,fixed,lf,xf,bad,gdiv,cm,first,csplit0,csplit1]
   ·rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
    ·rcases first with first|first
     ·linarith only[first,ma]
     ·rcases dbl with dbl|dbl|dbl|dbl|dbl
      ·linarith only[dbl,ma]
      ·linarith only[ut,nb,so,an,en,we,w2,pn,au,lit0,lf,xf,bad,cm,isrc,first,dbl]
      ·linarith only[ut,nb,so,an,en,we,pn,au,lit0,lf,xf,bad,cm,isrc,first,dbl,ma]
      ·linarith only[ut,nb,so,an,en,we,pn,au,lit0,xf,bad,cm,isrc,first,dbl,ma]
      ·rcases fixed with fixed|fixed
       ·rcases lt_or_ge (v) (1) with csplit34|csplit34
        ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·linarith only[ut,eu,hv,we,w5,fixed,lit0,lit2,lf,xf,bad,gdiv,cm,first,dbl,csplit34,csplit1]
          ·rcases lt_or_ge (i) (1) with csplit3|csplit3
           ·linarith only[ut,hv,we,w5,fixed,lit0,lit2,lf,xf,bad,gdiv,cm,first,dbl,csplit34,csplit1,csplit3]
           ·linarith only[eu,lit2,csplit34,csplit3]
          ·linarith only[ut,nv,en,hv,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit1]
         ·linarith only[ut,ii,en,hv,we,w2,au,fixed,lit0,lf,xf,bad,gdiv,cm,first,csplit34,csplit1]
        ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
         ·linarith only[ut,hiv,hv,we,w2,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit34,csplit1]
         ·linarith only[ut,ii,hv,we,w2,pn,au,lit0,lf,xf,bad,gdiv,cm,isrc,first,csplit34,csplit1]
       ·rcases fixed67 with fixed67|fixed67
        ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
         ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit1]
         ·linarith only[ii,en,hv,we,w2,au,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,first,csplit1]
        ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
         ·linarith only[nv,en,hv,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit1]
         ·linarith only[ii,hv,we,w2,pn,au,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,first,csplit1]
    ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,bad,gh,isrc,ma]
    ·linarith only[ut,nb,so,an,en,cz,we,pn,au,lit0,lf,bad,gh,isrc,ma]
    ·linarith only[ut,nb,so,an,en,cz,we,pn,au,lit0,xf,bad,gh,isrc,ma]
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (v) (1) with csplit34|csplit34
      ·linarith only[ut,ii,en,cz,hv,we,fixed,lit0,lf,xf,bad,gh,ma,csplit34]
      ·rcases lt_or_ge (w) (563) with csplit27|csplit27
       ·linarith only[un,ut,ii,hiv,cz,we,au,lit0,lf,xf,bad,gh,isrc,ma,csplit27]
       ·rcases first with first|first
        ·linarith only[hv,we,first,ma,csplit27]
        ·linarith only[ut,nb,so,an,en,cz,we,pn,au,lf,xf,bad,gh,isrc,first,ma,csplit27]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[nb,so,ii,cz,hv,we,au,fixed,fixed67,lf,xf,bad,gh,isrc,ma]
      ·linarith only[nb,so,ii,cz,hv,we,pn,au,fixed67,lf,xf,bad,gh,isrc,ma]
    ·linarith only[ut,nb,so,an,en,cz,we,pn,au,lit0,bad,gh,isrc,ma]
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge (v) (1) with csplit34|csplit34
      ·linarith only[ut,ii,en,cz,hv,we,fixed,lit0,lf,bad,gh,ma,csplit34]
      ·rcases lt_or_ge (k) (336) with csplit35|csplit35
       ·rcases lt_or_ge (((r-e)/2)) (180) with csplit11|csplit11
        ·linarith only[eu,stepR,hv,we,gh,ma,csplit11]
        ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
         ·linarith only[ii,stepR,hv,we,gdiv,isrc,ma,csplit34,csplit35,csplit11,csplit13]
         ·linarith only[hv,we,gdiv,ma,csplit35,csplit13]
       ·linarith only[ut,ii,hiv,we,pn,au,uv,lit0,lf,bad,cm,isrc,ma,csplit35]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[un,nb,so,ii,cz,hv,we,au,fixed,fixed67,lf,bad,gh,isrc,ma]
      ·rcases tv with tv|tv
       ·linarith only[un,nb,so,ii,cz,hv,we,au,tv,fixed,lf,bad,gh,isrc,ma]
       ·linarith only[ii,en,cz,hv,we,au,tv,fixed67,lit0,lf,bad,gh,ma]
    ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
     ·rcases fixed with fixed|fixed
      ·rcases lt_or_ge (v) (1) with csplit34|csplit34
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·linarith only[ut,eu,hv,we,w5,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit34,csplit13]
        ·linarith only[ut,eu,hv,we,w5,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit34,csplit13]
        ·linarith only[ut,nv,en,hv,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit13]
       ·linarith only[ut,hiv,hv,we,w2,fixed,lit0,xf,bad,gdiv,cm,isrc,ma,csplit34,csplit13]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit13]
       ·linarith only[nv,en,hv,w2,w5,au,fixed67,lit0,xf,bad,gdiv,cm,isrc,ma,csplit13]
     ·linarith only[ut,nb,so,ii,hv,we,pn,au,xf,bad,gdiv,cm,isrc,ma,csplit13]
    ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
     ·rcases fixed with fixed|fixed
      ·linarith only[ut,nv,hiv,hv,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit13]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,ma,csplit13]
       ·linarith only[nv,en,hv,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit13]
     ·linarith only[ut,nb,so,ii,hv,we,pn,au,lf,xf,bad,gdiv,cm,isrc,ma,csplit13]
    ·rcases fixed with fixed|fixed
     ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
      ·linarith only[ut,nv,hiv,hv,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit13]
      ·rcases dbl with dbl|dbl|dbl|dbl|dbl
       ·linarith only[ut,nv,hiv,hv,w2,w5,au,lit0,lf,xf,bad,cm,isrc,dbl,ma]
       ·rcases first with first|first
        ·linarith only[first,dbl]
        ·linarith only[ut,nb,so,an,en,we,w2,pn,au,lit0,lf,xf,bad,cm,isrc,first,dbl]
       ·linarith only[ut,nb,so,ii,hv,we,pn,au,lf,xf,bad,gdiv,cm,isrc,dbl,ma,csplit13]
       ·rcases first with first|first
        ·linarith only[ut,nv,hiv,hv,w2,w5,au,lit0,xf,bad,cm,isrc,first,dbl,ma]
        ·linarith only[ut,nb,so,ii,hv,we,pn,au,xf,bad,gdiv,cm,isrc,first,dbl,csplit13]
       ·rcases lt_or_ge (v) (1) with csplit34|csplit34
        ·rcases first with first|first
         ·linarith only[ut,nv,hiv,hv,w2,w5,au,lit0,lf,xf,bad,cm,isrc,first,dbl,ma]
         ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·linarith only[ut,eu,hv,we,w5,fixed,lit0,lit2,lf,xf,bad,gdiv,cm,first,dbl,csplit34,csplit1]
           ·rcases lt_or_ge (i) (1) with csplit3|csplit3
            ·linarith only[ut,hv,we,w5,fixed,lit0,lit2,lf,xf,bad,gdiv,cm,first,dbl,csplit34,csplit1,csplit3]
            ·linarith only[eu,lit2,csplit34,csplit3]
           ·linarith only[ut,nv,en,hv,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,ma,csplit1]
          ·linarith only[ut,ii,en,hv,we,w2,au,fixed,lit0,lf,xf,bad,gdiv,cm,first,csplit34,csplit1]
        ·rcases first with first|first
         ·linarith only[ut,nv,hiv,hv,w2,w5,au,lit0,lf,xf,bad,cm,isrc,first,dbl,ma]
         ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
          ·linarith only[ut,hiv,hv,we,w2,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit34,csplit1]
          ·linarith only[ut,ii,hv,we,w2,pn,au,lit0,lf,xf,bad,gdiv,cm,isrc,first,csplit34,csplit1]
     ·rcases fixed67 with fixed67|fixed67
      ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
       ·linarith only[nv,en,we,w2,w5,au,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,ma,csplit13]
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[nv,an,en,w2,w5,au,fixed,fixed67,lf,xf,bad,cm,isrc,dbl,ma]
        ·rcases first with first|first
         ·linarith only[first,dbl]
         ·linarith only[nb,so,an,en,we,w2,pn,au,fixed,fixed67,lf,xf,bad,cm,isrc,first,dbl]
        ·linarith only[nb,so,ii,hv,we,au,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,ma,csplit13]
        ·linarith only[nb,so,ii,hv,we,au,fixed,fixed67,xf,bad,gdiv,cm,isrc,dbl,ma,csplit13]
        ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
         ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,ma,csplit1]
         ·rcases first with first|first
          ·linarith only[nv,an,en,w2,w5,au,fixed,fixed67,lf,xf,bad,cm,isrc,first,dbl,ma]
          ·linarith only[ii,en,hv,we,w2,au,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,first,csplit1]
      ·rcases lt_or_ge ((g/512)) (2) with csplit13|csplit13
       ·linarith only[nv,en,hv,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit13]
       ·rcases dbl with dbl|dbl|dbl|dbl|dbl
        ·linarith only[nv,en,hv,w2,w5,au,fixed67,lit0,lf,xf,bad,cm,isrc,dbl,ma]
        ·rcases first with first|first
         ·linarith only[first,dbl]
         ·linarith only[nb,so,ii,an,en,we,w2,pn,au,fixed,fixed67,lf,xf,bad,cm,first,dbl]
        ·linarith only[un,nb,so,ii,hv,we,pn,au,fixed67,lf,xf,bad,gdiv,cm,isrc,dbl,ma,csplit13]
        ·rcases first with first|first
         ·linarith only[en,hv,we,w2,w5,pn,au,fixed67,lit0,xf,bad,cm,first,dbl,ma]
         ·linarith only[un,nb,so,ii,hv,we,pn,au,fixed67,xf,bad,gdiv,cm,isrc,first,dbl,csplit13]
        ·rcases first with first|first
         ·linarith only[nv,en,hv,w2,w5,au,fixed67,lit0,lf,xf,bad,cm,isrc,first,dbl,ma]
         ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
          ·linarith only[nv,en,hv,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit1]
          ·linarith only[ii,hv,we,w2,pn,au,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,first,csplit1]

theorem fresh512v0 : EligibleF72 512 ⟨1000001000,1000001000,-2999999500,115437832,1384562328,-1499999880,-61904998,0,100595650,3000000120,66132940,98443607,-862214773,0,82871117,99529029,7738117⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 exact ⟨fresh512v0_zero,fresh512v0_far,fresh512v0_near,fresh512v0_main⟩

private theorem fresh512v3_zero:
 ∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 512 H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Mode53.f.zero H (k-r+w) z L xT yT →
  (4*(k-r+w)= -H → -H≤xT ∨ 0≤yT) →
  0≤Line53.price (⟨1000001000,1000001000,-2999999500,451852526,1500000120,-1951852366,-140316492,0,298048414,120,47952826,110689455,-1022845065,0,82524152,51130855,17978539⟩ : Line53) k r e w a 0 c b v i p T u z L xT yT 0:=by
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
  have source:i≤0∨e=0:=by clear * - s0 hiv nv ii;omega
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
  have pole72:4*(k-r+w)≤ -1024∨0≤4*(k-r+w)∨ -512≤xT∨0≤yT:=by clear * - div pole;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  have zeroC:k-r+w=0∧0≤L∧0≤xT∧0≤yT∨512≤4*(k-r+w)∧ -9*4*(k-r+w)≤yT∨4*(k-r+w)≤ -512∧11*4*(k-r+w)≤yT:=by clear * - cost;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2999999500)*v+(451852526)*k+(1500000120)*(r-u)+(-1951852366)*e+(-140316492)*(w-u)+(298048414)*c+(47952826)*p+(110689455)*T+(82524152)*L+(51130855)*xT+(17978539)*yT):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,nb,so,ii,hs,cz,gap,pn,bad,ezr,zeroC]
   ·linarith only[un,ut,ii,nv,cz,gap,pn,bad,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases payz with payz|payz|payz
    ·linarith only[ut,nv,en,cz,hz,tight,pn,fixed,lf,xf,bad,ez,payz,zeroC]
    ·linarith only[nv,rn,en,cz,tight,fixed,lf,xf,bad,ez,ezr,erz,payz,zeroC]
    ·rcases za with za|za|za
     ·linarith only[fixed,za]
     ·linarith only[un,ut,rn,en,lim,cz,lf,xf,bad,ez,ezr,payz,zeroC,za]
     ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
      ·linarith only[fixed,zero67plus]
      ·linarith only[un,ut,hiv,rn,lim,cz,lf,xf,bad,ez,ezr,payz,zeroC,zero67plus]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,rn,en,lim,cz,lf,xf,bad,ez,ezr,payz,zeroC,zero67]
       ·linarith only[ut,hiv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,za,zero67plus,zero67]
       ·linarith only[un,ut,hiv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,ezr,erz,zeroC,za,zero67]
       ·linarith only[ut,hiv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,za,zero67plus,zero67]
       ·linarith only[ut,hiv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,za,zero67plus,zero67]
      ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,xf,bad,ezr,erz,zeroC,zero67plus]
      ·linarith only[ut,rn,en,lim,cz,lf,xf,bad,ez,ezr,erz,zeroC,zero67plus]
      ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,ezr,erz,zeroC,za,zero67plus]
      ·linarith only[ut,hiv,rn,lim,cz,hz,lf,xf,bad,ez,ezr,erz,zeroC,zero67plus]
      ·linarith only[ut,hiv,rn,lim,cz,hz,lf,xf,bad,ez,ezr,erz,zeroC,zero67plus]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,ez,ezr,erz,zeroC]
    ·linarith only[nv,hiv,rn,en,cz,tight,floor,fixed67,lf,xf,bad,ezr,erz,zeroC]
  ·rcases pole72 with pole72|pole72|pole72|pole72
   ·linarith only[ut,nb,so,cz,pn,au,uk,uv,floor,lf,xf,bad,pole72,ez,kwz,zeroC]
   ·linarith only[pole72,zeroC]
   ·linarith only[ut,nb,so,ii,cz,pn,uk,uv,lf,bad,pole72,ez,kwz,zeroC]
   ·linarith only[ut,nb,so,cz,pn,au,uk,uv,floor,lf,xf,bad,pole72,ez,kwz,zeroC]

private theorem fresh512v3_far:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 512 H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  Mode53.f.far H (k-r+w) G a k r w i xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-2999999500,451852526,1500000120,-1951852366,-140316492,0,298048414,120,47952826,110689455,-1022845065,0,82524152,51130855,17978539⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have fy:4*(k-r+w)≤ -512∧11*4*(k-r+w)-7680≤yT∨0≤4*(k-r+w)∧ -7680≤yT:=by clear * - fyp;omega
  have fz:0≤k-r+w∨a+2*g≤k+2*w∨2*g+r-i≤2*k+2*w:=by clear * - fzp;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2999999500)*v+(451852526)*k+(1500000120)*(r-u)+(-1951852366)*e+(-140316492)*(w-u)+(298048414)*c+(120)*e+(47952826)*p+(110689455)*T+(-1022845065)*g+(82524152)*L+(51130855)*xT+(17978539)*yT):=by clear * - contra;omega
  rcases fy with fy|fy
  ·rcases fz with fz|fz|fz
   ·linarith only[fy,fz]
   ·linarith only[ut,nb,so,hiv,an,eu,cz,pn,au,floor,lf,xf,bad,gh,fy,fz]
   ·linarith only[ut,nb,so,nv,hiv,eu,cz,pn,uv,lf,xf,bad,gh,fy,fz]
  ·rcases ff with ff|ff
   ·linarith only[ut,nb,so,nv,hiv,eu,cz,pn,uv,lf,xf,bad,gh,ff,fy]
   ·linarith only[ut,nb,so,hiv,an,eu,cz,we,pn,au,floor,lf,xf,bad,gh,ff,fy]

private theorem fresh512v3_near:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 512 H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near Mode53.f.spec G H a r w i L xT yT → 0≤Line53.price (⟨1000001000,1000001000,-2999999500,451852526,1500000120,-1951852366,-140316492,0,298048414,120,47952826,110689455,-1022845065,0,82524152,51130855,17978539⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have gdiv:g=512*(g/512):=by clear * - hg;omega
  have cdiv:c=1024*(c/1024)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have large:8*k-4*w-34-31*i≤0∨5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u):=by clear * - f2;omega
  have nv2:v≤0∨2≤r:=by clear * - nr nv hiv ii;omega
  have mg:M≤4*g-512∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=512∨ -3072+5*M≤yT:=by clear * - my0;omega
  have mz:1024≤g∨M≤512∧ -5120≤yT∨M≤1024∧1024≤L∧0≤xT∧ -1024≤yT∨M≤1536∧1024≤L∧512≤xT∧3072≤yT∨2048≤L∧1536≤xT∧15360≤yT:=by
   rcases step with q|q
   ·exact .inr (mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2999999500)*v+(451852526)*k+(1500000120)*(r-u)+(-1951852366)*e+(-140316492)*(w-u)+(298048414)*c+(120)*e+(47952826)*p+(110689455)*T+(-1022845065)*g+(82524152)*L+(51130855)*xT+(17978539)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,hiv,rn,an,eu,pn,au,bad,rb,cm,nw,nm,ml,mx,my,mz]
   ·linarith only[ut,nb,so,hiv,an,eu,cz,pn,au,floor,bad,gh,nw,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,hiv,an,eu,cz,pn,au,floor,bad,gh,nw,nm,mx,mz]
   ·linarith only[ut,nb,so,hiv,an,eu,cz,pn,au,floor,bad,gh,nw,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,hiv,rn,an,eu,cz,pn,au,bad,rb,gh,nw,nm,ml,mx,mz]
  ·rcases lt_or_ge (((r-e)/2)) (0) with csplit7|csplit7
   ·linarith only[rn,eu,stepR,csplit7]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·rcases mg with mg|mg
      ·linarith only[ut,nb,so,nv,hiv,eu,pn,uv,bad,cm,nk,nm,ml,mx,mg,my,mz]
      ·rcases lt_or_ge ((c/1024)) (1) with csplit0|csplit0
       ·linarith only[cm,cdiv,mz,csplit0]
       ·rcases nv2 with nv2|nv2
        ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
         ·linarith only[un,ut,nb,so,hiv,eu,pn,ue,bad,gdiv,cdiv,nk,nv2,mx,mg,my,csplit0,csplit1]
         ·rcases lt_or_ge (i) (1) with csplit2|csplit2
          ·rcases lt_or_ge (e) (1) with csplit3|csplit3
           ·linarith only[ut,nb,so,rn,isrc,pn,ue,bad,gdiv,cm,nk,nv2,mx,mg,my,csplit1,csplit3]
           ·rcases lt_or_ge (w) (1) with csplit4|csplit4
            ·linarith only[un,ut,pn,ue,bad,gdiv,cm,nk,nv2,mx,mg,my,csplit1,csplit2,csplit3,csplit4]
            ·rcases fixed with fixed|fixed
             ·linarith only[ut,nb,so,nv,eu,pn,fixed,bad,gdiv,cm,nw,mx,mg,my,csplit1,csplit2,csplit4]
             ·rcases lt_or_ge (u) (1) with csplit5|csplit5
              ·linarith only[nb,so,nv,eu,pn,au,fixed,bad,gdiv,cm,nw,mx,mg,my,csplit1,csplit2,csplit4,csplit5]
              ·linarith only[eu,pn,au,uk,ue,fixed,bad,gdiv,cm,nk,nv2,mx,mg,my,csplit1,csplit2,csplit5]
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[ut,nb,so,eu,stepR,pn,fixed67,bad,gdiv,cm,nk,nv2,mx,mg,my,csplit1,csplit2,csplit7]
           ·rcases lt_or_ge (u) (1) with csplit5|csplit5
            ·linarith only[ut,nb,so,eu,stepR,pn,bad,gdiv,cm,nk,nv2,mx,mg,my,csplit1,csplit2,csplit7,csplit5]
            ·rcases lt_or_ge ((T/4)) (2) with csplit8|csplit8
             ·linarith only[hiv,eu,stepR,au,uk,tu,fixed67,bad,gdiv,cm,nk,nv2,mx,mg,my,csplit1,csplit7,csplit5,csplit8]
             ·linarith only[hiv,eu,stepR,pn,uk,ue,tu,bad,gdiv,cm,nk,nv2,mx,mg,my,csplit1,csplit7,csplit8]
        ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
         ·linarith only[ut,nb,so,ii,hiv,eu,pn,uv,bad,gdiv,cdiv,nk,nv2,mx,mg,my,csplit0,csplit1]
         ·rcases hv with hv|hv
          ·linarith only[ut,eu,hv,pn,uk,uv,ue,bad,gdiv,cm,nk,nv2,mx,mg,my,csplit1]
          ·rcases lt_or_ge (v) (1) with csplit9|csplit9
           ·linarith only[ut,ii,eu,hv,pn,au,bad,gdiv,cm,nk,nv2,mx,mg,my,csplit1,csplit9]
           ·rcases lt_or_ge (((r-e)/2)) (1) with csplit10|csplit10
            ·linarith only[eu,stepR,nv2,csplit10]
            ·linarith only[ut,nb,so,ii,hiv,eu,stepR,pn,uv,bad,gdiv,cm,nk,mx,mg,my,csplit1,csplit10]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,ul,uv,bad,gh,nk,nm,ml,mx,mz]
    ·linarith only[ut,nb,so,nv,hiv,eu,cz,pn,uv,bad,gh,nk,nm,mx,mz]
    ·linarith only[ut,nb,so,nv,hiv,eu,cz,pn,uv,bad,gh,nk,nm,ml,mx,mz]
    ·rcases mg with mg|mg
     ·rcases my with my|my
      ·linarith only[ut,nb,so,nv,hiv,eu,pn,uv,bad,cm,nk,nm,mg,my,mz]
      ·linarith only[ut,nb,so,nv,hiv,eu,pn,uv,bad,cm,nk,nm,ml,mx,mg,my,mz]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (i) (1) with csplit2|csplit2
       ·rcases lt_or_ge (e) (1) with csplit3|csplit3
        ·rcases lt_or_ge ((g/512)) (2) with csplit11|csplit11
         ·linarith only[ut,nb,so,rn,hv,isrc,pn,ur,bad,gdiv,cm,nk,mg,mz,csplit3,csplit11]
         ·rcases my with my|my
          ·linarith only[gdiv,my,csplit11]
          ·rcases lt_or_ge ((c/1024)) (1) with csplit0|csplit0
           ·linarith only[gdiv,cm,cdiv,csplit11,csplit0]
           ·linarith only[ut,nb,so,rn,hv,isrc,pn,ue,bad,cm,cdiv,nk,mx,mg,my,csplit3,csplit0]
        ·rcases lt_or_ge (k) (1) with csplit12|csplit12
         ·linarith only[un,nb,so,nv,ue,nk,csplit2,csplit3,csplit12]
         ·rcases lt_or_ge ((g/512)) (2) with csplit11|csplit11
          ·linarith only[un,ut,eu,hv,pn,ue,bad,gdiv,cm,nk,mg,mz,csplit2,csplit12,csplit11]
          ·rcases my with my|my
           ·linarith only[gdiv,my,csplit11]
           ·rcases lt_or_ge ((c/1024)) (1) with csplit0|csplit0
            ·linarith only[gdiv,cm,cdiv,csplit11,csplit0]
            ·linarith only[un,ut,eu,hv,pn,ue,bad,cm,cdiv,nk,mx,mg,my,csplit2,csplit12,csplit0]
       ·rcases lt_or_ge (w) (2) with csplit13|csplit13
        ·rcases lt_or_ge (k) (0) with csplit14|csplit14
         ·linarith only[nb,so,nv,stepR,isrc,nk,csplit13,csplit14,csplit7]
         ·rcases lt_or_ge (w) (1) with csplit4|csplit4
          ·rcases lt_or_ge (k) (1) with csplit12|csplit12
           ·linarith only[nv,stepR,isrc,nk,csplit2,csplit4,csplit12,csplit7]
           ·rcases lt_or_ge (w) (0) with csplit6|csplit6
            ·rcases lt_or_ge (k) (2) with csplit18|csplit18
             ·linarith only[nv,stepR,isrc,nk,csplit2,csplit6,csplit18,csplit7]
             ·rcases lt_or_ge ((g/512)) (2) with csplit11|csplit11
              ·linarith only[ut,hiv,rn,eu,hv,pn,ue,bad,gdiv,cm,nk,mg,mz,csplit18,csplit11]
              ·rcases my with my|my
               ·linarith only[gdiv,my,csplit11]
               ·rcases lt_or_ge ((c/1024)) (1) with csplit0|csplit0
                ·linarith only[gdiv,cm,cdiv,csplit11,csplit0]
                ·linarith only[ut,hiv,rn,eu,hv,pn,ue,bad,cm,cdiv,nk,mx,mg,my,csplit18,csplit0]
            ·rcases fixed with fixed|fixed
             ·rcases lt_or_ge ((g/512)) (2) with csplit11|csplit11
              ·linarith only[ut,eu,hv,pn,fixed,bad,gdiv,cm,nk,mg,mz,csplit2,csplit12,csplit6,csplit11]
              ·rcases my with my|my
               ·linarith only[gdiv,my,csplit11]
               ·rcases lt_or_ge ((c/1024)) (1) with csplit0|csplit0
                ·linarith only[gdiv,cm,cdiv,csplit11,csplit0]
                ·linarith only[ut,eu,hv,pn,fixed,bad,cm,cdiv,nk,mx,mg,my,csplit2,csplit12,csplit6,csplit0]
             ·rcases fixed67 with fixed67|fixed67
              ·rcases lt_or_ge ((g/512)) (2) with csplit11|csplit11
               ·linarith only[ut,eu,hv,au,fixed,fixed67,bad,gdiv,cm,nk,mg,mz,csplit2,csplit12,csplit6,csplit11]
               ·rcases my with my|my
                ·linarith only[gdiv,my,csplit11]
                ·rcases lt_or_ge ((c/1024)) (1) with csplit0|csplit0
                 ·linarith only[gdiv,cm,cdiv,csplit11,csplit0]
                 ·linarith only[ut,eu,hv,au,fixed,fixed67,bad,cm,cdiv,nk,mx,mg,my,csplit2,csplit12,csplit6,csplit0]
              ·rcases lt_or_ge ((g/512)) (2) with csplit11|csplit11
               ·linarith only[eu,hv,pn,au,ue,fixed67,bad,gdiv,cm,nk,mg,mz,csplit2,csplit12,csplit6,csplit11]
               ·rcases my with my|my
                ·linarith only[gdiv,my,csplit11]
                ·rcases lt_or_ge ((c/1024)) (1) with csplit0|csplit0
                 ·linarith only[gdiv,cm,cdiv,csplit11,csplit0]
                 ·linarith only[eu,hv,pn,au,ue,fixed67,bad,cm,cdiv,nk,mx,mg,my,csplit2,csplit12,csplit6,csplit0]
          ·rcases fixed67 with fixed67|fixed67
           ·rcases lt_or_ge ((g/512)) (2) with csplit11|csplit11
            ·linarith only[ut,eu,hv,pn,fixed67,bad,gdiv,cm,nk,mg,mz,csplit2,csplit14,csplit4,csplit11]
            ·rcases my with my|my
             ·linarith only[gdiv,my,csplit11]
             ·rcases lt_or_ge ((c/1024)) (1) with csplit0|csplit0
              ·linarith only[gdiv,cm,cdiv,csplit11,csplit0]
              ·linarith only[ut,eu,hv,pn,fixed67,bad,cm,cdiv,nk,mx,mg,my,csplit2,csplit14,csplit4,csplit0]
           ·rcases lt_or_ge (u) (1) with csplit5|csplit5
            ·rcases lt_or_ge ((g/512)) (2) with csplit11|csplit11
             ·linarith only[eu,hv,pn,au,fixed67,bad,gdiv,cm,nk,mg,mz,csplit2,csplit14,csplit4,csplit5,csplit11]
             ·rcases my with my|my
              ·linarith only[gdiv,my,csplit11]
              ·rcases lt_or_ge ((c/1024)) (1) with csplit0|csplit0
               ·linarith only[gdiv,cm,cdiv,csplit11,csplit0]
               ·linarith only[eu,hv,pn,au,fixed67,bad,cm,cdiv,nk,mx,mg,my,csplit2,csplit14,csplit4,csplit5,csplit0]
            ·rcases lt_or_ge ((T/4)) (2) with csplit8|csplit8
             ·rcases lt_or_ge ((g/512)) (2) with csplit11|csplit11
              ·linarith only[eu,hv,au,ue,tu,fixed67,bad,gdiv,cm,nk,mg,mz,csplit2,csplit14,csplit5,csplit8,csplit11]
              ·rcases my with my|my
               ·linarith only[gdiv,my,csplit11]
               ·rcases lt_or_ge ((c/1024)) (1) with csplit0|csplit0
                ·linarith only[gdiv,cm,cdiv,csplit11,csplit0]
                ·linarith only[eu,hv,au,ue,tu,fixed67,bad,cm,cdiv,nk,mx,mg,my,csplit2,csplit14,csplit5,csplit8,csplit0]
             ·rcases lt_or_ge ((g/512)) (2) with csplit11|csplit11
              ·linarith only[hiv,eu,hv,pn,ue,tu,bad,gdiv,cm,nk,mg,mz,csplit14,csplit5,csplit8,csplit11]
              ·rcases my with my|my
               ·linarith only[gdiv,my,csplit11]
               ·rcases lt_or_ge ((c/1024)) (1) with csplit0|csplit0
                ·linarith only[gdiv,cm,cdiv,csplit11,csplit0]
                ·linarith only[hiv,eu,hv,pn,ue,tu,bad,cm,cdiv,nk,mx,mg,my,csplit14,csplit5,csplit8,csplit0]
        ·rcases lt_or_ge (u) (1) with csplit5|csplit5
         ·rcases lt_or_ge ((g/512)) (2) with csplit11|csplit11
          ·linarith only[ut,nb,so,nv,hiv,eu,pn,bad,gdiv,cm,nw,mg,mz,csplit13,csplit5,csplit11]
          ·rcases my with my|my
           ·linarith only[gdiv,my,csplit11]
           ·rcases lt_or_ge ((c/1024)) (1) with csplit0|csplit0
            ·linarith only[gdiv,cm,cdiv,csplit11,csplit0]
            ·linarith only[ut,nb,so,nv,hiv,eu,pn,bad,cm,cdiv,nw,mx,mg,my,csplit13,csplit5,csplit0]
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[ut,fixed67,csplit5]
          ·rcases lt_or_ge ((g/512)) (2) with csplit11|csplit11
           ·linarith only[hiv,eu,hv,pn,au,uk,fixed67,bad,gdiv,cm,nk,mg,mz,csplit13,csplit5,csplit11]
           ·rcases my with my|my
            ·linarith only[gdiv,my,csplit11]
            ·rcases lt_or_ge ((c/1024)) (1) with csplit0|csplit0
             ·linarith only[gdiv,cm,cdiv,csplit11,csplit0]
             ·linarith only[hiv,eu,hv,pn,au,uk,fixed67,bad,cm,cdiv,nk,mx,mg,my,csplit13,csplit5,csplit0]
      ·rcases lt_or_ge (w) (1) with csplit4|csplit4
       ·rcases lt_or_ge (v) (1) with csplit9|csplit9
        ·rcases lt_or_ge ((g/512)) (2) with csplit11|csplit11
         ·linarith only[ut,eu,hv,pn,au,ue,bad,gdiv,cm,nk,mg,mz,csplit9,csplit11]
         ·rcases my with my|my
          ·linarith only[gdiv,my,csplit11]
          ·rcases lt_or_ge ((c/1024)) (1) with csplit0|csplit0
           ·linarith only[gdiv,cm,cdiv,csplit11,csplit0]
           ·linarith only[ut,eu,hv,pn,au,ue,bad,cm,cdiv,nk,mx,mg,my,csplit9,csplit0]
        ·rcases nv2 with nv2|nv2
         ·linarith only[nv2,csplit9]
         ·rcases lt_or_ge (k) (3) with csplit20|csplit20
          ·rcases lt_or_ge (((r-e)/2)) (1) with csplit10|csplit10
           ·linarith only[eu,stepR,nv2,csplit10]
           ·linarith only[ii,stepR,isrc,nk,csplit4,csplit9,csplit20,csplit10]
          ·rcases lt_or_ge (w) (0) with csplit6|csplit6
           ·rcases lt_or_ge (k) (4) with csplit21|csplit21
            ·rcases lt_or_ge (((r-e)/2)) (1) with csplit10|csplit10
             ·linarith only[eu,stepR,nv2,csplit10]
             ·linarith only[ii,stepR,isrc,nk,csplit9,csplit6,csplit21,csplit10]
            ·rcases lt_or_ge ((g/512)) (2) with csplit11|csplit11
             ·linarith only[ut,ii,hiv,eu,au,uv,floor,bad,gdiv,cm,nk,nv2,mg,mz,csplit21,csplit11]
             ·rcases my with my|my
              ·linarith only[gdiv,my,csplit11]
              ·rcases lt_or_ge ((c/1024)) (1) with csplit0|csplit0
               ·linarith only[gdiv,cm,cdiv,csplit11,csplit0]
               ·linarith only[ut,ii,hiv,eu,au,uv,floor,bad,cm,cdiv,nk,nv2,mx,mg,my,csplit21,csplit0]
           ·rcases lt_or_ge ((g/512)) (2) with csplit11|csplit11
            ·linarith only[ut,ii,hiv,eu,pn,uv,bad,gdiv,cm,nk,mg,mz,csplit20,csplit6,csplit11]
            ·rcases my with my|my
             ·linarith only[gdiv,my,csplit11]
             ·rcases lt_or_ge ((c/1024)) (1) with csplit0|csplit0
              ·linarith only[gdiv,cm,cdiv,csplit11,csplit0]
              ·linarith only[ut,ii,hiv,eu,pn,uv,bad,cm,cdiv,nk,mx,mg,my,csplit20,csplit6,csplit0]
       ·rcases lt_or_ge ((g/512)) (2) with csplit11|csplit11
        ·linarith only[ut,hiv,eu,hv,pn,au,bad,gdiv,cm,nk,nw,mg,mz,csplit4,csplit11]
        ·rcases my with my|my
         ·linarith only[gdiv,my,csplit11]
         ·rcases lt_or_ge ((c/1024)) (1) with csplit0|csplit0
          ·linarith only[gdiv,cm,cdiv,csplit11,csplit0]
          ·linarith only[ut,hiv,eu,hv,pn,au,bad,cm,cdiv,nk,nw,mx,mg,my,csplit4,csplit0]

private theorem fresh512v3_main:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 512 H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → Mode53.f.main H (k-r+w) G L xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-2999999500,451852526,1500000120,-1951852366,-140316492,0,298048414,120,47952826,110689455,-1022845065,0,82524152,51130855,17978539⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  change g=512 → 7*512≤4*(k-r+w) → (4*(k-r+w)=7*512 ∧ -9*512≤yT)∨8*512≤4*(k-r+w) at se
  simp only[Mode53.spec,pSpec45] at rest
  unfold Main at one
  simp only[Mode53.spec,pSpec45] at one
  have step:=h.step gh
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have gdiv:g=512*(g/512):=by clear * - hg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  have first:g=512∨ -3072≤yT:=by clear * - rest step;omega
  have ma:1024≤g∨4*(k-r+w)=0∧0≤L∧ -512≤xT∧ -5120≤yT∨4*(k-r+w)=512∧0≤xT∧ -1536≤yT∨4*(k-r+w)=1024∧0≤L∧0≤yT∨4*(k-r+w)=1536∧ -6656≤yT∨4*(k-r+w)=2048∧0≤L∧ -512≤xT∧ -1024≤yT∨4*(k-r+w)=2560∧0≤xT∧ -1536≤yT∨4*(k-r+w)=3072∧0≤L∧ -6144≤yT∨4*(k-r+w)=3584∧ -4608≤yT∨4096≤4*(k-r+w)∧ -7680≤yT:=by
   rcases step with q|q
   ·right
    have vals: 4*(k-r+w)=0∧0≤L∧ -512≤xT∧ -5120≤yT ∨ 4*(k-r+w)=512∧0≤xT∧ -1536≤yT ∨ 4*(k-r+w)=1024∧0≤L∧0≤yT ∨ 4*(k-r+w)=1536∧ -6656≤yT ∨ 4*(k-r+w)=2048∧0≤L∧ -512≤xT∧ -1024≤yT ∨ 4*(k-r+w)=2560∧0≤xT∧ -1536≤yT ∨ 4*(k-r+w)=3072∧0≤L∧ -6144≤yT ∨ 7*512≤4*(k-r+w)∧ -15*512≤yT := by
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
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2999999500)*v+(451852526)*k+(1500000120)*(r-u)+(-1951852366)*e+(-140316492)*(w-u)+(298048414)*c+(120)*e+(47952826)*p+(110689455)*T+(-1022845065)*g+(82524152)*L+(51130855)*xT+(17978539)*yT):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases first with first|first
   ·linarith only[first,ma]
   ·linarith only[ut,nb,so,nv,hiv,an,eu,we,w2,pn,au,lf,xf,bad,cm,first,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[ut,nb,so,hiv,an,eu,cz,wh,we,pn,au,lf,bad,gh,ma]
  ·linarith only[ut,nb,so,hiv,an,eu,cz,we,pn,au,floor,xf,bad,gh,ma]
  ·rcases lt_or_ge (w) (563) with csplit0|csplit0
   ·linarith only[un,ut,ii,hiv,eu,cz,we,pn,au,lf,xf,bad,gh,ma,csplit0]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (k) (281) with csplit1|csplit1
     ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit1]
     ·rcases lt_or_ge (i) (1) with csplit2|csplit2
      ·rcases lt_or_ge (k) (282) with csplit3|csplit3
       ·linarith only[nb,so,nv,an,we,gh,ma,csplit2,csplit3]
       ·linarith only[ut,ii,an,eu,cz,hv,we,pn,au,lf,xf,bad,gh,ma,csplit3]
      ·rcases lt_or_ge (u) (1) with csplit4|csplit4
       ·rcases lt_or_ge (w) (564) with csplit5|csplit5
        ·linarith only[un,ut,eu,cz,hv,we,pn,au,lf,xf,bad,gh,ma,csplit2,csplit5]
        ·linarith only[ut,eu,hv,we,pn,au,lf,xf,bad,cm,ma,csplit1,csplit2,csplit4,csplit5]
       ·linarith only[ut,nb,so,hiv,eu,cz,we,pn,au,lf,xf,bad,gh,ma,csplit1,csplit4]
    ·rcases first with first|first
     ·linarith only[hv,we,first,ma,csplit0]
     ·linarith only[ut,nb,so,hiv,an,eu,cz,we,pn,au,lf,xf,bad,gh,first,ma,csplit0]
  ·linarith only[ut,nb,so,hiv,an,eu,cz,we,pn,au,floor,bad,gh,ma]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (k) (334) with csplit7|csplit7
    ·rcases lt_or_ge (w) (666) with csplit8|csplit8
     ·linarith only[an,we,gh,ma,csplit7,csplit8]
     ·rcases lt_or_ge (k) (332) with csplit9|csplit9
      ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit9]
      ·rcases lt_or_ge (u) (1) with csplit4|csplit4
       ·rcases lt_or_ge ((g/512)) (2) with csplit10|csplit10
        ·rcases lt_or_ge (i) (1) with csplit2|csplit2
         ·rcases fixed with fixed|fixed
          ·linarith only[ut,nb,so,nv,eu,pn,fixed,lf,bad,gdiv,cm,ma,csplit8,csplit2,csplit10]
          ·linarith only[nb,so,nv,eu,we,pn,fixed,lf,bad,gdiv,cm,ma,csplit8,csplit2,csplit10,csplit4]
         ·rcases lt_or_ge (((r-e)/2)) (179) with csplit11|csplit11
          ·linarith only[an,eu,stepR,we,gh,ma,csplit9,csplit11]
          ·linarith only[ut,nb,so,eu,stepR,hv,pn,lf,bad,gdiv,cm,ma,csplit2,csplit4,csplit11,csplit10]
        ·linarith only[ut,nb,so,hiv,an,eu,we,pn,au,lf,bad,gdiv,cm,ma,csplit7,csplit10]
       ·linarith only[ut,nb,so,nv,hiv,eu,cz,we,pn,au,lf,bad,gh,ma,csplit4]
    ·linarith only[un,ut,ii,eu,cz,hv,we,pn,au,lf,bad,gh,ma,csplit7]
   ·rcases lt_or_ge (((r-e)/2)) (180) with csplit12|csplit12
    ·linarith only[eu,stepR,hv,we,gh,ma,csplit12]
    ·linarith only[un,ut,nb,so,ii,eu,stepR,we,pn,au,uv,lf,bad,cm,ma,csplit12]
  ·rcases lt_or_ge ((g/512)) (2) with csplit10|csplit10
   ·rcases lit0 with lit0|lit0|lit0
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[fixed67,lit0]
     ·linarith only[nv,hiv,eu,we,w2,w5,au,floor,fixed67,xf,bad,gdiv,cm,ma,csplit10]
    ·rcases fixed with fixed|fixed
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (p) (1654) with csplit13|csplit13
       ·linarith only[ut,nv,hiv,eu,we,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit10,csplit13]
       ·rcases lt_or_ge (i) (1) with csplit2|csplit2
        ·linarith only[ut,eu,we,w2,w5,au,fixed,lit0,xf,bad,gdiv,cm,ma,csplit10,csplit2]
        ·linarith only[ut,nv,eu,we,w2,au,fixed,xf,bad,gdiv,cm,ma,csplit10,csplit13,csplit2]
      ·linarith only[ut,nv,eu,we,w2,w5,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit10]
      ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit10]
     ·linarith only[nv,hiv,eu,we,w2,w5,au,fixed,lit0,xf,bad,gdiv,cm,ma,csplit10]
    ·rcases fixed with fixed|fixed
     ·rcases hv with hv|hv
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (i) (1) with csplit2|csplit2
        ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit0,xf,bad,gdiv,cm,ma,csplit10,csplit2]
        ·rcases lt_or_ge (p) (1654) with csplit13|csplit13
         ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit10,csplit2,csplit13]
         ·linarith only[ut,nv,eu,we,w2,au,fixed,xf,bad,gdiv,cm,ma,csplit10,csplit2,csplit13]
       ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit10]
       ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit10]
      ·rcases lt_or_ge (v) (1) with csplit14|csplit14
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·rcases lt_or_ge (i) (1) with csplit2|csplit2
         ·linarith only[ut,eu,hv,we,w5,fixed,lit0,xf,bad,gdiv,cm,ma,csplit14,csplit2,csplit10]
         ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit14,csplit2,csplit10]
        ·rcases lt_or_ge (i) (1) with csplit2|csplit2
         ·linarith only[ut,eu,hv,we,w5,fixed,lit0,xf,bad,gdiv,cm,ma,csplit14,csplit2,csplit10]
         ·linarith only[eu,lit2,csplit14,csplit2]
        ·linarith only[ut,nv,hiv,hv,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit10]
       ·linarith only[ut,hiv,eu,hv,we,w2,fixed,lit0,xf,bad,gdiv,cm,ma,csplit14,csplit10]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,fixed67,xf,bad,gdiv,cm,ma,csplit10]
      ·linarith only[nv,hiv,eu,we,w2,w5,au,fixed67,lit0,xf,bad,gdiv,cm,ma,csplit10]
   ·linarith only[un,ut,nb,so,hiv,an,eu,we,pn,au,xf,bad,gdiv,cm,ma,csplit10]
  ·rcases lt_or_ge ((g/512)) (2) with csplit10|csplit10
   ·rcases fixed with fixed|fixed
    ·rcases lit0 with lit0|lit0|lit0
     ·linarith only[fixed,lit0]
     ·linarith only[ut,nv,hiv,eu,we,w2,w5,au,lit0,lf,xf,bad,gdiv,cm,ma,csplit10]
     ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,ma,csplit10]
    ·linarith only[nv,hiv,eu,we,w2,w5,au,floor,fixed,lf,xf,bad,gdiv,cm,ma,csplit10]
   ·linarith only[un,ut,nb,so,hiv,an,eu,we,pn,au,lf,xf,bad,gdiv,cm,ma,csplit10]
  ·rcases lt_or_ge ((g/512)) (2) with csplit10|csplit10
   ·linarith only[ut,nv,hiv,eu,we,w2,w5,au,floor,lf,xf,bad,gdiv,cm,ma,csplit10]
   ·linarith only[ut,nb,so,nv,hiv,an,eu,we,w2,pn,au,lf,xf,bad,gdiv,cm,ma,csplit10]

theorem fresh512v3 : EligibleF72 512 ⟨1000001000,1000001000,-2999999500,451852526,1500000120,-1951852366,-140316492,0,298048414,120,47952826,110689455,-1022845065,0,82524152,51130855,17978539⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 exact ⟨fresh512v3_zero,fresh512v3_far,fresh512v3_near,fresh512v3_main⟩

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.PoleRules72

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace
set_option autoImplicit false
set_option maxHeartbeats 85000000
set_option maxRecDepth 9000


private theorem fresh1024v0_zero:
 ∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 1024 H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Mode53.f.zero H (k-r+w) z L xT yT →
  (4*(k-r+w)= -H → -H≤xT ∨ 0≤yT) →
  0≤Line53.price (⟨1000001000,1000001000,-2999999500,401634556,1364074289,-1765708565,-129782854,0,268121212,3000000120,43576228,65067617,-926150891,0,74030882,47780658,16222856⟩ : Line53) k r e w a 0 c b v i p T u z L xT yT 0:=by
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
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have large:8*k-4*w-34-31*i≤0∨5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u):=by clear * - f2;omega
  have fZ:T≤0∨2≤T:=by clear * - pl;omega
  have pole72:4*(k-r+w)≤ -2048∨0≤4*(k-r+w)∨ -1024≤xT∨0≤yT:=by clear * - div pole;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  have zeroC:k-r+w=0∧0≤L∧0≤xT∧0≤yT∨1024≤4*(k-r+w)∧ -9*4*(k-r+w)≤yT∨4*(k-r+w)≤ -1024∧11*4*(k-r+w)≤yT:=by clear * - cost;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2999999500)*v+(401634556)*k+(1364074289)*(r-u)+(-1765708565)*e+(-129782854)*(w-u)+(268121212)*c+(43576228)*p+(65067617)*T+(74030882)*L+(47780658)*xT+(16222856)*yT):=by clear * - contra;omega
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
      ·linarith only[ut,hiv,rn,lim,cz,lf,xf,bad,ez,ezr,erz,zeroC,zero67plus]
      ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,ezr,erz,zeroC,za,zero67plus]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,ez,ezr,erz,zeroC]
    ·rcases lt_or_ge (i) (1) with csplit0|csplit0
     ·linarith only[nv,rn,en,cz,tight,floor,fixed67,lf,xf,bad,ezr,erz,zeroC,csplit0]
     ·rcases lt_or_ge ((T/4)) (515) with csplit1|csplit1
      ·linarith only[nv,hiv,rn,en,cz,tight,tu,fixed67,lf,xf,bad,ezr,erz,zeroC,csplit1]
      ·linarith only[rn,en,cz,hz,tight,tu,floor,lf,xf,bad,ez,ezr,erz,zeroC,csplit1]
  ·rcases pole72 with pole72|pole72|pole72|pole72
   ·linarith only[ut,nb,so,cz,pn,au,uk,uv,floor,lf,xf,bad,pole72,ez,kwz,zeroC]
   ·linarith only[pole72,zeroC]
   ·linarith only[ut,nb,so,ii,cz,pn,uk,uv,lf,bad,pole72,ez,kwz,zeroC]
   ·linarith only[ut,nb,so,cz,pn,au,uk,uv,floor,lf,xf,bad,pole72,ez,kwz,zeroC]

private theorem fresh1024v0_far:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 1024 H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  Mode53.f.far H (k-r+w) G a k r w i xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-2999999500,401634556,1364074289,-1765708565,-129782854,0,268121212,3000000120,43576228,65067617,-926150891,0,74030882,47780658,16222856⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have fy:4*(k-r+w)≤ -1024∧11*4*(k-r+w)-15360≤yT∨0≤4*(k-r+w)∧ -15360≤yT:=by clear * - fyp;omega
  have fz:0≤k-r+w∨a+2*g≤k+2*w∨2*g+r-i≤2*k+2*w:=by clear * - fzp;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2999999500)*v+(401634556)*k+(1364074289)*(r-u)+(-1765708565)*e+(-129782854)*(w-u)+(268121212)*c+(3000000120)*e+(43576228)*p+(65067617)*T+(-926150891)*g+(74030882)*L+(47780658)*xT+(16222856)*yT):=by clear * - contra;omega
  rcases fy with fy|fy
  ·rcases fz with fz|fz|fz
   ·linarith only[fy,fz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,xf,bad,gh,fy,fz]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,fy,fz]
  ·rcases ff with ff|ff
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,fy]
   ·linarith only[ut,nb,so,an,en,cz,we,isrc,pn,au,floor,lf,xf,bad,gh,ff,fy]

private theorem fresh1024v0_near:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 1024 H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near Mode53.f.spec G H a r w i L xT yT → 0≤Line53.price (⟨1000001000,1000001000,-2999999500,401634556,1364074289,-1765708565,-129782854,0,268121212,3000000120,43576228,65067617,-926150891,0,74030882,47780658,16222856⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have gdiv:g=1024*(g/1024):=by clear * - hg;omega
  have cdiv:c=2048*(c/2048)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have mg:M≤4*g-1024∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=1024∨ -6144+5*M≤yT:=by clear * - my0;omega
  have mz:2048≤g∨M≤1024∧ -10240≤yT∨M≤2048∧2048≤L∧0≤xT∧ -2048≤yT∨M≤3072∧2048≤L∧1024≤xT∧6144≤yT∨4096≤L∧3072≤xT∧30720≤yT:=by
   rcases step with q|q
   ·exact .inr (mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2999999500)*v+(401634556)*k+(1364074289)*(r-u)+(-1765708565)*e+(-129782854)*(w-u)+(268121212)*c+(3000000120)*e+(43576228)*p+(65067617)*T+(-926150891)*g+(74030882)*L+(47780658)*xT+(16222856)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,an,en,isrc,pn,au,floor,bad,rb,cm,nw,nm,ml,mx,my,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,nm,mx,mz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,bad,gh,nw,nm,ml,mx,mz]
   ·linarith only[nb,so,rn,an,en,cz,isrc,pn,au,floor,bad,rb,gh,nw,nm,ml,mx,mz]
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·rcases mg with mg|mg
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nk,nm,ml,mx,mg,my,mz]
     ·rcases lt_or_ge ((c/2048)) (1) with csplit0|csplit0
      ·linarith only[cm,cdiv,mz,csplit0]
      ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,cm,cdiv,nk,nm,mx,mg,my,csplit0]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nk,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nk,nm,mx,mz]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nk,nm,ml,mx,mz]
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nk,nm,mg,my,mz]
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nk,nm,ml,mx,mg,my,mz]
    ·rcases lt_or_ge ((g/1024)) (2) with csplit1|csplit1
     ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,gdiv,cm,nk,mg,mz,csplit1]
     ·rcases my with my|my
      ·linarith only[gdiv,my,csplit1]
      ·rcases lt_or_ge ((c/2048)) (1) with csplit0|csplit0
       ·linarith only[gdiv,cm,cdiv,csplit1,csplit0]
       ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,cm,cdiv,nk,mx,mg,my,csplit0]

private theorem fresh1024v0_main:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 1024 H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → Mode53.f.main H (k-r+w) G L xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-2999999500,401634556,1364074289,-1765708565,-129782854,0,268121212,3000000120,43576228,65067617,-926150891,0,74030882,47780658,16222856⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  change g=1024 → 7*1024≤4*(k-r+w) → (4*(k-r+w)=7*1024 ∧ -9*1024≤yT)∨8*1024≤4*(k-r+w) at se
  simp only[Mode53.spec,pSpec45] at rest
  unfold Main at one
  simp only[Mode53.spec,pSpec45] at one
  have step:=h.step gh
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have gdiv:g=1024*(g/1024):=by clear * - hg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  have first:g=1024∨ -6144≤yT:=by clear * - rest step;omega
  have ma:2048≤g∨4*(k-r+w)=0∧0≤L∧ -1024≤xT∧ -10240≤yT∨4*(k-r+w)=1024∧0≤xT∧ -3072≤yT∨4*(k-r+w)=2048∧0≤L∧0≤yT∨4*(k-r+w)=3072∧ -13312≤yT∨4*(k-r+w)=4096∧0≤L∧ -1024≤xT∧ -2048≤yT∨4*(k-r+w)=5120∧0≤xT∧ -3072≤yT∨4*(k-r+w)=6144∧0≤L∧ -12288≤yT∨4*(k-r+w)=7168∧ -9216≤yT∨8192≤4*(k-r+w)∧ -15360≤yT:=by
   rcases step with q|q
   ·right
    have vals: 4*(k-r+w)=0∧0≤L∧ -1024≤xT∧ -10240≤yT ∨ 4*(k-r+w)=1024∧0≤xT∧ -3072≤yT ∨ 4*(k-r+w)=2048∧0≤L∧0≤yT ∨ 4*(k-r+w)=3072∧ -13312≤yT ∨ 4*(k-r+w)=4096∧0≤L∧ -1024≤xT∧ -2048≤yT ∨ 4*(k-r+w)=5120∧0≤xT∧ -3072≤yT ∨ 4*(k-r+w)=6144∧0≤L∧ -12288≤yT ∨ 7*1024≤4*(k-r+w)∧ -15*1024≤yT := by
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
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2999999500)*v+(401634556)*k+(1364074289)*(r-u)+(-1765708565)*e+(-129782854)*(w-u)+(268121212)*c+(3000000120)*e+(43576228)*p+(65067617)*T+(-926150891)*g+(74030882)*L+(47780658)*xT+(16222856)*yT):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases first with first|first
   ·linarith only[first,ma]
   ·linarith only[ut,nb,so,an,en,we,w2,pn,au,floor,lf,xf,bad,cm,isrc,first,ma]
  ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,bad,gh,isrc,ma]
  ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,lf,bad,gh,isrc,ma]
  ·linarith only[ut,nb,so,an,en,cz,we,pn,au,floor,xf,bad,gh,isrc,ma]
  ·rcases hv with hv|hv
   ·rcases lt_or_ge (k) (564) with csplit2|csplit2
    ·rcases lt_or_ge (i) (1) with csplit5|csplit5
     ·linarith only[nb,so,nv,an,we,gh,ma,csplit2,csplit5]
     ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,lf,xf,bad,gh,isrc,ma,csplit5]
    ·linarith only[un,ut,ii,cz,hv,we,pn,au,lf,xf,bad,gh,isrc,ma,csplit2]
   ·linarith only[ut,nb,so,ii,cz,hv,we,pn,au,lf,xf,bad,gh,isrc,ma]
  ·linarith only[ut,nb,so,an,en,cz,we,pn,au,floor,bad,gh,isrc,ma]
  ·rcases lt_or_ge ((g/1024)) (2) with csplit7|csplit7
   ·rcases lt_or_ge (w) (1331) with csplit25|csplit25
    ·linarith only[un,ut,ii,an,cz,we,pn,au,lf,bad,gh,isrc,ma,csplit25]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (k) (666) with csplit8|csplit8
      ·rcases lt_or_ge (i) (1) with csplit5|csplit5
       ·linarith only[nb,so,nv,an,we,gh,ma,csplit8,csplit5]
       ·rcases lt_or_ge (w) (1332) with csplit9|csplit9
        ·linarith only[an,we,gh,ma,csplit8,csplit9]
        ·rcases lt_or_ge (k) (665) with csplit11|csplit11
         ·linarith only[nb,so,nv,hiv,csplit9,csplit11]
         ·linarith only[ut,hiv,cz,we,pn,au,lf,bad,cm,isrc,ma,csplit5,csplit9,csplit11]
      ·rcases fixed with fixed|fixed
       ·rcases lt_or_ge (e) (1) with csplit3|csplit3
        ·rcases lt_or_ge (((r-e)/2)) (359) with csplit6|csplit6
         ·linarith only[an,stepR,we,gh,ma,csplit8,csplit3,csplit6]
         ·linarith only[ut,nb,so,ii,en,stepR,hv,pn,fixed,lf,bad,gdiv,cm,ma,csplit7,csplit6]
        ·linarith only[ut,ii,an,cz,hv,we,pn,au,lf,bad,gh,ma,csplit8,csplit3]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases lt_or_ge (((r-e)/2)) (359) with csplit6|csplit6
         ·rcases lt_or_ge ((T/4)) (1) with csplit1|csplit1
          ·linarith only[ii,an,cz,stepR,hv,we,au,tu,fixed,lf,bad,gh,ma,csplit8,csplit1,csplit6]
          ·rcases lt_or_ge (e) (1) with csplit3|csplit3
           ·linarith only[an,stepR,we,gh,ma,csplit8,csplit3,csplit6]
           ·linarith only[ii,an,cz,hv,we,pn,au,tu,lf,bad,gh,ma,csplit8,csplit1,csplit3]
         ·rcases lt_or_ge ((T/4)) (1) with csplit1|csplit1
          ·rcases lt_or_ge (w) (1332) with csplit9|csplit9
           ·linarith only[ii,en,stepR,we,au,tu,fixed,lf,bad,cm,isrc,ma,csplit0,csplit1,csplit9,csplit6]
           ·linarith only[nb,so,en,we,tu,fixed,lf,bad,gdiv,cm,isrc,ma,csplit7,csplit8,csplit0,csplit1,csplit9]
          ·linarith only[nb,so,ii,en,stepR,pn,tu,lf,bad,gdiv,cm,isrc,ma,csplit7,csplit0,csplit1,csplit6]
        ·rcases lt_or_ge (k) (667) with csplit4|csplit4
         ·rcases lt_or_ge (e) (1) with csplit3|csplit3
          ·linarith only[nb,so,nv,we,au,gh,isrc,ma,csplit0,csplit4,csplit3]
          ·linarith only[ut,nb,so,cz,hv,we,pn,au,lf,bad,gh,ma,csplit8,csplit0,csplit3]
         ·linarith only[ii,cz,hv,we,pn,au,fixed,lf,bad,gh,isrc,ma,csplit0,csplit4]
     ·linarith only[hv,we,gdiv,ma,csplit25,csplit7]
   ·linarith only[ut,nb,so,ii,an,en,we,pn,au,lf,bad,gdiv,cm,isrc,ma,csplit7]
  ·rcases lt_or_ge ((g/1024)) (2) with csplit7|csplit7
   ·rcases lit0 with lit0|lit0|lit0
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[fixed67,lit0]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·rcases lt_or_ge (i) (1) with csplit5|csplit5
        ·rcases lt_or_ge (e) (1) with csplit3|csplit3
         ·rcases lt_or_ge (((r-e)/2)) (342) with csplit14|csplit14
          ·rcases lt_or_ge (w) (1366) with csplit17|csplit17
           ·linarith only[an,stepR,we,gh,csplit3,csplit17,csplit14]
           ·linarith only[nv,stepR,w2,csplit5,csplit3,csplit17,csplit14]
          ·rcases lt_or_ge (w) (1366) with csplit17|csplit17
           ·rcases lt_or_ge (k) (855) with csplit19|csplit19
            ·linarith only[en,stepR,ma,csplit17,csplit19,csplit14]
            ·linarith only[un,ii,en,cz,hv,we,au,floor,fixed67,xf,bad,cm,ma,csplit19]
           ·rcases lt_or_ge (k) (854) with csplit16|csplit16
            ·linarith only[en,stepR,w5,gdiv,ma,csplit7,csplit5,csplit16,csplit14]
            ·linarith only[ii,en,hv,we,floor,fixed67,xf,bad,gdiv,cm,ma,csplit0,csplit7,csplit17,csplit16]
         ·rcases lt_or_ge ((T/4)) (342) with csplit20|csplit20
          ·rcases lt_or_ge (w) (1366) with csplit17|csplit17
           ·linarith only[ii,an,cz,we,w2,au,tu,fixed67,xf,bad,gh,ma,csplit3,csplit20,csplit17]
           ·linarith only[hv,we,w5,tu,fixed67,xf,bad,gdiv,cm,ma,csplit0,csplit7,csplit5,csplit3,csplit20,csplit17]
          ·rcases lt_or_ge (k) (854) with csplit16|csplit16
           ·linarith only[nv,w2,w5,gdiv,ma,csplit7,csplit5,csplit3,csplit16]
           ·linarith only[ii,an,cz,hv,we,au,floor,fixed67,xf,bad,cm,ma,csplit3,csplit16]
        ·rcases lt_or_ge (w) (1366) with csplit17|csplit17
         ·rcases lt_or_ge ((T/4)) (347) with csplit23|csplit23
          ·linarith only[un,an,cz,we,au,tu,fixed67,xf,bad,gh,isrc,ma,csplit5,csplit23,csplit17]
          ·linarith only[un,an,cz,we,au,tu,floor,xf,bad,gh,isrc,ma,csplit5,csplit23,csplit17]
         ·rcases lt_or_ge (k) (853) with csplit22|csplit22
          ·linarith only[nv,hiv,w2,w5,gdiv,isrc,ma,csplit7,csplit22]
          ·linarith only[hv,we,floor,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit7,csplit5,csplit22,csplit17]
       ·rcases lt_or_ge (k) (854) with csplit16|csplit16
        ·rcases lt_or_ge (k) (853) with csplit22|csplit22
         ·linarith only[nv,hiv,we,w5,au,gdiv,isrc,ma,csplit0,csplit7,csplit22]
         ·rcases lt_or_ge (i) (1) with csplit5|csplit5
          ·linarith only[nv,en,we,w5,au,gdiv,ma,csplit0,csplit7,csplit5,csplit16]
          ·linarith only[cz,hv,we,au,floor,fixed67,xf,bad,cm,isrc,ma,csplit0,csplit5,csplit22]
        ·linarith only[ii,en,cz,hv,we,au,floor,fixed67,xf,bad,cm,ma,csplit0,csplit16]
      ·rcases tv with tv|tv
       ·linarith only[tv,lit0]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases lt_or_ge (i) (1) with csplit5|csplit5
         ·rcases lt_or_ge (e) (1) with csplit3|csplit3
          ·rcases lt_or_ge (k) (854) with csplit16|csplit16
           ·rcases lt_or_ge (((r-e)/2)) (342) with csplit14|csplit14
            ·linarith only[nv,stepR,hv,we,w2,gh,csplit5,csplit3,csplit14]
            ·linarith only[en,stepR,hv,we,gdiv,ma,csplit7,csplit16,csplit14]
           ·linarith only[ii,en,cz,hv,we,tv,floor,fixed67,xf,bad,cm,ma,csplit0,csplit16]
          ·linarith only[hv,we,w5,tv,floor,fixed67,xf,bad,gdiv,cm,ma,csplit7,csplit0,csplit5,csplit3]
         ·rcases lt_or_ge ((T/4)) (345) with csplit21|csplit21
          ·rcases lt_or_ge (w) (1367) with csplit15|csplit15
           ·linarith only[cz,hv,we,tu,tv,fixed67,xf,bad,gh,isrc,ma,csplit0,csplit5,csplit21,csplit15]
           ·linarith only[nv,hiv,hv,we,w5,gdiv,isrc,csplit7,csplit15]
          ·rcases lt_or_ge (k) (853) with csplit22|csplit22
           ·linarith only[nv,hiv,w2,w5,gdiv,isrc,ma,csplit7,csplit22]
           ·linarith only[cz,hv,we,tv,floor,fixed67,xf,bad,cm,isrc,ma,csplit0,csplit5,csplit22]
        ·linarith only[nv,hv,au,csplit0]
    ·rcases fixed with fixed|fixed
     ·rcases lit2 with lit2|lit2|lit2|lit2
      ·linarith only[fixed,lit2]
      ·rcases lt_or_ge (w) (1366) with csplit17|csplit17
       ·rcases hv with hv|hv
        ·rcases lt_or_ge (p) (3395) with csplit26|csplit26
         ·rcases lt_or_ge (i) (1) with csplit5|csplit5
          ·linarith only[an,lit0,ma,csplit17,csplit26,csplit5]
          ·linarith only[un,ut,an,cz,we,au,lit0,xf,bad,gh,isrc,ma,csplit17,csplit5]
         ·rcases lt_or_ge (k) (855) with csplit19|csplit19
          ·rcases lt_or_ge (((r-e)/2)) (342) with csplit14|csplit14
           ·linarith only[un,ut,ii,an,cz,stepR,we,au,xf,bad,gh,ma,csplit17,csplit26,csplit14]
           ·linarith only[en,stepR,ma,csplit17,csplit19,csplit14]
          ·linarith only[un,ut,ii,en,hv,we,au,lit0,xf,bad,cm,ma,csplit26,csplit19]
        ·linarith only[ut,ii,cz,hv,we,w2,fixed,lit0,xf,bad,gh,isrc,ma,csplit17]
       ·rcases lt_or_ge (p) (3359) with csplit27|csplit27
        ·linarith only[ut,nv,hiv,eu,we,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit7,csplit27]
        ·rcases hv with hv|hv
         ·rcases lt_or_ge (i) (1) with csplit5|csplit5
          ·linarith only[ut,hv,we,w5,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit7,csplit17,csplit5]
          ·linarith only[ut,eu,hv,we,fixed,lit2,xf,bad,gdiv,cm,ma,csplit7,csplit17,csplit5,csplit27]
         ·rcases lt_or_ge (v) (1) with csplit28|csplit28
          ·rcases lt_or_ge (i) (1) with csplit5|csplit5
           ·linarith only[hv,we,w5,lit2,gdiv,csplit7,csplit17,csplit5]
           ·linarith only[ut,hv,we,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit7,csplit28,csplit5,csplit27]
          ·linarith only[hiv,hv,we,w2,gdiv,csplit7,csplit17,csplit28]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (i) (1) with csplit5|csplit5
        ·rcases lt_or_ge (e) (1) with csplit3|csplit3
         ·linarith only[ii,hv,lit2,csplit3]
         ·linarith only[ut,we,w2,w5,au,fixed,lit0,xf,bad,gdiv,cm,ma,csplit7,csplit5,csplit3]
        ·linarith only[eu,hv,lit2,csplit5]
       ·rcases lt_or_ge (i) (1) with csplit5|csplit5
        ·rcases lt_or_ge (e) (1) with csplit3|csplit3
         ·linarith only[ii,lit2,isrc,csplit3]
         ·linarith only[ut,hv,we,w2,w5,fixed,lit0,xf,bad,gdiv,cm,ma,csplit7,csplit5,csplit3]
        ·linarith only[hiv,eu,lit2,csplit5]
      ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit7]
     ·rcases fixed67 with fixed67|fixed67
      ·rcases lt_or_ge (i) (1) with csplit5|csplit5
       ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,xf,bad,gdiv,cm,ma,csplit5,csplit7]
       ·linarith only[ut,nv,we,w2,w5,fixed,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit5,csplit7]
      ·linarith only[nv,en,we,w2,w5,au,fixed67,lit0,xf,bad,gdiv,cm,isrc,ma,csplit7]
    ·rcases lit10 with lit10|lit10|lit10|lit10
     ·rcases fixed with fixed|fixed
      ·linarith only[fixed,lit10]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·linarith only[nv,hiv,we,w2,w5,fixed,lit0,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit7]
        ·linarith only[hiv,hv,we,w5,au,fixed,lit0,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit7]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[fixed67,lit10]
        ·linarith only[nv,en,hv,w2,w5,au,fixed67,lit0,xf,bad,gdiv,cm,isrc,ma,csplit7]
     ·rcases lt_or_ge (v) (1) with csplit28|csplit28
      ·rcases fixed with fixed|fixed
       ·rcases lt_or_ge (w) (1366) with csplit17|csplit17
        ·linarith only[un,ut,ii,cz,we,au,lit0,xf,bad,gh,isrc,ma,csplit28,csplit17]
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases lt_or_ge (i) (1) with csplit5|csplit5
          ·rcases lt_or_ge (e) (1) with csplit3|csplit3
           ·linarith only[we,lit10,lit2,gdiv,csplit7,csplit3,csplit17]
           ·linarith only[we,w5,lit10,gdiv,csplit7,csplit5,csplit3,csplit17]
          ·rcases lt_or_ge (p) (3359) with csplit27|csplit27
           ·linarith only[hiv,eu,we,lit0,lit10,lit2,gdiv,ma,csplit28,csplit7,csplit27]
           ·linarith only[ut,eu,we,fixed,lit2,xf,bad,gdiv,cm,ma,csplit28,csplit7,csplit5,csplit17,csplit27]
         ·rcases lt_or_ge (i) (1) with csplit5|csplit5
          ·rcases lt_or_ge (e) (1) with csplit3|csplit3
           ·linarith only[ii,lit2,csplit28,csplit3]
           ·linarith only[we,w5,lit10,gdiv,csplit7,csplit5,csplit3,csplit17]
          ·linarith only[eu,lit2,csplit28,csplit5]
         ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit7]
       ·linarith only[nv,hiv,w2,w5,au,fixed,lit0,lit10,xf,bad,gdiv,cm,isrc,ma,csplit7]
      ·linarith only[ut,hiv,we,w2,au,lit0,lit10,xf,bad,gdiv,cm,isrc,ma,csplit28,csplit7]
     ·rcases fixed with fixed|fixed
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (w) (1366) with csplit17|csplit17
        ·linarith only[un,ut,ii,en,cz,hv,we,au,lit0,xf,bad,gh,ma,csplit17]
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases lt_or_ge (i) (1) with csplit5|csplit5
          ·rcases lt_or_ge (e) (1) with csplit3|csplit3
           ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit7,csplit3,csplit17]
           ·linarith only[ut,we,w2,w5,au,fixed,lit10,xf,bad,gdiv,cm,ma,csplit7,csplit5,csplit3]
          ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit7,csplit5,csplit17]
         ·rcases lt_or_ge (i) (1) with csplit5|csplit5
          ·rcases lt_or_ge (e) (1) with csplit3|csplit3
           ·linarith only[ii,hv,lit2,csplit3]
           ·linarith only[ut,we,w2,w5,au,fixed,lit10,xf,bad,gdiv,cm,ma,csplit7,csplit5,csplit3]
          ·linarith only[eu,hv,lit2,csplit5]
         ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit7]
       ·rcases lt_or_ge (v) (1) with csplit28|csplit28
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases lt_or_ge (e) (1) with csplit3|csplit3
          ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit28,csplit7,csplit3]
          ·linarith only[ut,hv,we,w5,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit28,csplit7,csplit3]
         ·rcases lt_or_ge (i) (1) with csplit5|csplit5
          ·linarith only[ut,hv,we,w5,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit28,csplit7,csplit5]
          ·linarith only[eu,lit2,csplit28,csplit5]
         ·linarith only[ut,nv,en,hv,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit7]
        ·linarith only[ut,hiv,hv,we,w2,fixed,lit0,xf,bad,gdiv,cm,isrc,ma,csplit28,csplit7]
      ·rcases fixed67 with fixed67|fixed67
       ·rcases lt_or_ge (i) (1) with csplit5|csplit5
        ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,xf,bad,gdiv,cm,ma,csplit5,csplit7]
        ·linarith only[ut,nv,we,w2,w5,fixed,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit5,csplit7]
       ·linarith only[nv,en,we,w2,w5,au,fixed67,lit10,xf,bad,gdiv,cm,isrc,ma,csplit7]
     ·rcases hv with hv|hv
      ·rcases fixed with fixed|fixed
       ·rcases lt_or_ge (w) (1366) with csplit17|csplit17
        ·linarith only[un,ut,ii,en,cz,hv,we,au,lit10,xf,bad,gh,ma,csplit17]
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases lt_or_ge (i) (1) with csplit5|csplit5
          ·rcases lt_or_ge (e) (1) with csplit3|csplit3
           ·linarith only[ut,ii,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit7,csplit3,csplit17]
           ·linarith only[ut,hv,we,w5,fixed,lit10,xf,bad,gdiv,cm,ma,csplit7,csplit5,csplit3,csplit17]
          ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit7,csplit5,csplit17]
         ·rcases lt_or_ge (i) (1) with csplit5|csplit5
          ·rcases lt_or_ge (e) (1) with csplit3|csplit3
           ·linarith only[ii,hv,lit2,csplit3]
           ·linarith only[ut,hv,we,w5,fixed,lit10,xf,bad,gdiv,cm,ma,csplit7,csplit5,csplit3,csplit17]
          ·linarith only[eu,hv,lit2,csplit5]
         ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit7]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·linarith only[nv,hiv,we,w2,w5,fixed,lit10,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit7]
        ·linarith only[hiv,hv,we,w5,au,fixed,lit10,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit7]
      ·rcases lt_or_ge (v) (1) with csplit28|csplit28
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·rcases fixed67 with fixed67|fixed67
         ·linarith only[fixed67,lit2]
         ·linarith only[nv,en,hv,w2,w5,au,fixed67,lit10,xf,bad,gdiv,cm,isrc,ma,csplit7]
        ·rcases lt_or_ge (i) (1) with csplit5|csplit5
         ·rcases fixed with fixed|fixed
          ·rcases lt_or_ge (e) (1) with csplit3|csplit3
           ·linarith only[ut,ii,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit28,csplit7,csplit3]
           ·linarith only[ut,hv,we,w5,fixed,lit10,xf,bad,gdiv,cm,ma,csplit28,csplit5,csplit7,csplit3]
          ·linarith only[hv,we,w5,au,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit28,csplit5,csplit7]
         ·rcases fixed with fixed|fixed
          ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit28,csplit5,csplit7]
          ·linarith only[eu,hv,we,au,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit28,csplit5,csplit7]
        ·rcases lt_or_ge (i) (1) with csplit5|csplit5
         ·rcases fixed with fixed|fixed
          ·rcases lt_or_ge (e) (1) with csplit3|csplit3
           ·linarith only[ii,lit2,csplit28,csplit3]
           ·linarith only[ut,hv,we,w5,fixed,lit10,xf,bad,gdiv,cm,ma,csplit28,csplit5,csplit7,csplit3]
          ·linarith only[hv,we,w5,au,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit28,csplit5,csplit7]
         ·linarith only[eu,lit2,csplit28,csplit5]
        ·rcases fixed with fixed|fixed
         ·linarith only[ut,nv,en,hv,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit7]
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·linarith only[nv,en,hv,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit7]
          ·linarith only[nv,hv,au,csplit0]
       ·linarith only[ut,hiv,hv,we,w2,au,lit10,xf,bad,gdiv,cm,isrc,ma,csplit28,csplit7]
   ·linarith only[ut,nb,so,ii,an,en,we,pn,au,xf,bad,gdiv,cm,isrc,ma,csplit7]
  ·rcases lt_or_ge ((g/1024)) (2) with csplit7|csplit7
   ·rcases lit0 with lit0|lit0|lit0
    ·rcases fixed with fixed|fixed
     ·linarith only[fixed,lit0]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[fixed67,lit0]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·linarith only[nv,hiv,we,w2,w5,floor,fixed,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit7]
        ·linarith only[hiv,hv,we,w5,au,floor,fixed,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit7]
       ·linarith only[nv,en,hv,w2,w5,au,floor,fixed67,lf,xf,bad,gdiv,cm,isrc,ma,csplit7]
    ·rcases fixed with fixed|fixed
     ·linarith only[ut,nv,en,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit7]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,ma,csplit7]
      ·linarith only[nv,en,we,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit7]
    ·rcases lit10 with lit10|lit10|lit10|lit10
     ·rcases fixed with fixed|fixed
      ·linarith only[fixed,lit10]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·linarith only[nv,hiv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit7]
        ·linarith only[hiv,hv,we,w5,au,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit7]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[fixed67,lit10]
        ·linarith only[nv,en,hv,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit7]
     ·linarith only[ut,nv,hiv,w2,w5,au,lit0,lit10,lf,xf,bad,gdiv,cm,isrc,ma,csplit7]
     ·rcases fixed with fixed|fixed
      ·linarith only[ut,nv,en,we,w2,w5,fixed,lit10,lf,xf,bad,gdiv,cm,isrc,ma,csplit7]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,ma,csplit7]
       ·linarith only[nv,en,we,w2,w5,au,fixed67,lit10,lf,xf,bad,gdiv,cm,isrc,ma,csplit7]
     ·linarith only[ut,hiv,we,w2,w5,au,uv,lit10,lf,xf,bad,gdiv,cm,isrc,ma,csplit7]
   ·linarith only[ut,nb,so,ii,an,en,we,pn,au,lf,xf,bad,gdiv,cm,isrc,ma,csplit7]
  ·rcases lt_or_ge ((g/1024)) (2) with csplit7|csplit7
   ·rcases lit0 with lit0|lit0|lit0
    ·rcases fixed with fixed|fixed
     ·linarith only[fixed,lit0]
     ·rcases lt_or_ge (u) (1) with csplit0|csplit0
      ·linarith only[nv,hiv,we,w2,w5,floor,fixed,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit7]
      ·linarith only[hiv,we,w2,w5,au,floor,fixed,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit7]
    ·rcases fixed with fixed|fixed
     ·linarith only[ut,nv,en,w2,w5,au,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit7]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[ut,nv,en,w2,w5,au,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,ma,csplit7]
      ·linarith only[nv,en,we,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit7]
    ·rcases fixed with fixed|fixed
     ·rcases lit10 with lit10|lit10|lit10|lit10
      ·linarith only[fixed,lit10]
      ·linarith only[ut,nv,hiv,w2,w5,fixed,lit0,lit10,lf,xf,bad,gdiv,cm,isrc,ma,csplit7]
      ·linarith only[ut,nv,en,w2,w5,au,fixed,lit10,lf,xf,bad,gdiv,cm,isrc,ma,csplit7]
      ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit10,lf,xf,bad,gdiv,cm,isrc,ma,csplit7]
     ·linarith only[hiv,we,w2,w5,au,uv,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit7]
   ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,lf,xf,bad,gdiv,cm,isrc,ma,csplit7]

theorem fresh1024v0 : EligibleF72 1024 ⟨1000001000,1000001000,-2999999500,401634556,1364074289,-1765708565,-129782854,0,268121212,3000000120,43576228,65067617,-926150891,0,74030882,47780658,16222856⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 exact ⟨fresh1024v0_zero,fresh1024v0_far,fresh1024v0_near,fresh1024v0_main⟩

private theorem fresh1024v1_zero:
 ∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 1024 H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Mode53.f.zero H (k-r+w) z L xT yT →
  (4*(k-r+w)= -H → -H≤xT ∨ 0≤yT) →
  0≤Line53.price (⟨1000001000,1000001000,-2390898133,109259193,1500000120,-1609259033,-63121174,0,102572056,120,71844021,107276822,-925308548,0,88758042,111190742,7890148⟩ : Line53) k r e w a 0 c b v i p T u z L xT yT 0:=by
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
  have source:i≤0∨e=0:=by clear * - s0 hiv nv ii;omega
  have vc2:v≤0∨0≤w∨1≤k+w:=by clear * - v0 hiv nv ii;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have large:8*k-4*w-34-31*i≤0∨5*(8*k-4*w-34-31*i)-40*r+66≤3*(p+8*T+4*u):=by clear * - f2;omega
  have pole72:4*(k-r+w)≤ -2048∨0≤4*(k-r+w)∨ -1024≤xT∨0≤yT:=by clear * - div pole;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  have zeroC:k-r+w=0∧0≤L∧0≤xT∧0≤yT∨1024≤4*(k-r+w)∧ -9*4*(k-r+w)≤yT∨4*(k-r+w)≤ -1024∧11*4*(k-r+w)≤yT:=by clear * - cost;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2390898133)*v+(109259193)*k+(1500000120)*(r-u)+(-1609259033)*e+(-63121174)*(w-u)+(102572056)*c+(71844021)*p+(107276822)*T+(88758042)*L+(111190742)*xT+(7890148)*yT):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC
  ·linarith only[un,ut,ii,nv,hs,cz,pn,bad,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases payz with payz|payz|payz
    ·linarith only[ut,nv,en,cz,tight,pn,fixed,lf,xf,bad,ez,erz,payz,zeroC]
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,lf,xf,bad,ezr,erz,payz,zeroC]
    ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
     ·linarith only[fixed,zero67plus]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,ez,ezr,payz,zeroC,zero67]
      ·linarith only[ut,ii,hiv,en,lim,cz,uv,lf,xf,bad,payz,zeroC,zero67plus,zero67]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,ezr,zeroC,zero67plus,zero67]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,ezr,zeroC,za,zero67]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,ezr,erz,zeroC,za,zero67]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,ezr,zeroC,zero67plus,zero67]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,ezr,zeroC,zero67plus,zero67]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,ez,ezr,payz,zeroC,zero67]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
      ·linarith only[un,ut,hiv,rn,en,cz,lf,xf,bad,ezr,zeroC,zero67plus,zero67]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,ezr,zeroC,za,zero67]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,ezr,erz,zeroC,za,zero67]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
     ·linarith only[ut,nv,hiv,en,lim,cz,floor,fixed,lf,xf,bad,erz,zeroC,zero67plus]
     ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,ez,ezr,zeroC,zero67plus]
     ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
      ·linarith only[fixed,zero67]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,ez,ezr,payz,zeroC,zero67]
      ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
      ·linarith only[ut,nv,hiv,rn,en,cz,hz,lf,xf,bad,ezr,zeroC,zero67plus,zero67]
      ·rcases za with za|za|za
       ·linarith only[fixed,za]
       ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,ezr,zeroC,za,zero67]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,ezr,erz,zeroC,za,zero67]
      ·linarith only[ut,nv,hiv,rn,en,cz,hz,lf,xf,bad,ezr,zeroC,zero67plus,zero67]
      ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,hz,lf,xf,bad,ezr,zeroC,zero67plus]
     ·linarith only[ut,nv,hiv,rn,en,lim,cz,hz,lf,xf,bad,ezr,zeroC,zero67plus]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,ezr,erz,zeroC]
    ·rcases lt_or_ge ((T/4)) (515) with csplit0|csplit0
     ·linarith only[nv,hiv,rn,cz,hz,tight,tu,fixed67,lf,xf,bad,ezr,erz,zeroC,csplit0]
     ·linarith only[nv,rn,en,cz,hz,tight,tu,floor,lf,xf,bad,ez,ezr,zeroC,csplit0]
  ·rcases pole72 with pole72|pole72|pole72|pole72
   ·linarith only[ut,nb,so,cz,pn,au,uk,uv,floor,lf,xf,bad,pole72,ez,kwz,zeroC]
   ·linarith only[pole72,zeroC]
   ·linarith only[ut,nb,so,cz,pn,au,uk,uv,floor,lf,bad,pole72,ez,kwz,zeroC]
   ·linarith only[ut,ii,cz,pn,au,uk,uv,floor,lf,xf,bad,pole72,ez,kwz,zeroC]

private theorem fresh1024v1_far:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 1024 H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  Mode53.f.far H (k-r+w) G a k r w i xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-2390898133,109259193,1500000120,-1609259033,-63121174,0,102572056,120,71844021,107276822,-925308548,0,88758042,111190742,7890148⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have fy:4*(k-r+w)≤ -1024∧11*4*(k-r+w)-15360≤yT∨0≤4*(k-r+w)∧ -15360≤yT:=by clear * - fyp;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2390898133)*v+(109259193)*k+(1500000120)*(r-u)+(-1609259033)*e+(-63121174)*(w-u)+(102572056)*c+(120)*e+(71844021)*p+(107276822)*T+(-925308548)*g+(88758042)*L+(111190742)*xT+(7890148)*yT):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fy with fy|fy
   ·linarith only[ut,nv,hiv,an,eu,cz,pn,au,uk,floor,lf,xf,bad,gh,ff,fy]
   ·linarith only[ut,nb,so,hiv,eu,cz,we,pn,au,uv,floor,lf,xf,bad,gh,ff,fy]
  ·rcases fy with fy|fy
   ·linarith only[ut,nb,so,hiv,an,eu,cz,pn,au,floor,lf,xf,bad,gh,ff,fy]
   ·linarith only[ut,nb,so,hiv,an,eu,cz,we,pn,au,floor,lf,xf,bad,gh,ff,fy]

private theorem fresh1024v1_near:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 1024 H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near Mode53.f.spec G H a r w i L xT yT → 0≤Line53.price (⟨1000001000,1000001000,-2390898133,109259193,1500000120,-1609259033,-63121174,0,102572056,120,71844021,107276822,-925308548,0,88758042,111190742,7890148⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have gdiv:g=1024*(g/1024):=by clear * - hg;omega
  have cdiv:c=2048*(c/2048)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have nv2:v≤0∨2≤r:=by clear * - nr nv hiv ii;omega
  have mg:M≤4*g-1024∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=1024∨ -6144+5*M≤yT:=by clear * - my0;omega
  have mz:2048≤g∨M≤1024∧ -10240≤yT∨M≤2048∧2048≤L∧0≤xT∧ -2048≤yT∨M≤3072∧2048≤L∧1024≤xT∧6144≤yT∨4096≤L∧3072≤xT∧30720≤yT:=by
   rcases step with q|q
   ·exact .inr (mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2390898133)*v+(109259193)*k+(1500000120)*(r-u)+(-1609259033)*e+(-63121174)*(w-u)+(102572056)*c+(120)*e+(71844021)*p+(107276822)*T+(-925308548)*g+(88758042)*L+(111190742)*xT+(7890148)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,hiv,an,eu,pn,au,floor,bad,cm,nw,nl,nm,ml,mx,my,mz]
   ·linarith only[ut,nb,so,hiv,an,eu,cz,pn,au,floor,bad,gh,nw,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,hiv,an,eu,cz,pn,au,floor,bad,gh,nw,nm,mx,mz]
   ·linarith only[ut,nb,so,hiv,an,eu,cz,pn,au,floor,bad,gh,nw,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,hiv,rn,an,eu,cz,pn,au,bad,rb,gh,nw,nm,ml,mx,mz]
  ·rcases mg with mg|mg
   ·rcases my with my|my
    ·rcases mz with mz|mz|mz|mz|mz
     ·linarith only[my,mz]
     ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nw,nm,ml,mx,mz]
     ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nw,nm,mx,mz]
     ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,nw,nm,ml,mx,mg,mz]
     ·linarith only[ut,nb,so,hiv,eu,pn,au,uv,floor,bad,cm,nw,nm,mg,my,mz]
    ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nw,nm,ml,mx,mg,my]
   ·rcases lt_or_ge (((r-e)/2)) (0) with csplit5|csplit5
    ·linarith only[rn,eu,stepR,csplit5]
    ·rcases mz with mz|mz|mz|mz|mz
     ·rcases my with my|my
      ·linarith only[my,mz]
      ·rcases lt_or_ge ((c/2048)) (1) with csplit0|csplit0
       ·linarith only[cm,cdiv,mz,csplit0]
       ·rcases hv with hv|hv
        ·rcases lt_or_ge (i) (1) with csplit1|csplit1
         ·rcases lt_or_ge (e) (1) with csplit2|csplit2
          ·linarith only[ut,nb,so,rn,hv,isrc,pn,ue,bad,cdiv,nw,mx,mg,my,mz,csplit0,csplit2]
          ·rcases lt_or_ge (w) (1) with csplit3|csplit3
           ·linarith only[un,ut,hv,pn,ue,bad,cdiv,nk,mx,mg,my,mz,csplit0,csplit1,csplit2,csplit3]
           ·linarith only[ut,nb,so,eu,hv,pn,ue,bad,cdiv,nw,mx,mg,my,mz,csplit0,csplit1,csplit3]
         ·rcases fixed with fixed|fixed
          ·linarith only[ut,nb,so,eu,stepR,hv,pn,fixed,bad,cdiv,nw,mx,mg,my,mz,csplit0,csplit1,csplit5]
          ·rcases fixed67 with fixed67|fixed67
           ·linarith only[ut,nb,so,eu,stepR,hv,pn,fixed67,bad,cdiv,nw,mx,mg,my,mz,csplit0,csplit1,csplit5]
           ·rcases lt_or_ge (u) (1) with csplit6|csplit6
            ·linarith only[ut,nb,so,eu,stepR,hv,pn,bad,cdiv,nw,mx,mg,my,mz,csplit0,csplit1,csplit5,csplit6]
            ·linarith only[eu,stepR,hv,pn,au,uk,ue,fixed67,bad,cdiv,nk,mx,mg,my,mz,csplit0,csplit5,csplit6]
        ·rcases nv2 with nv2|nv2
         ·linarith only[ut,eu,hv,pn,au,ue,bad,cdiv,nk,nv2,mx,mg,my,mz,csplit0]
         ·rcases lt_or_ge (v) (1) with csplit7|csplit7
          ·linarith only[ut,ii,eu,hv,pn,au,bad,cdiv,nk,nv2,mx,mg,my,mz,csplit0,csplit7]
          ·rcases lt_or_ge (((r-e)/2)) (1) with csplit8|csplit8
           ·linarith only[eu,stepR,nv2,csplit8]
           ·linarith only[ut,nb,so,ii,hiv,eu,stepR,pn,uv,bad,cdiv,nw,mx,mg,my,mz,csplit0,csplit8]
     ·linarith only[gh,mg,mz]
     ·linarith only[gh,mg,mz]
     ·linarith only[gh,mg,mz]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (i) (1) with csplit1|csplit1
       ·rcases lt_or_ge ((g/1024)) (2) with csplit9|csplit9
        ·rcases lt_or_ge (e) (1) with csplit2|csplit2
         ·linarith only[ut,nb,so,rn,hv,isrc,pn,ue,bad,gdiv,cm,nw,mg,mz,csplit9,csplit2]
         ·rcases lt_or_ge (k) (1) with csplit10|csplit10
          ·linarith only[un,nb,so,nv,ue,nk,csplit1,csplit2,csplit10]
          ·linarith only[un,ut,eu,hv,pn,ue,bad,gdiv,cm,nk,mg,mz,csplit1,csplit9,csplit10]
        ·rcases my with my|my
         ·linarith only[gdiv,my,csplit9]
         ·rcases lt_or_ge ((c/2048)) (1) with csplit0|csplit0
          ·linarith only[gdiv,cm,cdiv,csplit9,csplit0]
          ·rcases lt_or_ge (e) (1) with csplit2|csplit2
           ·linarith only[ut,nb,so,rn,hv,isrc,pn,ue,bad,gdiv,cdiv,nw,mx,mg,my,csplit9,csplit0,csplit2]
           ·rcases lt_or_ge (k) (1) with csplit10|csplit10
            ·linarith only[un,nb,so,nv,ue,nk,csplit1,csplit2,csplit10]
            ·linarith only[un,ut,eu,hv,pn,ue,bad,gdiv,cdiv,nk,mx,mg,my,csplit1,csplit9,csplit0,csplit10]
       ·rcases lt_or_ge (w) (2) with csplit11|csplit11
        ·rcases lt_or_ge (k) (0) with csplit13|csplit13
         ·linarith only[nb,so,nv,stepR,isrc,nk,csplit11,csplit13,csplit5]
         ·rcases lt_or_ge (w) (1) with csplit3|csplit3
          ·rcases lt_or_ge (k) (1) with csplit10|csplit10
           ·linarith only[nv,stepR,isrc,nk,csplit1,csplit3,csplit10,csplit5]
           ·rcases lt_or_ge (w) (0) with csplit4|csplit4
            ·rcases lt_or_ge (k) (2) with csplit14|csplit14
             ·linarith only[nv,stepR,isrc,nk,csplit1,csplit4,csplit14,csplit5]
             ·rcases lt_or_ge (w) (-1) with csplit15|csplit15
              ·rcases lt_or_ge (k) (3) with csplit16|csplit16
               ·linarith only[nv,stepR,isrc,nk,csplit1,csplit15,csplit16,csplit5]
               ·rcases lt_or_ge (w) (-2) with csplit17|csplit17
                ·rcases lt_or_ge (k) (4) with csplit18|csplit18
                 ·linarith only[nv,stepR,isrc,nk,csplit1,csplit17,csplit18,csplit5]
                 ·rcases lt_or_ge ((g/1024)) (2) with csplit9|csplit9
                  ·linarith only[ut,hiv,rn,eu,hv,pn,ue,bad,gdiv,cm,nk,mg,mz,csplit18,csplit9]
                  ·rcases my with my|my
                   ·linarith only[gdiv,my,csplit9]
                   ·rcases lt_or_ge ((c/2048)) (1) with csplit0|csplit0
                    ·linarith only[gdiv,cm,cdiv,csplit9,csplit0]
                    ·linarith only[un,ut,hiv,eu,hv,pn,ue,bad,gdiv,cdiv,nk,mx,mg,my,csplit18,csplit9,csplit0]
                ·rcases fixed with fixed|fixed
                 ·rcases lt_or_ge ((g/1024)) (2) with csplit9|csplit9
                  ·linarith only[ut,eu,hv,pn,fixed,bad,gdiv,cm,nk,mg,mz,csplit1,csplit16,csplit17,csplit9]
                  ·rcases my with my|my
                   ·linarith only[gdiv,my,csplit9]
                   ·rcases lt_or_ge ((c/2048)) (1) with csplit0|csplit0
                    ·linarith only[gdiv,cm,cdiv,csplit9,csplit0]
                    ·linarith only[ut,eu,hv,pn,fixed,bad,gdiv,cdiv,nk,mx,mg,my,csplit1,csplit16,csplit17,csplit9,csplit0]
                 ·rcases fixed67 with fixed67|fixed67
                  ·rcases lt_or_ge ((g/1024)) (2) with csplit9|csplit9
                   ·linarith only[an,eu,hv,au,fixed,fixed67,bad,gdiv,cm,nk,mg,mz,csplit1,csplit15,csplit16,csplit9]
                   ·rcases my with my|my
                    ·linarith only[un,hiv,rn,an,hv,ue,fixed,fixed67,bad,cm,mg,my,mz,csplit15,csplit16]
                    ·rcases lt_or_ge ((c/2048)) (1) with csplit0|csplit0
                     ·linarith only[gdiv,cm,cdiv,csplit9,csplit0]
                     ·linarith only[an,eu,hv,au,fixed,fixed67,bad,gdiv,cdiv,nk,mx,mg,my,csplit1,csplit15,csplit16,csplit9,csplit0]
                  ·rcases lt_or_ge ((g/1024)) (2) with csplit9|csplit9
                   ·linarith only[eu,hv,pn,au,ue,fixed67,bad,gdiv,cm,nk,mg,mz,csplit1,csplit16,csplit17,csplit9]
                   ·rcases my with my|my
                    ·linarith only[gdiv,my,csplit9]
                    ·rcases lt_or_ge ((c/2048)) (1) with csplit0|csplit0
                     ·linarith only[gdiv,cm,cdiv,csplit9,csplit0]
                     ·linarith only[eu,hv,pn,au,ue,fixed67,bad,gdiv,cdiv,nk,mx,mg,my,csplit1,csplit16,csplit17,csplit9,csplit0]
              ·rcases fixed with fixed|fixed
               ·rcases lt_or_ge ((g/1024)) (2) with csplit9|csplit9
                ·linarith only[ut,eu,hv,pn,fixed,bad,gdiv,cm,nk,mg,mz,csplit1,csplit14,csplit15,csplit9]
                ·rcases my with my|my
                 ·linarith only[gdiv,my,csplit9]
                 ·rcases lt_or_ge ((c/2048)) (1) with csplit0|csplit0
                  ·linarith only[gdiv,cm,cdiv,csplit9,csplit0]
                  ·linarith only[ut,eu,hv,pn,fixed,bad,gdiv,cdiv,nk,mx,mg,my,csplit1,csplit14,csplit15,csplit9,csplit0]
               ·rcases fixed67 with fixed67|fixed67
                ·rcases lt_or_ge ((g/1024)) (2) with csplit9|csplit9
                 ·linarith only[an,eu,hv,au,fixed,fixed67,bad,gdiv,cm,nk,mg,mz,csplit1,csplit4,csplit14,csplit9]
                 ·rcases my with my|my
                  ·linarith only[gdiv,my,csplit9]
                  ·rcases lt_or_ge ((c/2048)) (1) with csplit0|csplit0
                   ·linarith only[gdiv,cm,cdiv,csplit9,csplit0]
                   ·linarith only[an,eu,hv,au,fixed,fixed67,bad,gdiv,cdiv,nk,mx,mg,my,csplit1,csplit4,csplit14,csplit9,csplit0]
                ·rcases lt_or_ge ((g/1024)) (2) with csplit9|csplit9
                 ·linarith only[eu,hv,pn,au,ue,fixed67,bad,gdiv,cm,nk,mg,mz,csplit1,csplit14,csplit15,csplit9]
                 ·rcases my with my|my
                  ·linarith only[gdiv,my,csplit9]
                  ·rcases lt_or_ge ((c/2048)) (1) with csplit0|csplit0
                   ·linarith only[gdiv,cm,cdiv,csplit9,csplit0]
                   ·linarith only[eu,hv,pn,au,ue,fixed67,bad,gdiv,cdiv,nk,mx,mg,my,csplit1,csplit14,csplit15,csplit9,csplit0]
            ·rcases fixed with fixed|fixed
             ·rcases lt_or_ge ((g/1024)) (2) with csplit9|csplit9
              ·linarith only[ut,eu,hv,pn,fixed,bad,gdiv,cm,nk,mg,mz,csplit1,csplit10,csplit4,csplit9]
              ·rcases my with my|my
               ·linarith only[gdiv,my,csplit9]
               ·rcases lt_or_ge ((c/2048)) (1) with csplit0|csplit0
                ·linarith only[gdiv,cm,cdiv,csplit9,csplit0]
                ·linarith only[ut,eu,hv,pn,fixed,bad,gdiv,cdiv,nk,mx,mg,my,csplit1,csplit10,csplit4,csplit9,csplit0]
             ·rcases fixed67 with fixed67|fixed67
              ·rcases lt_or_ge ((g/1024)) (2) with csplit9|csplit9
               ·linarith only[an,eu,hv,au,fixed,fixed67,bad,gdiv,cm,nk,mg,mz,csplit1,csplit3,csplit10,csplit9]
               ·rcases my with my|my
                ·linarith only[gdiv,my,csplit9]
                ·rcases lt_or_ge ((c/2048)) (1) with csplit0|csplit0
                 ·linarith only[gdiv,cm,cdiv,csplit9,csplit0]
                 ·linarith only[an,eu,hv,au,fixed,fixed67,bad,gdiv,cdiv,nk,mx,mg,my,csplit1,csplit3,csplit10,csplit9,csplit0]
              ·rcases lt_or_ge ((g/1024)) (2) with csplit9|csplit9
               ·linarith only[eu,hv,pn,au,ue,fixed67,bad,gdiv,cm,nk,mg,mz,csplit1,csplit10,csplit4,csplit9]
               ·rcases my with my|my
                ·linarith only[gdiv,my,csplit9]
                ·rcases lt_or_ge ((c/2048)) (1) with csplit0|csplit0
                 ·linarith only[gdiv,cm,cdiv,csplit9,csplit0]
                 ·linarith only[eu,hv,pn,au,ue,fixed67,bad,gdiv,cdiv,nk,mx,mg,my,csplit1,csplit10,csplit4,csplit9,csplit0]
          ·rcases fixed67 with fixed67|fixed67
           ·rcases lt_or_ge ((g/1024)) (2) with csplit9|csplit9
            ·linarith only[ut,eu,hv,pn,fixed67,bad,gdiv,cm,nk,mg,mz,csplit1,csplit13,csplit3,csplit9]
            ·rcases my with my|my
             ·linarith only[gdiv,my,csplit9]
             ·rcases lt_or_ge ((c/2048)) (1) with csplit0|csplit0
              ·linarith only[gdiv,cm,cdiv,csplit9,csplit0]
              ·linarith only[ut,eu,hv,pn,fixed67,bad,gdiv,cdiv,nk,mx,mg,my,csplit1,csplit13,csplit3,csplit9,csplit0]
           ·rcases lt_or_ge ((g/1024)) (2) with csplit9|csplit9
            ·linarith only[eu,hv,pn,au,ue,fixed67,bad,gdiv,cm,nk,mg,mz,csplit1,csplit13,csplit3,csplit9]
            ·rcases my with my|my
             ·linarith only[gdiv,my,csplit9]
             ·rcases lt_or_ge ((c/2048)) (1) with csplit0|csplit0
              ·linarith only[gdiv,cm,cdiv,csplit9,csplit0]
              ·linarith only[eu,hv,pn,au,ue,fixed67,bad,gdiv,cdiv,nk,mx,mg,my,csplit1,csplit13,csplit3,csplit9,csplit0]
        ·rcases lt_or_ge (u) (1) with csplit6|csplit6
         ·rcases lt_or_ge ((g/1024)) (2) with csplit9|csplit9
          ·linarith only[ut,nb,so,nv,hiv,eu,pn,bad,gdiv,cm,nw,mg,mz,csplit11,csplit6,csplit9]
          ·rcases my with my|my
           ·linarith only[gdiv,my,csplit9]
           ·rcases lt_or_ge ((c/2048)) (1) with csplit0|csplit0
            ·linarith only[gdiv,cm,cdiv,csplit9,csplit0]
            ·linarith only[ut,nb,so,nv,hiv,eu,pn,bad,gdiv,cdiv,nw,mx,mg,my,csplit11,csplit6,csplit9,csplit0]
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[ut,fixed67,csplit6]
          ·rcases lt_or_ge ((g/1024)) (2) with csplit9|csplit9
           ·linarith only[hiv,eu,hv,pn,au,uk,fixed67,bad,gdiv,cm,nk,mg,mz,csplit11,csplit6,csplit9]
           ·rcases my with my|my
            ·linarith only[gdiv,my,csplit9]
            ·rcases lt_or_ge ((c/2048)) (1) with csplit0|csplit0
             ·linarith only[gdiv,cm,cdiv,csplit9,csplit0]
             ·linarith only[hiv,eu,hv,pn,au,uk,fixed67,bad,gdiv,cdiv,nk,mx,mg,my,csplit11,csplit6,csplit9,csplit0]
      ·rcases lt_or_ge (w) (1) with csplit3|csplit3
       ·rcases lt_or_ge (v) (1) with csplit7|csplit7
        ·rcases fixed with fixed|fixed
         ·rcases lt_or_ge ((g/1024)) (2) with csplit9|csplit9
          ·linarith only[ut,eu,hv,pn,ue,fixed,bad,gdiv,cm,nk,mg,mz,csplit7,csplit9]
          ·rcases my with my|my
           ·linarith only[gdiv,my,csplit9]
           ·rcases lt_or_ge ((c/2048)) (1) with csplit0|csplit0
            ·linarith only[gdiv,cm,cdiv,csplit9,csplit0]
            ·linarith only[ut,eu,hv,pn,ue,fixed,bad,gdiv,cdiv,nk,mx,mg,my,csplit7,csplit9,csplit0]
         ·rcases fixed67 with fixed67|fixed67
          ·rcases lt_or_ge ((g/1024)) (2) with csplit9|csplit9
           ·linarith only[un,eu,hv,ue,fixed,fixed67,bad,gdiv,cm,nk,mg,mz,csplit7,csplit9]
           ·rcases my with my|my
            ·linarith only[gdiv,my,csplit9]
            ·rcases lt_or_ge ((c/2048)) (1) with csplit0|csplit0
             ·linarith only[gdiv,cm,cdiv,csplit9,csplit0]
             ·linarith only[un,eu,hv,ue,fixed,fixed67,bad,gdiv,cdiv,nk,mx,mg,my,csplit7,csplit9,csplit0]
          ·rcases lt_or_ge ((g/1024)) (2) with csplit9|csplit9
           ·linarith only[un,ii,hv,pn,ue,fixed67,bad,gdiv,cm,nk,mg,mz,csplit7,csplit9]
           ·rcases my with my|my
            ·linarith only[gdiv,my,csplit9]
            ·rcases lt_or_ge ((c/2048)) (1) with csplit0|csplit0
             ·linarith only[gdiv,cm,cdiv,csplit9,csplit0]
             ·linarith only[un,ii,hv,pn,ue,fixed67,bad,gdiv,cdiv,nk,mx,mg,my,csplit7,csplit9,csplit0]
        ·rcases nv2 with nv2|nv2
         ·linarith only[nv2,csplit7]
         ·rcases lt_or_ge (((r-e)/2)) (1) with csplit8|csplit8
          ·linarith only[eu,stepR,nv2,csplit8]
          ·rcases lt_or_ge (k) (3) with csplit16|csplit16
           ·linarith only[ii,stepR,isrc,nk,csplit3,csplit7,csplit16,csplit8]
           ·rcases lt_or_ge (w) (0) with csplit4|csplit4
            ·rcases lt_or_ge (k) (4) with csplit18|csplit18
             ·linarith only[ii,stepR,isrc,nk,csplit7,csplit4,csplit18,csplit8]
             ·rcases lt_or_ge ((g/1024)) (2) with csplit9|csplit9
              ·linarith only[ut,ii,hiv,eu,au,uv,floor,bad,gdiv,cm,nk,nv2,mg,mz,csplit18,csplit9]
              ·rcases my with my|my
               ·linarith only[gdiv,my,csplit9]
               ·rcases lt_or_ge ((c/2048)) (1) with csplit0|csplit0
                ·linarith only[gdiv,cm,cdiv,csplit9,csplit0]
                ·linarith only[ut,ii,hiv,eu,au,uv,floor,bad,gdiv,cdiv,nk,nv2,mx,mg,my,csplit18,csplit9,csplit0]
            ·rcases lt_or_ge ((g/1024)) (2) with csplit9|csplit9
             ·linarith only[ut,ii,hiv,eu,pn,uv,bad,gdiv,cm,nk,mg,mz,csplit16,csplit4,csplit9]
             ·rcases my with my|my
              ·linarith only[gdiv,my,csplit9]
              ·rcases lt_or_ge ((c/2048)) (1) with csplit0|csplit0
               ·linarith only[gdiv,cm,cdiv,csplit9,csplit0]
               ·linarith only[ut,ii,hiv,eu,pn,uv,bad,gdiv,cdiv,nk,mx,mg,my,csplit16,csplit4,csplit9,csplit0]
       ·rcases lt_or_ge ((g/1024)) (2) with csplit9|csplit9
        ·linarith only[ut,hiv,eu,hv,pn,au,bad,gdiv,cm,nk,nw,mg,mz,csplit3,csplit9]
        ·rcases my with my|my
         ·linarith only[gdiv,my,csplit9]
         ·rcases lt_or_ge ((c/2048)) (1) with csplit0|csplit0
          ·linarith only[gdiv,cm,cdiv,csplit9,csplit0]
          ·linarith only[ut,hiv,eu,hv,pn,au,bad,gdiv,cdiv,nk,nw,mx,mg,my,csplit3,csplit9,csplit0]

private theorem fresh1024v1_main:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 1024 H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → Mode53.f.main H (k-r+w) G L xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-2390898133,109259193,1500000120,-1609259033,-63121174,0,102572056,120,71844021,107276822,-925308548,0,88758042,111190742,7890148⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  change g=1024 → 7*1024≤4*(k-r+w) → (4*(k-r+w)=7*1024 ∧ -9*1024≤yT)∨8*1024≤4*(k-r+w) at se
  simp only[Mode53.spec,pSpec45] at rest
  unfold Main at one
  simp only[Mode53.spec,pSpec45] at one
  have step:=h.step gh
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have gdiv:g=1024*(g/1024):=by clear * - hg;omega
  have cdiv:c=2048*(c/2048)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  have first:g=1024∨ -6144≤yT:=by clear * - rest step;omega
  have dbl:g≤1024∨3072≤g∨4*(k-r+w)≤9216∨4*(k-r+w)=10240∧0≤L∨11264≤4*(k-r+w):=by clear * - hb2 hg;omega
  have ma:2048≤g∨4*(k-r+w)=0∧0≤L∧ -1024≤xT∧ -10240≤yT∨4*(k-r+w)=1024∧0≤xT∧ -3072≤yT∨4*(k-r+w)=2048∧0≤L∧0≤yT∨4*(k-r+w)=3072∧ -13312≤yT∨4*(k-r+w)=4096∧0≤L∧ -1024≤xT∧ -2048≤yT∨4*(k-r+w)=5120∧0≤xT∧ -3072≤yT∨4*(k-r+w)=6144∧0≤L∧ -12288≤yT∨4*(k-r+w)=7168∧ -9216≤yT∨8192≤4*(k-r+w)∧ -15360≤yT:=by
   rcases step with q|q
   ·right
    have vals: 4*(k-r+w)=0∧0≤L∧ -1024≤xT∧ -10240≤yT ∨ 4*(k-r+w)=1024∧0≤xT∧ -3072≤yT ∨ 4*(k-r+w)=2048∧0≤L∧0≤yT ∨ 4*(k-r+w)=3072∧ -13312≤yT ∨ 4*(k-r+w)=4096∧0≤L∧ -1024≤xT∧ -2048≤yT ∨ 4*(k-r+w)=5120∧0≤xT∧ -3072≤yT ∨ 4*(k-r+w)=6144∧0≤L∧ -12288≤yT ∨ 7*1024≤4*(k-r+w)∧ -15*1024≤yT := by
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
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2390898133)*v+(109259193)*k+(1500000120)*(r-u)+(-1609259033)*e+(-63121174)*(w-u)+(102572056)*c+(120)*e+(71844021)*p+(107276822)*T+(-925308548)*g+(88758042)*L+(111190742)*xT+(7890148)*yT):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases first with first|first
   ·linarith only[first,ma]
   ·rcases dbl with dbl|dbl|dbl|dbl|dbl
    ·linarith only[dbl,ma]
    ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,cm,first,dbl]
    ·linarith only[ut,nb,so,hiv,an,eu,we,pn,au,floor,lf,xf,bad,cm,first,dbl,ma]
    ·linarith only[ut,nb,so,hiv,an,eu,we,pn,au,floor,xf,bad,cm,first,dbl,ma]
    ·rcases lt_or_ge ((c/2048)) (1) with csplit2|csplit2
     ·linarith only[cm,cdiv,ma,csplit2]
     ·rcases lt_or_ge ((g/1024)) (3) with csplit0|csplit0
      ·rcases lit0 with lit0|lit0|lit0
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[fixed67,lit0]
        ·rcases lt_or_ge (u) (1) with csplit1|csplit1
         ·linarith only[nv,hiv,eu,we,w2,w5,floor,fixed67,lf,xf,bad,gdiv,cdiv,first,dbl,csplit0,csplit1,csplit2]
         ·linarith only[nv,hiv,eu,we,w5,au,floor,fixed67,lf,xf,bad,gdiv,cdiv,first,dbl,csplit0,csplit1,csplit2]
       ·rcases fixed with fixed|fixed
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·linarith only[ut,hiv,an,eu,we,w2,au,lit0,lit2,lf,xf,bad,gdiv,cdiv,first,dbl,csplit0,csplit2]
         ·rcases lt_or_ge (i) (1) with csplit3|csplit3
          ·linarith only[ut,eu,we,w2,w5,au,fixed,lit0,lf,xf,bad,gdiv,cdiv,first,dbl,csplit0,csplit3,csplit2]
          ·linarith only[hiv,eu,lit2,csplit3]
         ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit0]
        ·linarith only[nv,hiv,eu,we,w2,w5,au,fixed,lit0,lf,xf,bad,gdiv,cm,first,dbl,csplit0]
       ·rcases fixed with fixed|fixed
        ·rcases hv with hv|hv
         ·rcases lit2 with lit2|lit2|lit2|lit2
          ·linarith only[fixed,lit2]
          ·rcases lt_or_ge (i) (1) with csplit3|csplit3
           ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,first,dbl,csplit0,csplit3,csplit2]
           ·linarith only[ut,nv,eu,we,w2,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,first,dbl,csplit0,csplit3,csplit2]
          ·rcases lt_or_ge (i) (1) with csplit3|csplit3
           ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,first,dbl,csplit0,csplit3,csplit2]
           ·linarith only[eu,hv,lit2,csplit3]
          ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit0]
         ·rcases lt_or_ge (v) (1) with csplit4|csplit4
          ·rcases lit2 with lit2|lit2|lit2|lit2
           ·linarith only[fixed,lit2]
           ·rcases lt_or_ge (i) (1) with csplit3|csplit3
            ·linarith only[ut,eu,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,first,dbl,csplit4,csplit0,csplit3,csplit2]
            ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,first,dbl,csplit4,csplit0,csplit3,csplit2]
           ·rcases lt_or_ge (i) (1) with csplit3|csplit3
            ·linarith only[ut,eu,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,first,dbl,csplit4,csplit0,csplit3,csplit2]
            ·linarith only[eu,lit2,csplit4,csplit3]
           ·linarith only[ut,nv,hiv,hv,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit0]
          ·linarith only[ut,hiv,eu,hv,we,w2,fixed,lit0,lf,xf,bad,gdiv,cdiv,first,dbl,csplit4,csplit0,csplit2]
        ·rcases lt_or_ge (i) (1) with csplit3|csplit3
         ·linarith only[eu,we,w2,w5,au,uv,fixed,lit0,lf,xf,bad,gdiv,cm,first,dbl,csplit3,csplit0]
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,first,dbl,csplit0]
          ·linarith only[hiv,eu,we,w2,w5,au,fixed67,lit0,lf,xf,bad,gdiv,cm,first,dbl,csplit3,csplit0]
      ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,gdiv,cm,first,csplit0]
  ·linarith only[ut,nb,so,hiv,an,eu,cz,wh,we,pn,au,bad,gh,ma]
  ·linarith only[ut,nb,so,hiv,an,eu,cz,wh,we,pn,au,lf,bad,gh,ma]
  ·linarith only[ut,nb,so,hiv,an,eu,cz,we,pn,au,floor,xf,bad,gh,ma]
  ·linarith only[un,ut,nb,so,ii,hiv,eu,cz,we,pn,au,lf,xf,bad,gh,ma]
  ·linarith only[ut,nb,so,hiv,an,eu,cz,we,pn,au,floor,bad,gh,ma]
  ·rcases lt_or_ge (w) (1331) with csplit5|csplit5
   ·linarith only[un,ut,ii,hiv,eu,cz,we,pn,au,lf,bad,gh,ma,csplit5]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (k) (665) with csplit6|csplit6
     ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit6]
     ·rcases lt_or_ge (i) (1) with csplit3|csplit3
      ·rcases lt_or_ge (k) (666) with csplit7|csplit7
       ·linarith only[nb,so,nv,an,we,gh,ma,csplit3,csplit7]
       ·linarith only[ut,ii,an,eu,cz,hv,we,pn,au,lf,bad,gh,ma,csplit7]
      ·linarith only[ut,an,eu,cz,hv,we,pn,au,lf,bad,gh,ma,csplit6,csplit3]
    ·rcases lt_or_ge ((g/1024)) (2) with csplit8|csplit8
     ·linarith only[hv,we,gdiv,ma,csplit5,csplit8]
     ·linarith only[un,ut,nb,so,ii,hiv,eu,we,pn,au,lf,bad,gdiv,cm,ma,csplit8]
  ·rcases lt_or_ge ((g/1024)) (2) with csplit8|csplit8
   ·rcases fixed with fixed|fixed
    ·rcases lit0 with lit0|lit0|lit0
     ·linarith only[fixed,lit0]
     ·rcases lt_or_ge (i) (1) with csplit3|csplit3
      ·linarith only[ut,eu,we,w2,w5,au,fixed,lit0,xf,bad,gdiv,cm,ma,csplit8,csplit3]
      ·rcases lit2 with lit2|lit2|lit2|lit2
       ·linarith only[fixed,lit2]
       ·rcases lt_or_ge (w) (1366) with csplit9|csplit9
        ·linarith only[un,ut,hiv,an,eu,cz,we,au,lit0,xf,bad,gh,ma,csplit9]
        ·rcases lt_or_ge (v) (1) with csplit4|csplit4
         ·rcases lt_or_ge (p) (3359) with csplit10|csplit10
          ·linarith only[ut,nv,hiv,eu,we,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit8,csplit10]
          ·linarith only[ut,eu,we,fixed,lit2,xf,bad,gdiv,cm,ma,csplit8,csplit9,csplit4,csplit3,csplit10]
         ·linarith only[ut,hiv,eu,we,w2,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit8,csplit4]
       ·linarith only[hiv,eu,lit2,csplit3]
       ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit8]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (w) (1366) with csplit9|csplit9
       ·linarith only[ut,ii,an,eu,cz,we,w2,au,lit0,xf,bad,gh,ma,csplit9]
       ·rcases lit10 with lit10|lit10|lit10|lit10
        ·linarith only[fixed,lit10]
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases lt_or_ge (i) (1) with csplit3|csplit3
          ·linarith only[ut,hv,we,w5,fixed,lit0,lit10,xf,bad,gdiv,cm,ma,csplit8,csplit3,csplit9]
          ·rcases lt_or_ge (p) (3359) with csplit10|csplit10
           ·linarith only[hiv,eu,hv,we,lit0,lit10,lit2,gdiv,ma,csplit8,csplit10]
           ·linarith only[ut,eu,hv,we,fixed,lit2,xf,bad,gdiv,cm,ma,csplit8,csplit3,csplit9,csplit10]
         ·rcases lt_or_ge (i) (1) with csplit3|csplit3
          ·linarith only[ut,hv,we,w5,fixed,lit0,lit10,xf,bad,gdiv,cm,ma,csplit8,csplit3,csplit9]
          ·linarith only[eu,hv,lit2,csplit3]
         ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit8]
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·linarith only[ut,hiv,eu,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit8,csplit9]
         ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit8]
         ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit8]
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases lt_or_ge (i) (1) with csplit3|csplit3
          ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit10,xf,bad,gdiv,cm,ma,csplit8,csplit3]
          ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit8,csplit3,csplit9]
         ·rcases lt_or_ge (i) (1) with csplit3|csplit3
          ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit10,xf,bad,gdiv,cm,ma,csplit8,csplit3]
          ·linarith only[eu,hv,lit2,csplit3]
         ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit8]
      ·rcases lt_or_ge (v) (1) with csplit4|csplit4
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·rcases lt_or_ge (i) (1) with csplit3|csplit3
         ·linarith only[ut,eu,hv,we,w5,fixed,lit0,xf,bad,gdiv,cm,ma,csplit4,csplit8,csplit3]
         ·rcases lt_or_ge (p) (3359) with csplit10|csplit10
          ·linarith only[hiv,eu,hv,we,lit0,lit2,gdiv,ma,csplit4,csplit8,csplit10]
          ·linarith only[ut,eu,cz,hv,we,fixed,lit2,xf,bad,cm,ma,csplit4,csplit3,csplit10]
        ·rcases lt_or_ge (i) (1) with csplit3|csplit3
         ·linarith only[ut,eu,hv,we,w5,fixed,lit0,xf,bad,gdiv,cm,ma,csplit4,csplit8,csplit3]
         ·linarith only[eu,lit2,csplit4,csplit3]
        ·linarith only[ut,nv,hiv,hv,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit8]
       ·linarith only[ut,hiv,eu,hv,we,w2,fixed,lit0,xf,bad,gdiv,cm,ma,csplit4,csplit8]
    ·rcases lt_or_ge (i) (1) with csplit3|csplit3
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[ut,nv,we,w2,w5,au,fixed,fixed67,xf,bad,gdiv,cm,ma,csplit3,csplit8]
      ·rcases lt_or_ge ((T/4)) (342) with csplit11|csplit11
       ·linarith only[nv,we,w2,w5,au,tu,floor,fixed67,xf,bad,gdiv,cm,ma,csplit3,csplit8,csplit11]
       ·rcases lt_or_ge (w) (1366) with csplit9|csplit9
        ·linarith only[ii,an,eu,cz,we,w2,au,floor,fixed67,xf,bad,gh,ma,csplit9]
        ·rcases hv with hv|hv
         ·linarith only[eu,hv,we,w5,au,tu,floor,xf,bad,gdiv,cm,ma,csplit3,csplit8,csplit11,csplit9]
         ·linarith only[hv,we,w2,w5,au,tu,floor,xf,bad,gdiv,cm,ma,csplit3,csplit8,csplit11,csplit9]
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,fixed67,xf,bad,gdiv,cm,ma,csplit8]
      ·rcases lt_or_ge (k) (853) with csplit14|csplit14
       ·linarith only[nv,hiv,w2,w5,gdiv,isrc,ma,csplit8,csplit14]
       ·rcases lt_or_ge (u) (1) with csplit1|csplit1
        ·rcases lt_or_ge ((T/4)) (347) with csplit15|csplit15
         ·rcases lt_or_ge (w) (1366) with csplit9|csplit9
          ·linarith only[un,an,eu,cz,we,au,tu,fixed67,xf,bad,gh,ma,csplit3,csplit15,csplit9]
          ·linarith only[hiv,eu,we,floor,fixed67,xf,bad,gdiv,cm,ma,csplit3,csplit8,csplit1,csplit14,csplit9]
         ·linarith only[un,hiv,eu,cz,we,au,tu,floor,xf,bad,gh,ma,csplit3,csplit14,csplit15]
        ·rcases lt_or_ge ((T/4)) (345) with csplit12|csplit12
         ·linarith only[hiv,eu,we,au,uv,tu,fixed67,xf,bad,gdiv,cm,ma,csplit3,csplit8,csplit12,csplit14]
         ·linarith only[eu,we,au,uv,tu,floor,fixed67,xf,bad,cm,ma,csplit3,csplit1,csplit12,csplit14]
   ·linarith only[un,ut,nb,so,ii,hiv,eu,we,pn,au,xf,bad,gdiv,cm,ma,csplit8]
  ·rcases lt_or_ge ((g/1024)) (2) with csplit8|csplit8
   ·rcases fixed with fixed|fixed
    ·rcases lit0 with lit0|lit0|lit0
     ·linarith only[fixed,lit0]
     ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,ma,csplit8]
     ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,ma,csplit8]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,ma,csplit8]
     ·linarith only[nv,hiv,eu,we,w2,w5,au,floor,fixed67,lf,xf,bad,gdiv,cm,ma,csplit8]
   ·linarith only[un,ut,nb,so,ii,hiv,eu,we,pn,au,lf,xf,bad,gdiv,cm,ma,csplit8]
  ·rcases fixed with fixed|fixed
   ·rcases lit0 with lit0|lit0|lit0
    ·linarith only[fixed,lit0]
    ·rcases lt_or_ge ((g/1024)) (2) with csplit8|csplit8
     ·linarith only[ut,nv,hiv,eu,w2,w5,au,fixed,lit0,lf,xf,bad,gdiv,cm,ma,csplit8]
     ·rcases dbl with dbl|dbl|dbl|dbl|dbl
      ·linarith only[ut,nv,hiv,eu,we,w2,w5,au,lit0,lf,xf,bad,cm,dbl,ma]
      ·rcases first with first|first
       ·linarith only[first,dbl]
       ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,cm,first,dbl]
      ·linarith only[un,ut,nb,so,ii,hiv,eu,we,pn,au,lf,xf,bad,gdiv,cm,dbl,ma,csplit8]
      ·rcases first with first|first
       ·linarith only[ut,nv,hiv,eu,we,w2,w5,au,lit0,xf,bad,cm,first,dbl,ma]
       ·linarith only[un,ut,nb,so,ii,hiv,eu,we,pn,au,xf,bad,gdiv,cm,first,dbl,csplit8]
      ·rcases lt_or_ge ((g/1024)) (3) with csplit0|csplit0
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·rcases lt_or_ge ((c/2048)) (1) with csplit2|csplit2
         ·linarith only[ut,hiv,an,eu,we,w2,au,lit0,lit2,lf,xf,bad,cm,cdiv,dbl,ma,csplit2]
         ·linarith only[ut,hiv,an,eu,we,w2,au,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,ma,csplit0,csplit2]
        ·rcases lt_or_ge (i) (1) with csplit3|csplit3
         ·rcases lt_or_ge ((c/2048)) (1) with csplit2|csplit2
          ·linarith only[ut,eu,we,w2,w5,au,fixed,lit0,lf,xf,bad,cm,cdiv,dbl,ma,csplit3,csplit2]
          ·linarith only[ut,eu,we,w2,w5,au,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,ma,csplit0,csplit3,csplit2]
         ·linarith only[hiv,eu,lit2,csplit3]
        ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,ma,csplit0]
       ·rcases first with first|first
        ·linarith only[ut,nv,hiv,eu,we,w2,w5,au,lit0,lf,xf,bad,cm,first,dbl,ma]
        ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,gdiv,cm,first,csplit0]
    ·rcases lt_or_ge ((g/1024)) (2) with csplit8|csplit8
     ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,ma,csplit8]
     ·rcases dbl with dbl|dbl|dbl|dbl|dbl
      ·rcases lit10 with lit10|lit10|lit10|lit10
       ·linarith only[fixed,lit10]
       ·linarith only[ut,hiv,eu,we,w2,w5,au,lit0,lit10,lf,xf,bad,cm,dbl,ma]
       ·linarith only[ut,nv,hiv,eu,we,w2,w5,au,lit10,lf,xf,bad,cm,dbl,ma]
       ·linarith only[ut,hiv,eu,we,w2,w5,au,uv,lit10,lf,xf,bad,cm,dbl,ma]
      ·rcases first with first|first
       ·linarith only[first,dbl]
       ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,cm,first,dbl]
      ·linarith only[un,ut,nb,so,ii,hiv,eu,we,pn,au,lf,xf,bad,gdiv,cm,dbl,ma,csplit8]
      ·rcases first with first|first
       ·rcases lit10 with lit10|lit10|lit10|lit10
        ·linarith only[fixed,lit10]
        ·linarith only[ut,hiv,eu,we,w2,w5,au,lit0,lit10,xf,bad,cm,first,dbl,ma]
        ·linarith only[ut,nv,hiv,eu,we,w2,w5,au,lit10,xf,bad,cm,first,dbl,ma]
        ·linarith only[ut,hiv,eu,we,w2,w5,au,uv,lit10,xf,bad,cm,first,dbl,ma]
       ·linarith only[un,ut,nb,so,hiv,eu,we,pn,au,uv,xf,bad,gdiv,cm,first,dbl,csplit8]
      ·rcases first with first|first
       ·rcases lit10 with lit10|lit10|lit10|lit10
        ·linarith only[fixed,lit10]
        ·linarith only[ut,hiv,eu,we,w2,w5,au,lit0,lit10,lf,xf,bad,cm,first,dbl,ma]
        ·linarith only[ut,nv,hiv,eu,we,w2,w5,au,lit10,lf,xf,bad,cm,first,dbl,ma]
        ·linarith only[ut,hiv,eu,we,w2,w5,au,uv,lit10,lf,xf,bad,cm,first,dbl,ma]
       ·rcases hv with hv|hv
        ·rcases lit10 with lit10|lit10|lit10|lit10
         ·linarith only[fixed,lit10]
         ·rcases lt_or_ge ((g/1024)) (3) with csplit0|csplit0
          ·rcases lt_or_ge (i) (1) with csplit3|csplit3
           ·rcases lt_or_ge ((c/2048)) (1) with csplit2|csplit2
            ·linarith only[ut,eu,we,w2,w5,fixed,lit0,lit10,lf,xf,bad,cm,cdiv,dbl,ma,csplit3,csplit2]
            ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,ma,csplit0,csplit3,csplit2]
           ·rcases lit2 with lit2|lit2|lit2|lit2
            ·linarith only[fixed,lit2]
            ·rcases lt_or_ge ((c/2048)) (1) with csplit2|csplit2
             ·linarith only[ut,eu,we,w2,w5,au,fixed,lit0,lit2,lf,xf,bad,cm,cdiv,dbl,ma,csplit2]
             ·linarith only[ut,nv,eu,we,w2,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,ma,csplit0,csplit3,csplit2]
            ·linarith only[eu,hv,lit2,csplit3]
            ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,ma,csplit0]
          ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,gdiv,cm,first,csplit0]
         ·rcases lt_or_ge (i) (1) with csplit3|csplit3
          ·rcases lt_or_ge ((g/1024)) (3) with csplit0|csplit0
           ·rcases lt_or_ge ((c/2048)) (1) with csplit2|csplit2
            ·linarith only[ut,eu,we,w2,w5,au,fixed,lit10,lf,xf,bad,cm,cdiv,dbl,ma,csplit3,csplit2]
            ·linarith only[ut,eu,we,w2,w5,au,fixed,lit10,lf,xf,bad,gdiv,cdiv,dbl,ma,csplit3,csplit0,csplit2]
           ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,gdiv,cm,first,csplit0]
          ·rcases lt_or_ge ((g/1024)) (3) with csplit0|csplit0
           ·rcases lit2 with lit2|lit2|lit2|lit2
            ·linarith only[fixed,lit2]
            ·rcases lt_or_ge ((c/2048)) (1) with csplit2|csplit2
             ·linarith only[ut,hiv,an,eu,we,w2,au,lit10,lit2,lf,xf,bad,cm,cdiv,dbl,ma,csplit2]
             ·linarith only[ut,hiv,an,eu,we,w2,au,lit10,lit2,lf,xf,bad,gdiv,cdiv,dbl,ma,csplit0,csplit2]
            ·linarith only[eu,hv,lit2,csplit3]
            ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,ma,csplit0]
           ·linarith only[ut,nb,so,nv,an,eu,we,w2,pn,au,lf,xf,bad,gdiv,cm,first,csplit3,csplit0]
         ·rcases lt_or_ge ((g/1024)) (3) with csplit0|csplit0
          ·rcases lt_or_ge (i) (1) with csplit3|csplit3
           ·rcases lt_or_ge ((c/2048)) (1) with csplit2|csplit2
            ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit10,lf,xf,bad,cm,cdiv,dbl,ma,csplit3,csplit2]
            ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit10,lf,xf,bad,gdiv,cdiv,dbl,ma,csplit0,csplit3,csplit2]
           ·rcases lit2 with lit2|lit2|lit2|lit2
            ·linarith only[fixed,lit2]
            ·rcases lt_or_ge ((c/2048)) (1) with csplit2|csplit2
             ·linarith only[ut,eu,we,w2,w5,au,fixed,lit10,lit2,lf,xf,bad,cm,cdiv,dbl,ma,csplit2]
             ·linarith only[ut,nv,eu,we,w2,fixed,lit10,lit2,lf,xf,bad,gdiv,cdiv,dbl,ma,csplit0,csplit3,csplit2]
            ·linarith only[eu,hv,lit2,csplit3]
            ·linarith only[ut,nv,hiv,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,ma,csplit0]
          ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,gdiv,cm,first,csplit0]
        ·rcases lt_or_ge (v) (1) with csplit4|csplit4
         ·rcases lt_or_ge ((g/1024)) (3) with csplit0|csplit0
          ·rcases lt_or_ge (i) (1) with csplit3|csplit3
           ·rcases lt_or_ge ((c/2048)) (1) with csplit2|csplit2
            ·linarith only[ut,eu,hv,we,w2,w5,fixed,lit0,lf,xf,bad,cm,cdiv,dbl,ma,csplit3,csplit2]
            ·linarith only[ut,eu,hv,we,w5,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,ma,csplit4,csplit0,csplit3,csplit2]
           ·rcases lit2 with lit2|lit2|lit2|lit2
            ·linarith only[fixed,lit2]
            ·rcases lt_or_ge ((c/2048)) (1) with csplit2|csplit2
             ·linarith only[ut,eu,we,w2,w5,au,fixed,lit0,lit2,lf,xf,bad,cm,cdiv,dbl,ma,csplit2]
             ·linarith only[ut,eu,hv,we,fixed,lit0,lit2,lf,xf,bad,gdiv,cdiv,dbl,ma,csplit4,csplit0,csplit3,csplit2]
            ·linarith only[eu,lit2,csplit4,csplit3]
            ·linarith only[ut,nv,hiv,hv,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,dbl,ma,csplit0]
          ·linarith only[ut,ii,eu,hv,we,w2,pn,fixed,lf,xf,bad,gdiv,cm,first,csplit4,csplit0]
         ·rcases lt_or_ge ((g/1024)) (3) with csplit0|csplit0
          ·rcases lt_or_ge ((c/2048)) (1) with csplit2|csplit2
           ·linarith only[ut,hiv,eu,hv,we,w2,fixed,lit0,lf,xf,bad,cm,cdiv,dbl,ma,csplit4,csplit2]
           ·linarith only[ut,hiv,eu,hv,we,w2,fixed,lit0,lf,xf,bad,gdiv,cdiv,dbl,ma,csplit4,csplit0,csplit2]
          ·linarith only[ut,ii,eu,hv,we,w2,pn,au,lf,xf,bad,gdiv,cm,first,csplit4,csplit0]
   ·rcases lt_or_ge ((g/1024)) (2) with csplit8|csplit8
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,hiv,we,w2,w5,au,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,ma,csplit8]
     ·linarith only[nv,hiv,eu,we,w2,w5,au,floor,fixed67,lf,xf,bad,gdiv,cm,ma,csplit8]
    ·rcases dbl with dbl|dbl|dbl|dbl|dbl
     ·rcases fixed67 with fixed67|fixed67
      ·linarith only[nv,hiv,an,w2,w5,au,fixed,fixed67,lf,xf,bad,cm,isrc,dbl,ma]
      ·linarith only[nv,hiv,eu,we,w2,w5,au,floor,fixed67,lf,xf,bad,cm,dbl,ma]
     ·rcases first with first|first
      ·linarith only[first,dbl]
      ·linarith only[ut,nb,so,an,eu,we,w2,w5,pn,au,fixed,lf,xf,bad,cm,first,dbl]
     ·rcases lt_or_ge (i) (1) with csplit3|csplit3
      ·linarith only[un,nb,so,an,eu,we,pn,au,fixed,lf,xf,bad,gdiv,cm,dbl,ma,csplit3,csplit8]
      ·linarith only[un,ut,nb,so,hiv,eu,we,pn,au,lf,xf,bad,gdiv,cm,dbl,ma,csplit3,csplit8]
     ·rcases lt_or_ge (i) (1) with csplit3|csplit3
      ·rcases first with first|first
       ·linarith only[nv,eu,we,w2,w5,au,floor,fixed,xf,bad,cm,first,dbl,ma,csplit3]
       ·linarith only[un,nb,so,an,eu,we,pn,au,fixed,xf,bad,gdiv,cm,first,dbl,csplit3,csplit8]
      ·rcases fixed67 with fixed67|fixed67
       ·rcases first with first|first
        ·linarith only[nv,hiv,an,w2,w5,au,fixed,fixed67,xf,bad,cm,isrc,first,dbl,ma]
        ·linarith only[un,ut,nb,so,hiv,eu,we,pn,au,xf,bad,gdiv,cm,first,dbl,csplit3,csplit8]
       ·rcases first with first|first
        ·linarith only[an,eu,we,w2,w5,pn,au,floor,fixed67,xf,bad,cm,first,dbl,ma]
        ·linarith only[un,ut,nb,so,hiv,eu,we,pn,au,xf,bad,gdiv,cm,first,dbl,csplit3,csplit8]
     ·rcases lt_or_ge (i) (1) with csplit3|csplit3
      ·rcases lt_or_ge ((g/1024)) (3) with csplit0|csplit0
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[ut,nv,we,w2,w5,au,fixed,fixed67,lf,xf,bad,gdiv,cm,dbl,ma,csplit3,csplit0]
        ·rcases lt_or_ge ((c/2048)) (1) with csplit2|csplit2
         ·linarith only[nv,eu,we,w2,w5,au,floor,fixed67,lf,xf,bad,cm,cdiv,dbl,ma,csplit3,csplit2]
         ·linarith only[nv,eu,we,w2,w5,au,floor,fixed67,lf,xf,bad,gdiv,cdiv,dbl,ma,csplit3,csplit0,csplit2]
       ·rcases first with first|first
        ·linarith only[nv,eu,we,w2,w5,au,floor,fixed,lf,xf,bad,cm,first,dbl,ma,csplit3]
        ·linarith only[ut,nb,so,an,eu,we,w2,w5,pn,au,fixed,lf,xf,bad,gdiv,cm,first,csplit0]
      ·rcases fixed67 with fixed67|fixed67
       ·rcases lt_or_ge ((g/1024)) (3) with csplit0|csplit0
        ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,dbl,ma,csplit0]
        ·rcases first with first|first
         ·linarith only[nv,hiv,an,w2,w5,au,fixed,fixed67,lf,xf,bad,cm,isrc,first,dbl,ma]
         ·linarith only[ut,nb,so,nv,an,eu,we,w2,pn,au,lf,xf,bad,gdiv,cm,first,csplit3,csplit0]
       ·rcases lt_or_ge ((g/1024)) (3) with csplit0|csplit0
        ·rcases lt_or_ge (u) (1) with csplit1|csplit1
         ·rcases lt_or_ge ((c/2048)) (1) with csplit2|csplit2
          ·linarith only[nv,hiv,eu,w2,w5,au,floor,fixed67,lf,xf,bad,cm,cdiv,dbl,ma,csplit1,csplit2]
          ·linarith only[nv,hiv,eu,we,w2,w5,floor,fixed67,lf,xf,bad,gdiv,cdiv,dbl,ma,csplit0,csplit1,csplit2]
         ·rcases lt_or_ge ((c/2048)) (1) with csplit2|csplit2
          ·linarith only[nv,hiv,eu,we,w5,au,floor,fixed67,lf,xf,bad,cm,cdiv,dbl,ma,csplit1,csplit2]
          ·linarith only[nv,hiv,eu,we,w5,au,floor,fixed67,lf,xf,bad,gdiv,cdiv,dbl,ma,csplit0,csplit1,csplit2]
        ·rcases first with first|first
         ·linarith only[an,eu,we,w2,w5,pn,au,floor,fixed67,lf,xf,bad,cm,first,dbl,ma]
         ·linarith only[ut,nb,so,nv,an,eu,we,w2,pn,au,lf,xf,bad,gdiv,cm,first,csplit3,csplit0]

theorem fresh1024v1 : EligibleF72 1024 ⟨1000001000,1000001000,-2390898133,109259193,1500000120,-1609259033,-63121174,0,102572056,120,71844021,107276822,-925308548,0,88758042,111190742,7890148⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 exact ⟨fresh1024v1_zero,fresh1024v1_far,fresh1024v1_near,fresh1024v1_main⟩

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

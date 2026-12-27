import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.PoleRules72

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace
set_option autoImplicit false
set_option maxHeartbeats 85000000
set_option maxRecDepth 9000


private theorem fresh256v0_zero:
 ∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 256 H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Mode53.f.zero H (k-r+w) z L xT yT →
  (4*(k-r+w)= -H → -H≤xT ∨ 0≤yT) →
  0≤Line53.price (⟨1000001000,1000001000,-2906295233,351577436,1101570590,-1453147746,-113998473,0,229629115,3000000120,35280863,52515768,-756395927,0,57842507,37124666,13788406⟩ : Line53) k r e w a 0 c b v i p T u z L xT yT 0:=by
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
  have pole72:4*(k-r+w)≤ -512∨0≤4*(k-r+w)∨ -256≤xT∨0≤yT:=by clear * - div pole;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  have zeroC:k-r+w=0∧0≤L∧0≤xT∧0≤yT∨256≤4*(k-r+w)∧ -9*4*(k-r+w)≤yT∨4*(k-r+w)≤ -256∧11*4*(k-r+w)≤yT:=by clear * - cost;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2906295233)*v+(351577436)*k+(1101570590)*(r-u)+(-1453147746)*e+(-113998473)*(w-u)+(229629115)*c+(35280863)*p+(52515768)*T+(57842507)*L+(37124666)*xT+(13788406)*yT):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,nb,so,ii,hs,cz,gap,pn,bad,ezr,zeroC]
   ·linarith only[un,ut,ii,nv,cz,gap,pn,bad,ezr,erz,zeroC]
  ·rcases fixed with fixed|fixed
   ·rcases payz with payz|payz|payz
    ·linarith only[ut,nv,hiv,cz,hz,tight,pn,fixed,lf,xf,bad,ez,payz,zeroC]
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,lf,xf,bad,ezr,erz,payz,zeroC]
    ·rcases za with za|za|za
     ·linarith only[fixed,za]
     ·linarith only[un,ut,ii,hiv,lim,cz,lf,xf,bad,ez,ezr,payz,zeroC,za]
     ·rcases zero67plus with zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus|zero67plus
      ·linarith only[fixed,zero67plus]
      ·linarith only[un,ut,ii,en,lim,cz,lf,xf,bad,ez,ezr,payz,zeroC,zero67plus]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,ii,hiv,lim,cz,lf,xf,bad,ez,ezr,payz,zeroC,zero67]
       ·linarith only[ut,hiv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,za,zero67plus,zero67]
       ·linarith only[un,ut,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,ezr,erz,zeroC,za,zero67]
       ·linarith only[ut,hiv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,za,zero67plus,zero67]
       ·linarith only[ut,hiv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,za,zero67plus,zero67]
      ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,xf,bad,ezr,erz,zeroC,zero67plus]
      ·linarith only[ut,hiv,rn,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus]
      ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,ezr,erz,zeroC,za,zero67plus]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus]
      ·linarith only[ut,nv,hiv,rn,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,ezr,erz,zeroC]
    ·linarith only[nv,hiv,rn,en,cz,tight,floor,fixed67,lf,xf,bad,ezr,erz,zeroC]
  ·rcases pole72 with pole72|pole72|pole72|pole72
   ·linarith only[ut,nb,so,ii,cz,pn,uk,uv,lf,xf,bad,pole72,ez,kwz,zeroC]
   ·linarith only[pole72,zeroC]
   ·rcases fixed with fixed|fixed
    ·linarith only[ut,ii,cz,pn,uv,fixed,lf,bad,pole72,ez,kz,kwz,zeroC]
    ·linarith only[ii,cz,pn,au,uk,uv,fixed,lf,bad,pole72,ez,kz,kwz,zeroC]
   ·linarith only[ut,nb,so,ii,cz,pn,uk,uv,lf,xf,bad,pole72,ez,kwz,zeroC]

private theorem fresh256v0_far:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 256 H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  Mode53.f.far H (k-r+w) G a k r w i xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-2906295233,351577436,1101570590,-1453147746,-113998473,0,229629115,3000000120,35280863,52515768,-756395927,0,57842507,37124666,13788406⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have fy:4*(k-r+w)≤ -256∧11*4*(k-r+w)-3840≤yT∨0≤4*(k-r+w)∧ -3840≤yT:=by clear * - fyp;omega
  have fz:0≤k-r+w∨a+2*g≤k+2*w∨2*g+r-i≤2*k+2*w:=by clear * - fzp;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2906295233)*v+(351577436)*k+(1101570590)*(r-u)+(-1453147746)*e+(-113998473)*(w-u)+(229629115)*c+(3000000120)*e+(35280863)*p+(52515768)*T+(-756395927)*g+(57842507)*L+(37124666)*xT+(13788406)*yT):=by clear * - contra;omega
  rcases fy with fy|fy
  ·rcases fz with fz|fz|fz
   ·linarith only[fy,fz]
   ·linarith only[ut,nb,so,an,en,cz,isrc,pn,au,floor,lf,xf,bad,gh,fy,fz]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,fy,fz]
  ·rcases ff with ff|ff
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,lf,xf,bad,gh,ff,fy]
   ·linarith only[ut,nb,so,ii,an,en,cz,we,isrc,au,floor,lf,xf,bad,gh,ff,fy]

private theorem fresh256v0_near:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 256 H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near Mode53.f.spec G H a r w i L xT yT → 0≤Line53.price (⟨1000001000,1000001000,-2906295233,351577436,1101570590,-1453147746,-113998473,0,229629115,3000000120,35280863,52515768,-756395927,0,57842507,37124666,13788406⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have gdiv:g=256*(g/256):=by clear * - hg;omega
  have cdiv:c=512*(c/512)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have mg:M≤4*g-256∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=256∨ -1536+5*M≤yT:=by clear * - my0;omega
  have mz:512≤g∨M≤256∧ -2560≤yT∨M≤512∧512≤L∧0≤xT∧ -512≤yT∨M≤768∧512≤L∧256≤xT∧1536≤yT∨1024≤L∧768≤xT∧7680≤yT:=by
   rcases step with q|q
   ·exact .inr (mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2906295233)*v+(351577436)*k+(1101570590)*(r-u)+(-1453147746)*e+(-113998473)*(w-u)+(229629115)*c+(3000000120)*e+(35280863)*p+(52515768)*T+(-756395927)*g+(57842507)*L+(37124666)*xT+(13788406)*yT):=by clear * - contra;omega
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
     ·rcases lt_or_ge ((c/512)) (1) with csplit0|csplit0
      ·linarith only[cm,cdiv,mz,csplit0]
      ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,cm,cdiv,nk,nm,mx,mg,my,csplit0]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nk,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,en,cz,isrc,pn,au,uv,floor,bad,gh,nk,nm,mx,mz]
   ·linarith only[ut,nb,so,ii,en,cz,isrc,pn,uv,bad,gh,nk,nm,ml,mx,mz]
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nk,nm,mg,my,mz]
     ·linarith only[ut,nb,so,en,isrc,pn,au,uv,floor,bad,cm,nk,nm,ml,mx,mg,my,mz]
    ·rcases lt_or_ge ((g/256)) (2) with csplit1|csplit1
     ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,gdiv,cm,nk,mg,mz,csplit1]
     ·rcases my with my|my
      ·linarith only[gdiv,my,csplit1]
      ·rcases lt_or_ge ((c/512)) (1) with csplit0|csplit0
       ·linarith only[gdiv,cm,cdiv,csplit1,csplit0]
       ·linarith only[ut,nb,so,ii,rn,isrc,pn,ur,ue,bad,cm,cdiv,nk,nm,mx,mg,my,csplit0]

private theorem fresh256v0_main:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 256 H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → Mode53.f.main H (k-r+w) G L xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-2906295233,351577436,1101570590,-1453147746,-113998473,0,229629115,3000000120,35280863,52515768,-756395927,0,57842507,37124666,13788406⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  change g=256 → 7*256≤4*(k-r+w) → (4*(k-r+w)=7*256 ∧ -9*256≤yT)∨8*256≤4*(k-r+w) at se
  simp only[Mode53.spec,pSpec45] at rest
  unfold Main at one
  simp only[Mode53.spec,pSpec45] at one
  have step:=h.step gh
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have gdiv:g=256*(g/256):=by clear * - hg;omega
  have cdiv:c=512*(c/512)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  have first:g=256∨ -1536≤yT:=by clear * - rest step;omega
  have ma:512≤g∨4*(k-r+w)=0∧0≤L∧ -256≤xT∧ -2560≤yT∨4*(k-r+w)=256∧0≤xT∧ -768≤yT∨4*(k-r+w)=512∧0≤L∧0≤yT∨4*(k-r+w)=768∧ -3328≤yT∨4*(k-r+w)=1024∧0≤L∧ -256≤xT∧ -512≤yT∨4*(k-r+w)=1280∧0≤xT∧ -768≤yT∨4*(k-r+w)=1536∧0≤L∧ -3072≤yT∨4*(k-r+w)=1792∧ -2304≤yT∨2048≤4*(k-r+w)∧ -3840≤yT:=by
   rcases step with q|q
   ·right
    have vals: 4*(k-r+w)=0∧0≤L∧ -256≤xT∧ -2560≤yT ∨ 4*(k-r+w)=256∧0≤xT∧ -768≤yT ∨ 4*(k-r+w)=512∧0≤L∧0≤yT ∨ 4*(k-r+w)=768∧ -3328≤yT ∨ 4*(k-r+w)=1024∧0≤L∧ -256≤xT∧ -512≤yT ∨ 4*(k-r+w)=1280∧0≤xT∧ -768≤yT ∨ 4*(k-r+w)=1536∧0≤L∧ -3072≤yT ∨ 7*256≤4*(k-r+w)∧ -15*256≤yT := by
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
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2906295233)*v+(351577436)*k+(1101570590)*(r-u)+(-1453147746)*e+(-113998473)*(w-u)+(229629115)*c+(3000000120)*e+(35280863)*p+(52515768)*T+(-756395927)*g+(57842507)*L+(37124666)*xT+(13788406)*yT):=by clear * - contra;omega
  rcases lit0 with lit0|lit0|lit0
  ·rcases fixed with fixed|fixed
   ·linarith only[fixed,lit0]
   ·rcases fixed67 with fixed67|fixed67
    ·linarith only[fixed67,lit0]
    ·rcases hv with hv|hv
     ·rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
      ·rcases first with first|first
       ·linarith only[first,ma]
       ·linarith only[nb,so,an,en,we,w2,pn,au,floor,fixed,lf,xf,bad,cm,isrc,first,ma]
      ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,bad,gh,isrc,ma]
      ·linarith only[nb,so,an,en,cz,wh,we,pn,au,fixed,lf,bad,gh,isrc,ma]
      ·linarith only[nb,so,an,en,cz,we,pn,au,floor,fixed,xf,bad,gh,isrc,ma]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·rcases lt_or_ge ((T/4)) (1) with csplit2|csplit2
        ·linarith only[tu,lit0,csplit0,csplit2]
        ·rcases lt_or_ge (i) (1) with csplit1|csplit1
         ·rcases lt_or_ge (k) (142) with csplit3|csplit3
          ·rcases lt_or_ge (w) (282) with csplit4|csplit4
           ·linarith only[an,we,gh,ma,csplit3,csplit4]
           ·rcases lt_or_ge (e) (1) with csplit5|csplit5
            ·rcases lt_or_ge (((r-e)/2)) (116) with csplit6|csplit6
             ·linarith only[nb,so,nv,stepR,ma,csplit1,csplit4,csplit5,csplit6]
             ·linarith only[nb,so,nv,en,stepR,ma,csplit1,csplit3,csplit6]
            ·linarith only[nb,so,hv,we,pn,au,tu,lf,xf,bad,cm,ma,csplit0,csplit1,csplit2,csplit4,csplit5]
          ·rcases first with first|first
           ·rcases lt_or_ge (((r-e)/2)) (116) with csplit6|csplit6
            ·linarith only[ii,an,cz,stepR,hv,we,pn,au,fixed67,lf,xf,bad,gh,ma,csplit3,csplit6]
            ·linarith only[ii,en,stepR,hv,we,pn,fixed67,lf,xf,bad,cm,first,ma,csplit0,csplit3,csplit6]
           ·linarith only[nb,so,an,en,cz,we,pn,au,fixed67,lf,xf,bad,gh,isrc,first,ma,csplit3]
         ·rcases lt_or_ge (k) (141) with csplit7|csplit7
          ·rcases lt_or_ge (w) (283) with csplit9|csplit9
           ·rcases lt_or_ge ((c/512)) (1) with csplit10|csplit10
            ·rcases lt_or_ge ((T/4)) (2) with csplit11|csplit11
             ·rcases lt_or_ge (((r-e)/2)) (115) with csplit12|csplit12
              ·linarith only[an,eu,stepR,we,gh,csplit9,csplit12]
              ·linarith only[nv,stepR,isrc,ma,csplit1,csplit7,csplit9,csplit12]
             ·linarith only[un,an,cz,we,pn,au,tu,lf,xf,bad,gh,isrc,ma,csplit1,csplit9,csplit11]
            ·linarith only[nb,so,an,en,we,pn,au,fixed,fixed67,lf,xf,bad,gh,cdiv,isrc,ma,csplit10]
           ·linarith only[nb,so,nv,we,pn,au,tu,lf,xf,bad,cm,isrc,ma,csplit0,csplit1,csplit2,csplit9]
          ·linarith only[an,cz,hv,we,pn,au,fixed67,lf,xf,bad,cm,isrc,ma,csplit1,csplit7]
       ·rcases lt_or_ge (k) (142) with csplit3|csplit3
        ·rcases lt_or_ge (i) (1) with csplit1|csplit1
         ·linarith only[nb,so,nv,we,au,gh,ma,csplit0,csplit3,csplit1]
         ·linarith only[ut,nb,so,nv,cz,we,pn,au,lf,xf,bad,gh,isrc,ma,csplit0,csplit1]
        ·rcases first with first|first
         ·rcases lt_or_ge ((T/4)) (1) with csplit2|csplit2
          ·linarith only[ii,en,hv,we,au,tu,fixed67,lf,xf,bad,cm,first,ma,csplit0,csplit3,csplit2]
          ·rcases lt_or_ge ((T/4)) (2) with csplit11|csplit11
           ·rcases lt_or_ge (w) (283) with csplit9|csplit9
            ·linarith only[ii,nv,en,cz,we,au,tu,fixed67,lf,xf,bad,gh,ma,csplit0,csplit11,csplit9]
            ·linarith only[ii,hv,pn,uv,tu,lf,xf,bad,cm,isrc,first,ma,csplit3,csplit2,csplit9]
           ·linarith only[ii,en,cz,hv,we,pn,au,tu,lf,xf,bad,gh,ma,csplit0,csplit3,csplit11]
         ·linarith only[nb,so,an,en,cz,we,pn,au,fixed67,lf,xf,bad,gh,isrc,first,ma,csplit3]
      ·linarith only[nb,so,an,en,cz,we,pn,au,floor,fixed,bad,gh,isrc,ma]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·rcases lt_or_ge ((T/4)) (1) with csplit2|csplit2
        ·linarith only[tu,lit0,csplit0,csplit2]
        ·rcases lt_or_ge (w) (333) with csplit13|csplit13
         ·linarith only[ii,an,en,cz,hv,we,pn,au,fixed67,lf,bad,gh,ma,csplit13]
         ·rcases lt_or_ge ((g/256)) (2) with csplit14|csplit14
          ·rcases lt_or_ge (i) (1) with csplit1|csplit1
           ·rcases lt_or_ge (e) (1) with csplit5|csplit5
            ·rcases lt_or_ge (k) (167) with csplit15|csplit15
             ·linarith only[nb,so,nv,csplit13,csplit1,csplit15]
             ·linarith only[ii,en,hv,pn,tu,lf,bad,gdiv,cm,ma,csplit0,csplit2,csplit13,csplit14,csplit15]
            ·linarith only[nb,so,an,cz,hv,we,pn,au,tu,lf,bad,ma,csplit2,csplit13,csplit1,csplit5]
           ·linarith only[nb,so,nv,an,cz,we,pn,au,tu,lf,bad,gh,isrc,ma,csplit2,csplit1]
          ·linarith only[nb,so,an,en,we,pn,au,fixed,fixed67,lf,bad,gdiv,cm,isrc,ma,csplit14]
       ·linarith only[ut,nb,so,ii,en,cz,we,pn,au,lf,bad,gh,isrc,ma,csplit0]
      ·rcases lt_or_ge ((g/256)) (2) with csplit14|csplit14
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·rcases lt_or_ge (e) (1) with csplit5|csplit5
         ·rcases lt_or_ge (((r-e)/2)) (86) with csplit18|csplit18
          ·rcases lt_or_ge (w) (342) with csplit21|csplit21
           ·linarith only[an,stepR,we,gh,csplit5,csplit21,csplit18]
           ·linarith only[nv,stepR,w2,isrc,csplit5,csplit21,csplit18]
          ·rcases lt_or_ge (w) (342) with csplit21|csplit21
           ·rcases lt_or_ge (k) (215) with csplit23|csplit23
            ·linarith only[en,stepR,ma,csplit21,csplit23,csplit18]
            ·linarith only[un,ii,en,cz,hv,we,au,floor,fixed67,xf,bad,cm,ma,csplit23]
           ·rcases lt_or_ge (k) (214) with csplit20|csplit20
            ·linarith only[nv,stepR,w5,gdiv,isrc,ma,csplit5,csplit14,csplit20,csplit18]
            ·rcases lt_or_ge ((T/4)) (87) with csplit24|csplit24
             ·linarith only[ii,en,hv,we,tu,fixed67,xf,bad,gdiv,cm,ma,csplit0,csplit14,csplit21,csplit20,csplit24]
             ·linarith only[en,hv,we,tu,floor,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit14,csplit21,csplit20,csplit24]
         ·rcases lt_or_ge (i) (1) with csplit1|csplit1
          ·rcases lt_or_ge (k) (214) with csplit20|csplit20
           ·linarith only[nv,w2,w5,gdiv,ma,csplit5,csplit14,csplit1,csplit20]
           ·linarith only[ii,an,cz,hv,we,au,floor,fixed67,xf,bad,cm,ma,csplit5,csplit20]
          ·rcases lt_or_ge (k) (213) with csplit27|csplit27
           ·linarith only[nv,hiv,w2,w5,gdiv,isrc,ma,csplit14,csplit27]
           ·rcases lt_or_ge ((T/4)) (91) with csplit28|csplit28
            ·rcases lt_or_ge (w) (342) with csplit21|csplit21
             ·linarith only[un,an,cz,we,au,tu,fixed67,xf,bad,gh,ma,csplit5,csplit1,csplit28,csplit21]
             ·linarith only[hv,we,floor,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit14,csplit1,csplit27,csplit21]
            ·linarith only[un,cz,hv,we,au,tu,floor,xf,bad,gh,isrc,ma,csplit5,csplit27,csplit28]
        ·rcases lt_or_ge (k) (213) with csplit27|csplit27
         ·linarith only[nv,hiv,we,w5,au,gdiv,isrc,ma,csplit0,csplit14,csplit27]
         ·rcases lt_or_ge (w) (343) with csplit19|csplit19
          ·linarith only[ii,en,cz,hv,we,au,floor,fixed67,xf,bad,gh,ma,csplit0,csplit19]
          ·rcases lt_or_ge (i) (1) with csplit1|csplit1
           ·rcases lt_or_ge (k) (214) with csplit20|csplit20
            ·linarith only[nv,en,we,w5,au,gdiv,ma,csplit0,csplit14,csplit1,csplit20]
            ·rcases lt_or_ge ((T/4)) (87) with csplit24|csplit24
             ·linarith only[ii,en,hv,we,uv,tu,fixed67,xf,bad,gdiv,cm,ma,csplit14,csplit20,csplit24,csplit19]
             ·linarith only[ii,hv,we,uv,tu,floor,xf,bad,gdiv,cm,isrc,ma,csplit14,csplit20,csplit24,csplit19]
           ·linarith only[cz,hv,we,au,floor,fixed67,xf,bad,cm,isrc,ma,csplit0,csplit1,csplit27]
       ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,xf,bad,gdiv,cm,isrc,ma,csplit14]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·rcases lt_or_ge ((g/256)) (2) with csplit14|csplit14
        ·linarith only[nv,en,we,w2,w5,floor,fixed,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit14]
        ·linarith only[nb,so,ii,an,en,we,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,ma,csplit14]
       ·rcases lt_or_ge ((g/256)) (2) with csplit14|csplit14
        ·linarith only[ii,hv,we,w5,au,floor,fixed,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit14]
        ·linarith only[nb,so,ii,en,we,pn,au,fixed,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit14]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·rcases lt_or_ge ((g/256)) (2) with csplit14|csplit14
        ·linarith only[nv,en,we,w2,w5,floor,fixed,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit14]
        ·linarith only[nb,so,ii,an,en,hv,we,w2,pn,au,lit0,lf,xf,bad,gdiv,cm,ma,csplit14]
       ·rcases lt_or_ge ((g/256)) (2) with csplit14|csplit14
        ·linarith only[en,we,w2,w5,au,floor,fixed,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit14]
        ·linarith only[ut,nb,so,ii,en,we,w5,pn,au,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit14]
     ·rcases tv with tv|tv
      ·linarith only[tv,lit0]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
        ·rcases first with first|first
         ·linarith only[first,ma]
         ·linarith only[ut,nb,so,an,en,we,w2,pn,au,fixed,fixed67,lf,xf,bad,cm,first,ma]
        ·linarith only[an,hv,wh,we,gh,ma]
        ·linarith only[nb,so,an,en,cz,hv,we,pn,au,fixed67,lf,bad,gh,isrc,ma]
        ·linarith only[nb,so,an,en,cz,hv,we,pn,au,fixed67,xf,bad,gh,isrc,ma]
        ·linarith only[ii,en,cz,hv,we,pn,au,tv,fixed67,lf,xf,bad,gh,ma]
        ·linarith only[nb,so,an,en,cz,hv,we,pn,au,fixed67,bad,gh,isrc,ma]
        ·linarith only[ii,en,cz,hv,we,pn,au,tv,fixed67,lf,bad,gh,ma]
        ·rcases lt_or_ge ((g/256)) (2) with csplit14|csplit14
         ·rcases lt_or_ge (w) (342) with csplit21|csplit21
          ·linarith only[ii,en,cz,hv,we,tv,floor,fixed67,xf,bad,gh,ma,csplit0,csplit21]
          ·rcases lt_or_ge (i) (1) with csplit1|csplit1
           ·rcases lt_or_ge (k) (214) with csplit20|csplit20
            ·rcases lt_or_ge (((r-e)/2)) (86) with csplit18|csplit18
             ·linarith only[eu,stepR,hv,we,w5,ma,csplit1,csplit20,csplit18]
             ·linarith only[en,stepR,hv,we,gdiv,ma,csplit14,csplit20,csplit18]
            ·linarith only[hv,we,gdiv,ma,csplit14,csplit20,csplit21]
           ·rcases lt_or_ge ((T/4)) (89) with csplit26|csplit26
            ·rcases lt_or_ge (w) (343) with csplit19|csplit19
             ·linarith only[cz,hv,we,tu,tv,fixed67,xf,bad,gh,isrc,ma,csplit0,csplit1,csplit26,csplit19]
             ·linarith only[nv,hiv,hv,we,w5,gdiv,isrc,csplit14,csplit19]
            ·rcases lt_or_ge (k) (213) with csplit27|csplit27
             ·linarith only[nv,hiv,w2,w5,gdiv,isrc,ma,csplit14,csplit27]
             ·linarith only[cz,hv,we,tv,floor,fixed67,xf,bad,cm,isrc,ma,csplit0,csplit1,csplit27]
         ·linarith only[ii,en,hv,we,pn,au,tv,fixed67,xf,bad,gdiv,cm,ma,csplit14]
        ·rcases lt_or_ge ((g/256)) (2) with csplit14|csplit14
         ·linarith only[nv,en,we,w2,w5,floor,fixed67,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit14]
         ·linarith only[ii,en,hv,we,pn,au,tv,fixed67,lf,xf,bad,gdiv,cm,ma,csplit14]
        ·rcases lt_or_ge ((g/256)) (2) with csplit14|csplit14
         ·linarith only[nv,en,hv,w2,w5,au,floor,fixed67,lf,xf,bad,gdiv,cm,isrc,ma,csplit14]
         ·linarith only[ii,en,hv,we,w2,pn,au,tv,fixed67,lf,xf,bad,gdiv,cm,ma,csplit14]
       ·linarith only[nv,hv,au,csplit0]
  ·rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
   ·rcases first with first|first
    ·linarith only[first,ma]
    ·linarith only[ut,nb,so,an,en,we,w2,pn,au,floor,lf,xf,bad,cm,isrc,first,ma]
   ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,bad,gh,isrc,ma]
   ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,lf,bad,gh,isrc,ma]
   ·linarith only[ut,nb,so,an,en,cz,we,pn,au,floor,xf,bad,gh,isrc,ma]
   ·rcases lt_or_ge (w) (281) with csplit30|csplit30
    ·linarith only[un,ut,ii,an,cz,we,pn,au,lf,xf,bad,gh,isrc,ma,csplit30]
    ·rcases first with first|first
     ·rcases lt_or_ge (i) (1) with csplit1|csplit1
      ·rcases lt_or_ge (((r-e)/2)) (116) with csplit6|csplit6
       ·rcases hv with hv|hv
        ·rcases fixed with fixed|fixed
         ·rcases lt_or_ge (e) (1) with csplit5|csplit5
          ·linarith only[nb,so,nv,an,stepR,we,gh,ma,csplit1,csplit5,csplit6]
          ·rcases lt_or_ge (k) (142) with csplit3|csplit3
           ·rcases lt_or_ge (w) (282) with csplit4|csplit4
            ·linarith only[an,we,gh,ma,csplit3,csplit4]
            ·linarith only[ut,nb,so,nv,pn,fixed,lf,xf,bad,cm,first,ma,csplit1,csplit5,csplit4]
           ·linarith only[ut,ii,an,cz,hv,we,pn,au,lf,xf,bad,gh,ma,csplit5,csplit3]
         ·rcases fixed67 with fixed67|fixed67
          ·rcases lt_or_ge (w) (282) with csplit4|csplit4
           ·linarith only[ii,an,cz,hv,we,au,fixed,fixed67,lf,xf,bad,gh,isrc,ma,csplit4]
           ·linarith only[ut,nb,so,nv,stepR,we,fixed,fixed67,lf,xf,bad,cm,first,ma,csplit4,csplit1,csplit6]
          ·rcases lt_or_ge (k) (142) with csplit3|csplit3
           ·rcases lt_or_ge (w) (282) with csplit4|csplit4
            ·linarith only[an,we,gh,ma,csplit3,csplit4]
            ·rcases lt_or_ge (u) (1) with csplit0|csplit0
             ·rcases lt_or_ge ((T/4)) (1) with csplit2|csplit2
              ·linarith only[nb,so,nv,stepR,we,tu,fixed,lf,xf,bad,cm,first,ma,csplit1,csplit2,csplit0,csplit4,csplit6]
              ·rcases lt_or_ge (e) (1) with csplit5|csplit5
               ·linarith only[nb,so,nv,stepR,ma,csplit1,csplit4,csplit5,csplit6]
               ·linarith only[nb,so,nv,pn,tu,lf,xf,bad,cm,first,ma,csplit1,csplit2,csplit4,csplit0,csplit5]
             ·linarith only[nb,so,nv,we,au,gh,ma,csplit3,csplit1,csplit0]
           ·linarith only[ii,an,cz,stepR,hv,we,pn,au,fixed67,lf,xf,bad,gh,ma,csplit3,csplit6]
        ·linarith only[eu,stepR,hv,we,gh,ma,csplit6]
       ·rcases hv with hv|hv
        ·rcases fixed with fixed|fixed
         ·rcases lt_or_ge (w) (283) with csplit9|csplit9
          ·linarith only[ut,ii,en,stepR,hv,pn,fixed,lf,xf,bad,cm,first,ma,csplit6,csplit9]
          ·linarith only[ut,nb,so,nv,en,pn,fixed,lf,xf,bad,cm,isrc,first,ma,csplit9]
         ·rcases fixed67 with fixed67|fixed67
          ·linarith only[ut,nb,so,nv,en,stepR,we,fixed,fixed67,lf,xf,bad,cm,isrc,first,ma,csplit6]
          ·rcases lt_or_ge (k) (142) with csplit3|csplit3
           ·linarith only[nb,so,nv,en,stepR,ma,csplit3,csplit1,csplit6]
           ·rcases lt_or_ge (u) (1) with csplit0|csplit0
            ·linarith only[ii,en,stepR,hv,we,pn,fixed67,lf,xf,bad,cm,first,ma,csplit3,csplit0,csplit6]
            ·rcases lt_or_ge ((T/4)) (1) with csplit2|csplit2
             ·linarith only[ii,en,hv,we,au,tu,fixed67,lf,xf,bad,cm,first,ma,csplit3,csplit0,csplit2]
             ·rcases lt_or_ge ((T/4)) (2) with csplit11|csplit11
              ·rcases lt_or_ge (w) (283) with csplit9|csplit9
               ·linarith only[ii,nv,en,cz,we,au,tu,fixed67,lf,xf,bad,gh,ma,csplit0,csplit11,csplit9]
               ·linarith only[ii,hv,pn,uv,tu,lf,xf,bad,cm,isrc,first,ma,csplit3,csplit2,csplit9]
              ·linarith only[ii,en,cz,hv,we,pn,au,tu,lf,xf,bad,gh,ma,csplit3,csplit0,csplit11]
        ·rcases lt_or_ge (v) (1) with csplit33|csplit33
         ·rcases fixed with fixed|fixed
          ·linarith only[ut,ii,en,cz,hv,we,pn,fixed,lf,xf,bad,gh,ma,csplit33]
          ·linarith only[ii,cz,hv,we,pn,au,fixed,lf,xf,bad,gh,isrc,ma,csplit33]
         ·linarith only[ii,stepR,hv,we,isrc,first,csplit30,csplit33,csplit6]
      ·rcases lt_or_ge (((r-e)/2)) (115) with csplit12|csplit12
       ·linarith only[nb,so,nv,hiv,an,eu,stepR,we,gh,ma,csplit12]
       ·linarith only[ut,nb,so,nv,cz,stepR,we,pn,au,lf,xf,bad,cm,isrc,ma,csplit1,csplit12]
     ·linarith only[ut,nb,so,an,en,cz,we,pn,au,lf,xf,bad,gh,isrc,first,ma,csplit30]
   ·linarith only[ut,nb,so,an,en,cz,we,pn,au,floor,bad,gh,isrc,ma]
   ·rcases lt_or_ge (k) (167) with csplit15|csplit15
    ·rcases lt_or_ge (i) (1) with csplit1|csplit1
     ·linarith only[nb,so,nv,an,we,gh,ma,csplit15,csplit1]
     ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,lf,bad,gh,isrc,ma,csplit1]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (u) (1) with csplit0|csplit0
      ·rcases lt_or_ge (w) (333) with csplit13|csplit13
       ·linarith only[ut,ii,an,en,cz,hv,we,pn,au,lf,bad,gh,ma,csplit13]
       ·rcases lt_or_ge ((g/256)) (2) with csplit14|csplit14
        ·linarith only[ut,ii,hv,pn,lf,bad,gdiv,cm,isrc,ma,csplit15,csplit0,csplit13,csplit14]
        ·linarith only[ut,nb,so,ii,an,en,we,pn,au,lf,bad,gdiv,cm,isrc,ma,csplit14]
      ·linarith only[ut,nb,so,en,cz,hv,we,pn,au,lf,bad,gh,isrc,ma,csplit0]
     ·rcases lt_or_ge (w) (333) with csplit13|csplit13
      ·linarith only[un,ut,ii,cz,hv,we,pn,au,lf,bad,gh,isrc,ma,csplit13]
      ·linarith only[ut,nb,so,ii,hv,we,pn,au,lf,bad,cm,isrc,ma,csplit13]
   ·rcases lt_or_ge ((g/256)) (2) with csplit14|csplit14
    ·rcases fixed with fixed|fixed
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (w) (342) with csplit21|csplit21
       ·rcases lt_or_ge (p) (835) with csplit34|csplit34
        ·rcases lt_or_ge (i) (1) with csplit1|csplit1
         ·linarith only[an,lit0,ma,csplit21,csplit34,csplit1]
         ·linarith only[un,ut,an,cz,we,au,lit0,xf,bad,gh,isrc,ma,csplit21,csplit1]
        ·rcases lt_or_ge (k) (215) with csplit23|csplit23
         ·rcases lt_or_ge (((r-e)/2)) (86) with csplit18|csplit18
          ·linarith only[un,ut,ii,an,cz,stepR,we,au,xf,bad,gh,ma,csplit21,csplit34,csplit18]
          ·linarith only[en,stepR,ma,csplit21,csplit23,csplit18]
         ·linarith only[ut,ii,an,en,hv,we,au,lit0,xf,bad,cm,ma,csplit34,csplit23]
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·rcases lt_or_ge (e) (1) with csplit5|csplit5
         ·rcases lit10 with lit10|lit10|lit10|lit10
          ·linarith only[fixed,lit10]
          ·linarith only[we,lit10,lit2,gdiv,csplit14,csplit21,csplit5]
          ·rcases lt_or_ge (p) (830) with csplit35|csplit35
           ·linarith only[ut,nv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,isrc,ma,csplit14,csplit5,csplit35]
           ·linarith only[ut,ii,en,hv,we,fixed,lit2,xf,bad,gdiv,cm,ma,csplit14,csplit21,csplit35]
          ·linarith only[ut,ii,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit14,csplit21,csplit5]
         ·rcases lt_or_ge (i) (1) with csplit1|csplit1
          ·linarith only[ut,hv,we,w5,fixed,lit0,xf,bad,gdiv,cm,ma,csplit14,csplit21,csplit5,csplit1]
          ·rcases lit10 with lit10|lit10|lit10|lit10
           ·linarith only[fixed,lit10]
           ·rcases lt_or_ge (p) (799) with csplit36|csplit36
            ·linarith only[nv,hiv,eu,we,lit0,lit10,lit2,gdiv,ma,csplit14,csplit36]
            ·linarith only[ut,hv,we,fixed,lit2,xf,bad,gdiv,cm,ma,csplit14,csplit21,csplit5,csplit1,csplit36]
           ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit14,csplit21,csplit1]
           ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit14,csplit21,csplit1]
        ·rcases lt_or_ge (e) (1) with csplit5|csplit5
         ·linarith only[ii,hv,lit2,csplit5]
         ·rcases lt_or_ge (i) (1) with csplit1|csplit1
          ·linarith only[ut,hv,we,w5,fixed,lit0,xf,bad,gdiv,cm,ma,csplit14,csplit5,csplit1,csplit21]
          ·linarith only[eu,hv,lit2,csplit1]
        ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit14]
      ·rcases lt_or_ge (v) (1) with csplit33|csplit33
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·rcases lt_or_ge (w) (342) with csplit21|csplit21
         ·linarith only[ut,ii,cz,hv,we,fixed,lit0,xf,bad,gh,isrc,ma,csplit33,csplit21]
         ·rcases lt_or_ge (i) (1) with csplit1|csplit1
          ·linarith only[hv,we,w5,lit2,gdiv,csplit14,csplit21,csplit1]
          ·rcases lt_or_ge (p) (799) with csplit36|csplit36
           ·linarith only[nv,hiv,eu,hv,we,lit0,lit2,gdiv,ma,csplit14,csplit36]
           ·linarith only[ut,hv,we,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit33,csplit14,csplit1,csplit36]
        ·rcases lt_or_ge (e) (1) with csplit5|csplit5
         ·linarith only[ii,lit2,csplit33,csplit5]
         ·rcases lt_or_ge (i) (1) with csplit1|csplit1
          ·linarith only[ut,hv,we,w5,fixed,lit0,xf,bad,gdiv,cm,ma,csplit33,csplit5,csplit14,csplit1]
          ·linarith only[eu,lit2,csplit33,csplit1]
        ·linarith only[ut,nv,en,hv,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit14]
       ·linarith only[ut,ii,hv,we,w2,fixed,lit0,xf,bad,gdiv,cm,isrc,ma,csplit33,csplit14]
     ·rcases fixed67 with fixed67|fixed67
      ·rcases lt_or_ge (i) (1) with csplit1|csplit1
       ·linarith only[ut,nv,en,we,w2,w5,fixed,fixed67,xf,bad,gdiv,cm,ma,csplit1,csplit14]
       ·linarith only[ut,nv,we,w2,w5,fixed,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit1,csplit14]
      ·linarith only[ii,en,we,w2,w5,au,fixed67,lit0,xf,bad,gdiv,cm,isrc,ma,csplit14]
    ·linarith only[ut,nb,so,ii,an,en,we,pn,au,xf,bad,gdiv,cm,isrc,ma,csplit14]
   ·rcases lt_or_ge ((g/256)) (2) with csplit14|csplit14
    ·linarith only[ut,ii,en,we,w2,w5,au,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit14]
    ·linarith only[ut,nb,so,ii,an,en,we,pn,au,lf,xf,bad,gdiv,cm,isrc,ma,csplit14]
   ·rcases first with first|first
    ·linarith only[ut,en,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,isrc,first,ma]
    ·rcases lt_or_ge ((g/256)) (2) with csplit14|csplit14
     ·linarith only[ut,en,we,w2,w5,au,uv,lit0,lf,xf,bad,gdiv,cm,isrc,first,ma,csplit14]
     ·linarith only[ut,nb,so,ii,an,en,we,w2,pn,au,lf,xf,bad,gdiv,cm,isrc,first,csplit14]
  ·rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
   ·rcases first with first|first
    ·linarith only[first,ma]
    ·linarith only[ut,nb,so,an,en,we,w2,pn,au,lit0,lf,xf,bad,cm,isrc,first,ma]
   ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,bad,gh,isrc,ma]
   ·linarith only[ut,nb,so,an,en,cz,wh,we,pn,au,lf,bad,gh,isrc,ma]
   ·linarith only[ut,nb,so,an,en,cz,we,pn,au,lit0,xf,bad,gh,isrc,ma]
   ·rcases first with first|first
    ·rcases lt_or_ge (k) (142) with csplit3|csplit3
     ·rcases lt_or_ge (w) (282) with csplit4|csplit4
      ·linarith only[an,we,gh,ma,csplit3,csplit4]
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·rcases lt_or_ge (((r-e)/2)) (116) with csplit6|csplit6
        ·rcases lt_or_ge (i) (1) with csplit1|csplit1
         ·linarith only[ut,nb,so,nv,stepR,pn,lf,xf,bad,cm,first,ma,csplit4,csplit0,csplit6,csplit1]
         ·rcases lt_or_ge (k) (141) with csplit7|csplit7
          ·rcases lt_or_ge (((r-e)/2)) (115) with csplit12|csplit12
           ·linarith only[nb,so,nv,hiv,an,eu,stepR,we,gh,ma,csplit12]
           ·linarith only[ut,nb,so,nv,stepR,pn,lf,xf,bad,cm,isrc,first,ma,csplit0,csplit1,csplit12]
          ·linarith only[ut,hiv,pn,lf,xf,bad,cm,isrc,first,ma,csplit4,csplit0,csplit1,csplit7]
        ·linarith only[ut,nb,so,nv,stepR,pn,lf,xf,bad,cm,isrc,first,ma,csplit3,csplit0,csplit6]
       ·rcases lt_or_ge (i) (1) with csplit1|csplit1
        ·linarith only[nb,so,nv,we,au,gh,ma,csplit3,csplit0,csplit1]
        ·linarith only[ut,nb,so,nv,cz,we,pn,au,lf,xf,bad,gh,isrc,ma,csplit0,csplit1]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (((r-e)/2)) (116) with csplit6|csplit6
       ·rcases lt_or_ge (e) (1) with csplit5|csplit5
        ·linarith only[an,stepR,we,gh,ma,csplit3,csplit5,csplit6]
        ·linarith only[un,ut,ii,cz,hv,we,pn,au,lf,xf,bad,gh,ma,csplit3,csplit5]
       ·rcases fixed with fixed|fixed
        ·rcases lt_or_ge (w) (282) with csplit4|csplit4
         ·rcases lt_or_ge (k) (143) with csplit31|csplit31
          ·linarith only[en,stepR,ma,csplit4,csplit31,csplit6]
          ·linarith only[ut,ii,en,cz,hv,we,au,fixed,lit0,lf,xf,bad,cm,ma,csplit31]
         ·linarith only[ut,ii,hv,pn,fixed,lf,xf,bad,cm,isrc,first,ma,csplit3,csplit4]
        ·rcases fixed67 with fixed67|fixed67
         ·linarith only[nb,so,ii,an,en,we,au,fixed,fixed67,lf,xf,bad,cm,isrc,ma,csplit3]
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·rcases lt_or_ge ((T/4)) (2) with csplit11|csplit11
           ·linarith only[ii,en,stepR,hv,we,tu,fixed67,lf,xf,bad,cm,first,ma,csplit3,csplit0,csplit11,csplit6]
           ·rcases lt_or_ge (w) (282) with csplit4|csplit4
            ·rcases lt_or_ge (k) (143) with csplit31|csplit31
             ·linarith only[en,stepR,ma,csplit4,csplit31,csplit6]
             ·linarith only[ii,en,hv,we,au,fixed67,lit0,lf,xf,bad,cm,first,ma,csplit0,csplit31]
            ·linarith only[ii,en,hv,pn,tu,lf,xf,bad,cm,first,ma,csplit3,csplit0,csplit11,csplit4]
          ·rcases lt_or_ge ((T/4)) (1) with csplit2|csplit2
           ·linarith only[ii,en,hv,we,au,tu,fixed67,lf,xf,bad,cm,first,ma,csplit3,csplit0,csplit2]
           ·rcases lt_or_ge ((T/4)) (2) with csplit11|csplit11
            ·rcases lt_or_ge (w) (283) with csplit9|csplit9
             ·linarith only[ii,nv,en,cz,we,au,tu,fixed67,lf,xf,bad,gh,ma,csplit0,csplit11,csplit9]
             ·linarith only[ii,hv,pn,uv,tu,lf,xf,bad,cm,isrc,first,ma,csplit3,csplit2,csplit9]
            ·linarith only[ii,en,cz,hv,we,pn,au,tu,lf,xf,bad,gh,ma,csplit3,csplit0,csplit11]
      ·rcases fixed with fixed|fixed
       ·rcases lt_or_ge (v) (1) with csplit33|csplit33
        ·linarith only[ut,ii,en,cz,hv,we,fixed,lit0,lf,xf,bad,gh,ma,csplit33]
        ·rcases lt_or_ge (k) (144) with csplit39|csplit39
         ·rcases lt_or_ge (((r-e)/2)) (116) with csplit6|csplit6
          ·linarith only[eu,stepR,hv,we,gh,ma,csplit6]
          ·linarith only[ii,stepR,hv,we,isrc,first,ma,csplit33,csplit39,csplit6]
         ·linarith only[ut,ii,hiv,cz,we,au,uv,lit0,lf,xf,bad,cm,isrc,ma,csplit39]
       ·rcases fixed67 with fixed67|fixed67
        ·linarith only[nb,so,ii,cz,hv,we,au,fixed,fixed67,lf,xf,bad,gh,isrc,ma]
        ·rcases tv with tv|tv
         ·linarith only[un,nb,so,ii,cz,hv,we,au,tv,fixed,lf,xf,bad,gh,isrc,ma]
         ·linarith only[ii,en,cz,hv,we,au,tv,fixed67,lit0,lf,xf,bad,gh,ma]
    ·linarith only[ut,nb,so,an,en,cz,we,pn,au,lit0,lf,xf,bad,gh,isrc,first,ma]
   ·linarith only[ut,nb,so,an,en,cz,we,pn,au,lit0,bad,gh,isrc,ma]
   ·rcases lt_or_ge (w) (333) with csplit13|csplit13
    ·linarith only[un,ut,ii,hiv,cz,we,au,lit0,lf,bad,gh,isrc,ma,csplit13]
    ·rcases lt_or_ge ((g/256)) (2) with csplit14|csplit14
     ·rcases lt_or_ge (i) (1) with csplit1|csplit1
      ·rcases lt_or_ge (k) (167) with csplit15|csplit15
       ·linarith only[nb,so,nv,csplit13,csplit1,csplit15]
       ·rcases fixed with fixed|fixed
        ·rcases lt_or_ge (e) (1) with csplit5|csplit5
         ·linarith only[ut,ii,pn,fixed,lf,bad,gdiv,cm,isrc,ma,csplit13,csplit14,csplit5,csplit15]
         ·linarith only[ut,nb,so,we,pn,au,fixed,lf,bad,cm,isrc,ma,csplit13,csplit1,csplit5]
        ·rcases hv with hv|hv
         ·rcases lt_or_ge (u) (1) with csplit0|csplit0
          ·rcases lt_or_ge ((T/4)) (1) with csplit2|csplit2
           ·linarith only[ii,hv,we,pn,au,tu,fixed,lf,bad,cm,isrc,ma,csplit0,csplit2,csplit15]
           ·linarith only[ii,en,hv,pn,tu,lf,bad,gdiv,cm,ma,csplit13,csplit14,csplit0,csplit2,csplit15]
          ·linarith only[ut,nb,so,ii,en,cz,we,pn,au,lf,bad,gh,isrc,ma,csplit0]
         ·linarith only[nb,so,ii,hv,we,pn,au,fixed,lf,bad,cm,isrc,ma,csplit13]
      ·linarith only[ut,nb,so,nv,an,cz,we,pn,au,lf,bad,gh,isrc,ma,csplit1]
     ·linarith only[ut,nb,so,an,en,we,pn,au,lit0,lf,bad,gdiv,cm,isrc,ma,csplit14]
   ·rcases lt_or_ge ((g/256)) (2) with csplit14|csplit14
    ·rcases fixed with fixed|fixed
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (e) (1) with csplit5|csplit5
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·rcases lt_or_ge (w) (342) with csplit21|csplit21
         ·rcases lt_or_ge (p) (855) with csplit40|csplit40
          ·linarith only[un,an,we,au,lit0,gh,isrc,ma,csplit5,csplit21,csplit40]
          ·rcases lt_or_ge (k) (215) with csplit23|csplit23
           ·rcases lt_or_ge (((r-e)/2)) (86) with csplit18|csplit18
            ·linarith only[an,stepR,we,gh,csplit5,csplit21,csplit18]
            ·linarith only[en,stepR,ma,csplit21,csplit23,csplit18]
           ·linarith only[ut,ii,en,cz,hv,we,au,fixed,lit0,xf,bad,cm,ma,csplit23]
         ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit5,csplit14,csplit21]
        ·linarith only[ii,hv,lit2,csplit5]
        ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit14]
       ·rcases lt_or_ge (i) (1) with csplit1|csplit1
        ·rcases lt_or_ge (k) (214) with csplit20|csplit20
         ·linarith only[nv,w2,w5,gdiv,ma,csplit5,csplit14,csplit1,csplit20]
         ·linarith only[ut,ii,cz,hv,we,au,fixed,lit0,xf,bad,cm,ma,csplit5,csplit20]
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·rcases lit10 with lit10|lit10|lit10|lit10
          ·linarith only[fixed,lit10]
          ·rcases lt_or_ge (p) (799) with csplit36|csplit36
           ·linarith only[hiv,eu,hv,we,lit0,lit10,lit2,gdiv,ma,csplit14,csplit36]
           ·rcases lt_or_ge (w) (342) with csplit21|csplit21
            ·linarith only[un,ut,cz,hv,we,au,lit0,xf,bad,gh,isrc,ma,csplit1,csplit21]
            ·linarith only[ut,hv,we,fixed,lit2,xf,bad,gdiv,cm,ma,csplit5,csplit14,csplit1,csplit36,csplit21]
          ·rcases lt_or_ge (w) (342) with csplit21|csplit21
           ·linarith only[un,ut,cz,hv,we,au,lit0,xf,bad,gh,isrc,ma,csplit1,csplit21]
           ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit14,csplit1,csplit21]
          ·rcases lt_or_ge (w) (342) with csplit21|csplit21
           ·linarith only[un,ut,cz,hv,we,au,lit10,xf,bad,gh,ma,csplit5,csplit1,csplit21]
           ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit14,csplit1,csplit21]
         ·linarith only[eu,hv,lit2,csplit1]
         ·linarith only[ut,nv,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit5,csplit14]
      ·rcases lt_or_ge (v) (1) with csplit33|csplit33
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·rcases lt_or_ge (e) (1) with csplit5|csplit5
         ·rcases lt_or_ge (w) (342) with csplit21|csplit21
          ·linarith only[ut,ii,cz,hv,we,fixed,lit0,xf,bad,gh,isrc,ma,csplit33,csplit21]
          ·linarith only[hv,we,lit2,gdiv,csplit14,csplit5,csplit21]
         ·rcases lt_or_ge (i) (1) with csplit1|csplit1
          ·rcases lt_or_ge (k) (214) with csplit20|csplit20
           ·linarith only[hv,we,w5,gdiv,ma,csplit14,csplit5,csplit1,csplit20]
           ·linarith only[ut,ii,cz,hv,we,fixed,lit0,xf,bad,cm,ma,csplit33,csplit5,csplit20]
          ·rcases lt_or_ge (p) (799) with csplit36|csplit36
           ·linarith only[hiv,eu,hv,we,lit0,lit2,gdiv,ma,csplit33,csplit14,csplit36]
           ·linarith only[ut,hv,we,fixed,lit2,xf,bad,gdiv,cm,ma,csplit33,csplit14,csplit5,csplit1,csplit36]
        ·rcases lt_or_ge (e) (1) with csplit5|csplit5
         ·linarith only[ii,lit2,csplit33,csplit5]
         ·rcases lt_or_ge (i) (1) with csplit1|csplit1
          ·rcases lt_or_ge (k) (214) with csplit20|csplit20
           ·linarith only[hv,we,w5,gdiv,ma,csplit5,csplit14,csplit1,csplit20]
           ·linarith only[ut,ii,cz,hv,we,fixed,lit0,xf,bad,cm,ma,csplit33,csplit5,csplit20]
          ·linarith only[eu,lit2,csplit33,csplit1]
        ·linarith only[ut,nv,en,hv,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit14]
       ·linarith only[ut,ii,hv,we,w2,fixed,lit0,xf,bad,gdiv,cm,isrc,ma,csplit33,csplit14]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·linarith only[en,hv,we,w2,w5,fixed,lit0,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit14]
       ·linarith only[en,hv,we,w5,au,fixed,lit0,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit14]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[ut,nv,en,hv,w2,w5,fixed,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit14]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·linarith only[nv,en,hv,w2,w5,fixed67,lit0,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit14]
        ·linarith only[nv,hv,au,csplit0]
    ·linarith only[ut,nb,so,ii,an,en,we,pn,au,xf,bad,gdiv,cm,isrc,ma,csplit14]
   ·rcases lt_or_ge ((g/256)) (2) with csplit14|csplit14
    ·rcases fixed with fixed|fixed
     ·rcases hv with hv|hv
      ·linarith only[ut,en,hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit14]
      ·rcases lt_or_ge (v) (1) with csplit33|csplit33
       ·rcases lt_or_ge (e) (1) with csplit5|csplit5
        ·rcases lit2 with lit2|lit2|lit2|lit2
         ·linarith only[fixed,lit2]
         ·linarith only[ut,ii,en,we,w2,fixed,lit0,lit2,lf,xf,bad,gdiv,cm,isrc,ma,csplit14]
         ·linarith only[ii,lit2,csplit33,csplit5]
         ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,lf,xf,bad,gdiv,cm,isrc,ma,csplit14]
        ·linarith only[ut,nv,hv,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit5,csplit14]
       ·linarith only[ut,ii,hv,we,w2,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit33,csplit14]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (u) (1) with csplit0|csplit0
       ·linarith only[en,hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit14]
       ·linarith only[en,hv,we,w5,au,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit14]
      ·rcases fixed67 with fixed67|fixed67
       ·linarith only[ut,nv,en,hv,w2,w5,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,ma,csplit14]
       ·rcases lt_or_ge (u) (1) with csplit0|csplit0
        ·linarith only[nv,en,hv,w2,w5,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit0,csplit14]
        ·linarith only[nv,hv,au,csplit0]
    ·rcases hv with hv|hv
     ·linarith only[ut,nb,so,an,en,hv,we,pn,au,lf,xf,bad,gdiv,cm,isrc,ma,csplit14]
     ·linarith only[un,ut,nb,so,ii,hv,we,pn,au,lf,xf,bad,gdiv,cm,isrc,ma,csplit14]
   ·rcases first with first|first
    ·linarith only[ut,en,we,w2,w5,au,uv,lit0,lf,xf,bad,cm,isrc,first,ma]
    ·rcases lt_or_ge ((g/256)) (2) with csplit14|csplit14
     ·rcases fixed with fixed|fixed
      ·rcases hv with hv|hv
       ·linarith only[ut,en,hv,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,first,ma,csplit14]
       ·linarith only[ut,nv,en,hv,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,isrc,first,ma,csplit14]
      ·rcases fixed67 with fixed67|fixed67
       ·rcases lt_or_ge (i) (1) with csplit1|csplit1
        ·linarith only[ut,en,w2,w5,au,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,first,ma,csplit1,csplit14]
        ·linarith only[ut,nv,w2,w5,au,fixed,fixed67,lf,xf,bad,gdiv,cm,isrc,first,ma,csplit1,csplit14]
       ·linarith only[en,we,w2,w5,au,uv,fixed67,lit0,lf,xf,bad,gdiv,cm,isrc,first,ma,csplit14]
     ·rcases hv with hv|hv
      ·linarith only[ut,nb,so,ii,an,en,hv,we,w2,pn,au,lf,xf,bad,gdiv,cm,first,csplit14]
      ·linarith only[ut,ii,hv,we,w2,pn,au,lit0,lf,xf,bad,gdiv,cm,isrc,first,csplit14]

theorem fresh256v0 : EligibleF72 256 ⟨1000001000,1000001000,-2906295233,351577436,1101570590,-1453147746,-113998473,0,229629115,3000000120,35280863,52515768,-756395927,0,57842507,37124666,13788406⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 exact ⟨fresh256v0_zero,fresh256v0_far,fresh256v0_near,fresh256v0_main⟩

private theorem fresh256v5_zero:
 ∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 256 H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Mode53.f.zero H (k-r+w) z L xT yT →
  (4*(k-r+w)= -H → -H≤xT ∨ 0≤yT) →
  0≤Line53.price (⟨1000001000,1000001000,-1162338751,222213483,712162120,-934375323,-71374922,0,147522553,868751006,22294680,32812399,-487557900,0,38832682,22527851,8821463⟩ : Line53) k r e w a 0 c b v i p T u z L xT yT 0:=by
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
  have pole72:4*(k-r+w)≤ -512∨0≤4*(k-r+w)∨ -256≤xT∨0≤yT:=by clear * - div pole;omega
  have za:1≤T∨k≤a-2*w∨0≤2*a-2*w-r:=by clear * - pl za0;omega
  have zeroC:k-r+w=0∧0≤L∧0≤xT∧0≤yT∨256≤4*(k-r+w)∧ -9*4*(k-r+w)≤yT∨4*(k-r+w)≤ -256∧11*4*(k-r+w)≤yT:=by clear * - cost;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-1162338751)*v+(222213483)*k+(712162120)*(r-u)+(-934375323)*e+(-71374922)*(w-u)+(147522553)*c+(22294680)*p+(32812399)*T+(38832682)*L+(22527851)*xT+(8821463)*yT):=by clear * - contra;omega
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
       ·linarith only[un,ut,ii,hiv,lim,cz,lf,xf,bad,ez,ezr,zeroC,zero67plus,zero67]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,ii,lim,cz,gap,lf,xf,bad,ez,ezr,payz,zeroC,zero67]
       ·linarith only[ut,nv,rn,en,cz,ur,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·linarith only[ut,ii,nv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,hiv,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,za,zero67]
        ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,ezr,erz,zeroC,za,zero67]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
      ·linarith only[ut,nv,hiv,en,lim,cz,fixed,lf,xf,bad,ezr,erz,zeroC,zero67plus]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus]
      ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
       ·linarith only[fixed,zero67]
       ·linarith only[un,ut,ii,lim,cz,gap,lf,xf,bad,ez,ezr,payz,zeroC,zero67]
       ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·linarith only[ut,nv,rn,en,cz,tight,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
       ·rcases za with za|za|za
        ·linarith only[fixed,za]
        ·linarith only[un,ut,hiv,en,lim,cz,lf,xf,bad,ezr,erz,zeroC,za,zero67]
        ·linarith only[ut,hiv,en,cz,hz,fixed,lf,xf,bad,ezr,erz,zeroC,za,zero67]
       ·linarith only[ut,nv,rn,en,cz,lf,xf,bad,ez,ezr,erz,zeroC,zero67plus,zero67]
       ·linarith only[ut,nv,hiv,rn,en,cz,lf,xf,bad,ezr,erz,zeroC,zero67plus,zero67]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,ez,ezr,erz,zeroC,zero67plus]
      ·linarith only[ut,nv,rn,en,lim,cz,lf,xf,bad,ez,ezr,erz,zeroC,zero67plus]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nv,hiv,rn,en,cz,tight,fixed,fixed67,lf,xf,bad,ezr,erz,zeroC]
     ·rcases lt_or_ge ((T/4)) (129) with csplit0|csplit0
      ·linarith only[ii,nv,rn,en,cz,tight,ur,tu,fixed67,lf,xf,bad,erz,zeroC,csplit0]
      ·rcases lt_or_ge (i) (1) with csplit1|csplit1
       ·linarith only[nv,rn,an,cz,gap,tu,floor,lf,xf,bad,ezr,erz,zeroC,csplit0,csplit1]
       ·rcases lt_or_ge (u) (1) with csplit2|csplit2
        ·rcases lt_or_ge ((T/4)) (131) with csplit3|csplit3
         ·linarith only[nv,rn,cz,hz,tight,tu,fixed67,lf,xf,bad,ezr,erz,zeroC,csplit1,csplit3]
         ·linarith only[nv,rn,en,cz,tight,tu,floor,lf,xf,bad,ez,ezr,erz,zeroC,csplit3]
        ·linarith only[nv,cz,hz,tight,tu,floor,fixed67,lf,xf,bad,ezr,erz,zeroC,csplit0,csplit2]
   ·rcases hv with hv|hv
    ·rcases fixed with fixed|fixed
     ·rcases large with large|large
      ·linarith only[ut,nv,en,cz,tight,gap,floor,fixed,lf,xf,bad,large,ez,zeroC]
      ·rcases payz with payz|payz|payz
       ·linarith only[ut,nv,en,cz,tight,gap,pn,fixed,lf,xf,bad,ez,payz,zeroC]
       ·linarith only[ii,nv,rn,cz,tight,gap,fixed,lf,xf,bad,ezr,erz,payz,zeroC]
       ·rcases zero67 with zero67|zero67|zero67|zero67|zero67|zero67|zero67
        ·linarith only[fixed,zero67]
        ·linarith only[un,ii,nv,lim,cz,lf,xf,bad,large,ez,ezr,payz,zeroC,zero67]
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
         ·linarith only[un,ut,ii,cz,hv,gap,vc,lf,xf,bad,ezr,zeroC,zero67]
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
   ·rcases fixed with fixed|fixed
    ·linarith only[ut,nb,so,ii,cz,pn,uk,fixed,lf,bad,pole72,ez,kwz,zeroC]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[nb,so,ii,cz,pn,au,uk,fixed,fixed67,lf,bad,pole72,ez,kwz,zeroC]
     ·linarith only[nb,so,ii,cz,pn,au,uk,fixed,fixed67,lf,bad,pole72,ez,kwz,zeroC]
   ·linarith only[ut,ii,cz,pn,au,uk,uv,floor,lf,xf,bad,pole72,ez,kwz,zeroC]

private theorem fresh256v5_far:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 256 H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  Mode53.f.far H (k-r+w) G a k r w i xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-1162338751,222213483,712162120,-934375323,-71374922,0,147522553,868751006,22294680,32812399,-487557900,0,38832682,22527851,8821463⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have fy:4*(k-r+w)≤ -256∧11*4*(k-r+w)-3840≤yT∨0≤4*(k-r+w)∧ -3840≤yT:=by clear * - fyp;omega
  have fz:0≤k-r+w∨a+2*g≤k+2*w∨2*g+r-i≤2*k+2*w:=by clear * - fzp;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-1162338751)*v+(222213483)*k+(712162120)*(r-u)+(-934375323)*e+(-71374922)*(w-u)+(147522553)*c+(868751006)*e+(22294680)*p+(32812399)*T+(-487557900)*g+(38832682)*L+(22527851)*xT+(8821463)*yT):=by clear * - contra;omega
  rcases fy with fy|fy
  ·rcases fz with fz|fz|fz
   ·linarith only[fy,fz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,lf,xf,bad,gh,fy,fz]
   ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,xf,bad,gh,fy,fz]
  ·rcases ff with ff|ff
   ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,lf,xf,bad,gh,ff,fy]
   ·linarith only[ut,nb,so,hiv,an,eu,cz,we,pn,au,floor,lf,xf,bad,gh,ff,fy]

private theorem fresh256v5_near:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 256 H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near Mode53.f.spec G H a r w i L xT yT → 0≤Line53.price (⟨1000001000,1000001000,-1162338751,222213483,712162120,-934375323,-71374922,0,147522553,868751006,22294680,32812399,-487557900,0,38832682,22527851,8821463⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have gdiv:g=256*(g/256):=by clear * - hg;omega
  have cdiv:c=512*(c/512)∧c≤g:=by clear * - hg cg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have nv2:v≤0∨2≤r:=by clear * - nr nv hiv ii;omega
  have mg:M≤4*g-256∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=256∨ -1536+5*M≤yT:=by clear * - my0;omega
  have mz:512≤g∨M≤256∧ -2560≤yT∨M≤512∧512≤L∧0≤xT∧ -512≤yT∨M≤768∧512≤L∧256≤xT∧1536≤yT∨1024≤L∧768≤xT∧7680≤yT:=by
   rcases step with q|q
   ·exact .inr (mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-1162338751)*v+(222213483)*k+(712162120)*(r-u)+(-934375323)*e+(-71374922)*(w-u)+(147522553)*c+(868751006)*e+(22294680)*p+(32812399)*T+(-487557900)*g+(38832682)*L+(22527851)*xT+(8821463)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[ut,nb,so,ii,an,eu,cz,pn,au,ue,floor,bad,nw,nm,ml,mx,my,mz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,bad,gh,nw,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,bad,gh,nw,nm,mx,mz]
   ·linarith only[ut,nb,so,ii,nv,an,eu,cz,pn,au,bad,gh,nw,nm,ml,mx,mz]
   ·linarith only[nb,so,hiv,rn,an,eu,cz,pn,au,floor,bad,rb,gh,nw,nm,ml,mx,mz]
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·rcases mg with mg|mg
     ·linarith only[ut,nb,so,hiv,eu,pn,au,uv,floor,bad,cm,nk,nm,ml,mx,mg,my,mz]
     ·rcases lt_or_ge ((c/512)) (1) with csplit0|csplit0
      ·linarith only[cm,cdiv,mz,csplit0]
      ·rcases hv with hv|hv
       ·linarith only[ut,nb,so,ii,rn,hv,pn,ur,ue,bad,cm,cdiv,nk,nm,mx,mg,my,csplit0]
       ·rcases nv2 with nv2|nv2
        ·linarith only[ut,ii,hv,pn,au,ue,bad,cm,cdiv,nk,nv2,mx,mg,my,csplit0]
        ·linarith only[un,ut,nb,so,ii,eu,pn,uv,bad,cm,cdiv,nk,nv2,mx,mg,my,csplit0]
   ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nk,nm,ml,mx,mz]
   ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nk,nm,mx,mz]
   ·linarith only[ut,nb,so,hiv,eu,cz,pn,au,uv,floor,bad,gh,nk,nm,ml,mx,mz]
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[ut,nb,so,hiv,eu,pn,au,uv,floor,bad,cm,nk,nm,mg,my,mz]
     ·linarith only[ut,nb,so,hiv,eu,pn,au,uv,floor,bad,cm,nk,nm,ml,mx,mg,my,mz]
    ·rcases lt_or_ge ((g/256)) (2) with csplit1|csplit1
     ·rcases hv with hv|hv
      ·linarith only[ut,nb,so,ii,rn,hv,pn,ur,ue,bad,gdiv,cm,nk,mg,mz,csplit1]
      ·rcases nv2 with nv2|nv2
       ·linarith only[ut,ii,hv,pn,au,ue,bad,gdiv,cm,nk,nv2,mg,mz,csplit1]
       ·linarith only[un,ut,nb,so,ii,eu,pn,uv,bad,gdiv,cm,nk,nv2,mg,mz,csplit1]
     ·rcases my with my|my
      ·linarith only[gdiv,my,csplit1]
      ·rcases lt_or_ge ((c/512)) (1) with csplit0|csplit0
       ·linarith only[gdiv,cm,cdiv,csplit1,csplit0]
       ·rcases nv2 with nv2|nv2
        ·linarith only[ut,nb,so,ii,rn,pn,ur,ue,bad,cm,cdiv,nk,nv2,mx,mg,my,csplit0]
        ·linarith only[ut,nb,so,ii,hiv,eu,pn,uv,bad,cm,cdiv,nk,nv2,mx,mg,my,csplit0]

private theorem fresh256v5_main:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 256 H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → Mode53.f.main H (k-r+w) G L xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-1162338751,222213483,712162120,-934375323,-71374922,0,147522553,868751006,22294680,32812399,-487557900,0,38832682,22527851,8821463⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  change g=256 → 7*256≤4*(k-r+w) → (4*(k-r+w)=7*256 ∧ -9*256≤yT)∨8*256≤4*(k-r+w) at se
  simp only[Mode53.spec,pSpec45] at rest
  unfold Main at one
  simp only[Mode53.spec,pSpec45] at one
  have step:=h.step gh
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have gdiv:g=256*(g/256):=by clear * - hg;omega
  have floor:8*k-4*w-34-31*i+a+e≤p:=by clear * - fl;omega
  have tu:T=4*(T/4)+2*u:=by clear * - pl;omega
  have tv:T≤0∨v=0:=by clear * - pl;omega
  have fixed:T≤0∨5*(8*k-4*w+a+e)-18*T+10*u≤p:=by clear * - f0;omega
  have fixed67:T≤0∨5*(8*k-4*w+a+e)-4*T+10*u+48*i-28≤p:=by clear * - f1;omega
  have lit0:1≤T∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+0-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit10:1≤T∨a≤1∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(2*r-w+1+e-a)≤2*p∨5*(8*k-4*w+a+e)+15*e-42*i-31-15*a+10-20*(3*e+v-2*i)≤2*p:=by clear * - lit pl;omega
  have lit2:1≤T∨0≤2*r-w+e-a∨2≤3*e+v-2*i∨5*(8*k-4*w+a+e)+35*e-25-21*i≤p:=by clear * - lit pl;omega
  have first:g=256∨ -1536≤yT:=by clear * - rest step;omega
  have ma:512≤g∨4*(k-r+w)=0∧0≤L∧ -256≤xT∧ -2560≤yT∨4*(k-r+w)=256∧0≤xT∧ -768≤yT∨4*(k-r+w)=512∧0≤L∧0≤yT∨4*(k-r+w)=768∧ -3328≤yT∨4*(k-r+w)=1024∧0≤L∧ -256≤xT∧ -512≤yT∨4*(k-r+w)=1280∧0≤xT∧ -768≤yT∨4*(k-r+w)=1536∧0≤L∧ -3072≤yT∨4*(k-r+w)=1792∧ -2304≤yT∨2048≤4*(k-r+w)∧ -3840≤yT:=by
   rcases step with q|q
   ·right
    have vals: 4*(k-r+w)=0∧0≤L∧ -256≤xT∧ -2560≤yT ∨ 4*(k-r+w)=256∧0≤xT∧ -768≤yT ∨ 4*(k-r+w)=512∧0≤L∧0≤yT ∨ 4*(k-r+w)=768∧ -3328≤yT ∨ 4*(k-r+w)=1024∧0≤L∧ -256≤xT∧ -512≤yT ∨ 4*(k-r+w)=1280∧0≤xT∧ -768≤yT ∨ 4*(k-r+w)=1536∧0≤L∧ -3072≤yT ∨ 7*256≤4*(k-r+w)∧ -15*256≤yT := by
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
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-1162338751)*v+(222213483)*k+(712162120)*(r-u)+(-934375323)*e+(-71374922)*(w-u)+(147522553)*c+(868751006)*e+(22294680)*p+(32812399)*T+(-487557900)*g+(38832682)*L+(22527851)*xT+(8821463)*yT):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases first with first|first
   ·linarith only[first,ma]
   ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,cm,first,ma]
  ·linarith only[ut,nb,so,ii,nv,an,eu,cz,we,pn,au,bad,gh,ma]
  ·linarith only[ut,nb,so,ii,nv,an,eu,cz,we,pn,au,lf,bad,gh,ma]
  ·linarith only[ut,nb,so,ii,nv,an,eu,cz,we,pn,au,xf,bad,gh,ma]
  ·rcases lt_or_ge (k) (143) with csplit0|csplit0
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (k) (142) with csplit1|csplit1
     ·rcases lt_or_ge (w) (282) with csplit2|csplit2
      ·linarith only[an,we,gh,ma,csplit1,csplit2]
      ·rcases first with first|first
       ·rcases lt_or_ge (i) (1) with csplit3|csplit3
        ·rcases fixed with fixed|fixed
         ·linarith only[ut,nb,so,nv,eu,pn,fixed,lf,xf,bad,cm,first,ma,csplit2,csplit3]
         ·rcases lt_or_ge (u) (1) with csplit4|csplit4
          ·linarith only[nb,so,nv,eu,we,pn,fixed,lf,xf,bad,cm,first,ma,csplit2,csplit3,csplit4]
          ·linarith only[ut,nb,so,nv,eu,cz,we,pn,au,lf,xf,bad,gh,ma,csplit1,csplit4]
        ·rcases lt_or_ge (k) (140) with csplit5|csplit5
         ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit5]
         ·linarith only[ut,an,eu,cz,hv,we,pn,au,lf,xf,bad,gh,ma,csplit3,csplit5]
       ·linarith only[ut,nb,so,ii,nv,an,eu,cz,we,pn,au,lf,xf,bad,gh,first,ma]
     ·linarith only[un,ut,ii,eu,cz,hv,we,pn,au,lf,xf,bad,gh,ma,csplit1]
    ·linarith only[hv,we,gh,ma,csplit0]
   ·linarith only[un,ut,ii,hiv,eu,cz,we,pn,au,lf,xf,bad,gh,ma,csplit0]
  ·linarith only[ut,nb,so,ii,nv,an,eu,cz,we,pn,au,bad,gh,ma]
  ·rcases lt_or_ge ((g/256)) (2) with csplit8|csplit8
   ·rcases lt_or_ge (k) (167) with csplit6|csplit6
    ·rcases lt_or_ge (i) (1) with csplit3|csplit3
     ·linarith only[nb,so,nv,an,we,gh,ma,csplit6,csplit3]
     ·rcases lt_or_ge (w) (334) with csplit7|csplit7
      ·linarith only[un,ut,hiv,eu,cz,we,pn,au,lf,bad,gh,ma,csplit3,csplit7]
      ·rcases lt_or_ge (u) (1) with csplit4|csplit4
       ·linarith only[ut,nb,so,nv,hiv,eu,pn,lf,bad,gdiv,cm,ma,csplit7,csplit8,csplit4]
       ·linarith only[ut,nb,so,nv,eu,cz,we,pn,au,lf,bad,gh,ma,csplit3,csplit4]
    ·rcases lt_or_ge (w) (333) with csplit9|csplit9
     ·linarith only[un,ut,ii,hiv,eu,cz,we,pn,au,lf,bad,gh,ma,csplit9]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (u) (1) with csplit4|csplit4
       ·rcases lt_or_ge (((r-e)/2)) (90) with csplit10|csplit10
        ·linarith only[eu,stepR,ma,csplit6,csplit9,csplit10]
        ·linarith only[ut,ii,stepR,hv,pn,lf,bad,gdiv,cm,ma,csplit6,csplit4,csplit9,csplit8,csplit10]
       ·linarith only[ut,nb,so,ii,eu,cz,we,pn,au,lf,bad,gh,ma,csplit6,csplit4]
      ·linarith only[hv,we,gdiv,ma,csplit9,csplit8]
   ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,bad,gdiv,cm,ma,csplit8]
  ·rcases lt_or_ge ((g/256)) (2) with csplit8|csplit8
   ·rcases fixed with fixed|fixed
    ·rcases lit0 with lit0|lit0|lit0
     ·linarith only[fixed,lit0]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (k) (214) with csplit13|csplit13
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·rcases lt_or_ge (i) (1) with csplit3|csplit3
         ·rcases lt_or_ge (e) (1) with csplit11|csplit11
          ·rcases lt_or_ge (w) (342) with csplit12|csplit12
           ·linarith only[un,ut,ii,cz,hv,we,au,lit0,xf,bad,gh,ma,csplit11,csplit12]
           ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit8,csplit11,csplit12]
          ·linarith only[nv,w2,w5,gdiv,ma,csplit8,csplit3,csplit11,csplit13]
         ·rcases lt_or_ge (w) (342) with csplit12|csplit12
          ·linarith only[un,ut,eu,cz,hv,we,au,lit0,xf,bad,gh,ma,csplit3,csplit12]
          ·rcases lit10 with lit10|lit10|lit10|lit10
           ·linarith only[fixed,lit10]
           ·rcases lt_or_ge (p) (799) with csplit14|csplit14
            ·linarith only[nv,hiv,eu,we,lit0,lit10,lit2,gdiv,ma,csplit8,csplit14]
            ·linarith only[ut,eu,hv,we,fixed,lit2,xf,bad,gdiv,cm,ma,csplit8,csplit3,csplit14,csplit12]
           ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit8,csplit3,csplit12]
           ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit8,csplit3,csplit12]
        ·rcases lt_or_ge (e) (1) with csplit11|csplit11
         ·linarith only[ii,hv,lit2,csplit11]
         ·rcases lt_or_ge (i) (1) with csplit3|csplit3
          ·linarith only[nv,w2,w5,gdiv,ma,csplit8,csplit11,csplit13,csplit3]
          ·linarith only[eu,hv,lit2,csplit3]
        ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit8]
       ·linarith only[ut,ii,an,eu,hv,we,au,lit0,xf,bad,gdiv,cm,ma,csplit8,csplit13]
      ·rcases lt_or_ge (v) (1) with csplit15|csplit15
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·rcases lt_or_ge (p) (799) with csplit14|csplit14
         ·linarith only[nv,hiv,eu,hv,we,lit0,lit2,gdiv,ma,csplit8,csplit14]
         ·rcases lt_or_ge (i) (1) with csplit3|csplit3
          ·rcases lt_or_ge (e) (1) with csplit11|csplit11
           ·linarith only[ut,ii,hv,we,fixed,lit0,lit2,xf,bad,gdiv,cm,ma,csplit8,csplit15,csplit11]
           ·rcases lt_or_ge (k) (214) with csplit13|csplit13
            ·linarith only[hv,we,w5,gdiv,ma,csplit8,csplit3,csplit11,csplit13]
            ·linarith only[ut,ii,eu,hv,we,fixed,lit0,xf,bad,cm,ma,csplit14,csplit15,csplit13]
          ·linarith only[ut,eu,hv,we,fixed,lit2,xf,bad,gdiv,cm,ma,csplit8,csplit14,csplit15,csplit3]
        ·rcases lt_or_ge (i) (1) with csplit3|csplit3
         ·rcases lt_or_ge (e) (1) with csplit11|csplit11
          ·linarith only[ii,lit2,isrc,csplit11]
          ·rcases lt_or_ge (k) (214) with csplit13|csplit13
           ·linarith only[hv,we,w5,gdiv,ma,csplit8,csplit3,csplit11,csplit13]
           ·linarith only[ut,ii,eu,hv,we,fixed,lit0,xf,bad,gdiv,cm,ma,csplit8,csplit15,csplit13]
         ·linarith only[hiv,eu,lit2,csplit3]
        ·linarith only[ut,nv,en,hv,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit8]
       ·linarith only[ut,hiv,eu,hv,we,w2,au,lit0,xf,bad,gdiv,cm,ma,csplit8,csplit15]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (k) (214) with csplit13|csplit13
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·rcases lt_or_ge (i) (1) with csplit3|csplit3
         ·linarith only[nv,we,w2,w5,lit2,gdiv,ma,csplit8,csplit3,csplit13]
         ·rcases lit10 with lit10|lit10|lit10|lit10
          ·linarith only[fixed,lit10]
          ·rcases lt_or_ge (p) (799) with csplit14|csplit14
           ·linarith only[hiv,eu,hv,we,lit0,lit10,lit2,gdiv,ma,csplit8,csplit14]
           ·rcases lt_or_ge (w) (342) with csplit12|csplit12
            ·linarith only[un,ut,eu,cz,hv,we,au,lit0,xf,bad,gh,ma,csplit3,csplit12]
            ·linarith only[ut,eu,hv,we,fixed,lit2,xf,bad,gdiv,cm,ma,csplit8,csplit3,csplit14,csplit12]
          ·rcases lt_or_ge (w) (342) with csplit12|csplit12
           ·linarith only[un,ut,eu,cz,hv,we,au,lit10,xf,bad,gh,ma,csplit3,csplit12]
           ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit8,csplit3,csplit12]
          ·rcases lt_or_ge (w) (342) with csplit12|csplit12
           ·linarith only[un,ut,ii,eu,cz,hv,we,au,lit10,xf,bad,gh,ma,csplit12]
           ·linarith only[ut,eu,hv,we,fixed,lit10,lit2,xf,bad,gdiv,cm,ma,csplit8,csplit12,csplit3]
        ·rcases lt_or_ge (i) (1) with csplit3|csplit3
         ·linarith only[nv,w2,w5,lit2,gdiv,ma,csplit8,csplit3,csplit13]
         ·linarith only[eu,hv,lit2,csplit3]
        ·linarith only[ut,nv,en,we,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit8]
       ·linarith only[ut,ii,eu,cz,hv,we,au,fixed,lit0,xf,bad,cm,ma,csplit13]
      ·rcases lt_or_ge (v) (1) with csplit15|csplit15
       ·rcases lit2 with lit2|lit2|lit2|lit2
        ·linarith only[fixed,lit2]
        ·rcases lt_or_ge (i) (1) with csplit3|csplit3
         ·rcases lt_or_ge (k) (214) with csplit13|csplit13
          ·linarith only[hv,we,w5,lit2,gdiv,ma,csplit8,csplit3,csplit13]
          ·linarith only[ut,ii,eu,cz,hv,we,fixed,lit0,xf,bad,cm,ma,csplit15,csplit13]
         ·rcases lt_or_ge (p) (799) with csplit14|csplit14
          ·linarith only[hiv,eu,hv,we,lit0,lit2,gdiv,ma,csplit8,csplit3,csplit14]
          ·linarith only[ut,hiv,eu,hv,we,fixed,lit2,xf,bad,gdiv,cm,ma,csplit8,csplit3,csplit14]
        ·rcases lt_or_ge (i) (1) with csplit3|csplit3
         ·rcases lt_or_ge (k) (214) with csplit13|csplit13
          ·linarith only[hv,we,w5,lit2,gdiv,ma,csplit8,csplit3,csplit15,csplit13]
          ·linarith only[ut,ii,eu,cz,hv,we,fixed,lit0,xf,bad,cm,ma,csplit15,csplit13]
         ·linarith only[hiv,eu,lit2,csplit3]
        ·linarith only[ut,nv,en,hv,w2,w5,fixed,lit2,xf,bad,gdiv,cm,isrc,ma,csplit8]
       ·linarith only[ut,ii,eu,hv,we,w2,au,lit0,xf,bad,gdiv,cm,ma,csplit8,csplit15]
    ·rcases fixed67 with fixed67|fixed67
     ·linarith only[ut,nv,hiv,we,w2,w5,fixed,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit8]
     ·rcases lt_or_ge (k) (213) with csplit22|csplit22
      ·linarith only[nv,hiv,w2,w5,gdiv,isrc,ma,csplit8,csplit22]
      ·rcases lt_or_ge (e) (1) with csplit11|csplit11
       ·rcases lt_or_ge (w) (342) with csplit12|csplit12
        ·linarith only[un,ii,an,cz,we,au,floor,fixed67,xf,bad,gh,ma,csplit11,csplit12]
        ·rcases lt_or_ge (k) (214) with csplit13|csplit13
         ·rcases lt_or_ge (((r-e)/2)) (86) with csplit19|csplit19
          ·linarith only[nv,stepR,w2,isrc,csplit11,csplit12,csplit19]
          ·linarith only[nv,stepR,w5,gdiv,isrc,ma,csplit8,csplit11,csplit13,csplit19]
         ·linarith only[un,ii,we,au,floor,fixed67,xf,bad,cm,isrc,ma,csplit11,csplit12,csplit13]
       ·rcases lt_or_ge (u) (1) with csplit4|csplit4
        ·rcases lt_or_ge (i) (1) with csplit3|csplit3
         ·rcases lt_or_ge ((T/4)) (86) with csplit20|csplit20
          ·rcases lt_or_ge (w) (342) with csplit12|csplit12
           ·linarith only[un,ii,an,cz,we,au,tu,fixed67,xf,bad,gh,ma,csplit11,csplit20,csplit12]
           ·rcases hv with hv|hv
            ·linarith only[hv,we,w5,tu,fixed67,xf,bad,gdiv,cm,ma,csplit8,csplit4,csplit11,csplit20,csplit12,csplit3]
            ·linarith only[hv,we,w5,gdiv,csplit8,csplit11,csplit12,csplit3]
          ·rcases lt_or_ge (k) (214) with csplit13|csplit13
           ·linarith only[nv,w2,w5,gdiv,ma,csplit8,csplit11,csplit3,csplit13]
           ·rcases hv with hv|hv
            ·linarith only[ii,an,eu,cz,hv,we,au,floor,fixed67,xf,bad,cm,ma,csplit13]
            ·rcases tv with tv|tv
             ·linarith only[un,tu,tv,csplit20]
             ·linarith only[ii,eu,cz,hv,we,tv,floor,fixed67,xf,bad,cm,ma,csplit4,csplit13]
         ·rcases lt_or_ge ((T/4)) (90) with csplit23|csplit23
          ·linarith only[un,hiv,we,au,tu,fixed67,xf,bad,gdiv,cm,isrc,ma,csplit8,csplit3,csplit22,csplit23]
          ·rcases lt_or_ge (w) (342) with csplit12|csplit12
           ·linarith only[un,an,eu,cz,we,au,floor,fixed67,xf,bad,gh,ma,csplit3,csplit12]
           ·linarith only[hiv,eu,we,tu,floor,xf,bad,gdiv,cm,ma,csplit8,csplit4,csplit3,csplit22,csplit23,csplit12]
        ·rcases lt_or_ge (i) (1) with csplit3|csplit3
         ·rcases lt_or_ge (w) (343) with csplit16|csplit16
          ·linarith only[ii,nv,eu,cz,we,au,floor,fixed67,xf,bad,gh,ma,csplit4,csplit16]
          ·linarith only[we,w5,uv,floor,fixed67,xf,bad,gdiv,cm,ma,csplit8,csplit4,csplit11,csplit16,csplit3]
         ·linarith only[eu,cz,we,au,uv,floor,fixed67,xf,bad,cm,ma,csplit4,csplit3,csplit22]
   ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,xf,bad,gdiv,cm,ma,csplit8]
  ·rcases lt_or_ge ((g/256)) (2) with csplit8|csplit8
   ·rcases fixed with fixed|fixed
    ·rcases lit0 with lit0|lit0|lit0
     ·linarith only[fixed,lit0]
     ·linarith only[ut,hiv,we,w2,w5,au,uv,lit0,lf,xf,bad,gdiv,cm,isrc,ma,csplit8]
     ·linarith only[ut,nv,hiv,eu,we,w2,w5,fixed,lit0,lf,xf,bad,gdiv,cm,ma,csplit8]
    ·linarith only[nv,hiv,we,w2,w5,au,floor,fixed,lf,xf,bad,gdiv,cm,isrc,ma,csplit8]
   ·linarith only[ut,nb,so,ii,nv,an,eu,we,pn,au,lf,xf,bad,gdiv,cm,ma,csplit8]
  ·rcases lt_or_ge ((g/256)) (2) with csplit8|csplit8
   ·linarith only[ut,nv,hiv,we,w2,w5,au,floor,lf,xf,bad,gdiv,cm,isrc,ma,csplit8]
   ·linarith only[ut,nb,so,ii,an,eu,we,w2,w5,pn,au,lf,xf,bad,gdiv,cm,ma,csplit8]

theorem fresh256v5 : EligibleF72 256 ⟨1000001000,1000001000,-1162338751,222213483,712162120,-934375323,-71374922,0,147522553,868751006,22294680,32812399,-487557900,0,38832682,22527851,8821463⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 exact ⟨fresh256v5_zero,fresh256v5_far,fresh256v5_near,fresh256v5_main⟩

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

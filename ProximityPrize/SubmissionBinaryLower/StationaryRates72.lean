import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace
set_option autoImplicit false
set_option maxHeartbeats 85000000
set_option maxRecDepth 9000


private theorem ratedF64x72_zero:
 ∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 64 H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Mode53.f.zero H (k-r+w) z L xT yT →
  0≤Line53.price (⟨1000001000,1000,-2954544955,703835267,773437620,-1477272607,-296164773,0,267400688,2954545575,0,10000000000,-555042294,0,30894885,0,14382101⟩ : Line53) k r e w a 0 c b v i p T u z L xT yT 0:=by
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
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have stepD:k-r+w=16*((k-r+w)/16):=by clear * - div;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have source:i≤0∨e=0:=by clear * - s0 hiv nv ii;omega
  have gap:e≤0∨w+1≤r:=by clear * - g0 en eu;omega
  have vc:v≤0∨e=0∧2≤r∧w≤0:=by clear * - v0 hiv nv ii;omega
  have vc2:v≤0∨0≤w∨1≤k+w:=by clear * - v0 hiv nv ii;omega
  have fZ:T≤0∨2≤T:=by clear * - pl;omega
  have zeroC:k-r+w=0∧0≤L∧0≤xT∧0≤yT∨64≤4*(k-r+w)∧ -9*4*(k-r+w)≤yT∨4*(k-r+w)≤ -64∧11*4*(k-r+w)≤yT:=by clear * - cost;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000)*b+(-2954544955)*v+(703835267)*k+(773437620)*(r-u)+(-1477272607)*e+(-296164773)*(w-u)+(267400688)*c+(10000000000)*T+(30894885)*L+(14382101)*yT):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·rcases lt_or_ge (i) (1) with csplit0|csplit0
    ·linarith only[un,ut,bi,so,nv,cz,gap,bad,ezr,zeroC,csplit0]
    ·rcases lt_or_ge (b) (1) with csplit1|csplit1
     ·linarith only[un,ut,so,nv,cz,gap,bad,ezr,zeroC,csplit0,csplit1]
     ·rcases lt_or_ge (w) (1) with csplit2|csplit2
      ·linarith only[un,ut,bi,nv,rn,cz,bad,ezr,zeroC,csplit0,csplit2]
      ·rcases lt_or_ge (k) (0) with csplit3|csplit3
       ·linarith only[so,nv,hiv,csplit1,csplit2,csplit3]
       ·linarith only[un,ut,bi,hiv,cz,bad,ez,zeroC,csplit0,csplit2,csplit3]
   ·rcases hv with hv|hv
    ·linarith only[un,ut,bi,cz,hv,gap,bad,ez,ezr,erz,zeroC]
    ·linarith only[un,ut,bi,so,ii,cz,hv,bad,ez,ezr,zeroC]
  ·linarith only[un,ut,bi,nv,hiv,rn,cz,lf,bad,ez,erz,zeroC]
  ·rcases lt_or_ge (((r-e)/2)) (8) with csplit4|csplit4
   ·linarith only[nv,stepR,ez,kwz,zeroC,csplit4]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (((k-r+w)/16)) (-1) with csplit5|csplit5
     ·linarith only[un,ut,bi,so,ii,cz,stepD,hv,lf,bad,ez,kwz,zeroC,csplit5]
     ·rcases lt_or_ge (w) (1) with csplit2|csplit2
      ·rcases source with source|source
       ·rcases lt_or_ge (e) (1) with csplit8|csplit8
        ·linarith only[un,ut,bi,cz,stepR,hv,source,lf,bad,kz,kwz,zeroC,csplit4,csplit8]
        ·linarith only[un,ut,bi,ii,cz,stepR,stepD,hv,lf,bad,zeroC,csplit4,csplit8,csplit2,csplit5]
       ·rcases lt_or_ge (i) (1) with csplit0|csplit0
        ·linarith only[un,ut,bi,cz,stepR,hv,source,lf,bad,kz,kwz,zeroC,csplit4,csplit0]
        ·linarith only[un,ut,bi,en,cz,stepR,stepD,hv,lf,bad,zeroC,csplit4,csplit2,csplit0,csplit5]
      ·linarith only[un,ut,bi,so,ii,nv,cz,lf,bad,ez,zeroC,csplit2]
    ·rcases vc with vc|vc
     ·linarith only[un,ut,bi,ii,cz,stepR,hv,vc,lf,bad,ez,kwz,zeroC,csplit4]
     ·rcases vc2 with vc2|vc2|vc2
      ·linarith only[un,ut,bi,cz,stepR,hv,vc,vc2,lf,bad,ez,kwz,zeroC,csplit4]
      ·linarith only[un,ut,bi,so,cz,hv,vc,vc2,lf,bad,ez,zeroC]
      ·rcases fZ with fZ|fZ
       ·rcases lt_or_ge (v) (1) with csplit6|csplit6
        ·linarith only[un,ut,bi,ii,cz,hv,vc,vc2,lf,bad,zeroC,csplit6]
        ·rcases lt_or_ge (((r-e)/2)) (9) with csplit7|csplit7
         ·linarith only[stepR,vc,vc2,zeroC,csplit7]
         ·rcases lt_or_ge (((k-r+w)/16)) (-1) with csplit5|csplit5
          ·linarith only[un,ut,bi,cz,stepD,hv,vc,vc2,lf,bad,ez,kz,zeroC,csplit5]
          ·linarith only[un,ut,bi,cz,stepR,stepD,vc,lf,bad,ez,kz,zeroC,csplit6,csplit7,csplit5]
       ·linarith only[bi,so,ii,cz,hv,vc,vc2,au,lf,bad,ez,zeroC,fZ]

private theorem ratedF64x72_far:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 64 H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  Mode53.f.far H (k-r+w) G a k r w i xT yT →
  0≤Line53.price (⟨1000001000,1000,-2954544955,703835267,773437620,-1477272607,-296164773,0,267400688,2954545575,0,10000000000,-555042294,0,30894885,0,14382101⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have fy:4*(k-r+w)≤ -64∧11*4*(k-r+w)-960≤yT∨0≤4*(k-r+w)∧ -960≤yT:=by clear * - fyp;omega
  have fz:0≤k-r+w∨a+2*g≤k+2*w∨2*g+r-i≤2*k+2*w:=by clear * - fzp;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000)*b+(-2954544955)*v+(703835267)*k+(773437620)*(r-u)+(-1477272607)*e+(-296164773)*(w-u)+(267400688)*c+(2954545575)*e+(10000000000)*T+(-555042294)*g+(30894885)*L+(14382101)*yT):=by clear * - contra;omega
  rcases fy with fy|fy
  ·rcases fz with fz|fz|fz
   ·linarith only[fy,fz]
   ·linarith only[un,ut,bi,so,nv,an,en,cz,isrc,lf,bad,gh,fy,fz]
   ·linarith only[un,ut,bi,so,ii,hiv,cz,isrc,lf,bad,gh,fy,fz]
  ·rcases ff with ff|ff
   ·linarith only[un,ut,bi,so,ii,hiv,cz,isrc,lf,bad,gh,ff,fy]
   ·linarith only[un,ut,bi,so,ii,an,cz,we,isrc,au,lf,bad,gh,ff,fy]

private theorem ratedF64x72_near:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 64 H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near Mode53.f.spec G H a r w i L xT yT → 0≤Line53.price (⟨1000001000,1000,-2954544955,703835267,773437620,-1477272607,-296164773,0,267400688,2954545575,0,10000000000,-555042294,0,30894885,0,14382101⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have mg:M≤4*g-64∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=64∨ -384+5*M≤yT:=by clear * - my0;omega
  have mz:128≤g∨M≤64∧ -640≤yT∨M≤128∧128≤L∧0≤xT∧ -128≤yT∨M≤192∧128≤L∧64≤xT∧384≤yT∨256≤L∧192≤xT∧1920≤yT:=by
   rcases step with q|q
   ·exact .inr (mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000)*b+(-2954544955)*v+(703835267)*k+(773437620)*(r-u)+(-1477272607)*e+(-296164773)*(w-u)+(267400688)*c+(2954545575)*e+(10000000000)*T+(-555042294)*g+(30894885)*L+(14382101)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases my with my|my
   ·rcases mz with mz|mz|mz|mz|mz
    ·linarith only[my,mz]
    ·linarith only[un,ut,bi,so,nv,an,en,cz,isrc,bad,gh,nk,nm,ml,mz]
    ·linarith only[un,ut,bi,so,nv,an,en,cz,isrc,bad,gh,nk,nm,mz]
    ·rcases mg with mg|mg
     ·linarith only[un,ut,bi,so,nv,an,en,cz,isrc,bad,nk,nm,ml,mg,mz]
     ·linarith only[gh,mg,mz]
    ·linarith only[un,ut,bi,so,ii,rn,an,en,isrc,bad,cm,nw,nm,ml,my,mz]
   ·linarith only[un,ut,bi,so,ii,rn,an,en,cz,isrc,bad,gh,nw,nm,ml,my]
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·rcases mg with mg|mg
     ·linarith only[un,ut,bi,so,ii,hiv,isrc,bad,cm,nk,nm,ml,mg,my,mz]
     ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
      ·linarith only[cm,cdiv,mz,csplit0]
      ·linarith only[un,ut,bi,so,ii,rn,isrc,ue,bad,cm,cdiv,nk,nm,mg,my,csplit0]
   ·linarith only[un,ut,bi,so,ii,hiv,cz,isrc,bad,gh,nk,nm,ml,mz]
   ·linarith only[un,ut,bi,so,ii,hiv,cz,isrc,bad,gh,nk,nm,mz]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (w) (22) with csplit5|csplit5
     ·linarith only[un,ut,bi,ii,cz,hv,isrc,bad,gh,nk,nm,ml,mz,csplit5]
     ·linarith only[un,ut,bi,so,nv,en,isrc,bad,cm,nk,nm,ml,mz,csplit5]
    ·rcases lt_or_ge (w) (21) with csplit1|csplit1
     ·rcases lt_or_ge (k) (13) with csplit2|csplit2
      ·rcases lt_or_ge (v) (1) with csplit3|csplit3
       ·linarith only[un,ut,bi,en,cz,hv,isrc,bad,gh,nk,nm,ml,mz,csplit3]
       ·rcases lt_or_ge (((r-e)/2)) (16) with csplit4|csplit4
        ·linarith only[hiv,eu,stepR,gh,nm,mz,csplit3,csplit4]
        ·linarith only[ii,stepR,isrc,nk,csplit1,csplit2,csplit3,csplit4]
      ·linarith only[un,ut,bi,ii,hiv,cz,isrc,bad,gh,nk,nm,ml,mz,csplit2]
     ·linarith only[un,ut,bi,so,ii,hv,isrc,bad,cm,nw,nm,ml,mz,csplit1]
   ·rcases mg with mg|mg
    ·rcases my with my|my
     ·linarith only[un,ut,bi,so,ii,hiv,isrc,bad,cm,nk,nm,mg,my,mz]
     ·linarith only[un,ut,bi,so,ii,hiv,isrc,bad,cm,nk,nm,ml,mg,my,mz]
    ·rcases lt_or_ge ((g/64)) (2) with csplit6|csplit6
     ·linarith only[un,ut,bi,so,ii,rn,isrc,ue,bad,gdiv,cm,nk,mg,mz,csplit6]
     ·rcases my with my|my
      ·linarith only[gdiv,my,csplit6]
      ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
       ·linarith only[gdiv,cm,cdiv,csplit6,csplit0]
       ·linarith only[un,ut,bi,so,ii,rn,isrc,ue,bad,cm,cdiv,nk,nm,mg,my,csplit0]

private theorem ratedF64x72_main:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 64 H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → Mode53.f.main H (k-r+w) G L xT yT →
  0≤Line53.price (⟨1000001000,1000,-2954544955,703835267,773437620,-1477272607,-296164773,0,267400688,2954545575,0,10000000000,-555042294,0,30894885,0,14382101⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have lit:=h.pay.litH (by have := h.q.hH;omega) hw we
  unfold Light54.SH Light54.HighLimit at lit
  have mp:=h.pay.mid (by have := h.q.hH;omega)
  have dp:=h.pay.direct (by have := h.q.hH;omega)
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  change g=64 → 7*64≤4*(k-r+w) → (4*(k-r+w)=7*64 ∧ -9*64≤yT)∨8*64≤4*(k-r+w) at se
  simp only[Mode53.spec,pSpec45] at rest
  unfold Main at one
  simp only[Mode53.spec,pSpec45] at one
  have step:=h.step gh
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have gdiv:g=64*(g/64):=by clear * - hg;omega
  have first:g=64∨ -384≤yT:=by clear * - rest step;omega
  have ma:128≤g∨4*(k-r+w)=0∧0≤L∧ -64≤xT∧ -640≤yT∨4*(k-r+w)=64∧0≤xT∧ -192≤yT∨4*(k-r+w)=128∧0≤L∧0≤yT∨4*(k-r+w)=192∧ -832≤yT∨4*(k-r+w)=256∧0≤L∧ -64≤xT∧ -128≤yT∨4*(k-r+w)=320∧0≤xT∧ -192≤yT∨4*(k-r+w)=384∧0≤L∧ -768≤yT∨4*(k-r+w)=448∧ -576≤yT∨512≤4*(k-r+w)∧ -960≤yT:=by
   rcases step with q|q
   ·right
    have vals: 4*(k-r+w)=0∧0≤L∧ -64≤xT∧ -640≤yT ∨ 4*(k-r+w)=64∧0≤xT∧ -192≤yT ∨ 4*(k-r+w)=128∧0≤L∧0≤yT ∨ 4*(k-r+w)=192∧ -832≤yT ∨ 4*(k-r+w)=256∧0≤L∧ -64≤xT∧ -128≤yT ∨ 4*(k-r+w)=320∧0≤xT∧ -192≤yT ∨ 4*(k-r+w)=384∧0≤L∧ -768≤yT ∨ 7*64≤4*(k-r+w)∧ -15*64≤yT := by
     have hv:=one q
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
  have bad:0≤ -1-((1000001000)*(i-b)+(1000)*b+(-2954544955)*v+(703835267)*k+(773437620)*(r-u)+(-1477272607)*e+(-296164773)*(w-u)+(267400688)*c+(2954545575)*e+(10000000000)*T+(-555042294)*g+(30894885)*L+(14382101)*yT):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases first with first|first
   ·linarith only[first,ma]
   ·linarith only[un,ut,bi,so,nv,an,en,we,w2,lf,bad,cm,isrc,first,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[un,ut,bi,so,nv,an,en,cz,we,bad,gh,isrc,ma]
  ·rcases lt_or_ge (w) (71) with csplit0|csplit0
   ·linarith only[un,ut,bi,ii,an,cz,we,au,lf,bad,gh,isrc,ma,csplit0]
   ·rcases first with first|first
    ·rcases lt_or_ge (k) (36) with csplit1|csplit1
     ·rcases lt_or_ge (i) (1) with csplit2|csplit2
      ·linarith only[nb,so,nv,csplit0,csplit1,csplit2]
      ·rcases lt_or_ge (k) (35) with csplit3|csplit3
       ·linarith only[un,ut,so,nv,hiv,an,cz,we,lf,bad,isrc,ma,csplit0,csplit3]
       ·linarith only[un,ut,bi,hiv,lf,bad,cm,isrc,first,ma,csplit0,csplit2,csplit3]
     ·linarith only[un,ut,bi,so,ii,lf,bad,cm,isrc,first,ma,csplit0,csplit1]
    ·linarith only[un,ut,bi,so,nv,an,en,cz,we,lf,bad,isrc,first,ma,csplit0]
  ·linarith only[un,ut,bi,so,nv,an,en,cz,we,bad,gh,isrc,ma]
  ·rcases lt_or_ge ((g/64)) (2) with csplit6|csplit6
   ·rcases lt_or_ge (k) (42) with csplit4|csplit4
    ·rcases lt_or_ge (i) (1) with csplit2|csplit2
     ·linarith only[nb,so,nv,an,we,gh,ma,csplit4,csplit2]
     ·rcases lt_or_ge (w) (84) with csplit5|csplit5
      ·linarith only[an,we,gh,ma,csplit4,csplit5]
      ·linarith only[un,ut,bi,so,nv,lf,bad,gdiv,cm,isrc,ma,csplit2,csplit5,csplit6]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (((r-e)/2)) (23) with csplit7|csplit7
      ·linarith only[un,ut,bi,ii,an,cz,stepR,hv,we,lf,bad,gh,ma,csplit4,csplit7]
      ·linarith only[un,ut,bi,so,ii,en,stepR,lf,bad,gdiv,cm,isrc,ma,csplit7,csplit6]
     ·linarith only[un,ut,bi,so,ii,cz,hv,we,lf,bad,gh,isrc,ma]
   ·linarith only[un,ut,bi,so,nv,an,en,we,lf,bad,gdiv,cm,isrc,ma,csplit6]
  ·rcases lt_or_ge ((g/64)) (2) with csplit6|csplit6
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (((r-e)/2)) (22) with csplit8|csplit8
     ·rcases lt_or_ge (w) (86) with csplit9|csplit9
      ·linarith only[un,ut,bi,ii,an,cz,stepR,hv,we,bad,gh,ma,csplit8,csplit9]
      ·rcases lt_or_ge (k) (53) with csplit10|csplit10
       ·linarith only[nv,hiv,w2,w5,gdiv,isrc,ma,csplit6,csplit10]
       ·linarith only[un,ut,bi,stepR,hv,w5,bad,gdiv,cm,ma,csplit6,csplit8,csplit9,csplit10]
     ·rcases lt_or_ge (w) (87) with csplit11|csplit11
      ·linarith only[un,ut,bi,ii,en,stepR,bad,gdiv,cm,isrc,ma,csplit6,csplit8,csplit11]
      ·rcases lt_or_ge (k) (54) with csplit12|csplit12
       ·rcases lt_or_ge (i) (1) with csplit2|csplit2
        ·linarith only[en,w5,gdiv,ma,csplit6,csplit11,csplit12,csplit2]
        ·linarith only[un,ut,bi,stepR,hv,w5,bad,gdiv,cm,isrc,ma,csplit6,csplit8,csplit2]
       ·linarith only[un,ut,bi,ii,en,hv,bad,gdiv,cm,ma,csplit6,csplit11,csplit12]
    ·rcases lt_or_ge (w) (87) with csplit11|csplit11
     ·rcases lt_or_ge (((r-e)/2)) (22) with csplit8|csplit8
      ·rcases lt_or_ge (v) (1) with csplit13|csplit13
       ·linarith only[un,ut,bi,cz,stepR,hv,we,w5,bad,gh,ma,csplit11,csplit8,csplit13]
       ·linarith only[hiv,eu,stepR,hv,we,w2,gh,csplit8,csplit13]
      ·linarith only[un,ut,bi,ii,en,stepR,hv,we,bad,gdiv,cm,isrc,ma,csplit6,csplit8]
     ·linarith only[nv,hiv,hv,we,w5,gdiv,isrc,csplit6,csplit11]
   ·linarith only[un,ut,bi,so,nv,an,en,we,bad,gdiv,cm,isrc,ma,csplit6]
  ·rcases first with first|first
   ·linarith only[un,ut,bi,nv,en,w2,w5,lf,bad,cm,isrc,first,ma]
   ·linarith only[un,ut,bi,so,nv,an,en,we,w2,lf,bad,cm,isrc,first,ma]
  ·rcases first with first|first
   ·linarith only[un,ut,bi,nv,en,w2,w5,lf,bad,cm,isrc,first,ma]
   ·linarith only[un,ut,bi,so,nv,an,en,we,w2,lf,bad,cm,isrc,first,ma]

theorem ratedF64x72 : Eligible53 .f 64 ⟨1000001000,1000,-2954544955,703835267,773437620,-1477272607,-296164773,0,267400688,2954545575,0,10000000000,-555042294,0,30894885,0,14382101⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 rw[if_neg (by decide)]
 exact ⟨ratedF64x72_zero,ratedF64x72_far,ratedF64x72_near,ratedF64x72_main⟩

private theorem ratedF128x72_zero:
 ∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 128 H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Mode53.f.zero H (k-r+w) z L xT yT →
  0≤Line53.price (⟨1000001000,1000,-3108796487,725025299,829373354,-1554398373,-274974741,0,267062797,1423584299,0,10000000000,-604754047,0,39912475,0,14836814⟩ : Line53) k r e w a 0 c b v i p T u z L xT yT 0:=by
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
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have stepD:k-r+w=32*((k-r+w)/32):=by clear * - div;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have source:i≤0∨e=0:=by clear * - s0 hiv nv ii;omega
  have gap:e≤0∨w+1≤r:=by clear * - g0 en eu;omega
  have vc:v≤0∨e=0∧2≤r∧w≤0:=by clear * - v0 hiv nv ii;omega
  have vc2:v≤0∨0≤w∨1≤k+w:=by clear * - v0 hiv nv ii;omega
  have fZ:T≤0∨2≤T:=by clear * - pl;omega
  have zeroC:k-r+w=0∧0≤L∧0≤xT∧0≤yT∨128≤4*(k-r+w)∧ -9*4*(k-r+w)≤yT∨4*(k-r+w)≤ -128∧11*4*(k-r+w)≤yT:=by clear * - cost;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000)*b+(-3108796487)*v+(725025299)*k+(829373354)*(r-u)+(-1554398373)*e+(-274974741)*(w-u)+(267062797)*c+(10000000000)*T+(39912475)*L+(14836814)*yT):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·rcases lt_or_ge (i) (1) with csplit0|csplit0
    ·linarith only[un,ut,bi,so,nv,cz,gap,bad,ezr,zeroC,csplit0]
    ·rcases lt_or_ge (b) (1) with csplit1|csplit1
     ·linarith only[un,ut,so,nv,cz,gap,bad,ezr,zeroC,csplit0,csplit1]
     ·rcases lt_or_ge (w) (1) with csplit2|csplit2
      ·linarith only[un,ut,bi,nv,rn,cz,bad,ezr,zeroC,csplit0,csplit2]
      ·rcases lt_or_ge (k) (0) with csplit3|csplit3
       ·linarith only[so,nv,hiv,csplit1,csplit2,csplit3]
       ·linarith only[un,ut,bi,hiv,cz,bad,ez,zeroC,csplit0,csplit2,csplit3]
   ·rcases hv with hv|hv
    ·linarith only[un,ut,bi,cz,hv,gap,bad,ez,ezr,erz,zeroC]
    ·linarith only[un,ut,bi,so,ii,cz,hv,bad,ez,ezr,zeroC]
  ·linarith only[un,ut,bi,hiv,rn,cz,lf,bad,ez,ezr,erz,zeroC]
  ·rcases lt_or_ge (((r-e)/2)) (16) with csplit4|csplit4
   ·linarith only[nv,stepR,ez,kwz,zeroC,csplit4]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (((k-r+w)/32)) (-1) with csplit5|csplit5
     ·linarith only[un,ut,bi,so,ii,cz,stepD,hv,lf,bad,ez,kwz,zeroC,csplit5]
     ·rcases lt_or_ge (w) (1) with csplit2|csplit2
      ·rcases source with source|source
       ·rcases lt_or_ge (e) (1) with csplit8|csplit8
        ·linarith only[un,ut,bi,cz,stepR,hv,source,lf,bad,kz,kwz,zeroC,csplit4,csplit8]
        ·linarith only[un,ut,bi,ii,cz,stepR,stepD,hv,lf,bad,zeroC,csplit4,csplit8,csplit2,csplit5]
       ·rcases lt_or_ge (i) (1) with csplit0|csplit0
        ·linarith only[un,ut,bi,cz,stepR,hv,source,lf,bad,kz,kwz,zeroC,csplit4,csplit0]
        ·linarith only[un,ut,bi,en,cz,stepR,stepD,hv,lf,bad,zeroC,csplit4,csplit0,csplit2,csplit5]
      ·linarith only[un,ut,bi,so,ii,nv,cz,lf,bad,ez,zeroC,csplit2]
    ·rcases vc with vc|vc
     ·linarith only[un,ut,bi,ii,cz,stepR,hv,vc,lf,bad,ez,kwz,zeroC,csplit4]
     ·rcases vc2 with vc2|vc2|vc2
      ·linarith only[un,ut,bi,cz,stepR,hv,vc,vc2,lf,bad,ez,kwz,zeroC,csplit4]
      ·linarith only[un,ut,bi,so,cz,hv,vc,vc2,lf,bad,ez,zeroC]
      ·rcases fZ with fZ|fZ
       ·rcases lt_or_ge (v) (1) with csplit6|csplit6
        ·linarith only[un,ut,bi,ii,cz,hv,vc,vc2,lf,bad,zeroC,csplit6]
        ·rcases lt_or_ge (((r-e)/2)) (17) with csplit7|csplit7
         ·linarith only[stepR,vc,vc2,zeroC,csplit7]
         ·linarith only[un,ut,bi,ii,cz,stepR,vc,vc2,lf,bad,ez,kz,zeroC,csplit7]
       ·linarith only[bi,so,ii,cz,hv,vc2,au,uv,lf,bad,ez,zeroC,fZ]

private theorem ratedF128x72_far:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 128 H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  Mode53.f.far H (k-r+w) G a k r w i xT yT →
  0≤Line53.price (⟨1000001000,1000,-3108796487,725025299,829373354,-1554398373,-274974741,0,267062797,1423584299,0,10000000000,-604754047,0,39912475,0,14836814⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have fy:4*(k-r+w)≤ -128∧11*4*(k-r+w)-1920≤yT∨0≤4*(k-r+w)∧ -1920≤yT:=by clear * - fyp;omega
  have fz:0≤k-r+w∨a+2*g≤k+2*w∨2*g+r-i≤2*k+2*w:=by clear * - fzp;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000)*b+(-3108796487)*v+(725025299)*k+(829373354)*(r-u)+(-1554398373)*e+(-274974741)*(w-u)+(267062797)*c+(1423584299)*e+(10000000000)*T+(-604754047)*g+(39912475)*L+(14836814)*yT):=by clear * - contra;omega
  rcases fy with fy|fy
  ·rcases fz with fz|fz|fz
   ·linarith only[fy,fz]
   ·linarith only[un,ut,bi,so,hiv,an,eu,cz,au,lf,bad,gh,fy,fz]
   ·linarith only[un,ut,bi,so,ii,hiv,eu,cz,lf,bad,gh,fy,fz]
  ·rcases ff with ff|ff
   ·linarith only[un,ut,bi,so,ii,hiv,eu,cz,lf,bad,gh,ff,fy]
   ·linarith only[un,ut,bi,so,ii,hiv,eu,cz,we,au,lf,bad,gh,ff,fy]

private theorem ratedF128x72_near:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 128 H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near Mode53.f.spec G H a r w i L xT yT → 0≤Line53.price (⟨1000001000,1000,-3108796487,725025299,829373354,-1554398373,-274974741,0,267062797,1423584299,0,10000000000,-604754047,0,39912475,0,14836814⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have nv2:v≤0∨2≤r:=by clear * - nr nv hiv ii;omega
  have mg:M≤4*g-128∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=128∨ -768+5*M≤yT:=by clear * - my0;omega
  have mz:256≤g∨M≤128∧ -1280≤yT∨M≤256∧256≤L∧0≤xT∧ -256≤yT∨M≤384∧256≤L∧128≤xT∧768≤yT∨512≤L∧384≤xT∧3840≤yT:=by
   rcases step with q|q
   ·exact .inr (mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000)*b+(-3108796487)*v+(725025299)*k+(829373354)*(r-u)+(-1554398373)*e+(-274974741)*(w-u)+(267062797)*c+(1423584299)*e+(10000000000)*T+(-604754047)*g+(39912475)*L+(14836814)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases my with my|my
   ·rcases mz with mz|mz|mz|mz|mz
    ·linarith only[my,mz]
    ·linarith only[un,ut,bi,so,hiv,an,eu,cz,bad,gh,nk,nw,nm,ml,mz]
    ·linarith only[un,ut,bi,so,hiv,an,eu,cz,bad,gh,nk,nw,nm,mz]
    ·rcases mg with mg|mg
     ·linarith only[un,ut,bi,so,hiv,an,eu,cz,bad,nk,nw,nm,ml,mg,mz]
     ·linarith only[gh,mg,mz]
    ·linarith only[un,ut,bi,so,ii,hiv,rn,au,ue,bad,cm,nw,nm,ml,my,mz]
   ·linarith only[un,ut,bi,so,hiv,rn,an,eu,cz,au,bad,gh,nw,nm,ml,my]
  ·rcases lt_or_ge (((r-e)/2)) (0) with csplit6|csplit6
   ·linarith only[rn,eu,stepR,csplit6]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·rcases mg with mg|mg
      ·linarith only[un,ut,bi,so,ii,hiv,eu,bad,cm,nk,nm,ml,mg,my,mz]
      ·rcases lt_or_ge ((c/256)) (1) with csplit0|csplit0
       ·linarith only[cm,cdiv,mz,csplit0]
       ·rcases hv with hv|hv
        ·rcases lt_or_ge ((g/128)) (3) with csplit1|csplit1
         ·linarith only[un,ut,bi,so,hiv,rn,eu,hv,bad,gdiv,cdiv,nk,mg,my,csplit0,csplit1]
         ·rcases lt_or_ge (i) (1) with csplit2|csplit2
          ·linarith only[un,ut,bi,so,rn,hv,ue,bad,gdiv,cm,nk,mg,my,csplit1,csplit2]
          ·rcases lt_or_ge (w) (1) with csplit3|csplit3
           ·linarith only[un,ut,bi,stepR,hv,isrc,bad,gdiv,cm,nk,mg,my,csplit1,csplit2,csplit3,csplit6]
           ·rcases lt_or_ge (k) (0) with csplit7|csplit7
            ·linarith only[nb,so,nv,hiv,stepR,isrc,nk,csplit7,csplit6]
            ·linarith only[un,ut,bi,eu,hv,bad,gdiv,cm,nk,mg,my,csplit1,csplit2,csplit3,csplit7]
        ·rcases nv2 with nv2|nv2
         ·linarith only[un,ut,bi,eu,hv,ue,bad,cm,cdiv,nk,nv2,mg,my,csplit0]
         ·rcases lt_or_ge ((g/128)) (3) with csplit1|csplit1
          ·linarith only[un,ut,bi,so,ii,hiv,eu,bad,gdiv,cdiv,nk,nv2,mg,my,csplit0,csplit1]
          ·rcases lt_or_ge (v) (1) with csplit8|csplit8
           ·linarith only[un,ut,bi,ii,eu,hv,bad,gdiv,cm,nk,nv2,mg,my,csplit1,csplit8]
           ·rcases lt_or_ge (((r-e)/2)) (1) with csplit9|csplit9
            ·linarith only[eu,stepR,nv2,csplit9]
            ·linarith only[un,ut,bi,so,ii,hiv,stepR,isrc,bad,gdiv,cm,nk,mg,my,csplit1,csplit9]
    ·linarith only[un,ut,bi,so,ii,hiv,eu,cz,bad,gh,nk,nm,ml,mz]
    ·linarith only[un,ut,bi,so,ii,hiv,eu,cz,bad,gh,nk,nm,mz]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (k) (21) with csplit13|csplit13
      ·linarith only[un,ut,so,nv,hiv,eu,cz,bad,gh,nk,nm,ml,mz,csplit13]
      ·linarith only[un,ut,bi,hiv,eu,cz,hv,bad,gh,nk,nm,ml,mz,csplit13]
     ·rcases lt_or_ge (w) (42) with csplit10|csplit10
      ·rcases lt_or_ge (k) (24) with csplit11|csplit11
       ·rcases lt_or_ge (v) (1) with csplit8|csplit8
        ·linarith only[un,ut,bi,hiv,eu,cz,hv,bad,gh,nk,nm,ml,mz,csplit8]
        ·rcases lt_or_ge (((r-e)/2)) (32) with csplit12|csplit12
         ·linarith only[hiv,eu,stepR,gh,nm,mz,csplit8,csplit12]
         ·linarith only[ii,stepR,isrc,nk,csplit10,csplit11,csplit8,csplit12]
       ·linarith only[un,ut,bi,ii,hiv,eu,cz,bad,gh,nk,nm,ml,mz,csplit11]
      ·rcases my with my|my
       ·linarith only[un,ut,bi,so,hiv,eu,hv,bad,cm,nw,my,mz,csplit10]
       ·linarith only[un,ut,bi,so,hiv,eu,cz,hv,bad,nw,nm,ml,my,mz,csplit10]
    ·rcases mg with mg|mg
     ·rcases my with my|my
      ·linarith only[un,ut,bi,so,ii,hiv,eu,bad,cm,nk,nm,mg,my,mz]
      ·linarith only[un,ut,bi,so,ii,hiv,eu,bad,cm,nk,nm,ml,mg,my,mz]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (i) (1) with csplit2|csplit2
       ·rcases lt_or_ge ((g/128)) (2) with csplit14|csplit14
        ·linarith only[un,ut,bi,so,rn,hv,ue,bad,gdiv,cm,nk,mg,mz,csplit2,csplit14]
        ·rcases my with my|my
         ·linarith only[gdiv,my,csplit14]
         ·rcases lt_or_ge ((c/256)) (1) with csplit0|csplit0
          ·linarith only[gdiv,cm,cdiv,csplit14,csplit0]
          ·linarith only[un,ut,bi,so,rn,hv,ue,bad,cm,cdiv,nk,mg,my,csplit2,csplit0]
       ·rcases lt_or_ge (w) (1) with csplit3|csplit3
        ·rcases lt_or_ge ((g/128)) (2) with csplit14|csplit14
         ·linarith only[un,ut,bi,stepR,hv,isrc,bad,gdiv,cm,nk,mg,mz,csplit2,csplit3,csplit6,csplit14]
         ·rcases my with my|my
          ·linarith only[gdiv,my,csplit14]
          ·rcases lt_or_ge ((c/256)) (1) with csplit0|csplit0
           ·linarith only[gdiv,cm,cdiv,csplit14,csplit0]
           ·linarith only[un,ut,bi,stepR,hv,isrc,bad,cm,cdiv,nk,mg,my,csplit2,csplit3,csplit6,csplit0]
        ·rcases lt_or_ge (k) (0) with csplit7|csplit7
         ·linarith only[nb,so,nv,hiv,stepR,isrc,nk,csplit7,csplit6]
         ·rcases lt_or_ge ((g/128)) (2) with csplit14|csplit14
          ·linarith only[un,ut,bi,eu,hv,bad,gdiv,cm,nk,mg,mz,csplit2,csplit3,csplit7,csplit14]
          ·rcases my with my|my
           ·linarith only[gdiv,my,csplit14]
           ·rcases lt_or_ge ((c/256)) (1) with csplit0|csplit0
            ·linarith only[gdiv,cm,cdiv,csplit14,csplit0]
            ·linarith only[un,ut,bi,eu,hv,bad,cm,cdiv,nk,mg,my,csplit2,csplit3,csplit7,csplit0]
      ·rcases nv2 with nv2|nv2
       ·rcases lt_or_ge ((g/128)) (2) with csplit14|csplit14
        ·linarith only[un,ut,bi,eu,hv,ue,bad,gdiv,cm,nk,nv2,mg,mz,csplit14]
        ·rcases my with my|my
         ·linarith only[gdiv,my,csplit14]
         ·rcases lt_or_ge ((c/256)) (1) with csplit0|csplit0
          ·linarith only[gdiv,cm,cdiv,csplit14,csplit0]
          ·linarith only[un,ut,bi,eu,hv,ue,bad,cm,cdiv,nk,nv2,mg,my,csplit0]
       ·rcases lt_or_ge (((r-e)/2)) (1) with csplit9|csplit9
        ·linarith only[eu,stepR,nv2,csplit9]
        ·rcases lt_or_ge ((g/128)) (2) with csplit14|csplit14
         ·linarith only[un,ut,bi,so,ii,hiv,stepR,isrc,bad,gdiv,cm,nk,mg,mz,csplit9,csplit14]
         ·rcases my with my|my
          ·linarith only[gdiv,my,csplit14]
          ·rcases lt_or_ge ((c/256)) (1) with csplit0|csplit0
           ·linarith only[gdiv,cm,cdiv,csplit14,csplit0]
           ·linarith only[un,ut,bi,so,ii,stepR,isrc,uv,bad,cm,cdiv,nk,mg,my,csplit9,csplit0]

private theorem ratedF128x72_main:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 128 H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → Mode53.f.main H (k-r+w) G L xT yT →
  0≤Line53.price (⟨1000001000,1000,-3108796487,725025299,829373354,-1554398373,-274974741,0,267062797,1423584299,0,10000000000,-604754047,0,39912475,0,14836814⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have lit:=h.pay.litH (by have := h.q.hH;omega) hw we
  unfold Light54.SH Light54.HighLimit at lit
  have mp:=h.pay.mid (by have := h.q.hH;omega)
  have dp:=h.pay.direct (by have := h.q.hH;omega)
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  change g=128 → 7*128≤4*(k-r+w) → (4*(k-r+w)=7*128 ∧ -9*128≤yT)∨8*128≤4*(k-r+w) at se
  simp only[Mode53.spec,pSpec45] at rest
  unfold Main at one
  simp only[Mode53.spec,pSpec45] at one
  have step:=h.step gh
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have first:g=128∨ -768≤yT:=by clear * - rest step;omega
  have ma:256≤g∨4*(k-r+w)=0∧0≤L∧ -128≤xT∧ -1280≤yT∨4*(k-r+w)=128∧0≤xT∧ -384≤yT∨4*(k-r+w)=256∧0≤L∧0≤yT∨4*(k-r+w)=384∧ -1664≤yT∨4*(k-r+w)=512∧0≤L∧ -128≤xT∧ -256≤yT∨4*(k-r+w)=640∧0≤xT∧ -384≤yT∨4*(k-r+w)=768∧0≤L∧ -1536≤yT∨4*(k-r+w)=896∧ -1152≤yT∨1024≤4*(k-r+w)∧ -1920≤yT:=by
   rcases step with q|q
   ·right
    have vals: 4*(k-r+w)=0∧0≤L∧ -128≤xT∧ -1280≤yT ∨ 4*(k-r+w)=128∧0≤xT∧ -384≤yT ∨ 4*(k-r+w)=256∧0≤L∧0≤yT ∨ 4*(k-r+w)=384∧ -1664≤yT ∨ 4*(k-r+w)=512∧0≤L∧ -128≤xT∧ -256≤yT ∨ 4*(k-r+w)=640∧0≤xT∧ -384≤yT ∨ 4*(k-r+w)=768∧0≤L∧ -1536≤yT ∨ 7*128≤4*(k-r+w)∧ -15*128≤yT := by
     have hv:=one q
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
  have bad:0≤ -1-((1000001000)*(i-b)+(1000)*b+(-3108796487)*v+(725025299)*k+(829373354)*(r-u)+(-1554398373)*e+(-274974741)*(w-u)+(267062797)*c+(1423584299)*e+(10000000000)*T+(-604754047)*g+(39912475)*L+(14836814)*yT):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases first with first|first
   ·linarith only[first,ma]
   ·linarith only[un,ut,bi,so,nv,hiv,an,eu,we,w2,lf,bad,cm,first,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[un,ut,bi,so,hiv,an,eu,cz,we,au,bad,gh,ma]
  ·rcases lt_or_ge (k) (70) with csplit0|csplit0
   ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit0]
   ·rcases hv with hv|hv
    ·linarith only[un,ut,bi,so,an,eu,cz,hv,we,lf,bad,cm,ma,csplit0]
    ·rcases lt_or_ge (w) (141) with csplit1|csplit1
     ·linarith only[un,ut,bi,ii,hiv,eu,cz,we,au,lf,bad,gh,ma,csplit1]
     ·linarith only[un,ut,bi,so,hiv,eu,hv,we,au,lf,bad,cm,ma,csplit1]
  ·linarith only[un,ut,bi,so,hiv,an,eu,cz,we,au,bad,gh,ma]
  ·rcases lt_or_ge (k) (83) with csplit2|csplit2
   ·linarith only[un,ut,so,nv,hiv,an,eu,cz,we,lf,bad,gh,ma,csplit2]
   ·rcases hv with hv|hv
    ·linarith only[un,ut,bi,so,an,eu,cz,hv,we,lf,bad,cm,ma,csplit2]
    ·linarith only[un,ut,bi,so,hiv,eu,cz,hv,we,au,lf,bad,gh,ma]
  ·rcases first with first|first
   ·rcases lt_or_ge (w) (172) with csplit3|csplit3
    ·linarith only[un,ut,bi,nv,hiv,an,eu,cz,we,w2,bad,ma,csplit3]
    ·rcases hv with hv|hv
     ·linarith only[un,ut,bi,hiv,hv,w5,bad,cm,isrc,first,ma,csplit3]
     ·linarith only[nv,hiv,hv,we,w5,isrc,first,csplit3]
   ·linarith only[un,ut,bi,so,nv,hiv,an,eu,we,w2,bad,cm,first,ma]
  ·rcases first with first|first
   ·linarith only[un,ut,bi,nv,hiv,w2,w5,lf,bad,cm,isrc,first,ma]
   ·linarith only[un,ut,bi,so,nv,hiv,an,eu,we,w2,lf,bad,cm,first,ma]
  ·rcases first with first|first
   ·linarith only[un,ut,bi,nv,hiv,w2,w5,lf,bad,cm,isrc,first,ma]
   ·linarith only[un,ut,bi,so,nv,hiv,an,eu,we,w2,lf,bad,cm,first,ma]

theorem ratedF128x72 : Eligible53 .f 128 ⟨1000001000,1000,-3108796487,725025299,829373354,-1554398373,-274974741,0,267062797,1423584299,0,10000000000,-604754047,0,39912475,0,14836814⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 rw[if_neg (by decide)]
 exact ⟨ratedF128x72_zero,ratedF128x72_far,ratedF128x72_near,ratedF128x72_main⟩

private theorem ratedF256x72_zero:
 ∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 256 H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Mode53.f.zero H (k-r+w) z L xT yT →
  0≤Line53.price (⟨1000001000,1000,-3147678825,725590098,848249724,-1573839542,-274409942,0,270643910,120,0,10000000000,-614541808,0,40216244,0,15252779⟩ : Line53) k r e w a 0 c b v i p T u z L xT yT 0:=by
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
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have stepD:k-r+w=64*((k-r+w)/64):=by clear * - div;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have source:i≤0∨e=0:=by clear * - s0 hiv nv ii;omega
  have gap:e≤0∨w+1≤r:=by clear * - g0 en eu;omega
  have vc2:v≤0∨0≤w∨1≤k+w:=by clear * - v0 hiv nv ii;omega
  have fZ:T≤0∨2≤T:=by clear * - pl;omega
  have zeroC:k-r+w=0∧0≤L∧0≤xT∧0≤yT∨256≤4*(k-r+w)∧ -9*4*(k-r+w)≤yT∨4*(k-r+w)≤ -256∧11*4*(k-r+w)≤yT:=by clear * - cost;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000)*b+(-3147678825)*v+(725590098)*k+(848249724)*(r-u)+(-1573839542)*e+(-274409942)*(w-u)+(270643910)*c+(10000000000)*T+(40216244)*L+(15252779)*yT):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·rcases lt_or_ge (i) (1) with csplit0|csplit0
    ·linarith only[un,ut,bi,so,nv,cz,gap,bad,ezr,zeroC,csplit0]
    ·rcases lt_or_ge (b) (1) with csplit1|csplit1
     ·linarith only[un,ut,so,nv,cz,gap,bad,ezr,zeroC,csplit0,csplit1]
     ·rcases lt_or_ge (w) (1) with csplit2|csplit2
      ·linarith only[un,ut,bi,nv,rn,cz,bad,ezr,zeroC,csplit0,csplit2]
      ·rcases lt_or_ge (k) (0) with csplit3|csplit3
       ·linarith only[so,nv,hiv,csplit1,csplit2,csplit3]
       ·linarith only[un,ut,bi,hiv,cz,bad,ez,zeroC,csplit0,csplit2,csplit3]
   ·rcases hv with hv|hv
    ·linarith only[un,ut,bi,cz,hv,gap,bad,ez,ezr,erz,zeroC]
    ·linarith only[un,ut,bi,so,ii,cz,hv,bad,ez,ezr,zeroC]
  ·linarith only[un,ut,bi,hiv,rn,cz,lf,bad,ez,ezr,erz,zeroC]
  ·rcases lt_or_ge (((r-e)/2)) (32) with csplit4|csplit4
   ·linarith only[nv,stepR,ez,kwz,zeroC,csplit4]
   ·rcases hv with hv|hv
    ·rcases source with source|source
     ·rcases lt_or_ge (((k-r+w)/64)) (-1) with csplit5|csplit5
      ·linarith only[un,ut,bi,so,ii,cz,stepD,hv,lf,bad,ez,kwz,zeroC,csplit5]
      ·linarith only[un,ut,bi,so,ii,cz,stepR,stepD,hv,lf,bad,ez,zeroC,csplit4,csplit5]
     ·rcases lt_or_ge (((k-r+w)/64)) (-1) with csplit5|csplit5
      ·linarith only[un,ut,bi,so,cz,stepD,hv,source,lf,bad,ez,kwz,zeroC,csplit5]
      ·linarith only[un,ut,bi,so,cz,stepR,stepD,hv,source,lf,bad,ez,zeroC,csplit4,csplit5]
    ·rcases fZ with fZ|fZ
     ·rcases vc2 with vc2|vc2|vc2
      ·linarith only[un,ut,bi,ii,cz,stepR,hv,vc2,lf,bad,ez,kwz,zeroC,csplit4]
      ·linarith only[un,ut,bi,so,ii,cz,hv,vc2,lf,bad,ez,zeroC]
      ·linarith only[un,ut,bi,ii,cz,hv,vc2,lf,bad,ez,kz,zeroC]
     ·linarith only[bi,so,ii,cz,hv,au,lf,bad,ez,kz,kwz,zeroC,fZ]

private theorem ratedF256x72_far:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 256 H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  Mode53.f.far H (k-r+w) G a k r w i xT yT →
  0≤Line53.price (⟨1000001000,1000,-3147678825,725590098,848249724,-1573839542,-274409942,0,270643910,120,0,10000000000,-614541808,0,40216244,0,15252779⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have fy:4*(k-r+w)≤ -256∧11*4*(k-r+w)-3840≤yT∨0≤4*(k-r+w)∧ -3840≤yT:=by clear * - fyp;omega
  have fz:0≤k-r+w∨a+2*g≤k+2*w∨2*g+r-i≤2*k+2*w:=by clear * - fzp;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000)*b+(-3147678825)*v+(725590098)*k+(848249724)*(r-u)+(-1573839542)*e+(-274409942)*(w-u)+(270643910)*c+(120)*e+(10000000000)*T+(-614541808)*g+(40216244)*L+(15252779)*yT):=by clear * - contra;omega
  rcases fy with fy|fy
  ·rcases fz with fz|fz|fz
   ·linarith only[fy,fz]
   ·linarith only[un,ut,bi,so,hiv,an,eu,cz,au,lf,bad,gh,fy,fz]
   ·linarith only[un,ut,bi,so,ii,hiv,eu,cz,lf,bad,gh,fy,fz]
  ·rcases ff with ff|ff
   ·linarith only[un,ut,bi,so,ii,hiv,eu,cz,lf,bad,gh,ff,fy]
   ·linarith only[un,ut,bi,so,ii,hiv,eu,cz,we,au,lf,bad,gh,ff,fy]

private theorem ratedF256x72_near:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 256 H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near Mode53.f.spec G H a r w i L xT yT → 0≤Line53.price (⟨1000001000,1000,-3147678825,725590098,848249724,-1573839542,-274409942,0,270643910,120,0,10000000000,-614541808,0,40216244,0,15252779⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have gdiv:g=256*(g/256):=by clear * - hg;omega
  have cdiv:c=512*(c/512)∧c≤g:=by clear * - hg cg;omega
  have nv2:v≤0∨2≤r:=by clear * - nr nv hiv ii;omega
  have mg:M≤4*g-256∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=256∨ -1536+5*M≤yT:=by clear * - my0;omega
  have mz:512≤g∨M≤256∧ -2560≤yT∨M≤512∧512≤L∧0≤xT∧ -512≤yT∨M≤768∧512≤L∧256≤xT∧1536≤yT∨1024≤L∧768≤xT∧7680≤yT:=by
   rcases step with q|q
   ·exact .inr (mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000)*b+(-3147678825)*v+(725590098)*k+(848249724)*(r-u)+(-1573839542)*e+(-274409942)*(w-u)+(270643910)*c+(120)*e+(10000000000)*T+(-614541808)*g+(40216244)*L+(15252779)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases my with my|my
   ·rcases mz with mz|mz|mz|mz|mz
    ·linarith only[my,mz]
    ·linarith only[un,ut,bi,so,hiv,an,eu,cz,bad,gh,nk,nw,nm,ml,mz]
    ·linarith only[un,ut,bi,so,hiv,an,eu,cz,bad,gh,nk,nw,nm,mz]
    ·rcases mg with mg|mg
     ·linarith only[un,ut,bi,so,hiv,an,eu,cz,bad,nk,nw,nm,ml,mg,mz]
     ·linarith only[gh,mg,mz]
    ·linarith only[un,ut,bi,so,ii,hiv,eu,au,ue,bad,cm,nw,nm,ml,my,mz]
   ·linarith only[un,ut,bi,so,hiv,rn,an,eu,cz,au,bad,gh,nw,nm,ml,my]
  ·rcases lt_or_ge (((r-e)/2)) (0) with csplit6|csplit6
   ·linarith only[rn,eu,stepR,csplit6]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·rcases mg with mg|mg
      ·linarith only[un,ut,bi,so,ii,hiv,eu,bad,cm,nk,nm,ml,mg,my,mz]
      ·rcases lt_or_ge ((c/512)) (1) with csplit0|csplit0
       ·linarith only[cm,cdiv,mz,csplit0]
       ·rcases hv with hv|hv
        ·rcases lt_or_ge ((g/256)) (3) with csplit1|csplit1
         ·linarith only[un,ut,bi,so,hiv,rn,eu,hv,bad,gdiv,cdiv,nk,mg,my,csplit0,csplit1]
         ·rcases lt_or_ge (i) (1) with csplit2|csplit2
          ·linarith only[un,ut,bi,so,eu,hv,ue,bad,gdiv,cm,nk,mg,my,csplit1,csplit2]
          ·rcases lt_or_ge (w) (1) with csplit3|csplit3
           ·linarith only[un,ut,bi,stepR,hv,isrc,bad,gdiv,cm,nk,mg,my,csplit1,csplit2,csplit3,csplit6]
           ·rcases lt_or_ge (k) (0) with csplit7|csplit7
            ·linarith only[nb,so,nv,hiv,stepR,isrc,nk,csplit7,csplit6]
            ·linarith only[un,ut,bi,eu,hv,bad,gdiv,cm,nk,mg,my,csplit1,csplit2,csplit3,csplit7]
        ·rcases nv2 with nv2|nv2
         ·linarith only[un,ut,bi,eu,hv,ue,bad,cm,cdiv,nk,nv2,mg,my,csplit0]
         ·rcases lt_or_ge ((g/256)) (3) with csplit1|csplit1
          ·linarith only[un,ut,bi,so,ii,hiv,eu,bad,gdiv,cdiv,nk,nv2,mg,my,csplit0,csplit1]
          ·rcases lt_or_ge (v) (1) with csplit8|csplit8
           ·linarith only[un,ut,bi,ii,eu,hv,bad,gdiv,cm,nk,nv2,mg,my,csplit1,csplit8]
           ·rcases lt_or_ge (((r-e)/2)) (1) with csplit9|csplit9
            ·linarith only[eu,stepR,nv2,csplit9]
            ·linarith only[un,ut,bi,so,ii,hiv,eu,stepR,bad,gdiv,cm,nk,mg,my,csplit1,csplit9]
    ·linarith only[un,ut,bi,so,ii,hiv,eu,cz,bad,gh,nk,nm,ml,mz]
    ·linarith only[un,ut,bi,so,ii,hiv,eu,cz,bad,gh,nk,nm,mz]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (w) (86) with csplit13|csplit13
      ·linarith only[un,ut,bi,hiv,eu,cz,hv,bad,gh,nk,nm,ml,mz,csplit13]
      ·linarith only[un,ut,bi,so,nv,hiv,eu,bad,cm,nk,nm,ml,mz,csplit13]
     ·rcases lt_or_ge (w) (85) with csplit10|csplit10
      ·rcases lt_or_ge (k) (45) with csplit11|csplit11
       ·rcases lt_or_ge (v) (1) with csplit8|csplit8
        ·linarith only[un,ut,bi,hiv,eu,cz,hv,bad,gh,nk,nm,ml,mz,csplit8]
        ·rcases lt_or_ge (((r-e)/2)) (64) with csplit12|csplit12
         ·linarith only[hiv,eu,stepR,gh,nm,mz,csplit8,csplit12]
         ·linarith only[ii,stepR,isrc,nk,csplit10,csplit11,csplit8,csplit12]
       ·linarith only[un,ut,bi,ii,hiv,eu,cz,bad,gh,nk,nm,ml,mz,csplit11]
      ·linarith only[un,ut,bi,so,hiv,eu,hv,bad,cm,nw,nm,ml,mz,csplit10]
    ·rcases mg with mg|mg
     ·rcases my with my|my
      ·linarith only[un,ut,bi,so,ii,hiv,eu,bad,cm,nk,nm,mg,my,mz]
      ·linarith only[un,ut,bi,so,ii,hiv,eu,bad,cm,nk,nm,ml,mg,my,mz]
     ·rcases lt_or_ge (i) (1) with csplit2|csplit2
      ·rcases hv with hv|hv
       ·rcases lt_or_ge ((g/256)) (2) with csplit14|csplit14
        ·linarith only[un,ut,bi,so,eu,hv,ue,bad,gdiv,cm,nk,mg,mz,csplit2,csplit14]
        ·rcases my with my|my
         ·linarith only[gdiv,my,csplit14]
         ·rcases lt_or_ge ((c/512)) (1) with csplit0|csplit0
          ·linarith only[gdiv,cm,cdiv,csplit14,csplit0]
          ·linarith only[un,ut,bi,so,eu,hv,ue,bad,cm,cdiv,nk,mg,my,csplit2,csplit0]
       ·rcases nv2 with nv2|nv2
        ·rcases lt_or_ge ((g/256)) (2) with csplit14|csplit14
         ·linarith only[un,ut,bi,eu,hv,ue,bad,gdiv,cm,nk,nv2,mg,mz,csplit14]
         ·rcases my with my|my
          ·linarith only[gdiv,my,csplit14]
          ·rcases lt_or_ge ((c/512)) (1) with csplit0|csplit0
           ·linarith only[gdiv,cm,cdiv,csplit14,csplit0]
           ·linarith only[un,ut,bi,eu,hv,ue,bad,cm,cdiv,nk,nv2,mg,my,csplit0]
        ·rcases lt_or_ge (((r-e)/2)) (1) with csplit9|csplit9
         ·linarith only[eu,stepR,nv2,csplit9]
         ·rcases lt_or_ge ((g/256)) (2) with csplit14|csplit14
          ·linarith only[un,ut,bi,so,ii,hiv,eu,stepR,bad,gdiv,cm,nk,mg,mz,csplit9,csplit14]
          ·rcases my with my|my
           ·linarith only[gdiv,my,csplit14]
           ·rcases lt_or_ge ((c/512)) (1) with csplit0|csplit0
            ·linarith only[gdiv,cm,cdiv,csplit14,csplit0]
            ·linarith only[un,ut,bi,so,ii,hiv,eu,stepR,bad,cm,cdiv,nk,mg,my,csplit9,csplit0]
      ·rcases lt_or_ge (w) (1) with csplit3|csplit3
       ·rcases lt_or_ge ((g/256)) (2) with csplit14|csplit14
        ·linarith only[un,ut,bi,hiv,stepR,isrc,bad,gdiv,cm,nk,mg,mz,csplit2,csplit3,csplit6,csplit14]
        ·rcases my with my|my
         ·linarith only[gdiv,my,csplit14]
         ·rcases lt_or_ge ((c/512)) (1) with csplit0|csplit0
          ·linarith only[gdiv,cm,cdiv,csplit14,csplit0]
          ·linarith only[un,ut,bi,hiv,stepR,isrc,bad,cm,cdiv,nk,mg,my,csplit2,csplit3,csplit6,csplit0]
       ·rcases lt_or_ge (k) (0) with csplit7|csplit7
        ·linarith only[nb,so,nv,hiv,stepR,isrc,nk,csplit7,csplit6]
        ·rcases lt_or_ge ((g/256)) (2) with csplit14|csplit14
         ·linarith only[un,ut,bi,hiv,eu,bad,gdiv,cm,nk,mg,mz,csplit2,csplit3,csplit7,csplit14]
         ·rcases my with my|my
          ·linarith only[gdiv,my,csplit14]
          ·rcases lt_or_ge ((c/512)) (1) with csplit0|csplit0
           ·linarith only[gdiv,cm,cdiv,csplit14,csplit0]
           ·linarith only[un,ut,bi,hiv,eu,bad,cm,cdiv,nk,mg,my,csplit2,csplit3,csplit7,csplit0]

private theorem ratedF256x72_main:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 256 H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → Mode53.f.main H (k-r+w) G L xT yT →
  0≤Line53.price (⟨1000001000,1000,-3147678825,725590098,848249724,-1573839542,-274409942,0,270643910,120,0,10000000000,-614541808,0,40216244,0,15252779⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have lit:=h.pay.litH (by have := h.q.hH;omega) hw we
  unfold Light54.SH Light54.HighLimit at lit
  have mp:=h.pay.mid (by have := h.q.hH;omega)
  have dp:=h.pay.direct (by have := h.q.hH;omega)
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  change g=256 → 7*256≤4*(k-r+w) → (4*(k-r+w)=7*256 ∧ -9*256≤yT)∨8*256≤4*(k-r+w) at se
  simp only[Mode53.spec,pSpec45] at rest
  unfold Main at one
  simp only[Mode53.spec,pSpec45] at one
  have step:=h.step gh
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have first:g=256∨ -1536≤yT:=by clear * - rest step;omega
  have ma:512≤g∨4*(k-r+w)=0∧0≤L∧ -256≤xT∧ -2560≤yT∨4*(k-r+w)=256∧0≤xT∧ -768≤yT∨4*(k-r+w)=512∧0≤L∧0≤yT∨4*(k-r+w)=768∧ -3328≤yT∨4*(k-r+w)=1024∧0≤L∧ -256≤xT∧ -512≤yT∨4*(k-r+w)=1280∧0≤xT∧ -768≤yT∨4*(k-r+w)=1536∧0≤L∧ -3072≤yT∨4*(k-r+w)=1792∧ -2304≤yT∨2048≤4*(k-r+w)∧ -3840≤yT:=by
   rcases step with q|q
   ·right
    have vals: 4*(k-r+w)=0∧0≤L∧ -256≤xT∧ -2560≤yT ∨ 4*(k-r+w)=256∧0≤xT∧ -768≤yT ∨ 4*(k-r+w)=512∧0≤L∧0≤yT ∨ 4*(k-r+w)=768∧ -3328≤yT ∨ 4*(k-r+w)=1024∧0≤L∧ -256≤xT∧ -512≤yT ∨ 4*(k-r+w)=1280∧0≤xT∧ -768≤yT ∨ 4*(k-r+w)=1536∧0≤L∧ -3072≤yT ∨ 7*256≤4*(k-r+w)∧ -15*256≤yT := by
     have hv:=one q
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
  have bad:0≤ -1-((1000001000)*(i-b)+(1000)*b+(-3147678825)*v+(725590098)*k+(848249724)*(r-u)+(-1573839542)*e+(-274409942)*(w-u)+(270643910)*c+(120)*e+(10000000000)*T+(-614541808)*g+(40216244)*L+(15252779)*yT):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases first with first|first
   ·linarith only[first,ma]
   ·linarith only[un,ut,bi,so,nv,hiv,an,eu,we,w2,lf,bad,cm,first,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[un,ut,bi,so,hiv,an,eu,cz,we,au,bad,gh,ma]
  ·rcases lt_or_ge (((r-e)/2)) (115) with csplit0|csplit0
   ·linarith only[nb,so,nv,hiv,an,eu,stepR,we,gh,ma,csplit0]
   ·rcases hv with hv|hv
    ·rcases first with first|first
     ·linarith only[un,ut,bi,so,hiv,eu,stepR,hv,lf,bad,cm,first,ma,csplit0]
     ·linarith only[un,ut,bi,so,hiv,an,eu,cz,hv,we,lf,bad,gh,first,ma]
    ·rcases lt_or_ge (k) (143) with csplit1|csplit1
     ·linarith only[hv,we,gh,ma,csplit1]
     ·linarith only[un,ut,bi,ii,hiv,eu,cz,we,au,lf,bad,cm,ma,csplit1]
  ·linarith only[un,ut,bi,so,hiv,an,eu,cz,we,au,bad,gh,ma]
  ·rcases lt_or_ge (k) (166) with csplit2|csplit2
   ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit2]
   ·rcases hv with hv|hv
    ·linarith only[un,ut,bi,so,an,eu,cz,hv,we,lf,bad,cm,ma,csplit2]
    ·rcases lt_or_ge (w) (333) with csplit3|csplit3
     ·linarith only[un,ut,bi,ii,hiv,eu,cz,we,au,lf,bad,gh,ma,csplit3]
     ·linarith only[un,ut,bi,so,hiv,eu,hv,we,au,lf,bad,cm,ma,csplit3]
  ·rcases first with first|first
   ·rcases lt_or_ge (w) (343) with csplit4|csplit4
    ·rcases lt_or_ge (w) (342) with csplit5|csplit5
     ·rcases hv with hv|hv
      ·linarith only[un,ut,bi,ii,an,eu,cz,hv,we,bad,gh,ma,csplit5]
      ·linarith only[un,ut,bi,hiv,eu,cz,hv,we,w2,bad,gh,ma,csplit5]
     ·rcases lt_or_ge (k) (213) with csplit6|csplit6
      ·linarith only[nv,hiv,w2,ma,csplit4,csplit6]
      ·rcases lt_or_ge (v) (1) with csplit7|csplit7
       ·linarith only[un,ut,bi,eu,w5,bad,cm,first,ma,csplit5,csplit6,csplit7]
       ·linarith only[un,ut,bi,hiv,eu,w2,bad,cm,first,ma,csplit4,csplit7]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (k) (213) with csplit6|csplit6
      ·linarith only[nv,hiv,w5,isrc,first,ma,csplit4,csplit6]
      ·linarith only[un,ut,bi,eu,hv,w5,bad,cm,first,ma,csplit4,csplit6]
     ·linarith only[nv,hiv,hv,we,w5,isrc,first,csplit4]
   ·linarith only[un,ut,bi,so,nv,hiv,an,eu,we,w2,bad,cm,first,ma]
  ·rcases first with first|first
   ·linarith only[un,ut,bi,nv,hiv,eu,w2,w5,lf,bad,cm,first,ma]
   ·linarith only[un,ut,bi,so,nv,hiv,an,eu,we,w2,lf,bad,cm,first,ma]
  ·rcases first with first|first
   ·linarith only[un,ut,bi,nv,hiv,eu,w2,w5,lf,bad,cm,first,ma]
   ·linarith only[un,ut,bi,so,nv,hiv,an,eu,we,w2,lf,bad,cm,first,ma]

theorem ratedF256x72 : Eligible53 .f 256 ⟨1000001000,1000,-3147678825,725590098,848249724,-1573839542,-274409942,0,270643910,120,0,10000000000,-614541808,0,40216244,0,15252779⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 rw[if_neg (by decide)]
 exact ⟨ratedF256x72_zero,ratedF256x72_far,ratedF256x72_near,ratedF256x72_main⟩

private theorem ratedF512x72_zero:
 ∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 512 H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Mode53.f.zero H (k-r+w) z L xT yT →
  0≤Line53.price (⟨1000001000,1000,-3167512190,726681512,857074993,-1583756225,-273318528,0,270552547,120,0,10000000000,-626080343,0,43464466,0,15139196⟩ : Line53) k r e w a 0 c b v i p T u z L xT yT 0:=by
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
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have gap:e≤0∨w+1≤r:=by clear * - g0 en eu;omega
  have zeroC:k-r+w=0∧0≤L∧0≤xT∧0≤yT∨512≤4*(k-r+w)∧ -9*4*(k-r+w)≤yT∨4*(k-r+w)≤ -512∧11*4*(k-r+w)≤yT:=by clear * - cost;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000)*b+(-3167512190)*v+(726681512)*k+(857074993)*(r-u)+(-1583756225)*e+(-273318528)*(w-u)+(270552547)*c+(10000000000)*T+(43464466)*L+(15139196)*yT):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·rcases lt_or_ge (i) (1) with csplit0|csplit0
    ·linarith only[un,ut,bi,so,nv,cz,gap,bad,ezr,zeroC,csplit0]
    ·rcases lt_or_ge (b) (1) with csplit1|csplit1
     ·linarith only[un,ut,so,nv,cz,gap,bad,ezr,zeroC,csplit0,csplit1]
     ·rcases lt_or_ge (w) (1) with csplit2|csplit2
      ·linarith only[un,ut,bi,nv,rn,cz,bad,ezr,zeroC,csplit0,csplit2]
      ·rcases lt_or_ge (k) (0) with csplit3|csplit3
       ·linarith only[so,nv,hiv,csplit1,csplit2,csplit3]
       ·linarith only[un,ut,bi,hiv,cz,bad,ez,zeroC,csplit0,csplit2,csplit3]
   ·rcases hv with hv|hv
    ·linarith only[un,ut,bi,cz,hv,gap,bad,ez,ezr,erz,zeroC]
    ·linarith only[un,ut,bi,so,ii,cz,hv,bad,ez,ezr,zeroC]
  ·linarith only[un,ut,bi,hiv,rn,cz,lf,bad,ez,ezr,erz,zeroC]
  ·linarith only[un,ut,bi,so,ii,cz,lf,bad,ez,kz,kwz,zeroC]

private theorem ratedF512x72_far:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 512 H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  Mode53.f.far H (k-r+w) G a k r w i xT yT →
  0≤Line53.price (⟨1000001000,1000,-3167512190,726681512,857074993,-1583756225,-273318528,0,270552547,120,0,10000000000,-626080343,0,43464466,0,15139196⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have fy:4*(k-r+w)≤ -512∧11*4*(k-r+w)-7680≤yT∨0≤4*(k-r+w)∧ -7680≤yT:=by clear * - fyp;omega
  have fz:0≤k-r+w∨a+2*g≤k+2*w∨2*g+r-i≤2*k+2*w:=by clear * - fzp;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000)*b+(-3167512190)*v+(726681512)*k+(857074993)*(r-u)+(-1583756225)*e+(-273318528)*(w-u)+(270552547)*c+(120)*e+(10000000000)*T+(-626080343)*g+(43464466)*L+(15139196)*yT):=by clear * - contra;omega
  rcases fy with fy|fy
  ·rcases fz with fz|fz|fz
   ·linarith only[fy,fz]
   ·linarith only[un,ut,bi,so,hiv,an,eu,cz,au,lf,bad,gh,fy,fz]
   ·linarith only[un,ut,bi,so,ii,hiv,eu,cz,lf,bad,gh,fy,fz]
  ·rcases ff with ff|ff
   ·linarith only[un,ut,bi,so,ii,hiv,eu,cz,lf,bad,gh,ff,fy]
   ·linarith only[un,ut,bi,so,ii,hiv,eu,cz,we,au,lf,bad,gh,ff,fy]

private theorem ratedF512x72_near:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 512 H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near Mode53.f.spec G H a r w i L xT yT → 0≤Line53.price (⟨1000001000,1000,-3167512190,726681512,857074993,-1583756225,-273318528,0,270552547,120,0,10000000000,-626080343,0,43464466,0,15139196⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have nv2:v≤0∨2≤r:=by clear * - nr nv hiv ii;omega
  have mg:M≤4*g-512∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=512∨ -3072+5*M≤yT:=by clear * - my0;omega
  have mz:1024≤g∨M≤512∧ -5120≤yT∨M≤1024∧1024≤L∧0≤xT∧ -1024≤yT∨M≤1536∧1024≤L∧512≤xT∧3072≤yT∨2048≤L∧1536≤xT∧15360≤yT:=by
   rcases step with q|q
   ·exact .inr (mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000)*b+(-3167512190)*v+(726681512)*k+(857074993)*(r-u)+(-1583756225)*e+(-273318528)*(w-u)+(270552547)*c+(120)*e+(10000000000)*T+(-626080343)*g+(43464466)*L+(15139196)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases my with my|my
   ·rcases mz with mz|mz|mz|mz|mz
    ·linarith only[my,mz]
    ·linarith only[un,ut,bi,so,hiv,an,eu,cz,bad,gh,nk,nw,nm,ml,mz]
    ·linarith only[un,ut,bi,so,hiv,an,eu,cz,bad,gh,nk,nw,nm,mz]
    ·rcases mg with mg|mg
     ·linarith only[un,ut,bi,so,hiv,an,eu,cz,bad,nk,nw,nm,ml,mg,mz]
     ·linarith only[gh,mg,mz]
    ·linarith only[un,ut,bi,so,hiv,rn,eu,au,ue,bad,cm,nw,nm,ml,my,mz]
   ·linarith only[un,ut,bi,so,hiv,rn,an,eu,cz,au,bad,gh,nw,nm,ml,my]
  ·rcases lt_or_ge (((r-e)/2)) (0) with csplit6|csplit6
   ·linarith only[rn,eu,stepR,csplit6]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·rcases mg with mg|mg
      ·linarith only[un,ut,bi,so,ii,hiv,eu,bad,cm,nk,nm,ml,mg,my,mz]
      ·rcases lt_or_ge ((c/1024)) (1) with csplit0|csplit0
       ·linarith only[cm,cdiv,mz,csplit0]
       ·rcases hv with hv|hv
        ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
         ·linarith only[un,ut,bi,so,hiv,rn,eu,hv,bad,gdiv,cdiv,nk,mg,my,csplit0,csplit1]
         ·rcases lt_or_ge (i) (1) with csplit2|csplit2
          ·linarith only[un,ut,bi,so,eu,hv,ue,bad,gdiv,cm,nk,mg,my,csplit1,csplit2]
          ·rcases lt_or_ge (w) (1) with csplit3|csplit3
           ·linarith only[un,ut,bi,stepR,hv,isrc,bad,gdiv,cm,nk,mg,my,csplit1,csplit2,csplit3,csplit6]
           ·rcases lt_or_ge (k) (0) with csplit7|csplit7
            ·linarith only[nb,so,nv,hiv,stepR,isrc,nk,csplit7,csplit6]
            ·linarith only[un,ut,bi,eu,hv,bad,gdiv,cm,nk,mg,my,csplit1,csplit2,csplit3,csplit7]
        ·rcases nv2 with nv2|nv2
         ·linarith only[un,ut,bi,eu,hv,ue,bad,cm,cdiv,nk,nv2,mg,my,csplit0]
         ·rcases lt_or_ge ((g/512)) (3) with csplit1|csplit1
          ·linarith only[un,ut,bi,so,ii,hiv,eu,bad,gdiv,cdiv,nk,nv2,mg,my,csplit0,csplit1]
          ·rcases lt_or_ge (v) (1) with csplit8|csplit8
           ·linarith only[un,ut,bi,ii,eu,hv,bad,gdiv,cm,nk,nv2,mg,my,csplit1,csplit8]
           ·rcases lt_or_ge (((r-e)/2)) (1) with csplit9|csplit9
            ·linarith only[eu,stepR,nv2,csplit9]
            ·linarith only[un,ut,bi,so,ii,hiv,eu,stepR,bad,gdiv,cm,nk,mg,my,csplit1,csplit9]
    ·linarith only[un,ut,bi,so,ii,hiv,eu,cz,bad,gh,nk,nm,ml,mz]
    ·linarith only[un,ut,bi,so,ii,hiv,eu,cz,bad,gh,nk,nm,mz]
    ·linarith only[un,ut,bi,so,ii,hiv,eu,cz,bad,gh,nk,nm,ml,mz]
    ·rcases mg with mg|mg
     ·rcases my with my|my
      ·linarith only[un,ut,bi,so,ii,hiv,eu,bad,cm,nk,nm,mg,my,mz]
      ·linarith only[un,ut,bi,so,ii,hiv,eu,bad,cm,nk,nm,ml,mg,my,mz]
     ·rcases lt_or_ge (i) (1) with csplit2|csplit2
      ·rcases hv with hv|hv
       ·rcases lt_or_ge ((g/512)) (2) with csplit10|csplit10
        ·linarith only[un,ut,bi,so,eu,hv,ue,bad,gdiv,cm,nk,mg,mz,csplit2,csplit10]
        ·rcases my with my|my
         ·linarith only[gdiv,my,csplit10]
         ·rcases lt_or_ge ((c/1024)) (1) with csplit0|csplit0
          ·linarith only[gdiv,cm,cdiv,csplit10,csplit0]
          ·linarith only[un,ut,bi,so,eu,hv,ue,bad,cm,cdiv,nk,mg,my,csplit2,csplit0]
       ·rcases nv2 with nv2|nv2
        ·rcases lt_or_ge ((g/512)) (2) with csplit10|csplit10
         ·linarith only[un,ut,bi,eu,hv,ue,bad,gdiv,cm,nk,nv2,mg,mz,csplit10]
         ·rcases my with my|my
          ·linarith only[gdiv,my,csplit10]
          ·rcases lt_or_ge ((c/1024)) (1) with csplit0|csplit0
           ·linarith only[gdiv,cm,cdiv,csplit10,csplit0]
           ·linarith only[un,ut,bi,eu,hv,ue,bad,cm,cdiv,nk,nv2,mg,my,csplit0]
        ·rcases lt_or_ge (((r-e)/2)) (1) with csplit9|csplit9
         ·linarith only[eu,stepR,nv2,csplit9]
         ·rcases lt_or_ge ((g/512)) (2) with csplit10|csplit10
          ·linarith only[un,ut,bi,so,ii,hiv,eu,stepR,bad,gdiv,cm,nk,mg,mz,csplit9,csplit10]
          ·rcases my with my|my
           ·linarith only[gdiv,my,csplit10]
           ·rcases lt_or_ge ((c/1024)) (1) with csplit0|csplit0
            ·linarith only[gdiv,cm,cdiv,csplit10,csplit0]
            ·linarith only[un,ut,bi,so,ii,hiv,eu,stepR,bad,cm,cdiv,nk,mg,my,csplit9,csplit0]
      ·rcases lt_or_ge (w) (1) with csplit3|csplit3
       ·rcases lt_or_ge ((g/512)) (2) with csplit10|csplit10
        ·linarith only[un,ut,bi,hiv,stepR,isrc,bad,gdiv,cm,nk,mg,mz,csplit2,csplit3,csplit6,csplit10]
        ·rcases my with my|my
         ·linarith only[gdiv,my,csplit10]
         ·rcases lt_or_ge ((c/1024)) (1) with csplit0|csplit0
          ·linarith only[gdiv,cm,cdiv,csplit10,csplit0]
          ·linarith only[un,ut,bi,hiv,stepR,isrc,bad,cm,cdiv,nk,mg,my,csplit2,csplit3,csplit6,csplit0]
       ·rcases lt_or_ge (k) (0) with csplit7|csplit7
        ·linarith only[nb,so,nv,hiv,stepR,isrc,nk,csplit7,csplit6]
        ·rcases lt_or_ge ((g/512)) (2) with csplit10|csplit10
         ·linarith only[un,ut,bi,hiv,eu,bad,gdiv,cm,nk,mg,mz,csplit2,csplit3,csplit7,csplit10]
         ·rcases my with my|my
          ·linarith only[gdiv,my,csplit10]
          ·rcases lt_or_ge ((c/1024)) (1) with csplit0|csplit0
           ·linarith only[gdiv,cm,cdiv,csplit10,csplit0]
           ·linarith only[un,ut,bi,hiv,eu,bad,cm,cdiv,nk,mg,my,csplit2,csplit3,csplit7,csplit0]

private theorem ratedF512x72_main:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 512 H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → Mode53.f.main H (k-r+w) G L xT yT →
  0≤Line53.price (⟨1000001000,1000,-3167512190,726681512,857074993,-1583756225,-273318528,0,270552547,120,0,10000000000,-626080343,0,43464466,0,15139196⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have lit:=h.pay.litH (by have := h.q.hH;omega) hw we
  unfold Light54.SH Light54.HighLimit at lit
  have mp:=h.pay.mid (by have := h.q.hH;omega)
  have dp:=h.pay.direct (by have := h.q.hH;omega)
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
  have first:g=512∨ -3072≤yT:=by clear * - rest step;omega
  have ma:1024≤g∨4*(k-r+w)=0∧0≤L∧ -512≤xT∧ -5120≤yT∨4*(k-r+w)=512∧0≤xT∧ -1536≤yT∨4*(k-r+w)=1024∧0≤L∧0≤yT∨4*(k-r+w)=1536∧ -6656≤yT∨4*(k-r+w)=2048∧0≤L∧ -512≤xT∧ -1024≤yT∨4*(k-r+w)=2560∧0≤xT∧ -1536≤yT∨4*(k-r+w)=3072∧0≤L∧ -6144≤yT∨4*(k-r+w)=3584∧ -4608≤yT∨4096≤4*(k-r+w)∧ -7680≤yT:=by
   rcases step with q|q
   ·right
    have vals: 4*(k-r+w)=0∧0≤L∧ -512≤xT∧ -5120≤yT ∨ 4*(k-r+w)=512∧0≤xT∧ -1536≤yT ∨ 4*(k-r+w)=1024∧0≤L∧0≤yT ∨ 4*(k-r+w)=1536∧ -6656≤yT ∨ 4*(k-r+w)=2048∧0≤L∧ -512≤xT∧ -1024≤yT ∨ 4*(k-r+w)=2560∧0≤xT∧ -1536≤yT ∨ 4*(k-r+w)=3072∧0≤L∧ -6144≤yT ∨ 7*512≤4*(k-r+w)∧ -15*512≤yT := by
     have hv:=one q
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
  have bad:0≤ -1-((1000001000)*(i-b)+(1000)*b+(-3167512190)*v+(726681512)*k+(857074993)*(r-u)+(-1583756225)*e+(-273318528)*(w-u)+(270552547)*c+(120)*e+(10000000000)*T+(-626080343)*g+(43464466)*L+(15139196)*yT):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases first with first|first
   ·linarith only[first,ma]
   ·linarith only[un,ut,bi,so,nv,hiv,an,eu,we,w2,lf,bad,cm,first,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[un,ut,bi,so,hiv,an,eu,cz,we,au,bad,gh,ma]
  ·rcases lt_or_ge (w) (564) with csplit0|csplit0
   ·rcases hv with hv|hv
    ·linarith only[un,ut,bi,ii,an,eu,cz,hv,we,lf,bad,gh,ma,csplit0]
    ·rcases lt_or_ge (k) (284) with csplit1|csplit1
     ·linarith only[hv,we,gh,ma,csplit1]
     ·linarith only[un,ut,bi,ii,hiv,eu,cz,we,au,lf,bad,cm,ma,csplit1]
   ·rcases first with first|first
    ·linarith only[un,ut,bi,so,nv,hiv,eu,lf,bad,cm,first,ma,csplit0]
    ·linarith only[un,ut,bi,so,hiv,an,eu,cz,we,lf,bad,gh,first,ma,csplit0]
  ·linarith only[un,ut,bi,so,hiv,an,eu,cz,we,au,bad,gh,ma]
  ·rcases lt_or_ge (((r-e)/2)) (179) with csplit2|csplit2
   ·linarith only[nb,so,nv,hiv,an,eu,stepR,we,gh,ma,csplit2]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge ((g/512)) (2) with csplit3|csplit3
     ·rcases lt_or_ge (i) (1) with csplit4|csplit4
      ·linarith only[un,ut,bi,so,eu,stepR,hv,lf,bad,gdiv,cm,ma,csplit2,csplit3,csplit4]
      ·rcases lt_or_ge (w) (667) with csplit5|csplit5
       ·linarith only[un,ut,bi,stepR,hv,lf,bad,gdiv,cm,isrc,ma,csplit2,csplit3,csplit4,csplit5]
       ·rcases lt_or_ge (k) (333) with csplit6|csplit6
        ·linarith only[un,ut,so,nv,hiv,eu,lf,bad,gdiv,cm,ma,csplit3,csplit5,csplit6]
        ·linarith only[un,ut,bi,eu,hv,lf,bad,gdiv,cm,ma,csplit3,csplit4,csplit5,csplit6]
     ·linarith only[un,ut,bi,so,hiv,an,eu,hv,we,lf,bad,gdiv,cm,ma,csplit3]
    ·rcases lt_or_ge (k) (335) with csplit7|csplit7
     ·linarith only[hv,we,gh,ma,csplit7]
     ·rcases lt_or_ge (((r-e)/2)) (180) with csplit8|csplit8
      ·linarith only[eu,stepR,hv,we,gh,ma,csplit7,csplit8]
      ·rcases lt_or_ge ((g/512)) (2) with csplit3|csplit3
       ·linarith only[un,ut,bi,ii,hiv,stepR,hv,we,lf,bad,gdiv,cm,isrc,ma,csplit8,csplit3]
       ·linarith only[un,ut,bi,so,hiv,eu,hv,we,au,lf,bad,gdiv,cm,ma,csplit3]
  ·rcases first with first|first
   ·rcases lt_or_ge (w) (684) with csplit9|csplit9
    ·linarith only[un,ut,bi,nv,hiv,an,eu,cz,we,w2,bad,ma,csplit9]
    ·rcases hv with hv|hv
     ·linarith only[un,ut,bi,hiv,eu,hv,w5,bad,cm,first,ma,csplit9]
     ·linarith only[nv,hiv,hv,we,w5,isrc,first,csplit9]
   ·linarith only[un,ut,bi,so,nv,hiv,an,eu,we,w2,bad,cm,first,ma]
  ·rcases first with first|first
   ·linarith only[un,ut,bi,nv,hiv,eu,w2,w5,lf,bad,cm,first,ma]
   ·linarith only[un,ut,bi,so,nv,hiv,an,eu,we,w2,lf,bad,cm,first,ma]
  ·rcases first with first|first
   ·linarith only[un,ut,bi,nv,hiv,eu,w2,w5,lf,bad,cm,first,ma]
   ·linarith only[un,ut,bi,so,nv,hiv,an,eu,we,w2,lf,bad,cm,first,ma]

theorem ratedF512x72 : Eligible53 .f 512 ⟨1000001000,1000,-3167512190,726681512,857074993,-1583756225,-273318528,0,270552547,120,0,10000000000,-626080343,0,43464466,0,15139196⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 rw[if_neg (by decide)]
 exact ⟨ratedF512x72_zero,ratedF512x72_far,ratedF512x72_near,ratedF512x72_main⟩

private theorem ratedG128x72_zero:
 ∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 128 H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Mode53.g.zero H (k-r+w) z L xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-2780292443,621109394,769037237,-1390146351,-378890646,0,29070734,1780293063,0,10000000000,-411799572,0,37346038,1953124,28506261⟩ : Line53) k r e w a 0 c b v i p T u z L xT yT 0:=by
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
  change Zero45 _ _ _ _ _ at cost
  unfold Zero45 at cost
  have gap:e≤0∨w+1≤r:=by clear * - g0 en eu;omega
  have zeroC:k-r+w=0∧0≤L∧0≤xT∧0≤yT∨4*(k-r+w)=128∧ -512≤yT∨4*(k-r+w)=256∧ -1024≤yT∨384≤4*(k-r+w)∧ -1536≤yT∨4*(k-r+w)≤ -128∧3*4*(k-r+w)≤yT:=by clear * - cost;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2780292443)*v+(621109394)*k+(769037237)*(r-u)+(-1390146351)*e+(-378890646)*(w-u)+(29070734)*c+(10000000000)*T+(37346038)*L+(1953124)*xT+(28506261)*yT):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,nb,so,ii,hs,cz,gap,bad,ezr,erz,zeroC]
   ·linarith only[un,ut,ii,nv,cz,gap,bad,ezr,erz,zeroC]
  ·linarith only[un,ut,ii,nv,rn,cz,lf,xf,bad,ezr,erz,zeroC]
  ·linarith only[un,ut,ii,nv,rn,cz,lf,xf,bad,ezr,erz,zeroC]
  ·linarith only[un,ut,ii,nv,rn,cz,lf,xf,bad,ezr,erz,zeroC]
  ·linarith only[un,ut,nb,so,ii,cz,lf,xf,bad,ez,kz,kwz,zeroC]

private theorem ratedG128x72_far:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 128 H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  Mode53.g.far H (k-r+w) G a k r w i xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-2780292443,621109394,769037237,-1390146351,-378890646,0,29070734,1780293063,0,10000000000,-411799572,0,37346038,1953124,28506261⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  unfold Far45 at fyp
  have step:=h.step gh
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have gdiv:g=128*(g/128):=by clear * - hg;omega
  have fy:4*(k-r+w)≤0∧ -1536+3*4*(k-r+w)≤yT∨4*(k-r+w)=128∧ -1536≤yT∨256≤4*(k-r+w)∧4*(k-r+w)≤512∧3*4*(k-r+w)-1920≤yT∨640≤4*(k-r+w)∧4*(k-r+w)≤768∧ -512≤yT∨896≤4*(k-r+w)∧ -1536≤yT:=by clear * - fyp;omega
  have fz:256≤g∨4*(k-r+w)≤127∨129≤4*(k-r+w)∨0≤xT:=by clear * - fzp step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2780292443)*v+(621109394)*k+(769037237)*(r-u)+(-1390146351)*e+(-378890646)*(w-u)+(29070734)*c+(1780293063)*e+(10000000000)*T+(-411799572)*g+(37346038)*L+(1953124)*xT+(28506261)*yT):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fy with fy|fy|fy|fy|fy
   ·linarith only[un,ut,nb,so,ii,hiv,ki,cz,isrc,lf,xf,bad,gh,ff,fy]
   ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,lf,xf,bad,gh,ff,fy]
   ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,lf,xf,bad,gh,ff,fy]
   ·linarith only[un,ut,ii,hiv,cz,we,isrc,lf,xf,bad,gh,ff,fy]
   ·linarith only[un,ut,ii,hiv,cz,we,isrc,lf,xf,bad,gh,ff,fy]
  ·rcases fy with fy|fy|fy|fy|fy
   ·linarith only[un,ut,nb,so,ii,hiv,ki,cz,isrc,au,lf,xf,bad,gh,ff,fy]
   ·rcases fx with fx|fx|fx
    ·rcases fz with fz|fz|fz|fz
     ·linarith only[un,ut,nb,so,ii,hiv,isrc,au,lf,xf,bad,cm,ff,fx,fy,fz]
     ·linarith only[fy,fz]
     ·linarith only[fx,fz]
     ·rcases lt_or_ge (k) (57) with csplit0|csplit0
      ·linarith only[nb,so,nv,hiv,an,gh,ff,fy,csplit0]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (i) (1) with csplit1|csplit1
        ·rcases lt_or_ge (k) (58) with csplit2|csplit2
         ·linarith only[nb,so,nv,an,gh,ff,fy,csplit1,csplit2]
         ·rcases lt_or_ge (((r-e)/2)) (71) with csplit3|csplit3
          ·linarith only[un,ut,ii,an,cz,stepR,hv,lf,bad,gh,ff,fx,fy,fz,csplit2,csplit3]
          ·rcases lt_or_ge ((g/128)) (2) with csplit4|csplit4
           ·linarith only[un,ut,nb,so,ii,en,stepR,hv,lf,bad,gdiv,cm,fx,fy,fz,csplit3,csplit4]
           ·linarith only[un,ut,nb,so,an,hv,isrc,lf,bad,gdiv,cm,ff,fx,fy,fz,csplit1,csplit4]
        ·rcases lt_or_ge (w) (116) with csplit5|csplit5
         ·linarith only[un,ut,an,cz,hv,isrc,lf,bad,gh,ff,fy,fz,csplit1,csplit5]
         ·rcases lt_or_ge ((g/128)) (2) with csplit4|csplit4
          ·linarith only[un,ut,hv,isrc,lf,bad,gdiv,cm,fx,fy,fz,csplit0,csplit1,csplit5,csplit4]
          ·linarith only[un,ut,nb,so,hiv,an,hv,isrc,lf,bad,gdiv,cm,ff,fx,fy,fz,csplit4]
       ·rcases lt_or_ge (k) (60) with csplit6|csplit6
        ·linarith only[hv,gh,ff,fy,csplit6]
        ·rcases lt_or_ge (w) (115) with csplit7|csplit7
         ·linarith only[un,ut,ii,hiv,cz,isrc,au,lf,bad,gh,ff,fy,fz,csplit7]
         ·rcases lt_or_ge ((g/128)) (2) with csplit4|csplit4
          ·linarith only[un,ut,ii,hiv,isrc,lf,bad,gdiv,cm,fx,fy,fz,csplit6,csplit7,csplit4]
          ·linarith only[un,ut,nb,so,ii,hiv,isrc,au,lf,bad,gdiv,cm,ff,fx,fy,fz,csplit4]
    ·linarith only[fx,fy]
    ·linarith only[fx,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[fx,fy]
    ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,au,xf,bad,gh,ff,fx,fy]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,lf,xf,bad,cm,ff,fx,fy]
   ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,lf,xf,bad,cm,ff,fy]
   ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,lf,xf,bad,cm,ff,fy]

private theorem ratedG128x72_near:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 128 H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near Mode53.g.spec G H a r w i L xT yT → 0≤Line53.price (⟨1000001000,1000001000,-2780292443,621109394,769037237,-1390146351,-378890646,0,29070734,1780293063,0,10000000000,-411799572,0,37346038,1953124,28506261⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  simp only[Mode53.spec,gSpec45] at my0 mz0
  have step:=h.step gh
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have nv2:v≤0∨2≤r:=by clear * - nr nv hiv ii;omega
  have mg:M≤4*g-128∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=128∨ -384+3*M≤yT:=by clear * - my0;omega
  have mz:256≤g∨M≤128∧ -640≤yT∨M≤256∧256≤L∧0≤xT∧256≤yT∨M≤384∧256≤L∧128≤xT∧1152≤yT∨512≤L∧384≤xT∧1152≤yT:=by
   rcases step with q|q
   ·exact .inr (mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2780292443)*v+(621109394)*k+(769037237)*(r-u)+(-1390146351)*e+(-378890646)*(w-u)+(29070734)*c+(1780293063)*e+(10000000000)*T+(-411799572)*g+(37346038)*L+(1953124)*xT+(28506261)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[un,ut,nb,so,ii,hiv,isrc,au,bad,cm,nw,nl,nm,ml,mx,my,mz]
   ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,au,bad,gh,nw,nm,ml,mx,mz]
   ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,au,bad,gh,nw,nm,mx,mz]
   ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,au,bad,gh,nw,nm,ml,mx,mz]
   ·rcases my with my|my
    ·linarith only[un,ut,nb,so,ii,hiv,rn,isrc,au,bad,cm,nw,nm,ml,mx,my,mz]
    ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,au,bad,gh,nw,nm,ml,my,mz]
  ·rcases mg with mg|mg
   ·rcases my with my|my
    ·rcases mz with mz|mz|mz|mz|mz
     ·linarith only[my,mz]
     ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,bad,gh,nw,nm,ml,mx,mz]
     ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,bad,gh,nw,nm,mx,mz]
     ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,bad,nw,nm,ml,mx,mg,mz]
     ·linarith only[un,ut,nb,so,ii,hiv,isrc,bad,cm,nw,nm,mg,my,mz]
    ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,bad,gh,nw,nm,ml,mx,mg,my]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[un,ut,nb,so,ii,hiv,rn,isrc,bad,cm,nw,nm,mx,mg,my,mz]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·rcases hv with hv|hv
     ·rcases my with my|my
      ·linarith only[un,ut,nb,so,ii,rn,en,hv,bad,cm,nw,mg,my,mz]
      ·linarith only[un,ut,nb,so,rn,en,cz,hv,bad,nw,nm,mg,my,mz]
     ·rcases nv2 with nv2|nv2
      ·rcases my with my|my
       ·linarith only[un,ut,ii,hv,isrc,bad,cm,nk,nv2,mg,my,mz]
       ·linarith only[un,ut,ii,cz,hv,isrc,bad,nk,nv2,mg,my,mz]
      ·rcases my with my|my
       ·linarith only[un,ut,nb,so,ii,hiv,isrc,bad,cm,nw,nv2,mg,my,mz]
       ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,bad,nw,nv2,mg,my,mz]

private theorem ratedG128x72_main:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 128 H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → Mode53.g.main H (k-r+w) G L xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-2780292443,621109394,769037237,-1390146351,-378890646,0,29070734,1780293063,0,10000000000,-411799572,0,37346038,1953124,28506261⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have lit:=h.pay.litH (by have := h.q.hH;omega) hw we
  unfold Light54.SH Light54.HighLimit at lit
  have mp:=h.pay.mid (by have := h.q.hH;omega)
  have dp:=h.pay.direct (by have := h.q.hH;omega)
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  change g=128 → 7*128≤4*(k-r+w) → (4*(k-r+w)=7*128 ∧ -8*128≤yT)∨8*128≤4*(k-r+w) at se
  simp only[Mode53.spec,gSpec45] at rest
  unfold Main at one
  simp only[Mode53.spec,gSpec45] at one
  have step:=h.step gh
  have stepD:k-r+w=32*((k-r+w)/32):=by clear * - div;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have gdiv:g=128*(g/128):=by clear * - hg;omega
  have cdiv:c=256*(c/256)∧c≤g:=by clear * - hg cg;omega
  have first:g=128∨ -384≤yT:=by clear * - rest step;omega
  have dbl:g≤128∨384≤g∨4*(k-r+w)≤1152∨4*(k-r+w)=1280∧0≤L∨1408≤4*(k-r+w):=by clear * - hb2 hg;omega
  have trp:g≤256∨512≤g∨4*(k-r+w)≤1920∨4*(k-r+w)=2048∧0≤L∧ -128≤xT∨2176≤4*(k-r+w):=by clear * - hb3 hg;omega
  have ma:256≤g∨4*(k-r+w)=0∧0≤L∧ -128≤xT∧ -1536≤yT∨4*(k-r+w)=128∧0≤xT∧ -1536≤yT∨4*(k-r+w)=256∧0≤L∧ -1152≤yT∨4*(k-r+w)=384∧ -768≤yT∨4*(k-r+w)=512∧0≤L∧ -128≤xT∧ -384≤yT∨4*(k-r+w)=640∧0≤xT∧0≤yT∨4*(k-r+w)=768∧0≤L∧ -512≤yT∨4*(k-r+w)=896∧ -1024≤yT∨1024≤4*(k-r+w)∧ -1536≤yT:=by
   rcases step with q|q
   ·right
    have vals: 4*(k-r+w)=0∧0≤L∧ -128≤xT∧ -1536≤yT ∨ 4*(k-r+w)=128∧0≤xT∧ -1536≤yT ∨ 4*(k-r+w)=256∧0≤L∧ -1152≤yT ∨ 4*(k-r+w)=384∧ -768≤yT ∨ 4*(k-r+w)=512∧0≤L∧ -128≤xT∧ -384≤yT ∨ 4*(k-r+w)=640∧0≤xT∧0≤yT ∨ 4*(k-r+w)=768∧0≤L∧ -512≤yT ∨ 7*128≤4*(k-r+w)∧ -12*128≤yT := by
     have hv:=one q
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
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2780292443)*v+(621109394)*k+(769037237)*(r-u)+(-1390146351)*e+(-378890646)*(w-u)+(29070734)*c+(1780293063)*e+(10000000000)*T+(-411799572)*g+(37346038)*L+(1953124)*xT+(28506261)*yT):=by clear * - contra;omega
  rcases lt_or_ge ((g/128)) (2) with csplit9|csplit9
  ·rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
   ·rcases first with first|first
    ·linarith only[first,ma]
    ·rcases lt_or_ge (((k-r+w)/32)) (22) with csplit0|csplit0
     ·rcases dbl with dbl|dbl|dbl|dbl|dbl
      ·linarith only[dbl,ma]
      ·rcases trp with trp|trp|trp|trp|trp
       ·linarith only[dbl,trp]
       ·linarith only[un,ut,nb,so,ii,hiv,stepD,we,au,lf,xf,bad,cm,isrc,first,trp,csplit0]
       ·linarith only[un,ut,nb,so,ii,hiv,we,au,lf,xf,bad,cm,isrc,first,dbl,trp]
       ·linarith only[un,ut,nb,so,ii,en,we,w2,au,bad,cm,isrc,first,trp]
       ·rcases lt_or_ge ((g/128)) (4) with csplit1|csplit1
        ·linarith only[un,ut,ii,w2,w5,uv,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit1]
        ·linarith only[un,ut,nb,so,ii,hiv,stepD,we,au,lf,xf,bad,gdiv,cm,isrc,first,csplit1,csplit0]
      ·linarith only[un,ut,nb,so,ii,hiv,we,au,lf,xf,bad,cm,isrc,first,dbl,ma]
      ·linarith only[un,ut,nb,so,ii,hiv,we,au,xf,bad,cm,isrc,first,dbl,ma]
      ·rcases lt_or_ge ((c/256)) (1) with csplit3|csplit3
       ·linarith only[cm,cdiv,ma,csplit3]
       ·rcases lt_or_ge ((g/128)) (3) with csplit2|csplit2
        ·rcases hv with hv|hv
         ·linarith only[un,ut,ii,en,hv,w2,w5,lf,xf,bad,gdiv,cdiv,first,dbl,csplit2,csplit3]
         ·linarith only[un,ut,ii,en,hv,we,w2,w5,lf,xf,bad,gdiv,cdiv,first,dbl,csplit2,csplit3]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit2]
         ·linarith only[un,ut,nb,so,ii,hiv,stepD,we,au,lf,xf,bad,cm,isrc,first,trp,csplit0]
         ·linarith only[un,ut,nb,so,ii,hiv,we,au,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit2]
         ·linarith only[un,ut,nb,so,ii,en,we,w2,au,bad,cm,isrc,first,trp]
         ·rcases lt_or_ge ((g/128)) (4) with csplit1|csplit1
          ·linarith only[un,ut,ii,w2,w5,uv,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit1]
          ·linarith only[un,ut,nb,so,ii,hiv,stepD,we,au,lf,xf,bad,gdiv,cm,isrc,first,csplit1,csplit0]
     ·linarith only[un,ut,nb,so,ii,en,stepD,we,w2,au,lf,xf,bad,cm,isrc,first,csplit0]
   ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
   ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
   ·linarith only[un,ut,nb,so,hiv,cz,wh,we,au,xf,bad,gh,isrc,ma]
   ·rcases lt_or_ge (w) (141) with csplit4|csplit4
    ·linarith only[un,ut,ii,hiv,cz,we,au,lf,xf,bad,gh,isrc,ma,csplit4]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (i) (1) with csplit6|csplit6
      ·rcases first with first|first
       ·rcases lt_or_ge (k) (71) with csplit7|csplit7
        ·linarith only[nb,so,nv,csplit4,csplit6,csplit7]
        ·linarith only[un,ut,ii,en,hv,lf,xf,bad,cm,first,ma,csplit4,csplit7]
       ·linarith only[un,ut,nb,so,an,cz,hv,we,lf,xf,bad,isrc,first,ma,csplit4,csplit6]
      ·rcases lt_or_ge (w) (142) with csplit5|csplit5
       ·linarith only[un,ut,an,cz,hv,we,lf,xf,bad,gh,isrc,ma,csplit5,csplit6]
       ·rcases first with first|first
        ·rcases lt_or_ge (k) (70) with csplit8|csplit8
         ·linarith only[nb,so,nv,hiv,csplit5,csplit8]
         ·linarith only[un,ut,hv,lf,xf,bad,cm,isrc,first,ma,csplit5,csplit8,csplit6]
        ·linarith only[un,ut,nb,so,nv,hiv,an,cz,we,lf,xf,bad,isrc,first,ma,csplit5]
     ·rcases first with first|first
      ·linarith only[hv,we,first,ma,csplit4]
      ·linarith only[un,ut,nb,so,hiv,cz,hv,we,au,lf,xf,bad,isrc,first,ma,csplit4]
   ·linarith only[un,ut,nb,so,ii,hiv,cz,we,au,bad,gh,isrc,ma]
   ·linarith only[un,ut,nb,so,ii,hiv,cz,we,au,lf,bad,gh,isrc,ma]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (w) (172) with csplit10|csplit10
     ·rcases lt_or_ge (w) (171) with csplit11|csplit11
      ·linarith only[un,ut,ii,an,en,cz,hv,we,xf,bad,gh,ma,csplit11]
      ·rcases lt_or_ge (k) (107) with csplit12|csplit12
       ·linarith only[un,ut,nv,an,we,w2,xf,bad,cm,isrc,ma,csplit10,csplit12]
       ·linarith only[un,ut,ii,en,hv,xf,bad,gdiv,cm,ma,csplit9,csplit11,csplit12]
     ·rcases lt_or_ge (k) (107) with csplit12|csplit12
      ·rcases lt_or_ge (i) (1) with csplit6|csplit6
       ·linarith only[en,w5,gdiv,ma,csplit9,csplit10,csplit12,csplit6]
       ·linarith only[un,ut,hv,w5,xf,bad,gdiv,cm,isrc,ma,csplit9,csplit10,csplit6]
      ·linarith only[un,ut,ii,en,hv,xf,bad,gdiv,cm,ma,csplit9,csplit10,csplit12]
    ·rcases lt_or_ge (w) (172) with csplit10|csplit10
     ·rcases lt_or_ge (v) (1) with csplit13|csplit13
      ·linarith only[un,ut,ii,cz,hv,we,xf,bad,gh,isrc,ma,csplit10,csplit13]
      ·linarith only[un,ut,ii,hv,we,w2,xf,bad,gdiv,cm,isrc,ma,csplit9,csplit13]
     ·linarith only[nv,hiv,hv,we,w5,gdiv,isrc,csplit9,csplit10]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (w) (172) with csplit10|csplit10
     ·rcases lt_or_ge (w) (171) with csplit11|csplit11
      ·linarith only[un,ut,ii,an,en,cz,hv,we,lf,xf,bad,gh,ma,csplit11]
      ·rcases lt_or_ge (k) (139) with csplit14|csplit14
       ·linarith only[un,ut,nv,an,we,w2,lf,xf,bad,cm,isrc,ma,csplit10,csplit14]
       ·linarith only[un,ut,ii,an,en,hv,we,lf,xf,bad,cm,ma,csplit11,csplit14]
     ·linarith only[un,ut,en,hv,w5,lf,xf,bad,gdiv,cm,isrc,ma,csplit9,csplit10]
    ·rcases lt_or_ge (w) (172) with csplit10|csplit10
     ·rcases lt_or_ge (v) (1) with csplit13|csplit13
      ·linarith only[un,ut,ii,cz,hv,we,lf,xf,bad,gh,isrc,ma,csplit10,csplit13]
      ·linarith only[un,ut,ii,hv,we,w2,lf,xf,bad,gdiv,cm,isrc,ma,csplit9,csplit13]
     ·linarith only[un,ut,hv,we,w2,w5,lf,xf,bad,gdiv,cm,isrc,ma,csplit9,csplit10]
   ·linarith only[un,ut,ii,hiv,w2,w5,lf,xf,bad,gdiv,cm,isrc,ma,csplit9]
  ·rcases first with first|first
   ·linarith only[gdiv,first,csplit9]
   ·rcases lt_or_ge (((k-r+w)/32)) (22) with csplit0|csplit0
    ·rcases dbl with dbl|dbl|dbl|dbl|dbl
     ·linarith only[gdiv,dbl,csplit9]
     ·rcases trp with trp|trp|trp|trp|trp
      ·linarith only[dbl,trp]
      ·linarith only[un,ut,nb,so,ii,hiv,stepD,we,au,lf,xf,bad,cm,isrc,first,trp,csplit0]
      ·linarith only[un,ut,nb,so,ii,hiv,we,au,lf,xf,bad,cm,isrc,first,dbl,trp]
      ·linarith only[un,ut,nb,so,ii,en,we,w2,au,bad,cm,isrc,first,trp]
      ·rcases lt_or_ge ((g/128)) (4) with csplit1|csplit1
       ·linarith only[un,ut,ii,w2,w5,uv,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit1]
       ·linarith only[un,ut,nb,so,ii,hiv,stepD,we,au,lf,xf,bad,gdiv,cm,isrc,first,csplit1,csplit0]
     ·linarith only[un,ut,nb,so,ii,hiv,we,au,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit9]
     ·linarith only[un,ut,nb,so,ii,hiv,we,au,xf,bad,gdiv,cm,isrc,first,dbl,csplit9]
     ·rcases lt_or_ge ((c/256)) (1) with csplit3|csplit3
      ·linarith only[gdiv,cm,cdiv,csplit9,csplit3]
      ·rcases lt_or_ge ((g/128)) (3) with csplit2|csplit2
       ·rcases hv with hv|hv
        ·linarith only[un,ut,ii,en,hv,w2,w5,lf,xf,bad,gdiv,cdiv,first,dbl,csplit2,csplit3]
        ·linarith only[un,ut,ii,en,hv,we,w2,w5,lf,xf,bad,gdiv,cdiv,first,dbl,csplit2,csplit3]
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[gdiv,trp,csplit2]
        ·linarith only[un,ut,nb,so,ii,hiv,stepD,we,au,lf,xf,bad,cm,isrc,first,trp,csplit0]
        ·linarith only[un,ut,nb,so,ii,hiv,we,au,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit2]
        ·linarith only[un,ut,nb,so,ii,en,we,w2,au,bad,cm,isrc,first,trp]
        ·rcases lt_or_ge ((g/128)) (4) with csplit1|csplit1
         ·linarith only[un,ut,ii,w2,w5,uv,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit1]
         ·linarith only[un,ut,nb,so,ii,hiv,stepD,we,au,lf,xf,bad,gdiv,cm,isrc,first,csplit1,csplit0]
    ·linarith only[un,ut,nb,so,ii,an,en,stepD,we,w2,lf,xf,bad,cm,isrc,first,csplit0]

theorem ratedG128x72 : Eligible53 .g 128 ⟨1000001000,1000001000,-2780292443,621109394,769037237,-1390146351,-378890646,0,29070734,1780293063,0,10000000000,-411799572,0,37346038,1953124,28506261⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 rw[if_neg (by decide)]
 exact ⟨ratedG128x72_zero,ratedG128x72_far,ratedG128x72_near,ratedG128x72_main⟩

private theorem ratedG256x72_zero:
 ∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 256 H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Mode53.g.zero H (k-r+w) z L xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-2786754467,620591927,772785716,-1393377363,-379408113,0,31418270,2786755087,0,10000000000,-415327184,0,39349647,1744877,28077141⟩ : Line53) k r e w a 0 c b v i p T u z L xT yT 0:=by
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
  change Zero45 _ _ _ _ _ at cost
  unfold Zero45 at cost
  have gap:e≤0∨w+1≤r:=by clear * - g0 en eu;omega
  have zeroC:k-r+w=0∧0≤L∧0≤xT∧0≤yT∨4*(k-r+w)=256∧ -1024≤yT∨4*(k-r+w)=512∧ -2048≤yT∨768≤4*(k-r+w)∧ -3072≤yT∨4*(k-r+w)≤ -256∧3*4*(k-r+w)≤yT:=by clear * - cost;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2786754467)*v+(620591927)*k+(772785716)*(r-u)+(-1393377363)*e+(-379408113)*(w-u)+(31418270)*c+(10000000000)*T+(39349647)*L+(1744877)*xT+(28077141)*yT):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,nb,so,ii,hs,cz,gap,bad,ezr,erz,zeroC]
   ·linarith only[un,ut,ii,nv,cz,gap,bad,ezr,erz,zeroC]
  ·linarith only[un,ut,ii,nv,rn,cz,lf,xf,bad,ezr,erz,zeroC]
  ·linarith only[un,ut,ii,nv,rn,cz,lf,xf,bad,ezr,erz,zeroC]
  ·linarith only[un,ut,ii,nv,rn,cz,lf,xf,bad,ezr,erz,zeroC]
  ·linarith only[un,ut,nb,so,ii,cz,lf,xf,bad,ez,kz,kwz,zeroC]

private theorem ratedG256x72_far:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 256 H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  Mode53.g.far H (k-r+w) G a k r w i xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-2786754467,620591927,772785716,-1393377363,-379408113,0,31418270,2786755087,0,10000000000,-415327184,0,39349647,1744877,28077141⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  unfold Far45 at fyp
  have step:=h.step gh
  have gdiv:g=256*(g/256):=by clear * - hg;omega
  have fy:4*(k-r+w)≤0∧ -3072+3*4*(k-r+w)≤yT∨4*(k-r+w)=256∧ -3072≤yT∨512≤4*(k-r+w)∧4*(k-r+w)≤1024∧3*4*(k-r+w)-3840≤yT∨1280≤4*(k-r+w)∧4*(k-r+w)≤1536∧ -1024≤yT∨1792≤4*(k-r+w)∧ -3072≤yT:=by clear * - fyp;omega
  have fz:512≤g∨4*(k-r+w)≤255∨257≤4*(k-r+w)∨0≤xT:=by clear * - fzp step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2786754467)*v+(620591927)*k+(772785716)*(r-u)+(-1393377363)*e+(-379408113)*(w-u)+(31418270)*c+(2786755087)*e+(10000000000)*T+(-415327184)*g+(39349647)*L+(1744877)*xT+(28077141)*yT):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fy with fy|fy|fy|fy|fy
   ·linarith only[un,ut,nb,so,ii,hiv,ki,cz,isrc,lf,xf,bad,gh,ff,fy]
   ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,lf,xf,bad,gh,ff,fy]
   ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,lf,xf,bad,gh,ff,fy]
   ·linarith only[un,ut,ii,hiv,cz,we,isrc,lf,xf,bad,gh,ff,fy]
   ·linarith only[un,ut,ii,hiv,cz,we,isrc,lf,xf,bad,gh,ff,fy]
  ·rcases fy with fy|fy|fy|fy|fy
   ·linarith only[un,ut,nb,so,ii,ki,an,en,cz,isrc,lf,xf,bad,gh,ff,fy]
   ·rcases fx with fx|fx|fx
    ·rcases fz with fz|fz|fz|fz
     ·linarith only[un,ut,nb,so,ii,an,en,isrc,lf,xf,bad,cm,ff,fx,fy,fz]
     ·linarith only[fy,fz]
     ·linarith only[fx,fz]
     ·rcases lt_or_ge (w) (231) with csplit0|csplit0
      ·linarith only[un,ut,ii,an,cz,isrc,au,lf,bad,gh,ff,fy,fz,csplit0]
      ·rcases lt_or_ge ((g/256)) (2) with csplit1|csplit1
       ·rcases lt_or_ge (i) (1) with csplit2|csplit2
        ·rcases lt_or_ge (k) (116) with csplit3|csplit3
         ·linarith only[nb,so,nv,csplit0,csplit2,csplit3]
         ·linarith only[un,ut,nb,so,ii,isrc,lf,bad,gdiv,cm,fx,fy,fz,csplit0,csplit1,csplit3]
        ·linarith only[un,ut,nb,so,nv,an,cz,isrc,lf,bad,ff,fx,fy,fz,csplit0,csplit2]
       ·linarith only[un,ut,nb,so,ii,an,en,isrc,lf,bad,gdiv,cm,ff,fx,fy,fz,csplit1]
    ·linarith only[fx,fy]
    ·linarith only[fx,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[fx,fy]
    ·linarith only[un,ut,nb,so,ii,an,en,cz,isrc,xf,bad,gh,ff,fx,fy]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,lf,xf,bad,cm,ff,fx,fy]
   ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,lf,xf,bad,cm,ff,fy]
   ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,lf,xf,bad,cm,ff,fy]

private theorem ratedG256x72_near:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 256 H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near Mode53.g.spec G H a r w i L xT yT → 0≤Line53.price (⟨1000001000,1000001000,-2786754467,620591927,772785716,-1393377363,-379408113,0,31418270,2786755087,0,10000000000,-415327184,0,39349647,1744877,28077141⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  simp only[Mode53.spec,gSpec45] at my0 mz0
  have step:=h.step gh
  have mg:M≤4*g-256∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=256∨ -768+3*M≤yT:=by clear * - my0;omega
  have mz:512≤g∨M≤256∧ -1280≤yT∨M≤512∧512≤L∧0≤xT∧512≤yT∨M≤768∧512≤L∧256≤xT∧2304≤yT∨1024≤L∧768≤xT∧2304≤yT:=by
   rcases step with q|q
   ·exact .inr (mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2786754467)*v+(620591927)*k+(772785716)*(r-u)+(-1393377363)*e+(-379408113)*(w-u)+(31418270)*c+(2786755087)*e+(10000000000)*T+(-415327184)*g+(39349647)*L+(1744877)*xT+(28077141)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[un,ut,nb,so,ii,an,en,isrc,bad,cm,nw,nl,nm,ml,mx,my,mz]
   ·linarith only[un,ut,nb,so,ii,an,en,cz,isrc,bad,gh,nw,nm,ml,mx,mz]
   ·linarith only[un,ut,nb,so,ii,an,en,cz,isrc,bad,gh,nw,nm,mx,mz]
   ·linarith only[un,ut,nb,so,ii,an,en,cz,isrc,bad,gh,nw,nm,ml,mx,mz]
   ·rcases my with my|my
    ·linarith only[un,ut,nb,so,ii,rn,an,en,isrc,bad,cm,nw,nm,ml,mx,my,mz]
    ·linarith only[un,ut,nb,so,ii,an,en,cz,isrc,bad,gh,nw,nm,ml,my,mz]
  ·rcases mg with mg|mg
   ·rcases my with my|my
    ·rcases mz with mz|mz|mz|mz|mz
     ·linarith only[my,mz]
     ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,bad,gh,nw,nm,ml,mx,mz]
     ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,bad,gh,nw,nm,mx,mz]
     ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,bad,nw,nm,ml,mx,mg,mz]
     ·linarith only[un,ut,nb,so,ii,hiv,isrc,bad,cm,nw,nm,mg,my,mz]
    ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,bad,gh,nw,nm,ml,mx,mg,my]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[un,ut,nb,so,ii,hiv,rn,isrc,bad,cm,nw,nm,mx,mg,my,mz]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·rcases my with my|my
     ·linarith only[un,ut,nb,so,ii,rn,isrc,ue,bad,cm,nw,mg,my,mz]
     ·linarith only[un,ut,nb,so,ii,rn,cz,isrc,ue,bad,nw,nm,mg,my,mz]

private theorem ratedG256x72_main:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 256 H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → Mode53.g.main H (k-r+w) G L xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-2786754467,620591927,772785716,-1393377363,-379408113,0,31418270,2786755087,0,10000000000,-415327184,0,39349647,1744877,28077141⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have lit:=h.pay.litH (by have := h.q.hH;omega) hw we
  unfold Light54.SH Light54.HighLimit at lit
  have mp:=h.pay.mid (by have := h.q.hH;omega)
  have dp:=h.pay.direct (by have := h.q.hH;omega)
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  change g=256 → 7*256≤4*(k-r+w) → (4*(k-r+w)=7*256 ∧ -8*256≤yT)∨8*256≤4*(k-r+w) at se
  simp only[Mode53.spec,gSpec45] at rest
  unfold Main at one
  simp only[Mode53.spec,gSpec45] at one
  have step:=h.step gh
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have stepD:k-r+w=64*((k-r+w)/64):=by clear * - div;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have gdiv:g=256*(g/256):=by clear * - hg;omega
  have cdiv:c=512*(c/512)∧c≤g:=by clear * - hg cg;omega
  have first:g=256∨ -768≤yT:=by clear * - rest step;omega
  have dbl:g≤256∨768≤g∨4*(k-r+w)≤2304∨4*(k-r+w)=2560∧0≤L∨2816≤4*(k-r+w):=by clear * - hb2 hg;omega
  have trp:g≤512∨1024≤g∨4*(k-r+w)≤3840∨4*(k-r+w)=4096∧0≤L∧ -256≤xT∨4352≤4*(k-r+w):=by clear * - hb3 hg;omega
  have ma:512≤g∨4*(k-r+w)=0∧0≤L∧ -256≤xT∧ -3072≤yT∨4*(k-r+w)=256∧0≤xT∧ -3072≤yT∨4*(k-r+w)=512∧0≤L∧ -2304≤yT∨4*(k-r+w)=768∧ -1536≤yT∨4*(k-r+w)=1024∧0≤L∧ -256≤xT∧ -768≤yT∨4*(k-r+w)=1280∧0≤xT∧0≤yT∨4*(k-r+w)=1536∧0≤L∧ -1024≤yT∨4*(k-r+w)=1792∧ -2048≤yT∨2048≤4*(k-r+w)∧ -3072≤yT:=by
   rcases step with q|q
   ·right
    have vals: 4*(k-r+w)=0∧0≤L∧ -256≤xT∧ -3072≤yT ∨ 4*(k-r+w)=256∧0≤xT∧ -3072≤yT ∨ 4*(k-r+w)=512∧0≤L∧ -2304≤yT ∨ 4*(k-r+w)=768∧ -1536≤yT ∨ 4*(k-r+w)=1024∧0≤L∧ -256≤xT∧ -768≤yT ∨ 4*(k-r+w)=1280∧0≤xT∧0≤yT ∨ 4*(k-r+w)=1536∧0≤L∧ -1024≤yT ∨ 7*256≤4*(k-r+w)∧ -12*256≤yT := by
     have hv:=one q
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
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2786754467)*v+(620591927)*k+(772785716)*(r-u)+(-1393377363)*e+(-379408113)*(w-u)+(31418270)*c+(2786755087)*e+(10000000000)*T+(-415327184)*g+(39349647)*L+(1744877)*xT+(28077141)*yT):=by clear * - contra;omega
  rcases lt_or_ge ((g/256)) (2) with csplit15|csplit15
  ·rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
   ·rcases first with first|first
    ·linarith only[first,ma]
    ·rcases lt_or_ge (((k-r+w)/64)) (22) with csplit0|csplit0
     ·rcases dbl with dbl|dbl|dbl|dbl|dbl
      ·linarith only[dbl,ma]
      ·rcases trp with trp|trp|trp|trp|trp
       ·linarith only[dbl,trp]
       ·linarith only[un,ut,nb,so,ii,en,stepD,we,au,lf,xf,bad,cm,isrc,first,trp,csplit0]
       ·linarith only[un,ut,nb,so,ii,en,we,au,lf,xf,bad,cm,isrc,first,dbl,trp]
       ·linarith only[un,ut,nb,so,ii,en,we,w2,au,bad,cm,isrc,first,trp]
       ·rcases lt_or_ge ((g/256)) (4) with csplit1|csplit1
        ·linarith only[un,ut,ii,en,w2,w5,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit1]
        ·linarith only[un,ut,nb,so,ii,en,stepD,we,au,lf,xf,bad,gdiv,cm,isrc,first,csplit1,csplit0]
      ·linarith only[un,ut,nb,so,ii,en,we,au,lf,xf,bad,cm,isrc,first,dbl,ma]
      ·linarith only[un,ut,nb,so,ii,en,we,au,xf,bad,cm,isrc,first,dbl,ma]
      ·rcases lt_or_ge ((g/256)) (3) with csplit2|csplit2
       ·rcases lt_or_ge ((c/512)) (1) with csplit3|csplit3
        ·linarith only[cm,cdiv,ma,csplit3]
        ·linarith only[un,ut,ii,en,w2,w5,lf,xf,bad,gdiv,cdiv,isrc,first,dbl,csplit2,csplit3]
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[gdiv,trp,csplit2]
        ·linarith only[un,ut,nb,so,ii,en,stepD,we,au,lf,xf,bad,cm,isrc,first,trp,csplit0]
        ·linarith only[un,ut,nb,so,ii,en,we,au,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit2]
        ·linarith only[un,ut,nb,so,ii,en,we,w2,au,bad,cm,isrc,first,trp]
        ·rcases lt_or_ge ((g/256)) (4) with csplit1|csplit1
         ·linarith only[un,ut,ii,en,w2,w5,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit1]
         ·linarith only[un,ut,nb,so,ii,en,stepD,we,au,lf,xf,bad,gdiv,cm,isrc,first,csplit1,csplit0]
     ·linarith only[un,ut,nb,so,ii,an,en,stepD,we,w2,lf,xf,bad,cm,isrc,first,csplit0]
   ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
   ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
   ·linarith only[un,ut,nb,so,an,en,cz,wh,we,xf,bad,gh,isrc,ma]
   ·rcases lt_or_ge (w) (282) with csplit4|csplit4
    ·rcases lt_or_ge (((r-e)/2)) (116) with csplit5|csplit5
     ·linarith only[un,ut,ii,an,cz,stepR,we,au,lf,xf,bad,gh,ma,csplit4,csplit5]
     ·linarith only[un,ut,ii,an,stepR,we,au,lf,xf,bad,cm,isrc,ma,csplit4,csplit5]
    ·rcases first with first|first
     ·rcases lt_or_ge (((r-e)/2)) (115) with csplit12|csplit12
      ·rcases lt_or_ge (k) (140) with csplit9|csplit9
       ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit9]
       ·linarith only[an,eu,stepR,we,gh,ma,csplit9,csplit12]
      ·rcases lt_or_ge (i) (1) with csplit6|csplit6
       ·rcases lt_or_ge (((r-e)/2)) (116) with csplit5|csplit5
        ·linarith only[un,ut,nb,so,nv,stepR,lf,xf,bad,cm,first,ma,csplit4,csplit6,csplit5]
        ·rcases lt_or_ge (w) (283) with csplit7|csplit7
         ·linarith only[un,ut,ii,en,stepR,lf,xf,bad,cm,isrc,first,ma,csplit5,csplit7]
         ·rcases lt_or_ge (k) (142) with csplit8|csplit8
          ·linarith only[nb,so,nv,csplit6,csplit7,csplit8]
          ·linarith only[un,ut,nb,so,ii,lf,xf,bad,cm,isrc,first,ma,csplit7,csplit8]
       ·linarith only[un,ut,nb,so,nv,stepR,lf,xf,bad,cm,isrc,first,ma,csplit6,csplit12]
     ·linarith only[un,ut,nb,so,an,en,cz,we,lf,xf,bad,gh,isrc,first,ma,csplit4]
   ·linarith only[un,ut,nb,so,ii,en,cz,we,au,bad,gh,isrc,ma]
   ·rcases lt_or_ge (k) (167) with csplit13|csplit13
    ·rcases lt_or_ge (i) (1) with csplit6|csplit6
     ·linarith only[nb,so,nv,an,we,gh,ma,csplit13,csplit6]
     ·linarith only[un,ut,nb,so,nv,an,cz,we,lf,bad,gh,isrc,ma,csplit6]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (w) (333) with csplit14|csplit14
      ·linarith only[un,ut,ii,an,cz,hv,we,lf,bad,gh,isrc,ma,csplit14]
      ·linarith only[un,ut,ii,hv,lf,bad,gdiv,cm,isrc,ma,csplit13,csplit14,csplit15]
     ·linarith only[un,ut,nb,so,ii,cz,hv,we,au,lf,bad,gh,isrc,ma]
   ·rcases lt_or_ge (((r-e)/2)) (86) with csplit16|csplit16
    ·rcases lt_or_ge (i) (1) with csplit6|csplit6
     ·rcases lt_or_ge (e) (1) with csplit17|csplit17
      ·linarith only[nv,an,stepR,we,w2,gh,csplit16,csplit6,csplit17]
      ·linarith only[un,ut,ii,stepR,w2,w5,xf,bad,gdiv,cm,ma,csplit15,csplit16,csplit17]
     ·linarith only[un,ut,nv,w2,w5,xf,bad,gdiv,cm,isrc,ma,csplit15,csplit6]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (w) (343) with csplit18|csplit18
      ·linarith only[un,ut,ii,en,stepR,hv,xf,bad,gdiv,cm,ma,csplit15,csplit16,csplit18]
      ·rcases lt_or_ge (k) (214) with csplit19|csplit19
       ·linarith only[un,ut,nv,stepR,w5,xf,bad,gdiv,cm,isrc,ma,csplit15,csplit16,csplit19]
       ·linarith only[un,ut,ii,en,hv,xf,bad,gdiv,cm,ma,csplit15,csplit18,csplit19]
     ·linarith only[un,ut,ii,en,stepR,hv,we,xf,bad,gdiv,cm,isrc,ma,csplit15,csplit16]
   ·rcases lt_or_ge (((r-e)/2)) (86) with csplit16|csplit16
    ·linarith only[un,ut,nv,an,cz,stepR,we,w2,lf,xf,bad,cm,isrc,ma,csplit16]
    ·rcases hv with hv|hv
     ·linarith only[un,ut,ii,en,stepR,hv,w5,lf,xf,bad,gdiv,cm,ma,csplit15,csplit16]
     ·linarith only[un,ut,ii,en,stepR,hv,we,lf,xf,bad,gdiv,cm,isrc,ma,csplit15,csplit16]
   ·linarith only[un,ut,ii,en,w2,w5,lf,xf,bad,gdiv,cm,isrc,ma,csplit15]
  ·rcases first with first|first
   ·linarith only[gdiv,first,csplit15]
   ·rcases lt_or_ge (((k-r+w)/64)) (22) with csplit0|csplit0
    ·rcases dbl with dbl|dbl|dbl|dbl|dbl
     ·linarith only[gdiv,dbl,csplit15]
     ·rcases trp with trp|trp|trp|trp|trp
      ·linarith only[dbl,trp]
      ·linarith only[un,ut,nb,so,ii,en,stepD,we,au,lf,xf,bad,cm,isrc,first,trp,csplit0]
      ·linarith only[un,ut,nb,so,ii,en,we,au,lf,xf,bad,cm,isrc,first,dbl,trp]
      ·linarith only[un,ut,nb,so,ii,en,we,w2,au,bad,cm,isrc,first,trp]
      ·rcases lt_or_ge ((g/256)) (4) with csplit1|csplit1
       ·linarith only[un,ut,ii,en,w2,w5,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit1]
       ·linarith only[un,ut,nb,so,ii,en,stepD,we,au,lf,xf,bad,gdiv,cm,isrc,first,csplit1,csplit0]
     ·linarith only[un,ut,nb,so,ii,en,we,au,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit15]
     ·linarith only[un,ut,nb,so,ii,en,we,au,xf,bad,gdiv,cm,isrc,first,dbl,csplit15]
     ·rcases lt_or_ge ((g/256)) (3) with csplit2|csplit2
      ·rcases lt_or_ge ((c/512)) (1) with csplit3|csplit3
       ·linarith only[gdiv,cm,cdiv,csplit15,csplit3]
       ·linarith only[un,ut,ii,en,w2,w5,lf,xf,bad,gdiv,cdiv,isrc,first,dbl,csplit2,csplit3]
      ·rcases trp with trp|trp|trp|trp|trp
       ·linarith only[gdiv,trp,csplit2]
       ·linarith only[un,ut,nb,so,ii,en,stepD,we,au,lf,xf,bad,cm,isrc,first,trp,csplit0]
       ·linarith only[un,ut,nb,so,ii,en,we,au,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit2]
       ·linarith only[un,ut,nb,so,ii,en,we,w2,au,bad,cm,isrc,first,trp]
       ·rcases lt_or_ge ((g/256)) (4) with csplit1|csplit1
        ·linarith only[un,ut,ii,en,w2,w5,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit1]
        ·linarith only[un,ut,nb,so,ii,en,stepD,we,au,lf,xf,bad,gdiv,cm,isrc,first,csplit1,csplit0]
    ·linarith only[un,ut,nb,so,ii,an,en,stepD,we,w2,lf,xf,bad,cm,isrc,first,csplit0]

theorem ratedG256x72 : Eligible53 .g 256 ⟨1000001000,1000001000,-2786754467,620591927,772785716,-1393377363,-379408113,0,31418270,2786755087,0,10000000000,-415327184,0,39349647,1744877,28077141⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 rw[if_neg (by decide)]
 exact ⟨ratedG256x72_zero,ratedG256x72_far,ratedG256x72_near,ratedG256x72_main⟩

private theorem ratedG512x72_zero:
 ∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 512 H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Mode53.g.zero H (k-r+w) z L xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-2813212109,618779121,787827344,-1406606184,-381220919,0,28926936,2813212729,0,10000000000,-420385275,0,41327063,0,28341926⟩ : Line53) k r e w a 0 c b v i p T u z L xT yT 0:=by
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
  change Zero45 _ _ _ _ _ at cost
  unfold Zero45 at cost
  have gap:e≤0∨w+1≤r:=by clear * - g0 en eu;omega
  have zeroC:k-r+w=0∧0≤L∧0≤xT∧0≤yT∨4*(k-r+w)=512∧ -2048≤yT∨4*(k-r+w)=1024∧ -4096≤yT∨1536≤4*(k-r+w)∧ -6144≤yT∨4*(k-r+w)≤ -512∧3*4*(k-r+w)≤yT:=by clear * - cost;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2813212109)*v+(618779121)*k+(787827344)*(r-u)+(-1406606184)*e+(-381220919)*(w-u)+(28926936)*c+(10000000000)*T+(41327063)*L+(28341926)*yT):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases gap with gap|gap
   ·linarith only[un,ut,nb,so,ii,hs,cz,gap,bad,ezr,erz,zeroC]
   ·linarith only[un,ut,ii,nv,cz,gap,bad,ezr,erz,zeroC]
  ·linarith only[un,ut,ii,nv,rn,cz,lf,bad,ezr,erz,zeroC]
  ·linarith only[un,ut,ii,nv,rn,cz,lf,bad,ezr,erz,zeroC]
  ·linarith only[un,ut,ii,nv,rn,cz,lf,bad,ezr,erz,zeroC]
  ·linarith only[un,ut,nb,so,ii,cz,lf,bad,ez,kz,kwz,zeroC]

private theorem ratedG512x72_far:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 512 H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  Mode53.g.far H (k-r+w) G a k r w i xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-2813212109,618779121,787827344,-1406606184,-381220919,0,28926936,2813212729,0,10000000000,-420385275,0,41327063,0,28341926⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  unfold Far45 at fyp
  have step:=h.step gh
  have fy:4*(k-r+w)≤0∧ -6144+3*4*(k-r+w)≤yT∨4*(k-r+w)=512∧ -6144≤yT∨1024≤4*(k-r+w)∧4*(k-r+w)≤2048∧3*4*(k-r+w)-7680≤yT∨2560≤4*(k-r+w)∧4*(k-r+w)≤3072∧ -2048≤yT∨3584≤4*(k-r+w)∧ -6144≤yT:=by clear * - fyp;omega
  have fz:1024≤g∨4*(k-r+w)≤511∨513≤4*(k-r+w)∨0≤xT:=by clear * - fzp step;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2813212109)*v+(618779121)*k+(787827344)*(r-u)+(-1406606184)*e+(-381220919)*(w-u)+(28926936)*c+(2813212729)*e+(10000000000)*T+(-420385275)*g+(41327063)*L+(28341926)*yT):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fy with fy|fy|fy|fy|fy
   ·linarith only[un,ut,nb,so,ii,hiv,ki,cz,isrc,lf,bad,gh,ff,fy]
   ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,lf,bad,gh,ff,fy]
   ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,lf,bad,gh,ff,fy]
   ·linarith only[un,ut,ii,hiv,cz,we,isrc,lf,bad,gh,ff,fy]
   ·linarith only[un,ut,ii,hiv,cz,we,isrc,lf,bad,gh,ff,fy]
  ·rcases fy with fy|fy|fy|fy|fy
   ·linarith only[un,ut,nb,so,ii,an,en,cz,isrc,lf,bad,gh,ff,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[un,ut,nb,so,ii,an,en,cz,isrc,lf,bad,gh,ff,fx,fy]
    ·linarith only[fx,fy]
    ·linarith only[fx,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[fx,fy]
    ·linarith only[un,ut,nb,so,ii,an,en,cz,isrc,bad,gh,ff,fx,fy]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,lf,bad,cm,ff,fx,fy]
   ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,lf,bad,cm,ff,fy]
   ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,lf,bad,cm,ff,fy]

private theorem ratedG512x72_near:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 512 H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near Mode53.g.spec G H a r w i L xT yT → 0≤Line53.price (⟨1000001000,1000001000,-2813212109,618779121,787827344,-1406606184,-381220919,0,28926936,2813212729,0,10000000000,-420385275,0,41327063,0,28341926⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  simp only[Mode53.spec,gSpec45] at my0 mz0
  have step:=h.step gh
  have mg:M≤4*g-512∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=512∨ -1536+3*M≤yT:=by clear * - my0;omega
  have mz:1024≤g∨M≤512∧ -2560≤yT∨M≤1024∧1024≤L∧0≤xT∧1024≤yT∨M≤1536∧1024≤L∧512≤xT∧4608≤yT∨2048≤L∧1536≤xT∧4608≤yT:=by
   rcases step with q|q
   ·exact .inr (mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2813212109)*v+(618779121)*k+(787827344)*(r-u)+(-1406606184)*e+(-381220919)*(w-u)+(28926936)*c+(2813212729)*e+(10000000000)*T+(-420385275)*g+(41327063)*L+(28341926)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[un,ut,nb,so,ii,an,en,isrc,bad,cm,nw,nl,nm,ml,my,mz]
   ·linarith only[un,ut,nb,so,ii,an,en,cz,isrc,bad,gh,nw,nm,ml,mz]
   ·linarith only[un,ut,nb,so,ii,an,en,cz,isrc,bad,gh,nw,nm,mz]
   ·linarith only[un,ut,nb,so,ii,an,en,cz,isrc,bad,gh,nw,nm,ml,mz]
   ·rcases my with my|my
    ·linarith only[un,ut,nb,so,ii,rn,an,en,isrc,bad,cm,nw,nm,ml,my,mz]
    ·linarith only[un,ut,nb,so,ii,an,en,cz,isrc,bad,gh,nw,nm,ml,my,mz]
  ·rcases mg with mg|mg
   ·rcases my with my|my
    ·rcases mz with mz|mz|mz|mz|mz
     ·linarith only[my,mz]
     ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,bad,gh,nw,nm,ml,mz]
     ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,bad,gh,nw,nm,mz]
     ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,bad,nw,nm,ml,mg,mz]
     ·linarith only[un,ut,nb,so,ii,hiv,isrc,bad,cm,nw,nm,mg,my,mz]
    ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,bad,gh,nw,nm,ml,mg,my]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[un,ut,nb,so,ii,hiv,rn,isrc,bad,cm,nw,nm,mg,my,mz]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·rcases my with my|my
     ·linarith only[un,ut,nb,so,ii,rn,isrc,ue,bad,cm,nw,mg,my,mz]
     ·linarith only[un,ut,nb,so,ii,rn,cz,isrc,ue,bad,nw,nm,mg,my,mz]

private theorem ratedG512x72_main:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 512 H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → Mode53.g.main H (k-r+w) G L xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-2813212109,618779121,787827344,-1406606184,-381220919,0,28926936,2813212729,0,10000000000,-420385275,0,41327063,0,28341926⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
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
  have lit:=h.pay.litH (by have := h.q.hH;omega) hw we
  unfold Light54.SH Light54.HighLimit at lit
  have mp:=h.pay.mid (by have := h.q.hH;omega)
  have dp:=h.pay.direct (by have := h.q.hH;omega)
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  change g=512 → 7*512≤4*(k-r+w) → (4*(k-r+w)=7*512 ∧ -8*512≤yT)∨8*512≤4*(k-r+w) at se
  simp only[Mode53.spec,gSpec45] at rest
  unfold Main at one
  simp only[Mode53.spec,gSpec45] at one
  have step:=h.step gh
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have stepD:k-r+w=128*((k-r+w)/128):=by clear * - div;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have gdiv:g=512*(g/512):=by clear * - hg;omega
  have cdiv:c=1024*(c/1024)∧c≤g:=by clear * - hg cg;omega
  have first:g=512∨ -1536≤yT:=by clear * - rest step;omega
  have dbl:g≤512∨1536≤g∨4*(k-r+w)≤4608∨4*(k-r+w)=5120∧0≤L∨5632≤4*(k-r+w):=by clear * - hb2 hg;omega
  have trp:g≤1024∨2048≤g∨4*(k-r+w)≤7680∨4*(k-r+w)=8192∧0≤L∧ -512≤xT∨8704≤4*(k-r+w):=by clear * - hb3 hg;omega
  have ma:1024≤g∨4*(k-r+w)=0∧0≤L∧ -512≤xT∧ -6144≤yT∨4*(k-r+w)=512∧0≤xT∧ -6144≤yT∨4*(k-r+w)=1024∧0≤L∧ -4608≤yT∨4*(k-r+w)=1536∧ -3072≤yT∨4*(k-r+w)=2048∧0≤L∧ -512≤xT∧ -1536≤yT∨4*(k-r+w)=2560∧0≤xT∧0≤yT∨4*(k-r+w)=3072∧0≤L∧ -2048≤yT∨4*(k-r+w)=3584∧ -4096≤yT∨4096≤4*(k-r+w)∧ -6144≤yT:=by
   rcases step with q|q
   ·right
    have vals: 4*(k-r+w)=0∧0≤L∧ -512≤xT∧ -6144≤yT ∨ 4*(k-r+w)=512∧0≤xT∧ -6144≤yT ∨ 4*(k-r+w)=1024∧0≤L∧ -4608≤yT ∨ 4*(k-r+w)=1536∧ -3072≤yT ∨ 4*(k-r+w)=2048∧0≤L∧ -512≤xT∧ -1536≤yT ∨ 4*(k-r+w)=2560∧0≤xT∧0≤yT ∨ 4*(k-r+w)=3072∧0≤L∧ -2048≤yT ∨ 7*512≤4*(k-r+w)∧ -12*512≤yT := by
     have hv:=one q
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
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2813212109)*v+(618779121)*k+(787827344)*(r-u)+(-1406606184)*e+(-381220919)*(w-u)+(28926936)*c+(2813212729)*e+(10000000000)*T+(-420385275)*g+(41327063)*L+(28341926)*yT):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases first with first|first
   ·linarith only[first,ma]
   ·rcases lt_or_ge (((k-r+w)/128)) (22) with csplit0|csplit0
    ·rcases dbl with dbl|dbl|dbl|dbl|dbl
     ·linarith only[dbl,ma]
     ·rcases trp with trp|trp|trp|trp|trp
      ·linarith only[dbl,trp]
      ·linarith only[un,ut,nb,so,ii,en,stepD,we,au,lf,bad,cm,isrc,first,trp,csplit0]
      ·linarith only[un,ut,nb,so,ii,en,we,au,lf,bad,cm,isrc,first,dbl,trp]
      ·linarith only[un,ut,nb,so,ii,en,we,w2,au,bad,cm,isrc,first,trp]
      ·rcases lt_or_ge ((g/512)) (4) with csplit1|csplit1
       ·linarith only[un,ut,ii,en,w2,w5,lf,bad,gdiv,cm,isrc,first,trp,csplit1]
       ·linarith only[un,ut,nb,so,ii,en,stepD,we,au,lf,bad,gdiv,cm,isrc,first,csplit1,csplit0]
     ·linarith only[un,ut,nb,so,ii,en,we,au,lf,bad,cm,isrc,first,dbl,ma]
     ·linarith only[un,ut,nb,so,ii,en,we,au,bad,cm,isrc,first,dbl,ma]
     ·rcases lt_or_ge ((g/512)) (3) with csplit2|csplit2
      ·rcases lt_or_ge ((c/1024)) (1) with csplit3|csplit3
       ·linarith only[cm,cdiv,ma,csplit3]
       ·linarith only[un,ut,ii,en,w2,w5,lf,bad,gdiv,cdiv,isrc,first,dbl,csplit2,csplit3]
      ·rcases trp with trp|trp|trp|trp|trp
       ·linarith only[gdiv,trp,csplit2]
       ·linarith only[un,ut,nb,so,ii,en,stepD,we,au,lf,bad,cm,isrc,first,trp,csplit0]
       ·linarith only[un,ut,nb,so,ii,en,we,au,lf,bad,gdiv,cm,isrc,first,trp,csplit2]
       ·linarith only[un,ut,nb,so,ii,en,we,w2,au,bad,cm,isrc,first,trp]
       ·rcases lt_or_ge ((g/512)) (4) with csplit1|csplit1
        ·linarith only[un,ut,ii,en,w2,w5,lf,bad,gdiv,cm,isrc,first,trp,csplit1]
        ·linarith only[un,ut,nb,so,ii,en,stepD,we,au,lf,bad,gdiv,cm,isrc,first,csplit1,csplit0]
    ·linarith only[un,ut,nb,so,ii,an,en,stepD,we,w2,lf,bad,cm,isrc,first,csplit0]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[un,ut,nb,so,ii,en,cz,we,au,bad,gh,isrc,ma]
  ·rcases lt_or_ge (k) (282) with csplit4|csplit4
   ·rcases lt_or_ge (i) (1) with csplit5|csplit5
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit4,csplit5]
    ·linarith only[un,ut,nb,so,nv,an,cz,we,lf,bad,gh,isrc,ma,csplit5]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (((r-e)/2)) (231) with csplit6|csplit6
     ·linarith only[un,ut,ii,an,cz,stepR,hv,we,lf,bad,gh,ma,csplit4,csplit6]
     ·rcases first with first|first
      ·linarith only[un,ut,nb,so,ii,en,stepR,lf,bad,cm,isrc,first,ma,csplit6]
      ·linarith only[un,ut,nb,so,ii,an,en,cz,we,lf,bad,gh,isrc,first,ma]
    ·linarith only[un,ut,nb,so,ii,cz,hv,we,lf,bad,gh,isrc,ma]
  ·linarith only[un,ut,nb,so,ii,en,cz,we,au,bad,gh,isrc,ma]
  ·rcases lt_or_ge (w) (666) with csplit7|csplit7
   ·rcases lt_or_ge (((r-e)/2)) (180) with csplit8|csplit8
    ·linarith only[un,ut,ii,an,cz,stepR,we,au,lf,bad,gh,ma,csplit7,csplit8]
    ·linarith only[un,ut,ii,an,stepR,we,au,lf,bad,cm,isrc,ma,csplit7,csplit8]
   ·rcases lt_or_ge ((g/512)) (2) with csplit9|csplit9
    ·rcases lt_or_ge (((r-e)/2)) (179) with csplit15|csplit15
     ·rcases lt_or_ge (k) (332) with csplit12|csplit12
      ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit12]
      ·linarith only[an,eu,stepR,we,gh,ma,csplit12,csplit15]
     ·rcases lt_or_ge (i) (1) with csplit5|csplit5
      ·rcases lt_or_ge (((r-e)/2)) (180) with csplit8|csplit8
       ·linarith only[un,ut,nb,so,nv,stepR,lf,bad,gdiv,cm,ma,csplit7,csplit9,csplit5,csplit8]
       ·rcases lt_or_ge (w) (667) with csplit10|csplit10
        ·linarith only[un,ut,ii,en,stepR,lf,bad,gdiv,cm,isrc,ma,csplit9,csplit8,csplit10]
        ·rcases lt_or_ge (k) (334) with csplit11|csplit11
         ·linarith only[nb,so,nv,csplit5,csplit10,csplit11]
         ·linarith only[un,ut,nb,so,ii,lf,bad,gdiv,cm,isrc,ma,csplit9,csplit10,csplit11]
      ·linarith only[un,ut,nb,so,nv,stepR,lf,bad,gdiv,cm,isrc,ma,csplit9,csplit5,csplit15]
    ·linarith only[un,ut,nb,so,ii,an,en,we,lf,bad,gdiv,cm,isrc,ma,csplit9]
  ·rcases lt_or_ge ((g/512)) (2) with csplit9|csplit9
   ·rcases lt_or_ge (k) (427) with csplit18|csplit18
    ·rcases lt_or_ge (w) (684) with csplit16|csplit16
     ·linarith only[un,ut,nv,an,we,w2,bad,cm,isrc,ma,csplit16,csplit18]
     ·linarith only[un,ut,nv,w5,bad,gdiv,cm,isrc,ma,csplit9,csplit16,csplit18]
    ·rcases lt_or_ge (w) (684) with csplit16|csplit16
     ·rcases lt_or_ge (w) (683) with csplit17|csplit17
      ·linarith only[un,ut,ii,an,cz,we,au,bad,gh,isrc,ma,csplit17]
      ·rcases lt_or_ge (v) (1) with csplit19|csplit19
       ·linarith only[un,ut,ii,bad,gdiv,cm,isrc,ma,csplit9,csplit17,csplit18,csplit19]
       ·linarith only[un,ut,ii,we,w2,au,bad,cm,isrc,ma,csplit16,csplit19]
     ·rcases hv with hv|hv
      ·linarith only[un,ut,ii,en,hv,bad,gdiv,cm,ma,csplit9,csplit16,csplit18]
      ·linarith only[un,ut,nv,hv,we,w5,bad,gdiv,cm,isrc,ma,csplit9,csplit16]
   ·linarith only[un,ut,nb,so,ii,en,we,au,bad,gdiv,cm,isrc,ma,csplit9]
  ·rcases lt_or_ge ((g/512)) (2) with csplit9|csplit9
   ·rcases lt_or_ge (k) (555) with csplit20|csplit20
    ·rcases lt_or_ge (w) (684) with csplit16|csplit16
     ·linarith only[un,ut,nv,an,we,w2,lf,bad,cm,isrc,ma,csplit16,csplit20]
     ·linarith only[un,ut,nv,w5,lf,bad,gdiv,cm,isrc,ma,csplit9,csplit16,csplit20]
    ·rcases lt_or_ge (w) (684) with csplit16|csplit16
     ·rcases lt_or_ge (w) (683) with csplit17|csplit17
      ·linarith only[un,ut,ii,an,cz,we,au,lf,bad,gh,isrc,ma,csplit17]
      ·rcases lt_or_ge (v) (1) with csplit19|csplit19
       ·linarith only[un,ut,ii,lf,bad,gdiv,cm,isrc,ma,csplit9,csplit17,csplit20,csplit19]
       ·linarith only[un,ut,ii,we,w2,au,lf,bad,cm,isrc,ma,csplit16,csplit19]
     ·rcases hv with hv|hv
      ·linarith only[un,ut,ii,en,hv,lf,bad,gdiv,cm,ma,csplit9,csplit16,csplit20]
      ·linarith only[un,ut,nv,hv,we,w5,lf,bad,gdiv,cm,isrc,ma,csplit9,csplit16]
   ·linarith only[un,ut,nb,so,ii,en,we,au,lf,bad,gdiv,cm,isrc,ma,csplit9]
  ·rcases lt_or_ge ((g/512)) (2) with csplit9|csplit9
   ·linarith only[un,ut,ii,en,w2,w5,lf,bad,gdiv,cm,isrc,ma,csplit9]
   ·rcases first with first|first
    ·linarith only[un,ut,ii,en,w2,w5,lf,bad,cm,isrc,first,ma]
    ·rcases lt_or_ge (((k-r+w)/128)) (22) with csplit0|csplit0
     ·rcases dbl with dbl|dbl|dbl|dbl|dbl
      ·linarith only[un,ut,ii,en,w2,w5,lf,bad,cm,isrc,dbl,ma]
      ·rcases trp with trp|trp|trp|trp|trp
       ·linarith only[dbl,trp]
       ·linarith only[un,ut,nb,so,ii,en,stepD,we,au,lf,bad,cm,isrc,first,trp,csplit0]
       ·linarith only[un,ut,nb,so,ii,en,we,au,lf,bad,cm,isrc,first,dbl,trp]
       ·linarith only[un,ut,nb,so,ii,en,we,w2,au,bad,cm,isrc,first,trp]
       ·rcases lt_or_ge ((g/512)) (4) with csplit1|csplit1
        ·linarith only[un,ut,ii,en,w2,w5,lf,bad,gdiv,cm,isrc,first,trp,csplit1]
        ·linarith only[un,ut,nb,so,ii,en,stepD,we,au,lf,bad,gdiv,cm,isrc,first,csplit1,csplit0]
      ·linarith only[un,ut,nb,so,ii,en,we,au,lf,bad,gdiv,cm,isrc,first,dbl,csplit9]
      ·linarith only[un,ut,nb,so,ii,en,we,au,bad,gdiv,cm,isrc,first,dbl,csplit9]
      ·rcases lt_or_ge ((g/512)) (3) with csplit2|csplit2
       ·rcases lt_or_ge ((c/1024)) (1) with csplit3|csplit3
        ·linarith only[gdiv,cm,cdiv,csplit9,csplit3]
        ·linarith only[un,ut,ii,en,w2,w5,lf,bad,gdiv,cdiv,isrc,first,dbl,csplit2,csplit3]
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[gdiv,trp,csplit2]
        ·linarith only[un,ut,nb,so,ii,en,stepD,we,au,lf,bad,cm,isrc,first,trp,csplit0]
        ·linarith only[un,ut,nb,so,ii,en,we,au,lf,bad,gdiv,cm,isrc,first,trp,csplit2]
        ·linarith only[un,ut,nb,so,ii,en,we,w2,au,bad,cm,isrc,first,trp]
        ·rcases lt_or_ge ((g/512)) (4) with csplit1|csplit1
         ·linarith only[un,ut,ii,en,w2,w5,lf,bad,gdiv,cm,isrc,first,trp,csplit1]
         ·linarith only[un,ut,nb,so,ii,en,stepD,we,au,lf,bad,gdiv,cm,isrc,first,csplit1,csplit0]
     ·linarith only[un,ut,nb,so,ii,an,en,stepD,we,w2,lf,bad,cm,isrc,first,csplit0]

theorem ratedG512x72 : Eligible53 .g 512 ⟨1000001000,1000001000,-2813212109,618779121,787827344,-1406606184,-381220919,0,28926936,2813212729,0,10000000000,-420385275,0,41327063,0,28341926⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 rw[if_neg (by decide)]
 exact ⟨ratedG512x72_zero,ratedG512x72_far,ratedG512x72_near,ratedG512x72_main⟩

private theorem ratedA64x72_zero:
 ∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 64 H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Mode53.a.zero H (k-r+w) z L xT yT →
  0≤Line53.price (⟨1000001000,46811903,-3207473795,831655773,772081534,-650547930,-168344267,0,499324340,120,0,10000000000,-732135157,239675626,33236602,0,39945937⟩ : Line53) k r e w a 0 c b v i p T u z L xT yT 0:=by
  intro k r e w a H c b v i p T u z L xT yT h lev div zero cost
  norm_num[Level53] at lev
  subst H
  have zp:=h.cz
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
  obtain ⟨ez,ezr,erz,kz,kwz,tight,_⟩:=h.noG zero
  obtain ⟨s0,hz,g0,n0,v0⟩:=zero
  have z0:=h.pay.zero rfl
  have za0:=h.pay.litZ rfl
  unfold Light54.SZ at za0
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have vc2:v≤0∨0≤w∨1≤k+w:=by clear * - v0 hiv nv ii;omega
  have zeroC:=cost
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(46811903)*b+(-3207473795)*v+(831655773)*k+(772081534)*(r-u)+(-650547930)*e+(-168344267)*(w-u)+(499324340)*c+(10000000000)*T+(239675626)*z+(33236602)*L+(39945937)*yT):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·rcases lt_or_ge (i) (1) with csplit0|csplit0
   ·linarith only[un,ut,bi,so,rn,en,cz,bad,zeroC,zp,ezr,csplit0]
   ·rcases lt_or_ge (b) (1) with csplit1|csplit1
    ·linarith only[un,ut,so,rn,en,cz,bad,zeroC,zp,ezr,csplit0,csplit1]
    ·rcases lt_or_ge (w) (1) with csplit2|csplit2
     ·linarith only[un,ut,bi,rn,en,cz,bad,zeroC,zp,ezr,csplit0,csplit2]
     ·rcases lt_or_ge (k) (0) with csplit3|csplit3
      ·linarith only[so,nv,hiv,csplit1,csplit2,csplit3]
      ·linarith only[un,ut,bi,hiv,cz,bad,zeroC,zp,ez,csplit0,csplit2,csplit3]
  ·rcases lt_or_ge (w) (1) with csplit2|csplit2
   ·linarith only[un,ut,bi,so,rn,en,cz,bad,zeroC,ezr,csplit2]
   ·rcases lt_or_ge (k) (0) with csplit3|csplit3
    ·linarith only[un,ut,so,nv,rn,en,cz,bad,zeroC,ez,csplit2,csplit3]
    ·linarith only[un,ut,bi,so,hiv,cz,bad,zeroC,ez,csplit2,csplit3]
  ·linarith only[un,ut,bi,hiv,rn,en,cz,lf,bad,zeroC,zp,ezr,erz]
  ·linarith only[un,ut,bi,hiv,rn,en,cz,lf,bad,zeroC,ezr,erz]
  ·linarith only[un,ut,bi,hiv,rn,en,cz,lf,bad,zeroC,zp,ezr,erz]
  ·rcases lt_or_ge (((r-e)/2)) (8) with csplit4|csplit4
   ·linarith only[nv,stepR,zeroC,ez,kwz,csplit4]
   ·rcases vc2 with vc2|vc2|vc2
    ·rcases lt_or_ge (w) (1) with csplit2|csplit2
     ·linarith only[un,ut,bi,so,en,cz,stepR,vc2,lf,bad,zeroC,zp,csplit4,csplit2]
     ·rcases lt_or_ge (k) (0) with csplit3|csplit3
      ·linarith only[un,ut,so,nv,hiv,cz,lf,bad,zeroC,zp,ez,csplit2,csplit3]
      ·linarith only[un,ut,bi,so,cz,vc2,lf,bad,zeroC,zp,ez,csplit2,csplit3]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (w) (1) with csplit2|csplit2
      ·linarith only[un,ut,bi,so,en,cz,stepR,hv,lf,bad,zeroC,zp,csplit4,csplit2]
      ·rcases lt_or_ge (k) (0) with csplit3|csplit3
       ·linarith only[un,ut,so,nv,hiv,cz,lf,bad,zeroC,zp,ez,csplit2,csplit3]
       ·linarith only[un,ut,bi,so,cz,hv,lf,bad,zeroC,zp,ez,csplit2,csplit3]
     ·linarith only[un,ut,bi,so,hiv,cz,hv,vc2,lf,bad,zeroC,zp,ez]
    ·rcases lt_or_ge (((r-e)/2)) (9) with csplit5|csplit5
     ·linarith only[un,ut,bi,so,ii,cz,stepR,vc2,lf,bad,zeroC,zp,ez,csplit5]
     ·linarith only[un,ut,bi,ii,hiv,cz,stepR,lf,bad,zeroC,zp,ez,kz,csplit5]
  ·linarith only[un,ut,bi,so,hiv,cz,lf,bad,zeroC,ez,kz,kwz]
  ·linarith only[un,ut,bi,so,hiv,cz,lf,bad,zeroC,zp,ez,kz,kwz]

private theorem ratedA64x72_far:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 64 H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  Mode53.a.far H (k-r+w) G a k r w i xT yT →
  0≤Line53.price (⟨1000001000,46811903,-3207473795,831655773,772081534,-650547930,-168344267,0,499324340,120,0,10000000000,-732135157,239675626,33236602,0,39945937⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
  intro k r e w a H g c b v i p T u z L xT yT h lev div gh isrc we ff fx cost
  norm_num[Level53] at lev
  subst H
  have zp:=h.cz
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
  simp only[Mode53.far,Mode53.spec] at cost
  have bucket:=h.bucket gh
  have fy:-6*64≤yT∨ -6*64+0*4*(k-r+w)≤yT:=by clear * - cost;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(46811903)*b+(-3207473795)*v+(831655773)*k+(772081534)*(r-u)+(-650547930)*e+(-168344267)*(w-u)+(499324340)*c+(120)*e+(10000000000)*T+(-732135157)*g+(239675626)*z+(33236602)*L+(39945937)*yT):=by clear * - contra;omega
  rcases fy with fy|fy
  ·rcases ff with ff|ff
   ·linarith only[un,ut,bi,so,ii,hiv,ki,eu,cz,lf,bad,gh,ff,fy,zp]
   ·rcases fx with fx|fx|fx
    ·linarith only[un,ut,bi,so,hiv,an,eu,cz,au,lf,bad,gh,ff,fx,fy,zp]
    ·linarith only[un,ut,bi,so,hiv,eu,cz,we,au,bad,gh,ff,fx,fy,zp]
    ·linarith only[un,ut,bi,ii,hiv,eu,cz,we,au,lf,bad,cm,ff,fx,fy,zp]
  ·rcases ff with ff|ff
   ·linarith only[un,ut,bi,so,ii,hiv,ki,eu,cz,lf,bad,gh,ff,fy,zp]
   ·rcases fx with fx|fx|fx
    ·linarith only[un,ut,bi,so,hiv,an,eu,cz,au,lf,bad,gh,ff,fx,fy,zp]
    ·linarith only[un,ut,bi,so,hiv,eu,cz,we,au,bad,gh,ff,fx,fy,zp]
    ·linarith only[un,ut,bi,ii,hiv,eu,cz,we,au,lf,bad,cm,ff,fx,fy,zp]

private theorem ratedA64x72_near:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 64 H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near Mode53.a.spec G H a r w i L xT yT → 0≤Line53.price (⟨1000001000,46811903,-3207473795,831655773,772081534,-650547930,-168344267,0,499324340,120,0,10000000000,-732135157,239675626,33236602,0,39945937⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
  intro k r e w a H g c b v i p T u z L xT yT h lev gh isrc nk nw nr nl nx cost
  norm_num[Level53] at lev
  subst H
  have zp:=h.cz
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
  simp only[Mode53.spec] at my0 mz0
  have step:=h.step gh
  have bucket:=h.bucket gh
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have gdiv:g=64*(g/64):=by clear * - hg;omega
  have cdiv:c=128*(c/128)∧c≤g:=by clear * - hg cg;omega
  have nv2:v≤0∨2≤r:=by clear * - nr nv hiv ii;omega
  have mg:M≤4*g-64∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=64∨ -4*64+2*M≤yT:=by clear * - my0;omega
  have mz:2*64≤g∨M≤64∧ -2*64≤yT∨M≤2*64∧2*64≤L∧0≤xT∧0*64≤yT∨M≤3*64∧2*64≤L∧64≤xT∧7*64≤yT∨4*64≤L∧3*64≤xT∧15*64≤yT:=by
   rcases step with q|q
   ·exact .inr (mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(46811903)*b+(-3207473795)*v+(831655773)*k+(772081534)*(r-u)+(-650547930)*e+(-168344267)*(w-u)+(499324340)*c+(120)*e+(10000000000)*T+(-732135157)*g+(239675626)*z+(33236602)*L+(39945937)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[un,ut,bi,so,hiv,rn,an,eu,au,bad,cm,nw,nm,ml,my,mz,zp]
   ·linarith only[un,ut,bi,so,hiv,an,eu,cz,au,bad,gh,nk,nm,ml,mz,zp]
   ·linarith only[un,ut,bi,so,hiv,an,eu,cz,au,bad,gh,nk,nm,mz,zp]
   ·rcases mg with mg|mg
    ·linarith only[un,ut,bi,so,hiv,an,eu,cz,au,bad,nw,nm,ml,mg,mz,zp]
    ·linarith only[gh,mg,mz]
   ·linarith only[un,ut,bi,so,ii,hiv,cz,isrc,au,ue,bad,cm,nk,nm,ml,mz,zp]
  ·rcases lt_or_ge (((r-e)/2)) (0) with csplit8|csplit8
   ·linarith only[rn,eu,stepR,csplit8]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·rcases mg with mg|mg
      ·linarith only[un,ut,bi,so,ii,hiv,eu,bad,cm,nk,nm,ml,mg,my,mz,zp]
      ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
       ·linarith only[cm,cdiv,mz,csplit0]
       ·rcases lt_or_ge ((g/64)) (3) with csplit1|csplit1
        ·linarith only[un,ut,bi,so,ii,hiv,isrc,ue,bad,gdiv,cdiv,nk,mg,my,zp,csplit0,csplit1]
        ·rcases lt_or_ge (i) (1) with csplit2|csplit2
         ·rcases hv with hv|hv
          ·linarith only[un,ut,bi,so,rn,hv,ue,bad,gdiv,cm,nk,mg,my,zp,csplit1,csplit2]
          ·rcases nv2 with nv2|nv2
           ·linarith only[un,ut,bi,eu,hv,ue,bad,gdiv,cm,nk,nv2,mg,my,zp,csplit1]
           ·rcases lt_or_ge (v) (1) with csplit3|csplit3
            ·linarith only[un,ut,bi,ii,eu,hv,bad,gdiv,cm,nk,nv2,mg,my,zp,csplit1,csplit3]
            ·rcases lt_or_ge (((r-e)/2)) (1) with csplit4|csplit4
             ·linarith only[eu,stepR,nv2,csplit4]
             ·linarith only[un,ut,bi,so,ii,hiv,stepR,isrc,bad,gdiv,cm,nk,mg,my,zp,csplit1,csplit4]
         ·rcases lt_or_ge (w) (1) with csplit5|csplit5
          ·linarith only[un,ut,bi,hiv,stepR,isrc,bad,gdiv,cm,nk,mg,my,zp,csplit1,csplit2,csplit5,csplit8]
          ·rcases lt_or_ge (k) (0) with csplit9|csplit9
           ·linarith only[nb,so,nv,hiv,stepR,isrc,nk,csplit9,csplit8]
           ·linarith only[un,ut,bi,hiv,eu,bad,gdiv,cm,nk,mg,my,zp,csplit1,csplit2,csplit5,csplit9]
    ·linarith only[un,ut,bi,so,ii,hiv,eu,cz,bad,gh,nk,nm,ml,mz,zp]
    ·linarith only[un,ut,bi,so,ii,hiv,eu,cz,bad,gh,nk,nm,mz,zp]
    ·linarith only[un,ut,bi,so,ii,hiv,eu,cz,bad,gh,nk,nm,ml,mz,zp]
    ·rcases mg with mg|mg
     ·rcases my with my|my
      ·linarith only[un,ut,bi,so,ii,hiv,eu,bad,cm,nk,nm,mg,my,mz,zp]
      ·linarith only[un,ut,bi,so,ii,hiv,eu,bad,cm,nk,nm,ml,mg,my,mz,zp]
     ·rcases lt_or_ge (i) (1) with csplit2|csplit2
      ·rcases hv with hv|hv
       ·rcases lt_or_ge ((g/64)) (2) with csplit10|csplit10
        ·linarith only[un,ut,bi,so,rn,hv,ue,bad,gdiv,cm,nk,mg,mz,zp,csplit2,csplit10]
        ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
         ·linarith only[gdiv,cm,cdiv,csplit10,csplit0]
         ·rcases my with my|my
          ·linarith only[gdiv,my,csplit10]
          ·linarith only[un,ut,bi,so,rn,hv,ue,bad,cm,cdiv,nk,mg,my,zp,csplit2,csplit0]
       ·rcases nv2 with nv2|nv2
        ·rcases lt_or_ge ((g/64)) (2) with csplit10|csplit10
         ·linarith only[un,ut,bi,eu,hv,ue,bad,gdiv,cm,nk,nv2,mg,mz,zp,csplit10]
         ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
          ·linarith only[gdiv,cm,cdiv,csplit10,csplit0]
          ·rcases my with my|my
           ·linarith only[gdiv,my,csplit10]
           ·linarith only[un,ut,bi,eu,hv,ue,bad,cm,cdiv,nk,nv2,mg,my,zp,csplit0]
        ·rcases lt_or_ge (((r-e)/2)) (1) with csplit4|csplit4
         ·linarith only[eu,stepR,nv2,csplit4]
         ·rcases lt_or_ge ((g/64)) (2) with csplit10|csplit10
          ·linarith only[un,ut,bi,so,ii,hiv,stepR,isrc,bad,gdiv,cm,nk,mg,mz,zp,csplit4,csplit10]
          ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
           ·linarith only[gdiv,cm,cdiv,csplit10,csplit0]
           ·rcases my with my|my
            ·linarith only[gdiv,my,csplit10]
            ·linarith only[un,ut,bi,so,ii,hiv,stepR,isrc,bad,cm,cdiv,nk,mg,my,zp,csplit4,csplit0]
      ·rcases lt_or_ge (w) (1) with csplit5|csplit5
       ·rcases lt_or_ge ((g/64)) (2) with csplit10|csplit10
        ·linarith only[un,ut,bi,hiv,stepR,isrc,bad,gdiv,cm,nk,mg,mz,zp,csplit2,csplit5,csplit8,csplit10]
        ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
         ·linarith only[gdiv,cm,cdiv,csplit10,csplit0]
         ·rcases my with my|my
          ·linarith only[gdiv,my,csplit10]
          ·linarith only[un,ut,bi,hiv,stepR,isrc,bad,cm,cdiv,nk,mg,my,zp,csplit2,csplit5,csplit8,csplit0]
       ·rcases lt_or_ge (k) (0) with csplit9|csplit9
        ·linarith only[nb,so,nv,hiv,stepR,isrc,nk,csplit9,csplit8]
        ·rcases lt_or_ge ((g/64)) (2) with csplit10|csplit10
         ·linarith only[un,ut,bi,hiv,eu,bad,gdiv,cm,nk,mg,mz,zp,csplit2,csplit5,csplit9,csplit10]
         ·rcases lt_or_ge ((c/128)) (1) with csplit0|csplit0
          ·linarith only[gdiv,cm,cdiv,csplit10,csplit0]
          ·rcases my with my|my
           ·linarith only[gdiv,my,csplit10]
           ·linarith only[un,ut,bi,hiv,eu,bad,cm,cdiv,nk,mg,my,zp,csplit2,csplit5,csplit9,csplit0]

private theorem ratedA64x72_main:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 64 H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → Mode53.a.main H (k-r+w) G L xT yT →
  0≤Line53.price (⟨1000001000,46811903,-3207473795,831655773,772081534,-650547930,-168344267,0,499324340,120,0,10000000000,-732135157,239675626,33236602,0,39945937⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
  intro k r e w a H g c b v i p T u z L xT yT h lev div high cost
  norm_num[Level53] at lev
  subst H
  have zp:=h.cz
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
  have lit:=h.pay.litH (by have := h.q.hH;omega) hw we
  unfold Light54.SH Light54.HighLimit at lit
  have mp:=h.pay.mid (by have := h.q.hH;omega)
  have dp:=h.pay.direct (by have := h.q.hH;omega)
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  simp only[Mode53.spec] at rest
  unfold Main at one
  simp only[Mode53.spec] at one
  have step:=h.step gh
  have bucket:=h.bucket gh
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have gdiv:g=64*(g/64):=by clear * - hg;omega
  have first:g=64∨ -4*64≤yT:=by clear * - rest step;omega
  have ma:2*64≤g∨4*(k-r+w)=0*64∧0≤L∧ -64≤xT∧ -6*64≤yT∨4*(k-r+w)=1*64∧0≤xT∧ -6*64≤yT∨4*(k-r+w)=2*64∧0≤L∧ -6*64≤yT∨4*(k-r+w)=3*64∧0*64≤yT∨4*(k-r+w)=4*64∧0≤L∧ -64≤xT∧3*64≤yT∨4*(k-r+w)=5*64∧0≤xT∧ -2*64≤yT∨4*(k-r+w)=6*64∧0≤L∧ -6*64≤yT∨7*64≤4*(k-r+w)∧ -6*64≤yT:=by
   rcases step with q|q
   ·right;have hv:=one q;norm_num at hv ⊢;exact hv
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(46811903)*b+(-3207473795)*v+(831655773)*k+(772081534)*(r-u)+(-650547930)*e+(-168344267)*(w-u)+(499324340)*c+(120)*e+(10000000000)*T+(-732135157)*g+(239675626)*z+(33236602)*L+(39945937)*yT):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases first with first|first
   ·linarith only[first,ma]
   ·linarith only[un,ut,bi,so,nv,hiv,an,eu,we,w2,lf,bad,cm,first,ma,zp]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[un,ut,bi,so,hiv,an,eu,cz,wh,we,bad,gh,ma,zp]
  ·linarith only[un,ut,bi,so,hiv,an,eu,cz,we,au,lf,bad,gh,ma,zp]
  ·linarith only[un,ut,bi,so,hiv,an,eu,cz,we,au,bad,gh,ma,zp]
  ·rcases lt_or_ge (w) (84) with csplit0|csplit0
   ·rcases hv with hv|hv
    ·linarith only[un,ut,bi,ii,an,eu,cz,hv,we,lf,bad,gh,ma,zp,csplit0]
    ·rcases lt_or_ge (k) (44) with csplit1|csplit1
     ·linarith only[hv,we,gh,ma,csplit1]
     ·linarith only[un,ut,bi,ii,hiv,eu,cz,we,au,lf,bad,cm,ma,zp,csplit1]
   ·rcases lt_or_ge ((g/64)) (2) with csplit2|csplit2
    ·linarith only[un,ut,bi,so,nv,hiv,eu,lf,bad,gdiv,cm,ma,zp,csplit0,csplit2]
    ·linarith only[un,ut,bi,so,hiv,an,eu,we,au,lf,bad,gdiv,cm,ma,zp,csplit2]
  ·rcases first with first|first
   ·rcases lt_or_ge (k) (53) with csplit4|csplit4
    ·rcases lt_or_ge (w) (87) with csplit3|csplit3
     ·linarith only[nv,hiv,w2,ma,csplit3,csplit4]
     ·linarith only[nv,hiv,w5,isrc,first,ma,csplit3,csplit4]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (i) (1) with csplit5|csplit5
      ·linarith only[un,ut,bi,eu,hv,w2,w5,bad,cm,first,ma,zp,csplit5]
      ·rcases lt_or_ge (w) (86) with csplit6|csplit6
       ·linarith only[un,ut,bi,an,eu,cz,hv,we,bad,gh,ma,zp,csplit5,csplit6]
       ·linarith only[un,ut,bi,eu,hv,bad,cm,first,ma,zp,csplit4,csplit5,csplit6]
     ·rcases lt_or_ge (v) (1) with csplit7|csplit7
      ·rcases lt_or_ge (i) (1) with csplit5|csplit5
       ·linarith only[un,ut,bi,eu,hv,we,w5,bad,cm,first,ma,zp,csplit7,csplit5]
       ·linarith only[un,ut,bi,eu,cz,hv,we,bad,cm,ma,zp,csplit4,csplit7,csplit5]
      ·linarith only[un,ut,bi,hiv,eu,hv,we,w2,bad,cm,first,ma,zp,csplit7]
   ·linarith only[un,ut,bi,so,nv,hiv,an,eu,we,w2,bad,cm,first,ma,zp]
  ·linarith only[un,ut,bi,so,nv,hiv,an,eu,we,w2,lf,bad,cm,ma,zp]

theorem ratedA64x72 : Eligible53 .a 64 ⟨1000001000,46811903,-3207473795,831655773,772081534,-650547930,-168344267,0,499324340,120,0,10000000000,-732135157,239675626,33236602,0,39945937⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 rw[if_neg (by decide)]
 exact ⟨ratedA64x72_zero,ratedA64x72_far,ratedA64x72_near,ratedA64x72_main⟩

private theorem ratedP64x72_zero:
 ∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 64 H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Mode53.p.zero H (k-r+w) z L xT yT →
  0≤Line53.price (⟨1000001000,1000,-2460431155,585431695,644784293,-1230215707,-414568345,500000000,85956355,3460431775,0,10000000000,-299909752,0,19222121,0,37170263⟩ : Line53) k r e w a 0 c b v i p T u z L xT yT 0:=by
  intro k r e w a H c b v i p T u z L xT yT h lev div zero cost
  norm_num[Level53] at lev
  subst H
  have zp:=h.cz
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
  obtain ⟨ez,ezr,erz,kz,kwz,tight,_⟩:=h.noG zero
  obtain ⟨s0,hz,g0,n0,v0⟩:=zero
  have z0:=h.pay.zero rfl
  have za0:=h.pay.litZ rfl
  unfold Light54.SZ at za0
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  have ax:2*(a/2)≤a∧a≤2*(a/2)+1:=by clear * - an;omega
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have stepD:k-r+w=16*((k-r+w)/16):=by clear * - div;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have source:i≤0∨e=0:=by clear * - s0 hiv nv ii;omega
  have gap:e≤0∨w+1≤r:=by clear * - g0 en eu;omega
  have vc:v≤0∨e=0∧2≤r∧w≤0:=by clear * - v0 hiv nv ii;omega
  have vc2:v≤0∨0≤w∨1≤k+w:=by clear * - v0 hiv nv ii;omega
  have zeroC:=cost
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000)*b+(-2460431155)*v+(585431695)*k+(644784293)*(r-u)+(-1230215707)*e+(-414568345)*(w-u)+(500000000)*(2*(a/2)+2*T-2*u)+(85956355)*c+(10000000000)*T+(19222121)*L+(37170263)*yT):=by clear * - contra;omega
  rcases lt_or_ge ((a/2)) (0) with csplit0|csplit0
  ·linarith only[an,ax,csplit0]
  ·rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
   ·rcases gap with gap|gap
    ·rcases lt_or_ge (i) (1) with csplit1|csplit1
     ·linarith only[un,ut,bi,so,nv,cz,gap,bad,zeroC,ezr,csplit0,csplit1]
     ·rcases lt_or_ge (b) (1) with csplit2|csplit2
      ·linarith only[un,ut,so,nv,cz,gap,bad,zeroC,ezr,erz,csplit0,csplit1,csplit2]
      ·rcases lt_or_ge (w) (1) with csplit3|csplit3
       ·linarith only[un,ut,bi,nv,rn,cz,bad,zeroC,ezr,csplit0,csplit1,csplit3]
       ·rcases lt_or_ge (k) (0) with csplit4|csplit4
        ·linarith only[so,nv,hiv,csplit2,csplit3,csplit4]
        ·linarith only[un,ut,bi,hiv,cz,bad,zeroC,ez,csplit0,csplit1,csplit3,csplit4]
    ·rcases hv with hv|hv
     ·linarith only[un,ut,bi,cz,hv,gap,bad,zeroC,ez,ezr,erz,csplit0]
     ·linarith only[un,ut,bi,so,ii,cz,hv,bad,zeroC,ez,ezr,erz,csplit0]
   ·rcases gap with gap|gap
    ·rcases lt_or_ge (i) (1) with csplit1|csplit1
     ·linarith only[un,ut,bi,so,nv,cz,gap,bad,zeroC,ezr,csplit0,csplit1]
     ·rcases lt_or_ge (b) (1) with csplit2|csplit2
      ·linarith only[un,ut,so,nv,cz,gap,bad,zeroC,ezr,erz,csplit0,csplit1,csplit2]
      ·rcases lt_or_ge (w) (1) with csplit3|csplit3
       ·linarith only[un,ut,bi,nv,rn,cz,bad,zeroC,ezr,csplit0,csplit1,csplit3]
       ·rcases lt_or_ge (k) (0) with csplit4|csplit4
        ·linarith only[so,nv,hiv,csplit2,csplit3,csplit4]
        ·linarith only[un,ut,bi,hiv,cz,bad,zeroC,ez,csplit0,csplit1,csplit3,csplit4]
    ·rcases hv with hv|hv
     ·linarith only[un,ut,bi,cz,hv,gap,bad,zeroC,ez,ezr,erz,csplit0]
     ·linarith only[un,ut,bi,so,ii,cz,hv,bad,zeroC,ez,ezr,erz,csplit0]
   ·linarith only[un,ut,bi,nv,hiv,rn,cz,lf,bad,zeroC,ez,erz,csplit0]
   ·linarith only[un,ut,bi,hiv,rn,an,cz,tight,lf,bad,zeroC,ax,ez,erz]
   ·linarith only[un,ut,bi,hiv,rn,an,cz,tight,lf,bad,zeroC,ax,ez,erz]
   ·linarith only[un,ut,bi,so,ii,nv,an,cz,lf,bad,zeroC,ax,ez,kwz]
   ·linarith only[un,ut,bi,so,ii,nv,an,cz,lf,bad,zeroC,ax,ez,kwz]
   ·rcases lt_or_ge (((r-e)/2)) (16) with csplit5|csplit5
    ·linarith only[nv,stepR,zeroC,ez,kwz,csplit5]
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (((k-r+w)/16)) (-2) with csplit7|csplit7
      ·linarith only[un,ut,bi,so,ii,nv,cz,stepD,lf,bad,zeroC,ez,kwz,csplit0,csplit7]
      ·rcases source with source|source
       ·rcases lt_or_ge (e) (1) with csplit6|csplit6
        ·linarith only[un,ut,bi,so,cz,stepR,hv,source,lf,bad,zeroC,kz,csplit5,csplit0,csplit6]
        ·rcases lt_or_ge (w) (1) with csplit3|csplit3
         ·linarith only[un,ut,bi,ii,cz,stepR,stepD,hv,lf,bad,zeroC,csplit5,csplit0,csplit6,csplit3,csplit7]
         ·linarith only[un,ut,bi,so,nv,cz,tight,source,lf,bad,zeroC,ax,ez,csplit3]
       ·rcases lt_or_ge (i) (1) with csplit1|csplit1
        ·linarith only[un,ut,bi,so,cz,stepR,hv,source,lf,bad,zeroC,kz,csplit5,csplit0,csplit1]
        ·rcases lt_or_ge (w) (1) with csplit3|csplit3
         ·linarith only[un,ut,bi,en,cz,stepR,stepD,hv,lf,bad,zeroC,csplit5,csplit0,csplit1,csplit3,csplit7]
         ·rcases lt_or_ge (k) (0) with csplit4|csplit4
          ·linarith only[un,ut,so,nv,en,cz,lf,bad,zeroC,ez,csplit0,csplit3,csplit4]
          ·linarith only[un,ut,bi,cz,hv,source,lf,bad,zeroC,csplit0,csplit1,csplit3,csplit4]
     ·rcases vc with vc|vc
      ·linarith only[un,ut,bi,ii,cz,stepR,hv,vc,lf,bad,zeroC,ax,ez,kwz,csplit5]
      ·rcases vc2 with vc2|vc2|vc2
       ·linarith only[un,ut,bi,cz,stepR,hv,vc,vc2,lf,bad,zeroC,ax,ez,kwz,csplit5]
       ·linarith only[un,ut,bi,so,cz,hv,vc,vc2,lf,bad,zeroC,ax,ez]
       ·linarith only[un,ut,bi,cz,hv,vc,vc2,lf,bad,zeroC,ax,ez,kz]

private theorem ratedP64x72_far:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 64 H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  Mode53.p.far H (k-r+w) G a k r w i xT yT →
  0≤Line53.price (⟨1000001000,1000,-2460431155,585431695,644784293,-1230215707,-414568345,500000000,85956355,3460431775,0,10000000000,-299909752,0,19222121,0,37170263⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
  intro k r e w a H g c b v i p T u z L xT yT h lev div gh isrc we ff fx cost
  norm_num[Level53] at lev
  subst H
  have zp:=h.cz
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
  simp only[Mode53.far,Mode53.spec] at cost
  have bucket:=h.bucket gh
  have ax:2*(a/2)≤a∧a≤2*(a/2)+1:=by clear * - an;omega
  have fy:-6*64≤yT∨ -6*64+1*4*(k-r+w)≤yT:=by clear * - cost;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000)*b+(-2460431155)*v+(585431695)*k+(644784293)*(r-u)+(-1230215707)*e+(-414568345)*(w-u)+(500000000)*(2*(a/2)+2*T-2*u)+(85956355)*c+(3460431775)*e+(10000000000)*T+(-299909752)*g+(19222121)*L+(37170263)*yT):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fy with fy|fy
   ·linarith only[un,ut,bi,so,ii,an,en,cz,we,isrc,lf,bad,gh,ff,fy,ax]
   ·linarith only[un,ut,bi,so,ii,ki,an,en,cz,isrc,lf,bad,gh,ff,fy,ax]
  ·rcases fx with fx|fx|fx
   ·rcases fy with fy|fy
    ·linarith only[un,ut,bi,so,nv,an,en,cz,isrc,lf,bad,gh,ff,fx,fy,ax]
    ·linarith only[un,ut,bi,so,nv,an,en,cz,isrc,lf,bad,gh,ff,fx,fy,ax]
   ·rcases lt_or_ge ((a/2)) (0) with csplit0|csplit0
    ·linarith only[an,ax,csplit0]
    ·rcases fy with fy|fy
     ·linarith only[un,ut,bi,so,an,en,cz,we,isrc,bad,gh,ff,fx,fy,csplit0]
     ·linarith only[un,ut,bi,so,an,en,cz,we,isrc,bad,gh,ff,fx,fy,csplit0]
   ·rcases fy with fy|fy
    ·linarith only[un,ut,bi,ii,an,cz,we,isrc,au,lf,bad,cm,ff,fx,fy,ax]
    ·linarith only[un,ut,bi,ii,an,cz,we,isrc,au,lf,bad,cm,ff,fx,fy,ax]

private theorem ratedP64x72_near:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 64 H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near Mode53.p.spec G H a r w i L xT yT → 0≤Line53.price (⟨1000001000,1000,-2460431155,585431695,644784293,-1230215707,-414568345,500000000,85956355,3460431775,0,10000000000,-299909752,0,19222121,0,37170263⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
  intro k r e w a H g c b v i p T u z L xT yT h lev gh isrc nk nw nr nl nx cost
  norm_num[Level53] at lev
  subst H
  have zp:=h.cz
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
  simp only[Mode53.spec] at my0 mz0
  have step:=h.step gh
  have bucket:=h.bucket gh
  have ax:2*(a/2)≤a∧a≤2*(a/2)+1:=by clear * - an;omega
  have mg:M≤4*g-64∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=64∨ -2*64+2*M≤yT:=by clear * - my0;omega
  have mz:2*64≤g∨M≤64∧ -4*64≤yT∨M≤2*64∧2*64≤L∧0≤xT∧1*64≤yT∨M≤3*64∧2*64≤L∧64≤xT∧6*64≤yT∨4*64≤L∧3*64≤xT∧6*64≤yT:=by
   rcases step with q|q
   ·exact .inr (mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000)*b+(-2460431155)*v+(585431695)*k+(644784293)*(r-u)+(-1230215707)*e+(-414568345)*(w-u)+(500000000)*(2*(a/2)+2*T-2*u)+(85956355)*c+(3460431775)*e+(10000000000)*T+(-299909752)*g+(19222121)*L+(37170263)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[un,ut,bi,so,nv,an,en,isrc,bad,cm,nk,nl,nm,ml,my,mz,ax]
   ·linarith only[un,ut,bi,so,nv,an,en,cz,isrc,bad,gh,nk,nm,ml,mz,ax]
   ·linarith only[un,ut,bi,so,nv,an,en,cz,isrc,bad,gh,nk,nm,mz,ax]
   ·linarith only[un,ut,bi,so,nv,an,en,cz,isrc,bad,gh,nw,nm,ml,mz,ax]
   ·rcases my with my|my
    ·linarith only[un,ut,bi,so,ii,rn,an,en,isrc,bad,cm,nw,nm,ml,my,mz,ax]
    ·linarith only[un,ut,bi,so,nv,an,en,cz,isrc,bad,gh,nw,nm,ml,my,mz,ax]
  ·rcases mg with mg|mg
   ·rcases my with my|my
    ·rcases mz with mz|mz|mz|mz|mz
     ·linarith only[my,mz]
     ·linarith only[un,ut,bi,so,nv,an,en,cz,isrc,bad,gh,nk,nm,ml,mz,ax]
     ·linarith only[un,ut,bi,so,nv,an,en,cz,isrc,bad,gh,nk,nm,mz,ax]
     ·linarith only[un,ut,bi,so,nv,an,en,cz,isrc,bad,nk,nm,ml,mg,mz,ax]
     ·linarith only[un,ut,bi,so,nv,an,en,isrc,bad,cm,nk,nm,mg,my,mz,ax]
    ·linarith only[un,ut,bi,so,nv,an,en,cz,isrc,bad,gh,nk,nm,ml,mg,my,ax]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[un,ut,bi,so,ii,rn,an,en,isrc,bad,cm,nw,nm,mg,my,mz,ax]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·rcases lt_or_ge ((a/2)) (0) with csplit0|csplit0
     ·linarith only[an,ax,csplit0]
     ·rcases my with my|my
      ·linarith only[un,ut,bi,so,ii,rn,en,isrc,bad,cm,nw,mg,my,mz,csplit0]
      ·linarith only[un,ut,bi,so,ii,rn,en,cz,isrc,bad,nw,nm,mg,my,mz,csplit0]

private theorem ratedP64x72_main:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 64 H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → Mode53.p.main H (k-r+w) G L xT yT →
  0≤Line53.price (⟨1000001000,1000,-2460431155,585431695,644784293,-1230215707,-414568345,500000000,85956355,3460431775,0,10000000000,-299909752,0,19222121,0,37170263⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
  intro k r e w a H g c b v i p T u z L xT yT h lev div high cost
  norm_num[Level53] at lev
  subst H
  have zp:=h.cz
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
  have lit:=h.pay.litH (by have := h.q.hH;omega) hw we
  unfold Light54.SH Light54.HighLimit at lit
  have mp:=h.pay.mid (by have := h.q.hH;omega)
  have dp:=h.pay.direct (by have := h.q.hH;omega)
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  simp only[Mode53.spec] at rest
  unfold Main at one
  simp only[Mode53.spec] at one
  have step:=h.step gh
  have bucket:=h.bucket gh
  have ax:2*(a/2)≤a∧a≤2*(a/2)+1:=by clear * - an;omega
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have stepD:k-r+w=16*((k-r+w)/16):=by clear * - div;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have gdiv:g=64*(g/64):=by clear * - hg;omega
  have cdiv:c=128*(c/128)∧c≤g:=by clear * - hg cg;omega
  have first:g=64∨ -2*64≤yT:=by clear * - rest step;omega
  have dbl:g≤64∨3*64≤g∨4*(k-r+w)≤9*64∨4*(k-r+w)=10*64∧0≤L∨11*64≤4*(k-r+w):=by clear * - hb2 hg bucket;omega
  have trp:g≤2*64∨4*64≤g∨4*(k-r+w)≤15*64∨4*(k-r+w)=16*64∧0≤L∧ -64≤xT∨17*64≤4*(k-r+w):=by clear * - hb3 hg bucket;omega
  have ma:2*64≤g∨4*(k-r+w)=0*64∧0≤L∧ -64≤xT∧ -6*64≤yT∨4*(k-r+w)=1*64∧0≤xT∧ -6*64≤yT∨4*(k-r+w)=2*64∧0≤L∧ -6*64≤yT∨4*(k-r+w)=3*64∧ -3*64≤yT∨4*(k-r+w)=4*64∧0≤L∧ -64≤xT∧ -2*64≤yT∨4*(k-r+w)=5*64∧0≤xT∧0*64≤yT∨4*(k-r+w)=6*64∧0≤L∧0*64≤yT∨7*64≤4*(k-r+w)∧ -6*64≤yT:=by
   rcases step with q|q
   ·right;have hv:=one q;norm_num at hv ⊢;exact hv
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000)*b+(-2460431155)*v+(585431695)*k+(644784293)*(r-u)+(-1230215707)*e+(-414568345)*(w-u)+(500000000)*(2*(a/2)+2*T-2*u)+(85956355)*c+(3460431775)*e+(10000000000)*T+(-299909752)*g+(19222121)*L+(37170263)*yT):=by clear * - contra;omega
  rcases lt_or_ge ((a/2)) (0) with csplit0|csplit0
  ·linarith only[an,ax,csplit0]
  ·rcases lt_or_ge ((g/64)) (2) with csplit7|csplit7
   ·rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma
    ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
     ·linarith only[cm,cdiv,ma,csplit2]
     ·rcases first with first|first
      ·linarith only[first,ma]
      ·rcases dbl with dbl|dbl|dbl|dbl|dbl
       ·linarith only[dbl,ma]
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[dbl,trp]
        ·linarith only[un,ut,bi,so,nv,an,en,we,w2,lf,bad,cm,isrc,first,trp,ax]
        ·linarith only[un,ut,bi,so,nv,an,en,we,lf,bad,cm,isrc,first,dbl,trp,ax]
        ·linarith only[un,ut,bi,so,nv,an,en,we,w2,bad,cm,isrc,first,trp,csplit0]
        ·rcases lt_or_ge ((g/64)) (4) with csplit1|csplit1
         ·linarith only[un,ut,bi,nv,an,en,we,w2,lf,bad,gdiv,cm,isrc,first,trp,ax,csplit1]
         ·linarith only[un,ut,bi,so,nv,an,en,we,w2,lf,bad,gdiv,cm,isrc,first,ax,csplit1]
       ·linarith only[un,ut,bi,so,nv,an,en,we,lf,bad,cm,isrc,first,dbl,ma,ax]
       ·linarith only[un,ut,bi,so,nv,an,en,we,bad,cdiv,isrc,first,dbl,ma,ax,csplit2]
       ·rcases lt_or_ge ((g/64)) (3) with csplit3|csplit3
        ·linarith only[un,ut,bi,nv,an,en,we,w2,lf,bad,gdiv,cdiv,isrc,first,dbl,ax,csplit3,csplit2]
        ·rcases trp with trp|trp|trp|trp|trp
         ·linarith only[gdiv,trp,csplit3]
         ·linarith only[un,ut,bi,so,nv,an,en,we,w2,lf,bad,cm,isrc,first,trp,ax]
         ·linarith only[un,ut,bi,so,nv,an,en,we,lf,bad,gdiv,cm,isrc,first,trp,ax,csplit3]
         ·linarith only[un,ut,bi,so,nv,an,en,we,w2,bad,cm,isrc,first,trp,csplit0]
         ·rcases lt_or_ge ((g/64)) (4) with csplit1|csplit1
          ·linarith only[un,ut,bi,nv,an,en,we,w2,lf,bad,gdiv,cm,isrc,first,trp,ax,csplit1]
          ·linarith only[un,ut,bi,so,nv,an,en,we,w2,lf,bad,gdiv,cm,isrc,first,ax,csplit1]
    ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
    ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
    ·linarith only[un,ut,nb,so,nv,an,cz,wh,we,bad,gh,isrc,ma,ax]
    ·linarith only[un,ut,bi,so,nv,an,en,cz,we,lf,bad,gh,isrc,ma,ax]
    ·rcases lt_or_ge (k) (39) with csplit4|csplit4
     ·rcases lt_or_ge (i) (1) with csplit5|csplit5
      ·linarith only[nb,so,nv,an,we,gh,ma,csplit4,csplit5]
      ·linarith only[un,ut,bi,so,nv,an,cz,we,bad,gh,isrc,ma,ax,csplit5]
     ·rcases lt_or_ge (w) (77) with csplit6|csplit6
      ·linarith only[un,ut,bi,ii,an,cz,we,au,bad,gh,isrc,ma,ax,csplit6]
      ·linarith only[un,ut,bi,so,ii,we,bad,gdiv,cm,isrc,ma,ax,csplit4,csplit6,csplit7]
    ·rcases lt_or_ge (k) (42) with csplit8|csplit8
     ·rcases lt_or_ge (i) (1) with csplit5|csplit5
      ·linarith only[nb,so,nv,an,we,gh,ma,csplit8,csplit5]
      ·rcases lt_or_ge (w) (84) with csplit9|csplit9
       ·linarith only[an,we,gh,ma,csplit8,csplit9]
       ·linarith only[un,ut,bi,so,nv,we,lf,bad,gdiv,cm,isrc,ma,ax,csplit5,csplit9,csplit7]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (((r-e)/2)) (23) with csplit10|csplit10
       ·linarith only[un,ut,bi,ii,an,cz,stepR,hv,we,lf,bad,gh,ma,ax,csplit8,csplit10]
       ·rcases lt_or_ge ((a/2)) (1) with csplit11|csplit11
        ·linarith only[un,ut,bi,ii,en,stepR,we,lf,bad,gdiv,cm,isrc,ma,ax,csplit10,csplit7,csplit11]
        ·linarith only[un,ut,bi,so,en,cz,stepR,we,lf,bad,gh,isrc,ma,ax,csplit10,csplit11]
      ·linarith only[un,ut,bi,so,ii,cz,hv,we,lf,bad,gh,isrc,ma,ax]
    ·linarith only[un,ut,bi,nv,an,en,we,w2,bad,gdiv,cm,isrc,ma,ax,csplit7]
    ·rcases lt_or_ge (w) (86) with csplit12|csplit12
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (((r-e)/2)) (22) with csplit13|csplit13
       ·linarith only[un,ut,bi,ii,an,cz,stepR,hv,we,lf,bad,gh,ma,ax,csplit12,csplit13]
       ·linarith only[un,ut,bi,ii,en,stepR,we,lf,bad,gdiv,cm,isrc,ma,ax,csplit7,csplit12,csplit13]
      ·rcases lt_or_ge (v) (1) with csplit14|csplit14
       ·linarith only[un,ut,bi,ii,cz,hv,we,lf,bad,gh,isrc,ma,ax,csplit12,csplit14]
       ·linarith only[un,ut,bi,ii,hv,we,w2,lf,bad,cm,isrc,ma,ax,csplit12,csplit14]
     ·rcases lt_or_ge (((k-r+w)/16)) (8) with csplit16|csplit16
      ·rcases lt_or_ge (((r-e)/2)) (22) with csplit13|csplit13
       ·rcases lt_or_ge (i) (1) with csplit5|csplit5
        ·linarith only[eu,stepR,w5,gdiv,csplit7,csplit12,csplit13,csplit5]
        ·rcases lt_or_ge (k) (69) with csplit15|csplit15
         ·linarith only[nv,hiv,w2,w5,gdiv,isrc,ma,csplit7,csplit15]
         ·linarith only[un,ut,bi,hiv,stepD,we,lf,bad,gdiv,cm,isrc,ma,ax,csplit7,csplit12,csplit5,csplit15,csplit16]
       ·rcases hv with hv|hv
        ·rcases lt_or_ge (w) (87) with csplit17|csplit17
         ·rcases lt_or_ge ((a/2)) (1) with csplit11|csplit11
          ·linarith only[en,stepR,we,gdiv,ax,csplit7,csplit12,csplit13,csplit11]
          ·linarith only[un,ut,bi,ii,en,cz,stepR,we,lf,bad,isrc,ma,ax,csplit13,csplit17,csplit11]
         ·rcases lt_or_ge (k) (70) with csplit18|csplit18
          ·linarith only[un,ut,bi,nv,stepR,we,w5,lf,bad,gdiv,cm,isrc,ma,ax,csplit7,csplit13,csplit18]
          ·linarith only[un,ut,bi,ii,stepD,hv,we,lf,bad,gdiv,cm,isrc,ma,ax,csplit7,csplit17,csplit18,csplit16]
        ·linarith only[en,stepR,hv,we,gdiv,csplit7,csplit12,csplit13]
      ·linarith only[un,ut,bi,nv,an,en,stepD,we,w2,lf,bad,gdiv,cm,isrc,ma,ax,csplit7,csplit16]
   ·rcases lt_or_ge ((c/128)) (1) with csplit2|csplit2
    ·linarith only[gdiv,cm,cdiv,csplit7,csplit2]
    ·rcases first with first|first
     ·linarith only[gdiv,first,csplit7]
     ·rcases dbl with dbl|dbl|dbl|dbl|dbl
      ·linarith only[gdiv,dbl,csplit7]
      ·rcases trp with trp|trp|trp|trp|trp
       ·linarith only[dbl,trp]
       ·linarith only[un,ut,bi,so,nv,an,en,we,w2,lf,bad,cm,isrc,first,trp,ax]
       ·linarith only[un,ut,bi,so,nv,an,en,we,lf,bad,cm,isrc,first,dbl,trp,ax]
       ·linarith only[un,ut,bi,so,nv,an,en,we,w2,bad,cm,isrc,first,trp,csplit0]
       ·rcases lt_or_ge ((g/64)) (4) with csplit1|csplit1
        ·linarith only[un,ut,bi,nv,an,en,we,w2,lf,bad,gdiv,cm,isrc,first,trp,ax,csplit1]
        ·linarith only[un,ut,bi,so,nv,an,en,we,w2,lf,bad,gdiv,cm,isrc,first,ax,csplit1]
      ·linarith only[un,ut,bi,so,nv,an,en,we,lf,bad,gdiv,cm,isrc,first,dbl,ax,csplit7]
      ·linarith only[un,ut,bi,so,nv,an,en,we,bad,gdiv,cdiv,isrc,first,dbl,ax,csplit7,csplit2]
      ·rcases lt_or_ge ((g/64)) (3) with csplit3|csplit3
       ·linarith only[un,ut,bi,nv,an,en,we,w2,lf,bad,gdiv,cdiv,isrc,first,dbl,ax,csplit3,csplit2]
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[gdiv,trp,csplit3]
        ·linarith only[un,ut,bi,so,nv,an,en,we,w2,lf,bad,cm,isrc,first,trp,ax]
        ·linarith only[un,ut,bi,so,nv,an,en,we,lf,bad,gdiv,cm,isrc,first,trp,ax,csplit3]
        ·linarith only[un,ut,bi,so,nv,an,en,we,w2,bad,cm,isrc,first,trp,csplit0]
        ·rcases lt_or_ge ((g/64)) (4) with csplit1|csplit1
         ·linarith only[un,ut,bi,nv,an,en,we,w2,lf,bad,gdiv,cm,isrc,first,trp,ax,csplit1]
         ·linarith only[un,ut,bi,so,nv,an,en,we,w2,lf,bad,gdiv,cm,isrc,first,ax,csplit1]

theorem ratedP64x72 : Eligible53 .p 64 ⟨1000001000,1000,-2460431155,585431695,644784293,-1230215707,-414568345,500000000,85956355,3460431775,0,10000000000,-299909752,0,19222121,0,37170263⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 rw[if_neg (by decide)]
 exact ⟨ratedP64x72_zero,ratedP64x72_far,ratedP64x72_near,ratedP64x72_main⟩

private theorem ratedP128x72_zero:
 ∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 128 H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Mode53.p.zero H (k-r+w) z L xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-2390624500,586914103,608398558,-1195312380,-413085937,0,80078245,2390625120,0,10000000000,-271728196,0,5493163,32714843,25268554⟩ : Line53) k r e w a 0 c b v i p T u z L xT yT 0:=by
  intro k r e w a H c b v i p T u z L xT yT h lev div zero cost
  norm_num[Level53] at lev
  subst H
  have zp:=h.cz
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
  obtain ⟨ez,ezr,erz,kz,kwz,tight,_⟩:=h.noG zero
  obtain ⟨s0,hz,g0,n0,v0⟩:=zero
  have z0:=h.pay.zero rfl
  have za0:=h.pay.litZ rfl
  unfold Light54.SZ at za0
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  have gap:e≤0∨w+1≤r:=by clear * - g0 en eu;omega
  have zeroC:=cost
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2390624500)*v+(586914103)*k+(608398558)*(r-u)+(-1195312380)*e+(-413085937)*(w-u)+(80078245)*c+(10000000000)*T+(5493163)*L+(32714843)*xT+(25268554)*yT):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·linarith only[un,ut,ii,nv,hs,cz,bad,zeroC,ezr,erz]
  ·linarith only[un,ut,ii,nv,hs,cz,bad,zeroC,ezr,erz]
  ·linarith only[un,ut,ii,nv,rn,cz,lf,xf,bad,zeroC,ezr,erz]
  ·linarith only[un,ut,ii,nv,rn,cz,lf,xf,bad,zeroC,ezr,erz]
  ·linarith only[un,ut,ii,nv,rn,cz,lf,xf,bad,zeroC,ezr,erz]
  ·linarith only[un,ut,nb,so,ii,nv,cz,lf,bad,zeroC,ez,kwz]
  ·linarith only[un,ut,nb,so,ii,nv,cz,lf,xf,bad,zeroC,ez,kwz]
  ·linarith only[un,ut,nb,so,ii,nv,cz,lf,xf,bad,zeroC,ez,kwz]

private theorem ratedP128x72_far:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 128 H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  Mode53.p.far H (k-r+w) G a k r w i xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-2390624500,586914103,608398558,-1195312380,-413085937,0,80078245,2390625120,0,10000000000,-271728196,0,5493163,32714843,25268554⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
  intro k r e w a H g c b v i p T u z L xT yT h lev div gh isrc we ff fx cost
  norm_num[Level53] at lev
  subst H
  have zp:=h.cz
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
  simp only[Mode53.far,Mode53.spec] at cost
  have bucket:=h.bucket gh
  have fy:-6*128≤yT∨ -6*128+1*4*(k-r+w)≤yT:=by clear * - cost;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2390624500)*v+(586914103)*k+(608398558)*(r-u)+(-1195312380)*e+(-413085937)*(w-u)+(80078245)*c+(2390625120)*e+(10000000000)*T+(-271728196)*g+(5493163)*L+(32714843)*xT+(25268554)*yT):=by clear * - contra;omega
  rcases fy with fy|fy
  ·rcases ff with ff|ff
   ·linarith only[un,ut,nb,so,ii,hiv,cz,we,isrc,lf,xf,bad,gh,ff,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[un,ut,nb,so,ii,an,en,cz,isrc,lf,xf,bad,gh,ff,fx,fy]
    ·linarith only[un,ut,nb,so,ii,an,en,cz,isrc,xf,bad,gh,ff,fx,fy]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,lf,xf,bad,cm,ff,fx,fy]
  ·rcases ff with ff|ff
   ·linarith only[un,ut,nb,so,ii,ki,en,cz,isrc,lf,xf,bad,gh,ff,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[un,ut,nb,so,ii,an,en,cz,isrc,lf,xf,bad,gh,ff,fx,fy]
    ·linarith only[un,ut,nb,so,ii,an,en,cz,isrc,xf,bad,gh,ff,fx,fy]
    ·linarith only[un,ut,ii,hiv,cz,we,isrc,au,lf,xf,bad,cm,ff,fx,fy]

private theorem ratedP128x72_near:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 128 H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near Mode53.p.spec G H a r w i L xT yT → 0≤Line53.price (⟨1000001000,1000001000,-2390624500,586914103,608398558,-1195312380,-413085937,0,80078245,2390625120,0,10000000000,-271728196,0,5493163,32714843,25268554⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
  intro k r e w a H g c b v i p T u z L xT yT h lev gh isrc nk nw nr nl nx cost
  norm_num[Level53] at lev
  subst H
  have zp:=h.cz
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
  simp only[Mode53.spec] at my0 mz0
  have step:=h.step gh
  have bucket:=h.bucket gh
  have mg:M≤4*g-128∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=128∨ -2*128+2*M≤yT:=by clear * - my0;omega
  have mz:2*128≤g∨M≤128∧ -4*128≤yT∨M≤2*128∧2*128≤L∧0≤xT∧1*128≤yT∨M≤3*128∧2*128≤L∧128≤xT∧6*128≤yT∨4*128≤L∧3*128≤xT∧6*128≤yT:=by
   rcases step with q|q
   ·exact .inr (mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2390624500)*v+(586914103)*k+(608398558)*(r-u)+(-1195312380)*e+(-413085937)*(w-u)+(80078245)*c+(2390625120)*e+(10000000000)*T+(-271728196)*g+(5493163)*L+(32714843)*xT+(25268554)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[un,ut,nb,so,ii,an,en,isrc,bad,cm,nw,nl,nx,nm,mx,my,mz]
   ·linarith only[un,ut,nb,so,ii,an,en,cz,isrc,bad,gh,nw,nm,ml,mx,mz]
   ·linarith only[un,ut,nb,so,ii,an,en,cz,isrc,bad,gh,nw,nm,mx,mz]
   ·linarith only[un,ut,nb,so,ii,an,en,cz,isrc,bad,gh,nw,nm,ml,mx,mz]
   ·linarith only[un,ut,nb,so,ii,rn,an,en,cz,isrc,bad,gh,nw,nm,ml,mx,mz]
  ·rcases mg with mg|mg
   ·rcases my with my|my
    ·rcases mz with mz|mz|mz|mz|mz
     ·linarith only[my,mz]
     ·linarith only[un,ut,nb,so,ii,en,cz,isrc,bad,gh,nw,nm,ml,mx,mz]
     ·linarith only[un,ut,nb,so,ii,en,cz,isrc,bad,gh,nw,nm,mx,mz]
     ·linarith only[un,ut,nb,so,ii,en,cz,isrc,bad,nw,nm,ml,mx,mg,mz]
     ·linarith only[un,ut,nb,so,ii,en,isrc,bad,cm,nw,nm,mg,my,mz]
    ·linarith only[un,ut,nb,so,ii,en,cz,isrc,bad,gh,nw,nm,ml,mx,mg,my]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[un,ut,nb,so,ii,rn,en,isrc,bad,cm,nw,nm,mx,mg,my,mz]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·rcases my with my|my
     ·linarith only[un,ut,nb,so,ii,rn,en,isrc,bad,cm,nw,mg,my,mz]
     ·linarith only[un,ut,nb,so,ii,rn,en,cz,isrc,bad,cm,nw,nm,mg,my,mz]

private theorem ratedP128x72_main:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 128 H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → Mode53.p.main H (k-r+w) G L xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-2390624500,586914103,608398558,-1195312380,-413085937,0,80078245,2390625120,0,10000000000,-271728196,0,5493163,32714843,25268554⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
  intro k r e w a H g c b v i p T u z L xT yT h lev div high cost
  norm_num[Level53] at lev
  subst H
  have zp:=h.cz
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
  have lit:=h.pay.litH (by have := h.q.hH;omega) hw we
  unfold Light54.SH Light54.HighLimit at lit
  have mp:=h.pay.mid (by have := h.q.hH;omega)
  have dp:=h.pay.direct (by have := h.q.hH;omega)
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  simp only[Mode53.spec] at rest
  unfold Main at one
  simp only[Mode53.spec] at one
  have step:=h.step gh
  have bucket:=h.bucket gh
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have stepD:k-r+w=32*((k-r+w)/32):=by clear * - div;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have gdiv:g=128*(g/128):=by clear * - hg;omega
  have cdiv:c=256*(c/256)∧c≤g:=by clear * - hg cg;omega
  have first:g=128∨ -2*128≤yT:=by clear * - rest step;omega
  have dbl:g≤128∨3*128≤g∨4*(k-r+w)≤9*128∨4*(k-r+w)=10*128∧0≤L∨11*128≤4*(k-r+w):=by clear * - hb2 hg bucket;omega
  have trp:g≤2*128∨4*128≤g∨4*(k-r+w)≤15*128∨4*(k-r+w)=16*128∧0≤L∧ -128≤xT∨17*128≤4*(k-r+w):=by clear * - hb3 hg bucket;omega
  have ma:2*128≤g∨4*(k-r+w)=0*128∧0≤L∧ -128≤xT∧ -6*128≤yT∨4*(k-r+w)=1*128∧0≤xT∧ -6*128≤yT∨4*(k-r+w)=2*128∧0≤L∧ -6*128≤yT∨4*(k-r+w)=3*128∧ -3*128≤yT∨4*(k-r+w)=4*128∧0≤L∧ -128≤xT∧ -2*128≤yT∨4*(k-r+w)=5*128∧0≤xT∧0*128≤yT∨4*(k-r+w)=6*128∧0≤L∧0*128≤yT∨7*128≤4*(k-r+w)∧ -6*128≤yT:=by
   rcases step with q|q
   ·right;have hv:=one q;norm_num at hv ⊢;exact hv
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2390624500)*v+(586914103)*k+(608398558)*(r-u)+(-1195312380)*e+(-413085937)*(w-u)+(80078245)*c+(2390625120)*e+(10000000000)*T+(-271728196)*g+(5493163)*L+(32714843)*xT+(25268554)*yT):=by clear * - contra;omega
  rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma
  ·rcases lt_or_ge ((c/256)) (1) with csplit1|csplit1
   ·linarith only[cm,cdiv,ma,csplit1]
   ·rcases first with first|first
    ·linarith only[first,ma]
    ·rcases dbl with dbl|dbl|dbl|dbl|dbl
     ·linarith only[dbl,ma]
     ·rcases trp with trp|trp|trp|trp|trp
      ·linarith only[dbl,trp]
      ·linarith only[un,ut,nb,so,ii,en,we,w2,au,lf,xf,bad,cm,isrc,first,trp]
      ·linarith only[un,ut,nb,so,ii,en,we,au,lf,xf,bad,cm,isrc,first,dbl,trp]
      ·linarith only[un,ut,nb,so,ii,en,we,w2,au,bad,cm,isrc,first,trp]
      ·rcases lt_or_ge ((g/128)) (4) with csplit0|csplit0
       ·linarith only[un,ut,ii,en,w2,w5,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit0]
       ·linarith only[un,ut,nb,so,ii,en,we,w2,au,lf,xf,bad,gdiv,cm,isrc,first,csplit0]
     ·linarith only[un,ut,nb,so,ii,en,we,au,lf,xf,bad,cm,isrc,first,dbl,ma]
     ·linarith only[un,ut,nb,so,ii,en,we,au,xf,bad,cdiv,isrc,first,dbl,ma,csplit1]
     ·rcases lt_or_ge ((g/128)) (3) with csplit2|csplit2
      ·linarith only[un,ut,ii,en,w2,w5,lf,xf,bad,gdiv,cdiv,isrc,first,dbl,csplit2,csplit1]
      ·rcases trp with trp|trp|trp|trp|trp
       ·linarith only[gdiv,trp,csplit2]
       ·linarith only[un,ut,nb,so,ii,en,we,w2,au,lf,xf,bad,cm,isrc,first,trp]
       ·linarith only[un,ut,nb,so,ii,en,we,au,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit2]
       ·linarith only[un,ut,nb,so,ii,en,we,w2,au,bad,cm,isrc,first,trp]
       ·rcases lt_or_ge ((g/128)) (4) with csplit0|csplit0
        ·linarith only[un,ut,ii,en,w2,w5,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit0]
        ·linarith only[un,ut,nb,so,ii,en,we,w2,au,lf,xf,bad,gdiv,cm,isrc,first,csplit0]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
  ·linarith only[un,ut,nb,so,nv,an,cz,wh,we,xf,bad,gh,isrc,ma]
  ·rcases lt_or_ge (k) (71) with csplit3|csplit3
   ·rcases lt_or_ge (i) (1) with csplit4|csplit4
    ·linarith only[nb,so,nv,an,we,gh,ma,csplit3,csplit4]
    ·linarith only[un,ut,nb,so,nv,an,cz,we,lf,xf,bad,gh,isrc,ma,csplit4]
   ·rcases hv with hv|hv
    ·linarith only[un,ut,ii,an,cz,hv,we,lf,xf,bad,cm,isrc,ma,csplit3]
    ·linarith only[un,ut,nb,so,ii,cz,hv,we,lf,xf,bad,gh,isrc,ma]
  ·rcases lt_or_ge (w) (154) with csplit5|csplit5
   ·rcases lt_or_ge (((r-e)/2)) (52) with csplit6|csplit6
    ·linarith only[un,ut,ii,an,cz,stepR,we,au,bad,gh,ma,csplit5,csplit6]
    ·linarith only[un,ut,ii,an,stepR,we,au,bad,cm,isrc,ma,csplit5,csplit6]
   ·rcases lt_or_ge ((g/128)) (2) with csplit7|csplit7
    ·rcases lt_or_ge (((r-e)/2)) (51) with csplit13|csplit13
     ·rcases lt_or_ge (k) (76) with csplit10|csplit10
      ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit10]
      ·linarith only[an,eu,stepR,we,gh,ma,csplit10,csplit13]
     ·rcases lt_or_ge (i) (1) with csplit4|csplit4
      ·rcases lt_or_ge (((r-e)/2)) (52) with csplit6|csplit6
       ·linarith only[un,ut,nb,so,nv,stepR,bad,gdiv,cm,ma,csplit5,csplit7,csplit4,csplit6]
       ·rcases lt_or_ge (w) (155) with csplit8|csplit8
        ·linarith only[un,ut,ii,en,stepR,bad,gdiv,cm,isrc,ma,csplit7,csplit6,csplit8]
        ·rcases lt_or_ge (k) (78) with csplit9|csplit9
         ·linarith only[nb,so,nv,csplit4,csplit8,csplit9]
         ·rcases hv with hv|hv
          ·linarith only[un,ut,ii,hv,bad,gdiv,cm,isrc,ma,csplit7,csplit8,csplit9]
          ·linarith only[un,ut,nb,so,ii,hv,we,bad,cm,isrc,ma,csplit8]
      ·linarith only[un,ut,nb,so,nv,stepR,bad,gdiv,cm,isrc,ma,csplit7,csplit4,csplit13]
    ·linarith only[un,ut,nb,so,ii,an,en,we,bad,gdiv,cm,isrc,ma,csplit7]
  ·rcases lt_or_ge (w) (167) with csplit14|csplit14
   ·linarith only[un,ut,ii,an,cz,we,au,lf,bad,gh,isrc,ma,csplit14]
   ·rcases lt_or_ge ((g/128)) (2) with csplit7|csplit7
    ·rcases lt_or_ge (i) (1) with csplit4|csplit4
     ·rcases lt_or_ge (k) (84) with csplit15|csplit15
      ·linarith only[nb,so,nv,csplit14,csplit4,csplit15]
      ·rcases hv with hv|hv
       ·linarith only[un,ut,ii,en,hv,lf,bad,gdiv,cm,ma,csplit14,csplit7,csplit15]
       ·linarith only[un,ut,nb,so,ii,hv,we,lf,bad,cm,isrc,ma,csplit14]
     ·linarith only[un,ut,nb,so,nv,an,cz,we,lf,bad,isrc,ma,csplit14,csplit4]
    ·linarith only[un,ut,nb,so,ii,an,en,we,lf,bad,gdiv,cm,isrc,ma,csplit7]
  ·rcases lt_or_ge ((g/128)) (2) with csplit7|csplit7
   ·linarith only[un,ut,ii,en,w2,w5,xf,bad,gdiv,cm,isrc,ma,csplit7]
   ·linarith only[un,ut,nb,so,ii,en,we,au,xf,bad,gdiv,cm,isrc,ma,csplit7]
  ·rcases lt_or_ge ((g/128)) (2) with csplit7|csplit7
   ·rcases lt_or_ge (((k-r+w)/32)) (8) with csplit20|csplit20
    ·rcases lt_or_ge (w) (172) with csplit16|csplit16
     ·rcases lt_or_ge (w) (171) with csplit17|csplit17
      ·linarith only[un,ut,ii,an,cz,we,au,lf,xf,bad,gh,isrc,ma,csplit17]
      ·rcases lt_or_ge (k) (139) with csplit18|csplit18
       ·linarith only[un,ut,nv,an,we,w2,lf,xf,bad,cm,isrc,ma,csplit16,csplit18]
       ·rcases lt_or_ge (v) (1) with csplit19|csplit19
        ·linarith only[un,ut,ii,stepD,lf,xf,bad,gdiv,cm,isrc,ma,csplit7,csplit17,csplit18,csplit19,csplit20]
        ·linarith only[un,ut,ii,we,w2,au,lf,xf,bad,cm,isrc,ma,csplit16,csplit19]
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (k) (139) with csplit18|csplit18
       ·linarith only[un,ut,nv,w5,lf,xf,bad,gdiv,cm,isrc,ma,csplit7,csplit16,csplit18]
       ·linarith only[un,ut,ii,en,stepD,hv,lf,xf,bad,gdiv,cm,ma,csplit7,csplit16,csplit18,csplit20]
      ·linarith only[un,ut,nv,hv,we,w5,lf,xf,bad,gdiv,cm,isrc,ma,csplit7,csplit16]
    ·linarith only[un,ut,ii,en,stepD,w2,w5,lf,xf,bad,gdiv,cm,isrc,ma,csplit7,csplit20]
   ·rcases lt_or_ge ((c/256)) (1) with csplit1|csplit1
    ·linarith only[gdiv,cm,cdiv,csplit7,csplit1]
    ·rcases first with first|first
     ·linarith only[gdiv,first,csplit7]
     ·rcases dbl with dbl|dbl|dbl|dbl|dbl
      ·linarith only[gdiv,dbl,csplit7]
      ·rcases trp with trp|trp|trp|trp|trp
       ·linarith only[dbl,trp]
       ·linarith only[un,ut,nb,so,ii,an,en,we,w2,lf,xf,bad,cm,isrc,first,trp]
       ·linarith only[un,ut,nb,so,ii,en,we,au,lf,xf,bad,cm,isrc,first,dbl,trp]
       ·linarith only[un,ut,nb,so,ii,en,we,w2,au,bad,cm,isrc,first,trp]
       ·rcases lt_or_ge ((g/128)) (4) with csplit0|csplit0
        ·linarith only[un,ut,ii,en,w2,w5,lf,xf,bad,gdiv,cm,isrc,trp,ma,csplit0]
        ·linarith only[un,ut,nb,so,ii,en,we,w2,au,lf,xf,bad,gdiv,cm,isrc,first,csplit0]
      ·linarith only[un,ut,nb,so,ii,en,we,au,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit7]
      ·linarith only[un,ut,nb,so,ii,en,we,au,xf,bad,gdiv,cdiv,isrc,first,dbl,csplit7,csplit1]
      ·rcases lt_or_ge ((g/128)) (3) with csplit2|csplit2
       ·linarith only[un,ut,ii,en,w2,w5,lf,xf,bad,gdiv,cdiv,isrc,first,dbl,csplit2,csplit1]
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[gdiv,trp,csplit2]
        ·linarith only[un,ut,nb,so,ii,en,we,w2,au,lf,xf,bad,cm,isrc,first,trp]
        ·linarith only[un,ut,nb,so,ii,en,we,au,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit2]
        ·linarith only[un,ut,nb,so,ii,en,we,w2,au,bad,cm,isrc,first,trp]
        ·rcases lt_or_ge ((g/128)) (4) with csplit0|csplit0
         ·linarith only[un,ut,ii,en,w2,w5,lf,xf,bad,gdiv,cm,isrc,trp,ma,csplit0]
         ·linarith only[un,ut,nb,so,ii,en,we,w2,au,lf,xf,bad,gdiv,cm,isrc,first,csplit0]

theorem ratedP128x72 : Eligible53 .p 128 ⟨1000001000,1000001000,-2390624500,586914103,608398558,-1195312380,-413085937,0,80078245,2390625120,0,10000000000,-271728196,0,5493163,32714843,25268554⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 rw[if_neg (by decide)]
 exact ⟨ratedP128x72_zero,ratedP128x72_far,ratedP128x72_near,ratedP128x72_main⟩

private theorem ratedP256x72_zero:
 ∀ {k r e w a H c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H 0 c b v i p T u z L xT → Level53 256 H → H∣4*(k-r+w) →
  Zero53 k r e w v i → Mode53.p.zero H (k-r+w) z L xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-2449166645,599525277,625058456,-1224583453,-400474763,0,65277798,1449167265,0,10000000000,-298007739,0,11652560,25059681,29369794⟩ : Line53) k r e w a 0 c b v i p T u z L xT yT 0:=by
  intro k r e w a H c b v i p T u z L xT yT h lev div zero cost
  norm_num[Level53] at lev
  subst H
  have zp:=h.cz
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
  obtain ⟨ez,ezr,erz,kz,kwz,tight,_⟩:=h.noG zero
  obtain ⟨s0,hz,g0,n0,v0⟩:=zero
  have z0:=h.pay.zero rfl
  have za0:=h.pay.litZ rfl
  unfold Light54.SZ at za0
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  have gap:e≤0∨w+1≤r:=by clear * - g0 en eu;omega
  have zeroC:=cost
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2449166645)*v+(599525277)*k+(625058456)*(r-u)+(-1224583453)*e+(-400474763)*(w-u)+(65277798)*c+(10000000000)*T+(11652560)*L+(25059681)*xT+(29369794)*yT):=by clear * - contra;omega
  rcases zeroC with zeroC|zeroC|zeroC|zeroC|zeroC|zeroC|zeroC|zeroC
  ·linarith only[un,ut,ii,nv,hs,cz,bad,zeroC,ezr,erz]
  ·linarith only[un,ut,ii,nv,hs,cz,bad,zeroC,ezr,erz]
  ·linarith only[un,ut,ii,nv,rn,cz,lf,xf,bad,zeroC,ezr,erz]
  ·linarith only[un,ut,ii,nv,rn,cz,lf,xf,bad,zeroC,ezr,erz]
  ·linarith only[un,ut,ii,nv,rn,cz,lf,xf,bad,zeroC,ezr,erz]
  ·linarith only[un,ut,nb,so,ii,nv,cz,lf,bad,zeroC,ez,kwz]
  ·linarith only[un,ut,nb,so,ii,nv,cz,lf,xf,bad,zeroC,ez,kwz]
  ·linarith only[un,ut,nb,so,ii,nv,cz,lf,xf,bad,zeroC,ez,kwz]

private theorem ratedP256x72_far:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 256 H → H∣4*(k-r+w) →
  H≤G → i+v≤e → w≤r → (2*G-i≤r∨2*G+a≤w+r) →
  (4*(k-r+w)≤H∨(4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w)) →
  Mode53.p.far H (k-r+w) G a k r w i xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-2449166645,599525277,625058456,-1224583453,-400474763,0,65277798,1449167265,0,10000000000,-298007739,0,11652560,25059681,29369794⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
  intro k r e w a H g c b v i p T u z L xT yT h lev div gh isrc we ff fx cost
  norm_num[Level53] at lev
  subst H
  have zp:=h.cz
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
  simp only[Mode53.far,Mode53.spec] at cost
  have bucket:=h.bucket gh
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have fy:-6*256≤yT∨ -6*256+1*4*(k-r+w)≤yT:=by clear * - cost;omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2449166645)*v+(599525277)*k+(625058456)*(r-u)+(-1224583453)*e+(-400474763)*(w-u)+(65277798)*c+(1449167265)*e+(10000000000)*T+(-298007739)*g+(11652560)*L+(25059681)*xT+(29369794)*yT):=by clear * - contra;omega
  rcases ff with ff|ff
  ·rcases fy with fy|fy
   ·linarith only[un,ut,nb,so,ii,hiv,cz,we,isrc,lf,xf,bad,gh,ff,fy]
   ·linarith only[un,ut,nb,so,ii,hiv,ki,cz,isrc,lf,xf,bad,gh,ff,fy]
  ·rcases fy with fy|fy
   ·rcases fx with fx|fx|fx
    ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,au,lf,xf,bad,gh,ff,fx,fy]
    ·rcases lt_or_ge (w) (256) with csplit0|csplit0
     ·linarith only[un,ut,ii,hiv,cz,isrc,au,xf,bad,gh,ff,fx,fy,csplit0]
     ·rcases hv with hv|hv
      ·linarith only[un,ut,nb,so,an,cz,hv,we,isrc,xf,bad,ff,fx,fy,csplit0]
      ·linarith only[un,ut,nb,so,hiv,hv,isrc,au,xf,bad,cm,ff,fx,fy,csplit0]
    ·linarith only[un,ut,nb,so,ii,hiv,we,isrc,au,lf,xf,bad,cm,ff,fx,fy]
   ·rcases fx with fx|fx|fx
    ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,au,lf,xf,bad,gh,ff,fx,fy]
    ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,au,xf,bad,gh,ff,fx,fy]
    ·linarith only[un,ut,nb,so,ii,hiv,we,isrc,au,lf,xf,bad,cm,ff,fx,fy]

private theorem ratedP256x72_near:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 256 H →
  H≤G → i+v≤e → k=r-w → 3*w≤2*r+3*i-4*v → (v=1 → 2≤r) → 0≤L → -H≤xT →
  Near Mode53.p.spec G H a r w i L xT yT → 0≤Line53.price (⟨1000001000,1000001000,-2449166645,599525277,625058456,-1224583453,-400474763,0,65277798,1449167265,0,10000000000,-298007739,0,11652560,25059681,29369794⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
  intro k r e w a H g c b v i p T u z L xT yT h lev gh isrc nk nw nr nl nx cost
  norm_num[Level53] at lev
  subst H
  have zp:=h.cz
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
  simp only[Mode53.spec] at my0 mz0
  have step:=h.step gh
  have bucket:=h.bucket gh
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have nv2:v≤0∨2≤r:=by clear * - nr nv hiv ii;omega
  have mg:M≤4*g-256∨4*g≤L∧4*g≤M:=by clear * - mg0;omega
  have my:g=256∨ -2*256+2*M≤yT:=by clear * - my0;omega
  have mz:2*256≤g∨M≤256∧ -4*256≤yT∨M≤2*256∧2*256≤L∧0≤xT∧1*256≤yT∨M≤3*256∧2*256≤L∧256≤xT∧6*256≤yT∨4*256≤L∧3*256≤xT∧6*256≤yT:=by
   rcases step with q|q
   ·exact .inr (mz0 q)
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2449166645)*v+(599525277)*k+(625058456)*(r-u)+(-1224583453)*e+(-400474763)*(w-u)+(65277798)*c+(1449167265)*e+(10000000000)*T+(-298007739)*g+(11652560)*L+(25059681)*xT+(29369794)*yT):=by clear * - contra;omega
  rcases nm with nm|nm
  ·rcases mz with mz|mz|mz|mz|mz
   ·rcases my with my|my
    ·linarith only[my,mz]
    ·linarith only[un,ut,nb,so,ii,hiv,isrc,au,bad,cm,nw,nl,nx,nm,mx,my,mz]
   ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,au,bad,gh,nw,nm,ml,mx,mz]
   ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,au,bad,gh,nw,nm,mx,mz]
   ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,au,bad,gh,nw,nm,ml,mx,mz]
   ·linarith only[un,ut,nb,so,ii,hiv,rn,cz,isrc,au,bad,cm,nw,nm,ml,mx,mz]
  ·rcases mg with mg|mg
   ·rcases my with my|my
    ·rcases mz with mz|mz|mz|mz|mz
     ·linarith only[my,mz]
     ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,bad,gh,nw,nm,ml,mx,mz]
     ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,bad,gh,nw,nm,mx,mz]
     ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,bad,nw,nm,ml,mx,mg,mz]
     ·linarith only[un,ut,nb,so,ii,hiv,isrc,bad,cm,nw,nm,mg,my,mz]
    ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,bad,gh,nw,nm,ml,mx,mg,my]
   ·rcases mz with mz|mz|mz|mz|mz
    ·rcases my with my|my
     ·linarith only[my,mz]
     ·linarith only[un,ut,nb,so,ii,hiv,rn,isrc,bad,cm,nw,nm,mx,mg,my,mz]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·linarith only[gh,mg,mz]
    ·rcases hv with hv|hv
     ·rcases my with my|my
      ·linarith only[un,ut,nb,so,ii,rn,en,hv,bad,cm,nw,mg,my,mz]
      ·linarith only[un,ut,nb,so,rn,en,cz,hv,bad,cm,nw,nm,mg,my,mz]
     ·rcases nv2 with nv2|nv2
      ·rcases my with my|my
       ·linarith only[un,ut,ii,hv,isrc,bad,cm,nk,nv2,mg,my,mz]
       ·linarith only[un,ut,ii,cz,hv,isrc,bad,cm,nk,nv2,mg,my,mz]
      ·rcases my with my|my
       ·linarith only[un,ut,nb,so,ii,hiv,isrc,bad,cm,nw,nv2,mg,my,mz]
       ·linarith only[un,ut,nb,so,ii,hiv,cz,isrc,bad,cm,nw,nv2,mg,my,mz]

private theorem ratedP256x72_main:
 ∀ {k r e w a H G c b v i p T u z L xT yT:ℤ},
  Frame53 k r e w a H G c b v i p T u z L xT → Level53 256 H → H∣4*(k-r+w) →
  High53 k r e w a H G b v i → Mode53.p.main H (k-r+w) G L xT yT →
  0≤Line53.price (⟨1000001000,1000001000,-2449166645,599525277,625058456,-1224583453,-400474763,0,65277798,1449167265,0,10000000000,-298007739,0,11652560,25059681,29369794⟩ : Line53) k r e w a G c b v i p T u z L xT yT e:=by
  intro k r e w a H g c b v i p T u z L xT yT h lev div high cost
  norm_num[Level53] at lev
  subst H
  have zp:=h.cz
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
  have lit:=h.pay.litH (by have := h.q.hH;omega) hw we
  unfold Light54.SH Light54.HighLimit at lit
  have mp:=h.pay.mid (by have := h.q.hH;omega)
  have dp:=h.pay.direct (by have := h.q.hH;omega)
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  simp only[Mode53.spec] at rest
  unfold Main at one
  simp only[Mode53.spec] at one
  have step:=h.step gh
  have bucket:=h.bucket gh
  have stepR:r-e=2*((r-e)/2):=by clear * - hp;omega
  have stepD:k-r+w=64*((k-r+w)/64):=by clear * - div;omega
  have hv:v≤0∨a=1∧w+4≤2*k∧1≤r:=by clear * - hv1 hiv nv ii;omega
  have wh:r+1≤w:=by clear * - hw;omega
  have gdiv:g=256*(g/256):=by clear * - hg;omega
  have cdiv:c=512*(c/512)∧c≤g:=by clear * - hg cg;omega
  have first:g=256∨ -2*256≤yT:=by clear * - rest step;omega
  have dbl:g≤256∨3*256≤g∨4*(k-r+w)≤9*256∨4*(k-r+w)=10*256∧0≤L∨11*256≤4*(k-r+w):=by clear * - hb2 hg bucket;omega
  have trp:g≤2*256∨4*256≤g∨4*(k-r+w)≤15*256∨4*(k-r+w)=16*256∧0≤L∧ -256≤xT∨17*256≤4*(k-r+w):=by clear * - hb3 hg bucket;omega
  have ma:2*256≤g∨4*(k-r+w)=0*256∧0≤L∧ -256≤xT∧ -6*256≤yT∨4*(k-r+w)=1*256∧0≤xT∧ -6*256≤yT∨4*(k-r+w)=2*256∧0≤L∧ -6*256≤yT∨4*(k-r+w)=3*256∧ -3*256≤yT∨4*(k-r+w)=4*256∧0≤L∧ -256≤xT∧ -2*256≤yT∨4*(k-r+w)=5*256∧0≤xT∧0*256≤yT∨4*(k-r+w)=6*256∧0≤L∧0*256≤yT∨7*256≤4*(k-r+w)∧ -6*256≤yT:=by
   rcases step with q|q
   ·right;have hv:=one q;norm_num at hv ⊢;exact hv
   exact .inl q
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  by_contra! contra
  have bad:0≤ -1-((1000001000)*(i-b)+(1000001000)*b+(-2449166645)*v+(599525277)*k+(625058456)*(r-u)+(-1224583453)*e+(-400474763)*(w-u)+(65277798)*c+(1449167265)*e+(10000000000)*T+(-298007739)*g+(11652560)*L+(25059681)*xT+(29369794)*yT):=by clear * - contra;omega
  rcases lt_or_ge ((g/256)) (2) with csplit9|csplit9
  ·rcases ma with ma|ma|ma|ma|ma|ma|ma|ma|ma
   ·rcases lt_or_ge ((c/512)) (1) with csplit1|csplit1
    ·linarith only[cm,cdiv,ma,csplit1]
    ·rcases first with first|first
     ·linarith only[first,ma]
     ·rcases dbl with dbl|dbl|dbl|dbl|dbl
      ·linarith only[dbl,ma]
      ·rcases trp with trp|trp|trp|trp|trp
       ·linarith only[dbl,trp]
       ·linarith only[un,ut,nb,so,ii,an,we,w2,au,lf,xf,bad,cm,isrc,first,trp]
       ·linarith only[un,ut,nb,so,ii,hiv,we,au,lf,xf,bad,cm,isrc,first,dbl,trp]
       ·linarith only[un,ut,nb,so,ii,en,we,w2,au,bad,cm,isrc,first,trp]
       ·rcases lt_or_ge ((g/256)) (4) with csplit0|csplit0
        ·linarith only[un,ut,ii,w2,w5,uv,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit0]
        ·linarith only[un,ut,nb,so,ii,an,we,w2,au,lf,xf,bad,gdiv,cm,isrc,first,csplit0]
      ·linarith only[un,ut,nb,so,ii,hiv,we,au,lf,xf,bad,cm,isrc,first,dbl,ma]
      ·linarith only[un,ut,nb,so,ii,hiv,we,au,xf,bad,cdiv,isrc,first,dbl,ma,csplit1]
      ·rcases lt_or_ge ((g/256)) (3) with csplit2|csplit2
       ·rcases hv with hv|hv
        ·linarith only[un,ut,ii,en,hv,w2,w5,lf,xf,bad,gdiv,cdiv,first,dbl,csplit2,csplit1]
        ·linarith only[un,ut,ii,en,hv,we,w2,w5,lf,xf,bad,gdiv,cdiv,first,dbl,csplit2,csplit1]
       ·rcases trp with trp|trp|trp|trp|trp
        ·linarith only[gdiv,trp,csplit2]
        ·linarith only[un,ut,nb,so,ii,an,we,w2,au,lf,xf,bad,cm,isrc,first,trp]
        ·linarith only[un,ut,nb,so,ii,hiv,we,au,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit2]
        ·linarith only[un,ut,nb,so,ii,en,we,w2,au,bad,cm,isrc,first,trp]
        ·rcases lt_or_ge ((g/256)) (4) with csplit0|csplit0
         ·linarith only[un,ut,ii,w2,w5,uv,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit0]
         ·linarith only[un,ut,nb,so,ii,an,we,w2,au,lf,xf,bad,gdiv,cm,isrc,first,csplit0]
   ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
   ·linarith only[nb,so,nv,hiv,an,wh,we,gh,ma]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (w) (257) with csplit3|csplit3
     ·linarith only[an,wh,we,gh,csplit3]
     ·linarith only[un,ut,nb,so,nv,hiv,an,we,xf,bad,cm,isrc,ma,csplit3]
    ·linarith only[an,hv,wh,we,gh,ma]
   ·linarith only[un,ut,nb,so,ii,hiv,cz,we,au,lf,xf,bad,gh,isrc,ma]
   ·rcases lt_or_ge (k) (156) with csplit4|csplit4
    ·rcases hv with hv|hv
     ·rcases lt_or_ge (k) (153) with csplit5|csplit5
      ·linarith only[nb,so,nv,hiv,an,we,gh,ma,csplit5]
      ·rcases lt_or_ge (i) (1) with csplit6|csplit6
       ·rcases lt_or_ge (k) (154) with csplit7|csplit7
        ·linarith only[nb,so,nv,an,we,gh,ma,csplit6,csplit7]
        ·rcases lt_or_ge (((r-e)/2)) (103) with csplit8|csplit8
         ·linarith only[un,ut,ii,an,cz,stepR,hv,we,bad,gh,ma,csplit7,csplit8]
         ·linarith only[un,ut,nb,so,ii,en,stepR,hv,bad,gdiv,cm,ma,csplit8,csplit9]
       ·rcases lt_or_ge (w) (308) with csplit10|csplit10
        ·linarith only[un,ut,an,cz,hv,we,bad,gh,isrc,ma,csplit6,csplit10]
        ·linarith only[un,ut,hv,bad,gdiv,cm,isrc,ma,csplit5,csplit6,csplit10,csplit9]
     ·linarith only[hv,we,gh,ma,csplit4]
    ·rcases lt_or_ge (w) (307) with csplit11|csplit11
     ·linarith only[un,ut,ii,hiv,cz,we,au,bad,gh,isrc,ma,csplit11]
     ·linarith only[un,ut,ii,hiv,bad,gdiv,cm,isrc,ma,csplit4,csplit11,csplit9]
   ·rcases lt_or_ge (w) (333) with csplit12|csplit12
    ·linarith only[un,ut,ii,hiv,cz,we,au,lf,bad,gh,isrc,ma,csplit12]
    ·rcases lt_or_ge (w) (334) with csplit13|csplit13
     ·rcases hv with hv|hv
      ·rcases lt_or_ge (i) (1) with csplit6|csplit6
       ·rcases lt_or_ge (k) (167) with csplit14|csplit14
        ·linarith only[nb,so,nv,csplit12,csplit6,csplit14]
        ·linarith only[un,ut,ii,en,hv,lf,bad,gdiv,cm,ma,csplit12,csplit9,csplit14]
       ·linarith only[un,ut,an,cz,hv,we,lf,bad,gh,isrc,ma,csplit13,csplit6]
      ·linarith only[hv,we,gdiv,ma,csplit12,csplit9]
     ·rcases lt_or_ge (k) (166) with csplit15|csplit15
      ·linarith only[nb,so,nv,hiv,csplit13,csplit15]
      ·rcases hv with hv|hv
       ·rcases lt_or_ge (i) (1) with csplit6|csplit6
        ·linarith only[un,ut,nb,so,nv,en,lf,bad,gdiv,cm,ma,csplit13,csplit9,csplit6]
        ·linarith only[un,ut,hv,lf,bad,gdiv,cm,isrc,ma,csplit13,csplit9,csplit15,csplit6]
       ·linarith only[hv,we,gdiv,ma,csplit13,csplit9]
   ·linarith only[un,ut,ii,hiv,w2,w5,xf,bad,gdiv,cm,isrc,ma,csplit9]
   ·rcases hv with hv|hv
    ·rcases lt_or_ge (((k-r+w)/64)) (8) with csplit19|csplit19
     ·rcases lt_or_ge (((r-e)/2)) (86) with csplit16|csplit16
      ·rcases lt_or_ge (w) (342) with csplit17|csplit17
       ·linarith only[un,ut,ii,an,cz,stepR,hv,we,lf,xf,bad,gh,ma,csplit16,csplit17]
       ·rcases lt_or_ge (k) (277) with csplit18|csplit18
        ·linarith only[nv,hiv,w2,w5,gdiv,isrc,ma,csplit9,csplit18]
        ·rcases lt_or_ge (i) (1) with csplit6|csplit6
         ·linarith only[eu,stepR,w5,gdiv,csplit9,csplit16,csplit17,csplit6]
         ·linarith only[un,ut,stepD,hv,lf,xf,bad,gdiv,cm,isrc,ma,csplit9,csplit17,csplit18,csplit6,csplit19]
      ·rcases lt_or_ge (w) (343) with csplit20|csplit20
       ·linarith only[un,ut,ii,en,stepR,hv,lf,xf,bad,gdiv,cm,ma,csplit9,csplit16,csplit20]
       ·rcases lt_or_ge (k) (278) with csplit21|csplit21
        ·rcases lt_or_ge (i) (1) with csplit6|csplit6
         ·linarith only[nv,w5,gdiv,isrc,ma,csplit9,csplit20,csplit21,csplit6]
         ·linarith only[un,ut,stepR,hv,w5,lf,xf,bad,gdiv,cm,isrc,ma,csplit9,csplit16,csplit6]
        ·linarith only[un,ut,ii,en,stepD,hv,lf,xf,bad,gdiv,cm,ma,csplit9,csplit20,csplit21,csplit19]
     ·linarith only[un,ut,ii,stepD,hv,w2,w5,lf,xf,bad,gdiv,cm,isrc,ma,csplit9,csplit19]
    ·rcases lt_or_ge (((r-e)/2)) (86) with csplit16|csplit16
     ·rcases lt_or_ge (w) (343) with csplit20|csplit20
      ·rcases lt_or_ge (v) (1) with csplit22|csplit22
       ·rcases lt_or_ge (i) (1) with csplit6|csplit6
        ·linarith only[eu,stepR,hv,we,w5,gh,csplit16,csplit6]
        ·linarith only[un,ut,cz,hv,we,lf,xf,bad,gh,isrc,ma,csplit20,csplit22,csplit6]
       ·linarith only[hiv,eu,stepR,hv,we,w2,gh,csplit16,csplit22]
      ·linarith only[nv,hiv,hv,we,w5,gdiv,isrc,csplit9,csplit20]
     ·linarith only[un,ut,ii,en,stepR,hv,we,lf,xf,bad,gdiv,cm,isrc,ma,csplit9,csplit16]
  ·rcases lt_or_ge ((c/512)) (1) with csplit1|csplit1
   ·linarith only[gdiv,cm,cdiv,csplit9,csplit1]
   ·rcases first with first|first
    ·linarith only[gdiv,first,csplit9]
    ·rcases dbl with dbl|dbl|dbl|dbl|dbl
     ·linarith only[gdiv,dbl,csplit9]
     ·rcases trp with trp|trp|trp|trp|trp
      ·linarith only[dbl,trp]
      ·linarith only[un,ut,nb,so,ii,an,we,w2,au,lf,xf,bad,cm,isrc,first,trp]
      ·linarith only[un,ut,nb,so,ii,hiv,we,au,lf,xf,bad,cm,isrc,first,dbl,trp]
      ·linarith only[un,ut,nb,so,ii,en,we,w2,au,bad,cm,isrc,first,trp]
      ·rcases lt_or_ge ((g/256)) (4) with csplit0|csplit0
       ·linarith only[un,ut,ii,w2,w5,uv,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit0]
       ·linarith only[un,ut,nb,so,ii,an,we,w2,au,lf,xf,bad,gdiv,cm,isrc,first,csplit0]
     ·linarith only[un,ut,nb,so,ii,hiv,we,au,lf,xf,bad,gdiv,cm,isrc,first,dbl,csplit9]
     ·linarith only[un,ut,nb,so,ii,hiv,we,au,xf,bad,gdiv,cdiv,isrc,first,dbl,csplit9,csplit1]
     ·rcases lt_or_ge ((g/256)) (3) with csplit2|csplit2
      ·rcases hv with hv|hv
       ·linarith only[un,ut,ii,en,hv,w2,w5,lf,xf,bad,gdiv,cdiv,first,dbl,csplit2,csplit1]
       ·linarith only[un,ut,ii,en,hv,we,w2,w5,lf,xf,bad,gdiv,cdiv,first,dbl,csplit2,csplit1]
      ·rcases trp with trp|trp|trp|trp|trp
       ·linarith only[gdiv,trp,csplit2]
       ·linarith only[un,ut,nb,so,ii,an,we,w2,au,lf,xf,bad,cm,isrc,first,trp]
       ·linarith only[un,ut,nb,so,ii,hiv,we,au,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit2]
       ·linarith only[un,ut,nb,so,ii,en,we,w2,au,bad,cm,isrc,first,trp]
       ·rcases lt_or_ge ((g/256)) (4) with csplit0|csplit0
        ·linarith only[un,ut,ii,w2,w5,uv,lf,xf,bad,gdiv,cm,isrc,first,trp,csplit0]
        ·linarith only[un,ut,nb,so,ii,an,we,w2,au,lf,xf,bad,gdiv,cm,isrc,first,csplit0]

theorem ratedP256x72 : Eligible53 .p 256 ⟨1000001000,1000001000,-2449166645,599525277,625058456,-1224583453,-400474763,0,65277798,1449167265,0,10000000000,-298007739,0,11652560,25059681,29369794⟩:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 rw[if_neg (by decide)]
 exact ⟨ratedP256x72_zero,ratedP256x72_far,ratedP256x72_near,ratedP256x72_main⟩

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem SB73F16x209n0A:Rules53 .f 16 ⟨940608,940608,-1002496,316548,419452,-736000,-154556,0,99486,531392,0,102304,-283386,0,29394,0,5527⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -16 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[t0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pole.1,h.q.hv.1,l0,y0]
  ·linarith only[h.q.hv.1,erz,ezr,h.q.hc,h.q.hi,h.pay.pole.1,un,h.q.hL,y0,t0]
  ·have tf:4*(k-r+w)≤ -16:=by omega
   rcases splitGap53 h.q.hp (by decide) (1) with d0x0|d0x0
   ·linarith only[h.q.hv.1,ez,kwz,d0x0,tf]
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·linarith only[h.so,h.q.he.2,kwz,ez,h.q.hc,h.b0,h.q.hi,uk,ut,h.q.hL,y0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·linarith only[d3x0,d0x0,d2x0,h.q.hc,h.b0,d4x0,h.q.hi,h.so,h.q.hL,y0,h.q.he.2,d1x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·linarith only[d3x0,ay,d0x0,d2x0,h.q.hc,h.b0,h.so,h.q.hi,d4x1,ut,h.q.hL,y0,d5x0,d1x0]
        ·rcases step53 k (0) with d6x0|d6x0
         ·linarith only[h.q.hv.1,h.so,d6x0,d0x0,h.q.hc,h.b0,ez,d3x0,ut,h.q.hL,y0,d1x0]
         ·linarith only[d6x0,ez,d0x0,h.q.hi,h.q.hc,d3x0,ut,h.q.hL,y0,d2x0,d1x0]
       ·linarith only[h.q.hi,h.q.he.2,d4x1,h.q.hc,h.b0,d4x2,h.so,d3x0,ut,h.q.hL,y0,d2x0,tf]
       ·linarith only[h.q.hi,d4x1,h.so,h.q.hc,h.b0,d4x2,h.q.he.2,d3x0,ut,h.q.hL,y0,d2x0,tf]
       ·linarith only[h.q.hi,h.q.he.2,d4x1,h.q.hc,h.b0,d4x2,h.so,d3x0,ut,h.q.hL,y0,d2x0,tf]
       ·linarith only[h.q.he.2,h.so,ez,d4x1,h.q.hc,h.b0,d4x2,d3x0,ut,h.q.hL,y0,h.q.hi,tf]
       ·linarith only[h.q.he.2,ez,d4x1,h.q.hc,h.b0,h.so,d4x2,d3x0,ut,h.q.hL,y0,h.q.hi,tf]
      ·linarith only[d2x0,h.q.he.2,d3x4,h.q.hc,d3x1,d0x0,h.q.hi,h.q.hL,y0,um,d1x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[d2x0,ez,kz,h.q.hi,h.q.hc,d0x0,uv,ut,h.q.hL,y0,kwz]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases more (by omega) with d0x0|d0x0
   ·linarith only[d0x0,av,h.so,h.q.ha,h.b0,h.q.hc,h.q.he.2,h.q.hi,z0x0,h.pay.pole.1,h.q.hv.1,h.q.hL,z0x1,hg]
   ·linarith only[z0x0,d0x0,h.so,h.q.hi,h.q.hv.2,h.q.hc,h.b0,h.q.he.2,uv,ut,h.q.hL,z0x1,hg]
  ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,her,gr,h.b0,ie,uv,ut,h.q.hL,z0x1,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hi,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,h.q.hv.1,wax0,wax1,lmu,hg]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,uv,ut,wax0,wax1,lmu,hg]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hi,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,h.q.hv.1,hg,wax0,wax3,wax1]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,uv,ut,hg,wax0,wax3,wax1]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hi,h.so,h.q.ha,wax0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,h.q.hv.1,hg,d0x0,lmu,wax3]
    ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
     ·linarith only[h.so,hk,h.q.he.2,wax0,h.q.hc,h.b0,h.q.hv.2,d1x0,um,ut,hg,d0x0,lmu,wax3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,g0x0,h.b0,ie,uv,ut,cm,wax1,d1x0,wax3]
   ·linarith only[ue,re,rv,ur,g0x0,h.b0,h.so,h.q.hi,uk,ut,cm,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,h.q.hi,h.so,h.q.ha,d0x0,av,h.b0,h.q.he.2,cm,h.pay.pole.1,h.q.hv.1,y,re,lmu,g0x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·linarith only[d1x0,g0x0]
    ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.he.2,h.b0,h.pay.pole.1,d1x1,ue,ut,y,rv,lmu,g0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.so,d1x1,h.q.he.2,d2x0,d0x0,hk,h.b0,h.q.hi,ut,y,d3x0,lmu,um,d1x0]
      ·linarith only[d3x0,re,rv,ur,ue,h.b0,h.so,h.q.hi,uk,ut,d3x1,d1x1,y,d1x0]
     ·have vr:=hv d2x0
      rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.so,d1x1,h.q.hv.2,d0x0,hk,h.b0,h.q.hi,h.q.he.2,uv,ut,y,d3x0,lmu,d1x0]
      ·linarith only[vr,d3x0,ie,h.q.hi,h.q.he.2,h.b0,h.so,uv,ut,d3x1,hk,d1x1,y,d1x0]
    ·linarith only[h.so,hk,h.q.hi,d1x1,d0x0,h.b0,h.pay.pole.1,h.q.he.2,ue,ut,y,rv,lmu,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[hw,high.eq,h.q.hv.2,h.q.ha,h.b0,h.q.hv.1,h.so,wax0,hg]
   ·linarith only[h.q.hv.1,high.eq,h.q.hv.2,hw,h.q.ha,wax0,h.b0,h.so,hg]
   ·linarith only[hw,high.eq,h.pay.pole.1,h.b0,h.q.hv.1,av,h.q.hc,h.so,hg,la,ut,wax1,wax2,wax0]
   ·rcases step53 r (14) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (6) with d1x0|d1x0
     ·linarith only[d1x0,high.eq,h.so,h.q.hv.1,h.q.ha,h.q.hv.2,hg,wax0,h.b0,h.q.he.2]
     ·linarith only[d1x0,high.eq,d0x0,h.q.ha,h.so,h.b0,ie,hg,h.q.hv.1,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.he.2,h.q.hi,d2x0,d0x0,g0x0,h.b0,d1x0,h.so,cm,high.eq,ut,h.q.hL,wax1,la]
      ·linarith only[h.so,um,wax0,h.q.hi,h.q.hc,h.b0,d1x0,d2x2,hg,d2x1,high.eq,h.q.hL,wax1,h.q.he.2]
     ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
      ·linarith only[h.q.he.2,d1x3,d2x0,hg,d1x1,high.eq,wax0]
      ·linarith only[ie,high.eq,d2x0,hw,h.q.hi,g0x0,d1x0,d1x1]
   ·linarith only[high.eq,av,h.so,la,h.b0,h.q.hc,h.q.he.1,hg,h.pay.pole.1,ut,wax1,wax3,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·rcases step53 k (9) with d1x0|d1x0
     ·linarith only[h.so,h.q.hv.2,h.q.hv.1,h.q.ha,h.b0,high.eq,hg,d1x0,wax0]
     ·rcases step53 i (0) with d2x0|d2x0
      ·linarith only[h.q.hv.1,la,d0x0,h.q.ha,high.eq,h.b0,h.q.he.2,hg,d2x0,wax0]
      ·linarith only[h.q.he.2,d1x0,h.q.ha,high.eq,h.q.hc,h.q.hv.2,cm,d2x0,av,ut,h.q.hL,wax2,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·linarith only[h.so,h.q.hi,d1x0,cm,g0x0,h.b0,h.q.he.1,d0x0,d2x0,h.q.hL,wax2,d3x0,wax0]
       ·linarith only[d0x0,high.eq,h.q.he.1,d1x0,g0x0,cm,h.q.hi,d2x0,ut,h.q.hL,wax2,d3x0,wax0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·linarith only[ay,d3x1,d4x0]
        ·rcases step53 r (12) with d5x0|d5x0
         ·linarith only[h.q.hv.1,high.eq,h.so,d3x1,d5x0,h.b0,ie,hg,d0x0,wax0]
         ·linarith only[d0x0,h.so,h.q.hi,g0x0,h.b0,d5x0,cm,d2x0,ut,h.q.hL,wax2,d1x0,wax0]
       ·linarith only[h.q.he.2,high.eq,d3x2,h.q.hi,h.b0,h.q.hc,h.so,h.q.hv.1,d2x0,ut,h.q.hL,wax2,hg,wax0]
      ·linarith only[h.q.he.2,high.eq,h.so,d1x0,d2x2,h.q.hc,h.b0,hg,h.q.hi,d2x1,um,h.q.hL,wax2,wax0]
     ·linarith only[av,high.eq,d0x0,g0x0,ie,cm,h.q.hi,d1x0,ut,h.q.hL,wax2,d1x1,wax0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.he.2,d0x0,cm,h.q.ha,lm,g0x0,h.q.hi,d1x0,high.eq,av,wax1,wax2,wax0]
     ·rcases step53 k (13) with d2x0|d2x0
      ·rcases step53 r (10) with d3x0|d3x0
       ·linarith only[h.q.hv.1,hg,h.q.hv.2,d1x1,h.q.ha,high.eq,d3x0,lm]
       ·linarith only[high.eq,d1x1,d2x0,h.q.hv.2,d3x0,g0x0,cm,d1x2,d1x0,ut,wax1,wax2,wax0]
      ·linarith only[d0x0,d1x2,d2x0,high.eq,h.q.ha,h.q.he.2,cm,h.q.hi,av,ut,wax1,wax2,wax0]
     ·rcases step53 k (13) with d2x0|d2x0
      ·linarith only[d2x0,h.q.he.2,d0x0,lm,g0x0,high.eq,d1x1,wax0]
      ·linarith only[d2x0,cm,high.eq,h.q.ha,h.q.hc,d0x0,h.q.he.2,d1x0,ut,wax1,wax2,h.q.hi,wax0]
     ·linarith only[d0x0,lm,h.q.he.1,ie,g0x0,cm,high.eq,d1x0,ut,wax1,wax2,d1x1,wax0]
     ·linarith only[h.q.hi,high.eq,cm,lm,g0x0,ie,d1x1,d0x0,d1x0,ut,wax1,wax2,wax0]
    ·linarith only[d0x0,h.q.hi,high.eq,g0x0,h.q.he.2,cm,high.w2,uv,ut,wax1,wax2,d0x1,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hi,lm,h.q.he.2,av,g0x0,high.eq,cm,high.w2,ut,h.q.hL,y7,uv,wax0]
    ·linarith only[ge8,h.q.hi,lm,h.q.he.2,high.eq,g0x0,av,cm,high.w2,ut,h.q.hL,wax1,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,la,g0x1,high.w2,lm,h.b0,h.q.he.2,h.so,h.q.hi,ut,h.q.hL,y,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,g0x1,la,high.w2,lm,high.eq,h.b0,h.q.he.2,h.so,h.q.hi,ut,h.q.hL,y,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,la,high.w2,g0x1,lm,h.b0,h.q.he.2,h.so,h.q.hi,ut,h.q.hL,y,g0x0]

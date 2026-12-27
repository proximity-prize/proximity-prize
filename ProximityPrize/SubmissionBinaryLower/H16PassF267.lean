import ProximityPrize.SubmissionBinaryLower.SB73F16x209n0A
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Strong53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
set_option Elab.async false
section ProofsH16PassF267
set_option linter.all false
set_option Elab.async false
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payF267:Rules53 .f 16 ⟨612512162,306256251,-289697742,100000200,137592151,-237591751,-43396982,0,30859061,50,0,100000000,-89713613,20,9570495,0,1714389⟩:=by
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
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,kz,t0,l0,y0]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -16:=by omega
   rcases splitGap53 h.q.hp (by decide) (1) with d0x0|d0x0
   ·linarith only[h.q.hv.1,ez,kwz,tf,d0x0]
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uk,ez,kz,kwz,y0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,uk,y0,d0x0,d1x0,d2x0,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,y0,d0x0,d1x0,d2x0,d3x1,d4x0]
       ·rcases step53 w (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,kwz,y0,d0x0,d1x0,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,d2x0,d3x1,d3x2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,kz,kwz,y0,d0x0,d2x0,d2x5,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases more (by omega) with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,av,cm,hg,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,gr,her,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,hL,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,hk,wax0,wax1,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases nu with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,hg,hk,wax0,wax1,wax3,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (3) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,un,ut,hg,hk,wax0,wax1,wax3,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,hk,g0x0,wax1,wax3,d0x0,d2x0]
    ·have vr:=hv d0x0
     rcases nu with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hg,hs,wax0,wax1,wax3,d0x0,d0x1,d0x5,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (3) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.hv.2,hg,wax0,d0x0,d1x0,d2x0]
      ·rcases step53 w (4) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,hk,g0x0,wax1,wax3,d0x0,d0x5,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,g0x0,wax1,wax3,d0x0,d0x5,d3x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.cz,re,un,ut,hk,g0x0,wax0,wax2,d0x0,d1x0]
     ·rcases step53 k (0) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,re,un,ut,g0x0,wax0,wax2,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,hk,g0x0,wax0,wax2,d0x0,d1x0,d2x0]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,g0x0,wax0,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,av,ue,cm,hs,lmu,g0x0,y,d0x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·linarith only[g0x0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,hk,lmu,g0x0,y,d0x0,d1x1,d2x0,d3x0]
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,ue,hk,g0x0,y,d1x1,d2x0,d3x0,d3x1]
     ·have vr:=hv d2x0
      rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,lmu,g0x0,y,d0x0,d1x1,d2x0,d2x5,d3x0]
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,g0x0,y,d1x1,d2x0,d2x5,vr,d3x0,d3x1]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,hk,lmu,y,d0x0,d1x0,d1x1,d2x0,d3x0]
      ·rcases step53 w (0) with d4x0|d4x0
       ·linarith only[h.q.hi,h.q.hr,h.bi,h.cz,re,un,ut,hk,y,d1x0,d1x1,d2x0,d3x0,d3x1,d4x0]
       ·rcases step53 k (0) with d5x0|d5x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,re,un,ut,y,d1x0,d1x1,d3x0,d3x1,d4x0,d5x0]
        ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,hk,y,d1x0,d1x1,d2x0,d3x0,d3x1,d4x0,d5x0]
     ·have vr:=hv d2x0
      rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,lmu,y,d0x0,d1x0,d1x1,d2x0,d2x5,d3x0]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·linarith only[h.q.he.2,vr,d4x0]
       ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hk,y,d1x0,d1x1,d2x0,d2x5,d3x0,d3x1,d4x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,ue,cm,hk,rv,lmu,y,d0x0,d1x1]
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
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (14) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,un,ut,hg,la,high.eq,wax0,wax1,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,g0x0,wax0,wax1,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hg,high.eq,wax0,wax1,d1x0,d1x1,d1x5]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,un,ut,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases step53 r (11) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.cz,un,ut,av,hg,la,high.eq,wax0,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
      ·linarith only[h.q.he.2,d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,g0x0,wax0,wax2,d1x0,d2x0]
     ·rcases step53 r (12) with d2x0|d2x0
      ·linarith only[hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,g0x0,wax0,wax2,d1x0,d1x1,d1x5,d2x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases step53 k (13) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x2,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,wax0,wax1,wax2,d0x0,d2x0]
     ·rcases step53 k (13) with d2x0|d2x0
      ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x0,d1x1,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,wax0,wax1,wax2,d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option linter.unusedVariables false

theorem passF267 {x:ℕ→ℚ} {z back joint cr xr sr:ℚ}
 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
 (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (fee:Fee53 .f ((x 18-x 19)/2) (x 15-2*x 19) (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) sr)
 (prices:∀ d:Line53,Eligible53 .f 16 d → 0≤d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr)
 (hy:31000≤x 15-2*x 19) (cap:joint≤x 15-2*x 19):Tight71 x z:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have row:=prices ⟨612512162,306256251,-289697742,100000200,137592151,-237591751,-43396982,0,30859061,50,0,100000000,-89713613,20,9570495,0,1714389⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payF267⟩
 norm_num[Line53.total,Line53.offset] at row
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with sig|sig
 ·rw[max_eq_left sig] at fee
  exfalso
  rcases (band.pair1671 rfl).1 with hy73|⟨j73,_⟩
  ·linarith only[fee,cap,row,gate.short41b,gate.cross13,b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cc,hy73]
  ·have paySB73F16x209n0A:=prices ⟨940608,940608,-1002496,316548,419452,-736000,-154556,0,99486,531392,0,102304,-283386,0,29394,0,5527⟩ ⟨by decide,by decide,by decide,SB73F16x209n0A⟩
   norm_num[Line53.total,Line53.offset] at paySB73F16x209n0A
   linarith only[fee,hy,gate.short41b,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cc,paySB73F16x209n0A,j73]
 ·rw[max_eq_right sig] at fee
  exfalso
  linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short41b,gate.cross13,band.cap,band.cc,fee,hy,row,sig]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end ProofsH16PassF267

section ProofsStableA6463
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def Bfr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 775119238 (.sub (.v 0) (.v 1))) (.mul 287542544 (.v 1))) (.mul (-459250669) (.v 2))) (.mul 218250967 (.v 3))) (.mul 159723995 (.sub (.v 4) (.v 5)))) (.mul (-377974362) (.v 6))) (.mul (-69291427) (.sub (.v 7) (.v 5)))) (.mul 14229108 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 36960874 (.v 11))) (.mul 150000500 (.v 10))) (.mul 21716055 (.v 12))) (.mul 11130582 (.v 13))) (.mul 14631780 (.v 14))) (.mul 3542137 (.v 15))) (.k 0)
private noncomputable def Bfr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def Bfr2:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def Bfr3:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def Bfr4:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def Bfr5:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr6:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def Bfr7:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def Bfr8:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def Bfr9:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def Bfr10:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def Bfr11:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def Bfr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def Bfr13:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def Bfr14:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def Bfr15:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def Bfr16:FQ.R:=.le (.k 64) (.v 12)
private noncomputable def Bfr17:FQ.R:=.le (.mul (-6) (.k 64)) (.v 15)
private noncomputable def Bfr18:FQ.R:=.le (.neg (.k 64)) (.v 13)
private noncomputable def Bfr19:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def Bfr20:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def Bfr21:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def Bfr22:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def Bfr23:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def Bfr24:FQ.R:=.le (.mul (-4) (.k 64)) (.v 15)
private noncomputable def Bfr25:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def Bfr26:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr27:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def Bfr28:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def Bfr29:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.neg (.k 64))
private noncomputable def Bfr30:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 7))
private noncomputable def Bfr31:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def Bfr32:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def Bfr33:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def Bfr34:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def Bfr35:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def Bfr36:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def Bfr37:FQ.R:=.le (.neg (.k 64)) (.v 14)
private noncomputable def Bfr38:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr39:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def Bfr40:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def Bfr41:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def Bfr42:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def Bfr43:FQ.R:=.le (.v 4) (.k 16)
private noncomputable def Bfr44:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def Bfr45:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 0))
private noncomputable def Bfr46:FQ.R:=.le (.add (.k 16) (.k 1)) (.v 4)
private noncomputable def Bfr47:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def Bfr48:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def Bfr49:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def Bfr50:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def Bfr51:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def Bfr52:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def Bfr53:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def Bfr54:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def Bfr55:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def Bfr56:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def Bfr57:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def Bfr58:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def Bfr59:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def Bfr60:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def Bfr61:FQ.R:=.le (.add (.sub (.v 8) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def Bfr62:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 8))
private noncomputable def Bfr63:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def Bfr64:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def Bfr65:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 775119238 (.sub (.v 0) (.v 1))) (.mul 287542544 (.v 1))) (.mul (-459250669) (.v 2))) (.mul 218250967 (.v 3))) (.mul 159723995 (.sub (.v 4) (.v 5)))) (.mul (-377974362) (.v 6))) (.mul (-69291427) (.sub (.v 7) (.v 5)))) (.mul 14229108 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 36960874 (.v 11))) (.mul 50 (.v 6))) (.mul 150000500 (.v 10))) (.mul (-141549677) (.v 16))) (.mul 21716055 (.v 12))) (.mul 11130582 (.v 13))) (.mul 14631780 (.v 14))) (.mul 3542137 (.v 15))) (.k 0)
private noncomputable def Bfr66:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def Bfr67:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def Bfr68:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 11)
private noncomputable def Bfr69:FQ.R:=.le (.k 64) (.v 16)
private noncomputable def Bfr70:FQ.R:=.le (.sub (.mul 2 (.v 16)) (.v 0)) (.v 4)
private noncomputable def Bfr71:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def Bfr72:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def Bfr73:FQ.R:=.le (.add (.mul 2 (.v 16)) (.v 8)) (.add (.v 7) (.v 4))
private noncomputable def Bfr74:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr75:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def Bfr76:FQ.R:=.le (.v 16) (.v 4)
private noncomputable def Bfr77:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def Bfr78:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 64))
private noncomputable def Bfr79:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def Bfr80:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def Bfr81:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr82:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def Bfr83:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def Bfr84:FQ.R:=.le (.mul (-2) (.k 64)) (.v 15)
private noncomputable def Bfr85:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 8) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def Bfr86:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def Bfr87:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def Bfr88:FQ.R:=.le (.v 17) (.mul 2 (.k 64))
private noncomputable def Bfr89:FQ.R:=.le (.mul 2 (.k 64)) (.v 13)
private noncomputable def Bfr90:FQ.R:=.le (.mul 0 (.k 64)) (.v 15)
private noncomputable def Bfr91:FQ.R:=.le (.v 17) (.mul 3 (.k 64))
private noncomputable def Bfr92:FQ.R:=.le (.k 64) (.v 14)
private noncomputable def Bfr93:FQ.R:=.le (.mul 7 (.k 64)) (.v 15)
private noncomputable def Bfr94:FQ.R:=.eq (.v 16) (.k 64)
private noncomputable def Bfr95:FQ.R:=.le (.mul 4 (.k 64)) (.v 13)
private noncomputable def Bfr96:FQ.R:=.le (.mul 3 (.k 64)) (.v 14)
private noncomputable def Bfr97:FQ.R:=.le (.mul 15 (.k 64)) (.v 15)
private noncomputable def Bfr98:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def Bfr99:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def Bfr100:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def Bfr101:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def Bfr102:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def Bfr103:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def Bfr104:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def Bfr105:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 7)
private noncomputable def Bfr106:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def Bfr107:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def Bfr108:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def Bfr109:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr110:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 13)
private noncomputable def Bfr111:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 64))) (.v 14)
private noncomputable def Bfr112:FQ.R:=.le (.mul 2 (.k 64)) (.v 16)
private noncomputable def Bfr113:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def Bfr114:FQ.R:=.le (.v 17) (.sub (.mul 4 (.v 16)) (.k 64))
private noncomputable def Bfr115:FQ.R:=.le (.mul 2 (.k 64)) (.v 0)
private noncomputable def Bfr116:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def Bfr117:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def Bfr118:FQ.R:=.le (.mul 4 (.v 16)) (.v 13)
private noncomputable def Bfr119:FQ.R:=.le (.mul 4 (.v 16)) (.v 17)
private noncomputable def Bfr120:FQ.R:=.eq (.v 11) (.v 16)
private noncomputable def Bfr121:FQ.R:=.eq (.v 16) (.mul 3 (.k 64))
private noncomputable def Bfr122:FQ.R:=.le (.mul 2 (.v 16)) (.mul 3 (.v 11))
private noncomputable def Bfr123:FQ.R:=.le (.mul 4 (.k 64)) (.v 11)
private noncomputable def Bfr124:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def Bfr125:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def Bfr126:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def Bfr127:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def Bfr128:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def Bfr129:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 64))
private noncomputable def Bfr130:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 64))
private noncomputable def Bfr131:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def Bfr132:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def Bfr133:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 16)) (.v 8)) (.v 4))
private noncomputable def Bfr134:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 64))
private noncomputable def Bfr135:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 64))
private noncomputable def Bfr136:FQ.R:=.le (.mul 3 (.k 64)) (.v 15)
private noncomputable def Bfr137:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 64))
private noncomputable def Bfr138:FQ.R:=.le (.v 7) (.k 83)
private noncomputable def Bfr139:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 7)
private noncomputable def Bfr140:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def Bfr141:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def Bfr142:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def Bfr143:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def Bfr144:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def Bfr145:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def Bfr146:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def Bfr147:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 20))
private noncomputable def Bfr148:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def Bfr149:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr150:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def Bfr151:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def Bfr152:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def Bfr153:FQ.R:=.eq (.v 7) (.k 64)
private noncomputable def Bfr154:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 64))
private noncomputable def Bfr155:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr156:FQ.R:=.le (.v 2) (.k 53)
private noncomputable def Bfr157:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def Bfr158:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr159:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def Bfr160:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def Bfr161:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr162:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr163:FQ.R:=.eq (.v 16) (.mul 2 (.k 64))
private noncomputable def Bfr164:FQ.R:=.le (.mul 4 (.k 64)) (.v 16)
private noncomputable def Bfr165:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 100000360 (.sub (.v 0) (.v 1))) (.mul 350 (.v 1))) (.mul (-93793538) (.v 2))) (.mul 40303022 (.v 3))) (.mul 37277047 (.sub (.v 4) (.v 5)))) (.mul (-30923129) (.v 6))) (.mul (-8115182) (.sub (.v 7) (.v 5)))) (.mul 23612206 (.v 9))) (.mul 20000000500 (.v 8))) (.mul 11347079 (.v 10))) (.mul 1754476 (.v 11))) (.mul 1891175 (.v 12))) (.k 0)
private noncomputable def Bfr166:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def Bfr167:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def Bfr168:FQ.R:=.le (.mul 2 (.v 5)) (.v 8)
private noncomputable def Bfr169:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def Bfr170:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def Bfr171:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def Bfr172:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 100000360 (.sub (.v 0) (.v 1))) (.mul 350 (.v 1))) (.mul (-93793538) (.v 2))) (.mul 40303022 (.v 3))) (.mul 37277047 (.sub (.v 4) (.v 5)))) (.mul (-30923129) (.v 6))) (.mul (-8115182) (.sub (.v 7) (.v 5)))) (.mul 23612206 (.v 10))) (.mul 20000000500 (.v 9))) (.mul 11347079 (.v 11))) (.mul 1754476 (.v 12))) (.mul 1891175 (.v 13))) (.k 0)
private noncomputable def Bfr173:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def Bfr174:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def Bfr175:FQ.R:=.le (.k 64) (.v 10)
private noncomputable def Bfr176:FQ.R:=.le (.mul (-6) (.k 64)) (.v 12)
private noncomputable def Bfr177:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def Bfr178:FQ.R:=.le (.mul (-6) (.k 64)) (.v 13)
private noncomputable def Bfr179:FQ.R:=.le (.neg (.k 64)) (.v 11)
private noncomputable def Bfr180:FQ.R:=.le (.mul (-4) (.k 64)) (.v 12)
private noncomputable def Bfr181:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def Bfr182:FQ.R:=.le (.mul (-4) (.k 64)) (.v 13)
private noncomputable def Bfr183:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def Bfr184:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 100000360 (.sub (.v 0) (.v 1))) (.mul 350 (.v 1))) (.mul (-93793538) (.v 2))) (.mul 40303022 (.v 3))) (.mul 37277047 (.sub (.v 4) (.v 5)))) (.mul (-30923129) (.v 6))) (.mul (-8115182) (.sub (.v 7) (.v 5)))) (.mul 23612206 (.v 9))) (.mul 50 (.v 6))) (.mul 20000000500 (.v 8))) (.mul (-35357946) (.v 13))) (.mul 11347079 (.v 10))) (.mul 1754476 (.v 11))) (.mul 1891175 (.v 12))) (.k 0)
private noncomputable def Bfr185:FQ.R:=.le (.sub (.v 13) (.k 64)) (.v 9)
private noncomputable def Bfr186:FQ.R:=.le (.k 64) (.v 13)
private noncomputable def Bfr187:FQ.R:=.le (.sub (.mul 2 (.v 13)) (.v 0)) (.v 4)
private noncomputable def Bfr188:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 100000360 (.sub (.v 0) (.v 1))) (.mul 350 (.v 1))) (.mul (-93793538) (.v 2))) (.mul 40303022 (.v 3))) (.mul 37277047 (.sub (.v 4) (.v 5)))) (.mul (-30923129) (.v 6))) (.mul (-8115182) (.sub (.v 7) (.v 5)))) (.mul 23612206 (.v 10))) (.mul 50 (.v 6))) (.mul 20000000500 (.v 9))) (.mul (-35357946) (.v 14))) (.mul 11347079 (.v 11))) (.mul 1754476 (.v 12))) (.mul 1891175 (.v 13))) (.k 0)
private noncomputable def Bfr189:FQ.R:=.le (.sub (.v 14) (.k 64)) (.v 10)
private noncomputable def Bfr190:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def Bfr191:FQ.R:=.le (.add (.mul 2 (.v 14)) (.v 8)) (.add (.v 7) (.v 4))
private noncomputable def Bfr192:FQ.R:=.le (.v 13) (.v 4)
private noncomputable def Bfr193:FQ.R:=.le (.v 15) (.k 64)
private noncomputable def Bfr194:FQ.R:=.le (.mul (-2) (.k 64)) (.v 13)
private noncomputable def Bfr195:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 8) (.mul 2 (.v 14))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def Bfr196:FQ.R:=.le (.v 14) (.k 64)
private noncomputable def Bfr197:FQ.R:=.le (.mul (-2) (.k 64)) (.v 12)
private noncomputable def Bfr198:FQ.R:=.le (.sub (.mul 4 (.v 13)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 14)
private noncomputable def Bfr199:FQ.R:=.le (.v 15) (.mul 2 (.k 64))
private noncomputable def Bfr200:FQ.R:=.le (.mul 2 (.k 64)) (.v 12)
private noncomputable def Bfr201:FQ.R:=.le (.mul 0 (.k 64)) (.v 13)
private noncomputable def Bfr202:FQ.R:=.le (.v 14) (.mul 2 (.k 64))
private noncomputable def Bfr203:FQ.R:=.le (.mul 2 (.k 64)) (.v 11)
private noncomputable def Bfr204:FQ.R:=.le (.mul 0 (.k 64)) (.v 12)
private noncomputable def Bfr205:FQ.R:=.le (.v 15) (.mul 3 (.k 64))
private noncomputable def Bfr206:FQ.R:=.le (.mul 7 (.k 64)) (.v 13)
private noncomputable def Bfr207:FQ.R:=.le (.v 14) (.mul 3 (.k 64))
private noncomputable def Bfr208:FQ.R:=.le (.mul 7 (.k 64)) (.v 12)
private noncomputable def Bfr209:FQ.R:=.le (.sub (.sub (.mul 2 (.v 5)) (.v 3)) (.mul 6 (.v 0))) (.mul 4 (.v 2))
private noncomputable def Bfr210:FQ.R:=.le (.v 4) (.v 3)
private noncomputable def Bfr211:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def Bfr212:FQ.R:=.eq (.v 2) (.sub (.v 3) (.v 5))
private noncomputable def Bfr213:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def Bfr214:FQ.R:=.le (.v 2) (.neg (.k 1))
private noncomputable def Bfr215:FQ.R:=.eq (.v 13) (.k 64)
private noncomputable def Bfr216:FQ.R:=.le (.mul 15 (.k 64)) (.v 12)
private noncomputable def Bfr217:FQ.R:=.le (.sub (.v 15) (.k 64)) (.v 12)
private noncomputable def Bfr218:FQ.R:=.le (.mul 2 (.k 64)) (.v 14)
private noncomputable def Bfr219:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul 2 (.v 15))) (.v 13)
private noncomputable def Bfr220:FQ.R:=.le (.sub (.v 14) (.k 64)) (.v 11)
private noncomputable def Bfr221:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul 2 (.v 14))) (.v 12)
private noncomputable def Bfr222:FQ.R:=.le (.v 14) (.sub (.mul 4 (.v 13)) (.k 64))
private noncomputable def Bfr223:FQ.R:=.le (.mul 4 (.v 13)) (.v 11)
private noncomputable def Bfr224:FQ.R:=.le (.mul 4 (.v 13)) (.v 14)
private noncomputable def Bfr225:FQ.R:=.eq (.v 9) (.v 13)
private noncomputable def Bfr226:FQ.R:=.eq (.v 13) (.mul 3 (.k 64))
private noncomputable def Bfr227:FQ.R:=.le (.mul 2 (.v 13)) (.mul 3 (.v 9))
private noncomputable def Bfr228:FQ.R:=.le (.mul 4 (.k 64)) (.v 9)
private noncomputable def Bfr229:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 14)) (.v 8)) (.v 4))
private noncomputable def Bfr230:FQ.R:=.le (.mul 3 (.k 64)) (.v 13)
private noncomputable def Bfr231:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 64))
private noncomputable def Bfr232:FQ.R:=.le (.v 4) (.k 44)
private noncomputable def Bfr233:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def Bfr234:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def Bfr235:FQ.R:=.eq (.v 14) (.k 64)
private noncomputable def Bfr236:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def Bfr237:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def Bfr238:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr239:FQ.R:=.eq (.v 14) (.mul 2 (.k 64))
private noncomputable def Bfr240:FQ.R:=.eq (.v 10) (.v 14)
private noncomputable def Bfr241:FQ.R:=.eq (.v 14) (.mul 3 (.k 64))
private noncomputable def Bfr242:FQ.R:=.le (.mul 2 (.v 14)) (.mul 3 (.v 10))
private noncomputable def Bfr243:FQ.R:=.le (.mul 4 (.k 64)) (.v 14)
private noncomputable def Bfr244:FQ.R:=.le (.mul 4 (.k 64)) (.v 10)
private noncomputable def Bfr245:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 313513874 (.sub (.v 0) (.v 1))) (.mul 156757107 (.v 1))) (.mul (-245700146) (.v 2))) (.mul 61425261 (.v 3))) (.mul 61425411 (.sub (.v 4) (.v 5)))) (.mul (-49899751) (.v 6))) (.mul (-11504097) (.sub (.v 7) (.v 5)))) (.mul 37419610 (.v 9))) (.mul 20000000500 (.v 8))) (.mul 17961421 (.v 10))) (.mul 3382006 (.v 11))) (.mul 2993565 (.v 12))) (.k 0)
private noncomputable def Bfr246:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def Bfr247:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def Bfr248:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr249:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def Bfr250:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def Bfr251:FQ.R:=.eq (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 4))) (.neg (.k 64))
private noncomputable def Bfr252:FQ.R:=.le (.v 0) (.add (.v 1) (.v 4))
private noncomputable def Bfr253:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 8))
private noncomputable def Bfr254:FQ.R:=.eq (.v 3) (.k 0)
private noncomputable def Bfr255:FQ.R:=.le (.mul 2 (.add (.k 8) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr256:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 313513874 (.sub (.v 0) (.v 1))) (.mul 156757107 (.v 1))) (.mul (-245700146) (.v 2))) (.mul 61425261 (.v 3))) (.mul 61425411 (.sub (.v 4) (.v 5)))) (.mul (-49899751) (.v 6))) (.mul (-11504097) (.sub (.v 7) (.v 5)))) (.mul 37419610 (.v 9))) (.mul 50 (.v 6))) (.mul 20000000500 (.v 8))) (.mul (-58431447) (.v 13))) (.mul 17961421 (.v 10))) (.mul 3382006 (.v 11))) (.mul 2993565 (.v 12))) (.k 0)
private noncomputable def Bfr257:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 313513874 (.sub (.v 0) (.v 1))) (.mul 156757107 (.v 1))) (.mul (-245700146) (.v 2))) (.mul 61425261 (.v 3))) (.mul 61425411 (.sub (.v 4) (.v 5)))) (.mul (-49899751) (.v 6))) (.mul (-11504097) (.sub (.v 7) (.v 5)))) (.mul 37419610 (.v 10))) (.mul 50 (.v 6))) (.mul 20000000500 (.v 9))) (.mul (-58431447) (.v 14))) (.mul 17961421 (.v 11))) (.mul 3382006 (.v 12))) (.mul 2993565 (.v 13))) (.k 0)
private noncomputable def Bfr258:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 313513874 (.sub (.v 0) (.v 1))) (.mul 156757107 (.v 1))) (.mul (-245700146) (.v 2))) (.mul 61425261 (.v 3))) (.mul 61425411 (.sub (.v 4) (.v 5)))) (.mul (-49899751) (.v 6))) (.mul (-11504097) (.sub (.v 7) (.v 5)))) (.mul 37419610 (.v 11))) (.mul 50 (.v 6))) (.mul 20000000500 (.v 10))) (.mul (-58431447) (.v 15))) (.mul 17961421 (.v 12))) (.mul 3382006 (.v 13))) (.mul 2993565 (.v 14))) (.k 0)
private noncomputable def Bfr259:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def Bfr260:FQ.R:=.le (.k 64) (.v 15)
private noncomputable def Bfr261:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 15)) (.v 8)) (.v 4))
private noncomputable def Bfr262:FQ.R:=.le (.mul (-6) (.k 64)) (.v 14)
private noncomputable def Bfr263:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def Bfr264:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr265:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def Bfr266:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def Bfr267:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def Bfr268:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def Bfr269:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def Bfr270:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def Bfr271:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr272:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr273:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def Bfr274:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def Bfr275:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 13)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
@[reducible] private noncomputable def Bfrc0:List FQ.C:=[⟨[Bfr115,Bfr116],[1,1]⟩,⟨[Bfr100,Bfr107],[1,1]⟩]
private theorem Bfrk0:FQ.allOk 1 Bfrc0=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc1:List FQ.C:=[⟨[Bfr54,Bfr55,Bfr56],[1,1,1]⟩,⟨[Bfr106,Bfr107,Bfr108],[1,1,1]⟩]
private theorem Bfrk1:FQ.allOk 2 Bfrc1=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc2:List FQ.C:=[⟨[Bfr143,Bfr4,Bfr42,Bfr158,Bfr103],[3,2,1,1,2]⟩]
private theorem Bfrk2:FQ.allOk 4 Bfrc2=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc3:List FQ.C:=[⟨[Bfr2,Bfr3,Bfr98,Bfr99,Bfr58,Bfr100],[4,1,1,1,2,3]⟩,⟨[Bfr251,Bfr252,Bfr253,Bfr56,Bfr254],[1,4,4,(-4),4]⟩]
private theorem Bfrk3:FQ.allOk 5 Bfrc3=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc4:List FQ.C:=[⟨[Bfr3,Bfr27,Bfr28,Bfr29,Bfr30],[4,4,4,1,4]⟩,⟨[Bfr143,Bfr3,Bfr144,Bfr20,Bfr145,Bfr146,Bfr147],[5,3,3,3,4,1,6]⟩,⟨[Bfr3,Bfr209,Bfr210,Bfr211,Bfr212,Bfr213,Bfr214],[6,1,6,6,(-7),5,11]⟩,⟨[Bfr143,Bfr25,Bfr267,Bfr268,Bfr269,Bfr272],[2,1,1,(-3),1,1]⟩,⟨[Bfr273,Bfr267,Bfr268,Bfr269,Bfr274],[1,1,(-5),1,1]⟩]
private theorem Bfrk4:FQ.allOk 6 Bfrc4=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc5:List FQ.C:=[⟨[Bfr143,Bfr144,Bfr265,Bfr266,Bfr267,Bfr268,Bfr269,Bfr270],[3,1,2,(-1),1,(-5),(-1),3]⟩]
private theorem Bfrk5:FQ.allOk 7 Bfrc5=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc6:List FQ.C:=[⟨[Bfr2,Bfr66,Bfr124,Bfr3,Bfr125,Bfr126,Bfr127,Bfr128,Bfr129],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Bfr2,Bfr66,Bfr124,Bfr3,Bfr125,Bfr126,Bfr127,Bfr128,Bfr130],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Bfr150,Bfr151,Bfr152,Bfr153,Bfr154,Bfr101,Bfr155,Bfr156],[14,4,12,8,(-3),6,6,12]⟩,⟨[Bfr2,Bfr66,Bfr124,Bfr3,Bfr125,Bfr126,Bfr128,Bfr231,Bfr232],[14,6,6,2,2,12,(-6),1,10]⟩]
private theorem Bfrk6:FQ.allOk 8 Bfrc6=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc7:List FQ.C:=[⟨[Bfr165,Bfr166,Bfr2,Bfr66,Bfr20,Bfr4,Bfr5,Bfr41,Bfr34,Bfr10,Bfr12,Bfr1,Bfr6,Bfr167],[6,141673236,193226310,95617537,184322003,503163652,96836408,68082474,98053179,87485595,(-48145316),10526856,11347050,120000003000]⟩,⟨[Bfr165,Bfr166,Bfr2,Bfr66,Bfr20,Bfr5,Bfr41,Bfr71,Bfr168,Bfr34,Bfr12,Bfr1,Bfr6,Bfr169],[2,47224412,1012412344,338153082,258323750,200000020,22694158,39970839135,29161865,61846258,(-183769656),3508952,3782350,503163652]⟩,⟨[Bfr165,Bfr166,Bfr25,Bfr4,Bfr41,Bfr71,Bfr21,Bfr168,Bfr12,Bfr1,Bfr6,Bfr170,Bfr42,Bfr171],[2,47224412,700,200000020,22694158,39970839135,61846258,29161865,16230364,3508952,3782350,96836408,187587076,3522528]⟩,⟨[Bfr165,Bfr166,Bfr4,Bfr41,Bfr71,Bfr168,Bfr34,Bfr11,Bfr12,Bfr1,Bfr6,Bfr170,Bfr42,Bfr99],[2,47224412,200000020,22694158,39970839135,29161865,30922779,30923479,(-14693115),3508952,3782350,65912929,94817339,58323730]⟩,⟨[Bfr165,Bfr166,Bfr2,Bfr66,Bfr20,Bfr4,Bfr5,Bfr34,Bfr10,Bfr12,Bfr1,Bfr175,Bfr176,Bfr167],[6,141673236,193226310,95617537,184322003,503163652,96836408,98053179,87485595,(-48145316),10526856,68082474,11347050,120000003000]⟩,⟨[Bfr165,Bfr166,Bfr2,Bfr66,Bfr20,Bfr5,Bfr71,Bfr168,Bfr34,Bfr12,Bfr1,Bfr175,Bfr176,Bfr169],[2,47224412,1012412344,338153082,258323750,200000020,39970839135,29161865,61846258,(-183769656),3508952,22694158,3782350,503163652]⟩,⟨[Bfr165,Bfr166,Bfr25,Bfr4,Bfr71,Bfr21,Bfr168,Bfr12,Bfr1,Bfr175,Bfr176,Bfr170,Bfr42,Bfr171],[2,47224412,700,200000020,39970839135,61846258,29161865,16230364,3508952,22694158,3782350,96836408,187587076,3522528]⟩,⟨[Bfr165,Bfr166,Bfr4,Bfr71,Bfr168,Bfr34,Bfr11,Bfr12,Bfr1,Bfr175,Bfr176,Bfr170,Bfr42,Bfr99],[2,47224412,200000020,39970839135,29161865,30922779,30923479,(-14693115),3508952,22694158,3782350,65912929,94817339,58323730]⟩,⟨[Bfr165,Bfr166,Bfr179,Bfr124,Bfr2,Bfr66,Bfr20,Bfr4,Bfr41,Bfr7,Bfr168,Bfr11,Bfr23,Bfr180],[2,47224412,3508952,34990150,102921448,96835708,58323730,200000020,22694158,79941678270,40000001000,96836408,(-20151511),3782350]⟩,⟨[Bfr165,Bfr166,Bfr179,Bfr124,Bfr2,Bfr66,Bfr20,Bfr4,Bfr7,Bfr168,Bfr11,Bfr23,Bfr175,Bfr176],[2,47224412,3508952,34990150,102921448,96835708,58323730,200000020,79941678270,40000001000,96836408,(-20151511),22694158,3782350]⟩,⟨[Bfr165,Bfr166,Bfr179,Bfr124,Bfr2,Bfr66,Bfr4,Bfr41,Bfr7,Bfr168,Bfr10,Bfr11,Bfr26,Bfr176],[2,47224412,3508952,93313880,219568908,96835708,200000020,22694158,80058325730,40000001000,58323730,96836408,20151511,3782350]⟩,⟨[Bfr165,Bfr166,Bfr179,Bfr124,Bfr4,Bfr5,Bfr41,Bfr67,Bfr32,Bfr34,Bfr36,Bfr180,Bfr38,Bfr167],[24,566692944,42107424,1119758160,2141472148,258528092,272329896,313432140,386452620,903500404,(-15940931),45388200,958412852,480000012000]⟩,⟨[Bfr165,Bfr166,Bfr179,Bfr124,Bfr2,Bfr5,Bfr41,Bfr71,Bfr168,Bfr34,Bfr36,Bfr180,Bfr38,Bfr169],[2,47224412,3508952,596476832,1012412344,200000020,22694158,39970839135,29161865,399999340,(-45942414),3782350,258323750,503163652]⟩,⟨[Bfr165,Bfr166,Bfr179,Bfr124,Bfr25,Bfr4,Bfr41,Bfr71,Bfr168,Bfr180,Bfr38,Bfr170,Bfr42,Bfr53],[2,47224412,3508952,12707836,700,200000020,22694158,39970839135,29161865,3782350,74554094,80606044,187587076,16230364]⟩,⟨[Bfr165,Bfr166,Bfr179,Bfr4,Bfr5,Bfr41,Bfr71,Bfr168,Bfr34,Bfr36,Bfr180,Bfr170,Bfr42,Bfr57],[4,94448824,7017904,338153082,61846958,45388316,79941678270,58323730,123692516,37277047,7564700,186626360,4093804,178494418]⟩,⟨[Bfr165,Bfr166,Bfr179,Bfr66,Bfr4,Bfr41,Bfr71,Bfr47,Bfr36,Bfr180,Bfr38,Bfr48,Bfr49,Bfr50],[2,47224412,3508952,96835708,200000020,22694158,40000001000,96836408,4057591,3782350,58323730,(-102921448),58323730,3522528]⟩,⟨[Bfr165,Bfr166,Bfr179,Bfr2,Bfr66,Bfr4,Bfr5,Bfr7,Bfr168,Bfr34,Bfr51,Bfr36,Bfr175,Bfr176],[12,283346472,21053712,580125436,559879080,1006327304,193672816,479650069620,240000006000,371077548,543615196,111831141,136164948,22694100]⟩,⟨[Bfr165,Bfr166,Bfr179,Bfr2,Bfr66,Bfr4,Bfr5,Bfr41,Bfr7,Bfr168,Bfr34,Bfr51,Bfr63,Bfr183],[12,283346472,21053712,580125436,559879080,1006327304,193672816,136164948,479650069620,240000006000,371077548,543615196,111831141,22694100]⟩,⟨[Bfr245,Bfr166,Bfr124,Bfr25,Bfr246,Bfr4,Bfr5,Bfr41,Bfr7,Bfr168,Bfr10,Bfr47,Bfr1,Bfr6],[5,187098050,57627701,476658032,599,726264548,57519287,89807105,200364651342,100000002500,307126456,192085335,16910030,14967825]⟩,⟨[Bfr245,Bfr166,Bfr124,Bfr25,Bfr246,Bfr4,Bfr5,Bfr7,Bfr168,Bfr10,Bfr47,Bfr1,Bfr175,Bfr176],[5,187098050,57627701,476658032,599,726264548,57519287,200364651342,100000002500,307126456,192085335,16910030,89807105,14967825]⟩,⟨[Bfr245,Bfr166,Bfr179,Bfr124,Bfr25,Bfr20,Bfr4,Bfr41,Bfr7,Bfr168,Bfr10,Bfr11,Bfr23,Bfr180],[4,149678440,13528024,291801288,335310996,2396,627027068,71845684,160199684464,80000002000,199682860,291717432,(-61425261),11974260]⟩,⟨[Bfr245,Bfr166,Bfr179,Bfr124,Bfr25,Bfr20,Bfr4,Bfr7,Bfr168,Bfr10,Bfr11,Bfr23,Bfr175,Bfr176],[4,149678440,13528024,291801288,335310996,2396,627027068,160199684464,80000002000,199682860,291717432,(-61425261),71845684,11974260]⟩,⟨[Bfr245,Bfr166,Bfr179,Bfr124,Bfr25,Bfr20,Bfr4,Bfr41,Bfr7,Bfr168,Bfr10,Bfr11,Bfr26,Bfr176],[4,149678440,13528024,291801288,335310996,2396,627027068,71845684,160199684464,80000002000,199682860,291717432,61425261,11974260]⟩,⟨[Bfr245,Bfr166,Bfr179,Bfr124,Bfr25,Bfr4,Bfr5,Bfr41,Bfr7,Bfr168,Bfr51,Bfr180,Bfr38,Bfr42],[1,37419610,3382006,11525660,95331846,132446981,24309786,17961421,39950079686,20000000500,12805689,2993565,61425411,148461002]⟩,⟨[Bfr245,Bfr166,Bfr179,Bfr25,Bfr4,Bfr41,Bfr71,Bfr36,Bfr180,Bfr247,Bfr48,Bfr248,Bfr49,Bfr50],[4,149678440,13528024,627028428,627027068,71845684,80000002000,61425411,11974260,445386600,982800584,245701344,199685256,199599004]⟩,⟨[Bfr245,Bfr166,Bfr179,Bfr60,Bfr25,Bfr4,Bfr41,Bfr7,Bfr168,Bfr36,Bfr180,Bfr249,Bfr250,Bfr42],[4,149678440,13528024,199599004,627028428,627027068,71845684,159800318744,80000002000,61425411,11974260,291717432,491402688,491397896]⟩,⟨[Bfr245,Bfr166,Bfr179,Bfr124,Bfr25,Bfr4,Bfr41,Bfr7,Bfr168,Bfr67,Bfr36,Bfr180,Bfr249,Bfr255],[4,149678440,13528024,291803684,627028428,627027068,71845684,160783119328,80000002000,982800584,(-61425261),11974260,291717432,491402688]⟩,⟨[Bfr245,Bfr166,Bfr179,Bfr25,Bfr4,Bfr7,Bfr168,Bfr67,Bfr34,Bfr47,Bfr51,Bfr36,Bfr175,Bfr176],[4,149678440,13528024,335224744,627027068,160000085460,80000002000,199766716,199599004,291717432,199685256,61425411,71845684,11974260]⟩,⟨[Bfr245,Bfr166,Bfr179,Bfr25,Bfr4,Bfr41,Bfr7,Bfr168,Bfr67,Bfr34,Bfr47,Bfr51,Bfr63,Bfr183],[4,149678440,13528024,335224744,627027068,71845684,160000085460,80000002000,199766716,199599004,291717432,199685256,61425411,11974260]⟩]
private theorem Bfrk7:FQ.allOk 13 Bfrc7=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc8:List FQ.C:=[⟨[Bfr172,Bfr41,Bfr25,Bfr4,Bfr1,Bfr166,Bfr12,Bfr6,Bfr13,Bfr44,Bfr48,Bfr160,Bfr49,Bfr50,Bfr173],[1,23612206,350,100000010,11347079,20000000500,(-88721226),1754476,1891175,48418204,93793538,48418204,29161865,30923129,125998273]⟩,⟨[Bfr172,Bfr41,Bfr2,Bfr66,Bfr4,Bfr5,Bfr1,Bfr166,Bfr174,Bfr34,Bfr12,Bfr6,Bfr13,Bfr61,Bfr62],[6,141673236,18255120,8131942,503163652,96836408,68082474,119912517405,87485595,185538774,495469880,10526856,11347050,543615196,271807598]⟩,⟨[Bfr172,Bfr41,Bfr25,Bfr4,Bfr166,Bfr12,Bfr6,Bfr177,Bfr178,Bfr44,Bfr48,Bfr160,Bfr49,Bfr50,Bfr173],[1,23612206,350,100000010,20000000500,(-88721226),1754476,11347079,1891175,48418204,93793538,48418204,29161865,30923129,125998273]⟩,⟨[Bfr172,Bfr41,Bfr2,Bfr66,Bfr4,Bfr5,Bfr166,Bfr174,Bfr34,Bfr12,Bfr6,Bfr177,Bfr178,Bfr61,Bfr62],[6,141673236,18255120,8131942,503163652,96836408,119912517405,87485595,185538774,495469880,10526856,68082474,11347050,543615196,271807598]⟩,⟨[Bfr172,Bfr41,Bfr181,Bfr2,Bfr66,Bfr4,Bfr5,Bfr1,Bfr166,Bfr174,Bfr34,Bfr36,Bfr182,Bfr61,Bfr62],[6,141673236,10526856,18255120,8131942,503163652,96836408,68082474,119912517405,87485595,185538774,123867470,11347050,543615196,271807598]⟩,⟨[Bfr184,Bfr179,Bfr60,Bfr2,Bfr66,Bfr40,Bfr4,Bfr5,Bfr41,Bfr7,Bfr168,Bfr185,Bfr186,Bfr183,Bfr187],[1,1754476,30923079,16246909,77579719,24072658,91884828,8115182,11347079,39970839135,20000000500,23612206,62808354,1891175,37277047]⟩,⟨[Bfr184,Bfr179,Bfr60,Bfr2,Bfr66,Bfr4,Bfr5,Bfr41,Bfr7,Bfr168,Bfr185,Bfr186,Bfr74,Bfr176,Bfr187],[6,10526856,185538474,290062718,465478314,503163652,96836408,68082474,239825034810,120000003000,141673236,473140756,12036329,11347050,271807598]⟩,⟨[Bfr184,Bfr66,Bfr4,Bfr5,Bfr41,Bfr7,Bfr168,Bfr185,Bfr86,Bfr79,Bfr192,Bfr77,Bfr78,Bfr1,Bfr176],[2,57263664,169749564,24165416,22694158,79941678270,40000001000,47224412,9321588,6085040,23491480,65082706,(-5026283),3508952,3782350]⟩,⟨[Bfr184,Bfr179,Bfr60,Bfr25,Bfr4,Bfr41,Bfr7,Bfr168,Bfr67,Bfr185,Bfr192,Bfr77,Bfr80,Bfr81,Bfr176],[2,3508952,27013908,700,200000020,22694158,80129265346,40000001000,187587076,47224412,23491480,34832250,96836408,20151511,3782350]⟩,⟨[Bfr184,Bfr166,Bfr4,Bfr5,Bfr41,Bfr21,Bfr7,Bfr168,Bfr82,Bfr215,Bfr123,Bfr216,Bfr104,Bfr42,Bfr170],[1,23612206,99999835,175,11347079,30923079,39970839135,20000000500,6353968,35357946,1754476,1891175,1761039,93792838,46656640]⟩,⟨[Bfr184,Bfr166,Bfr60,Bfr66,Bfr4,Bfr5,Bfr41,Bfr71,Bfr82,Bfr215,Bfr123,Bfr216,Bfr48,Bfr49,Bfr173],[3,70836618,92769237,96835358,251581826,48418204,34041237,60000001500,(-24072658),106073838,5263428,5673525,(-9127560),87485595,135903799]⟩,⟨[Bfr184,Bfr166,Bfr60,Bfr2,Bfr4,Bfr5,Bfr41,Bfr7,Bfr168,Bfr86,Bfr82,Bfr215,Bfr123,Bfr216,Bfr105],[2,47224412,217005596,277892638,122419951,77580069,22694158,79941678270,40000001000,155159438,74554094,70715892,3508952,3782350,135903799]⟩,⟨[Bfr184,Bfr166,Bfr179,Bfr60,Bfr2,Bfr66,Bfr4,Bfr5,Bfr41,Bfr7,Bfr168,Bfr215,Bfr137,Bfr197,Bfr233],[6,141673236,10526856,185538474,18255120,193670716,503163652,96836408,68082474,239825034810,120000003000,212147676,(-12036329),11347050,271807598]⟩,⟨[Bfr256,Bfr179,Bfr60,Bfr25,Bfr40,Bfr4,Bfr5,Bfr41,Bfr7,Bfr168,Bfr67,Bfr185,Bfr186,Bfr183,Bfr187],[1,3382006,49899701,33906435,38417067,145252670,11504097,17961421,40149763444,20000000500,199683758,37419610,101838985,2993565,61425411]⟩,⟨[Bfr256,Bfr179,Bfr60,Bfr25,Bfr4,Bfr5,Bfr41,Bfr7,Bfr168,Bfr67,Bfr185,Bfr186,Bfr74,Bfr176,Bfr187],[4,13528024,199598804,135625740,529787924,97239144,71845684,160394162752,80000002000,593844008,149678440,509801452,12805689,11974260,296924400]⟩,⟨[Bfr256,Bfr25,Bfr4,Bfr5,Bfr41,Bfr7,Bfr168,Bfr67,Bfr185,Bfr86,Bfr192,Bfr77,Bfr78,Bfr1,Bfr176],[4,445828388,529787924,97239144,71845684,160380884504,80000002000,580565760,149678440,13278248,84047348,212877052,(-12805689),13528024,11974260]⟩,⟨[Bfr256,Bfr179,Bfr60,Bfr25,Bfr4,Bfr41,Bfr7,Bfr168,Bfr67,Bfr185,Bfr192,Bfr77,Bfr80,Bfr81,Bfr176],[4,13528024,83960896,627028428,627027068,71845684,160783119328,80000002000,982800584,149678440,84047348,115637908,291717432,61425261,11974260]⟩,⟨[Bfr256,Bfr166,Bfr25,Bfr20,Bfr246,Bfr4,Bfr41,Bfr7,Bfr168,Bfr22,Bfr82,Bfr215,Bfr123,Bfr216,Bfr42],[1,37419610,33928048,12176506,12154893,156756767,17961421,39999979387,20000000500,49899701,(-12805689),58431447,3382006,2993565,245700146]⟩,⟨[Bfr256,Bfr166,Bfr25,Bfr4,Bfr5,Bfr41,Bfr71,Bfr86,Bfr82,Bfr215,Bfr123,Bfr216,Bfr48,Bfr49,Bfr109],[1,37419610,132468934,132446981,24309786,17961421,20000000500,24331399,(-12805689),58431447,3382006,2993565,124129603,49921314,74231100]⟩,⟨[Bfr256,Bfr166,Bfr179,Bfr124,Bfr25,Bfr4,Bfr5,Bfr41,Bfr7,Bfr168,Bfr215,Bfr137,Bfr197,Bfr264,Bfr42],[4,149678440,13528024,97325596,432550140,529787924,97239144,71845684,159800318744,80000002000,233725788,(-12805689),11974260,296924400,593844008]⟩,⟨[Bfr256,Bfr166,Bfr179,Bfr60,Bfr25,Bfr4,Bfr41,Bfr7,Bfr168,Bfr67,Bfr141,Bfr275,Bfr215,Bfr161,Bfr176],[4,149678440,13528024,168921412,335310996,627027068,71845684,159923023520,80000002000,122704776,215023952,15338696,295080572,61425261,11974260]⟩,⟨[Bfr256,Bfr166,Bfr179,Bfr60,Bfr25,Bfr4,Bfr41,Bfr7,Bfr168,Bfr67,Bfr141,Bfr275,Bfr215,Bfr176,Bfr162],[4,149678440,13528024,168921412,335310996,627027068,71845684,159923023520,80000002000,122704776,215023952,15338696,295080572,11974260,61425261]⟩]
private theorem Bfrk8:FQ.allOk 14 Bfrc8=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc9:List FQ.C:=[⟨[Bfr188,Bfr181,Bfr60,Bfr2,Bfr66,Bfr71,Bfr4,Bfr5,Bfr1,Bfr7,Bfr174,Bfr189,Bfr92,Bfr72,Bfr190,Bfr191],[5,8772380,154615395,287020198,251994796,135903799,374001777,125998273,56735395,199854195675,100000002500,118061030,213078898,12620359,9455875,135903799]⟩,⟨[Bfr188,Bfr181,Bfr60,Bfr2,Bfr66,Bfr71,Bfr4,Bfr5,Bfr1,Bfr7,Bfr174,Bfr189,Bfr92,Bfr75,Bfr178,Bfr191],[5,8772380,154615395,287020198,251994796,135903799,374001777,125998273,56735395,199854195675,100000002500,118061030,213078898,12620359,9455875,135903799]⟩,⟨[Bfr184,Bfr166,Bfr60,Bfr2,Bfr66,Bfr4,Bfr5,Bfr41,Bfr7,Bfr168,Bfr186,Bfr82,Bfr1,Bfr196,Bfr197,Bfr198],[6,141673236,185538474,290062718,465478314,503163652,96836408,68082474,239825034810,120000003000,331467520,(-48145316),10526856,135903799,11347050,135903799]⟩,⟨[Bfr184,Bfr166,Bfr60,Bfr2,Bfr66,Bfr4,Bfr5,Bfr41,Bfr7,Bfr168,Bfr186,Bfr82,Bfr202,Bfr203,Bfr204,Bfr198],[6,141673236,185538474,290062718,465478314,503163652,96836408,68082474,239825034810,120000003000,331467520,(-48145316),135903799,10526856,11347050,135903799]⟩,⟨[Bfr184,Bfr166,Bfr60,Bfr2,Bfr66,Bfr4,Bfr5,Bfr41,Bfr7,Bfr168,Bfr186,Bfr82,Bfr207,Bfr203,Bfr208,Bfr198],[6,141673236,185538474,290062718,465478314,503163652,96836408,68082474,239825034810,120000003000,331467520,(-48145316),135903799,10526856,11347050,135903799]⟩,⟨[Bfr184,Bfr60,Bfr2,Bfr66,Bfr4,Bfr5,Bfr41,Bfr7,Bfr168,Bfr185,Bfr82,Bfr220,Bfr89,Bfr221,Bfr198,Bfr222],[6,185538474,290062718,465478314,503163652,96836408,68082474,239825034810,120000003000,141673236,(-48145316),10526856,62409384,11347050,135903799,102682843]⟩,⟨[Bfr184,Bfr60,Bfr2,Bfr4,Bfr5,Bfr41,Bfr21,Bfr7,Bfr168,Bfr86,Bfr82,Bfr89,Bfr221,Bfr223,Bfr224,Bfr225],[3,53700796,9127560,251581826,48418204,34041237,135903799,119912517405,60000001500,96835358,(-24072658),31204692,5673525,5263428,11347050,(-70836618)]⟩,⟨[Bfr184,Bfr4,Bfr5,Bfr41,Bfr21,Bfr7,Bfr168,Bfr82,Bfr221,Bfr223,Bfr224,Bfr226,Bfr227,Bfr104,Bfr42,Bfr170],[3,299999505,525,34041237,92769237,119912517405,60000001500,19061904,5673525,5263428,11347050,(-7592486),23612206,5283117,281378514,139969920]⟩,⟨[Bfr184,Bfr60,Bfr66,Bfr4,Bfr5,Bfr41,Bfr71,Bfr82,Bfr221,Bfr223,Bfr224,Bfr226,Bfr227,Bfr48,Bfr49,Bfr173],[3,92769237,96835358,251581826,48418204,34041237,60000001500,(-24072658),5673525,5263428,11347050,(-7592486),23612206,(-9127560),87485595,135903799]⟩,⟨[Bfr184,Bfr60,Bfr2,Bfr4,Bfr5,Bfr41,Bfr7,Bfr168,Bfr86,Bfr82,Bfr221,Bfr223,Bfr224,Bfr226,Bfr227,Bfr105],[6,651016788,833677914,367259853,232740207,68082474,239825034810,120000003000,465478314,223662282,11347050,10526856,22694100,(-15184972),47224412,407711397]⟩,⟨[Bfr184,Bfr60,Bfr2,Bfr4,Bfr5,Bfr41,Bfr21,Bfr7,Bfr168,Bfr185,Bfr86,Bfr82,Bfr221,Bfr223,Bfr224,Bfr228],[3,53700796,9127560,251581826,48418204,34041237,135903799,119912517405,60000001500,39631926,96835358,(-24072658),5673525,5263428,11347050,31204692]⟩,⟨[Bfr188,Bfr41,Bfr2,Bfr66,Bfr5,Bfr1,Bfr7,Bfr174,Bfr92,Bfr86,Bfr131,Bfr132,Bfr229,Bfr78,Bfr6,Bfr178],[3,70836618,743647266,305282622,41676280,34041237,119912517405,60000001500,152249912,36392638,129161875,238097978,(-129161875),55191811,5263428,5673525]⟩,⟨[Bfr188,Bfr41,Bfr181,Bfr60,Bfr2,Bfr66,Bfr71,Bfr4,Bfr1,Bfr7,Bfr174,Bfr92,Bfr131,Bfr229,Bfr134,Bfr201],[5,118061030,8772380,28617122,287020198,251994796,9905526,248003504,56735395,199854195675,100000002500,95017868,125998273,(-135903799),12620359,9455875]⟩,⟨[Bfr188,Bfr41,Bfr60,Bfr2,Bfr66,Bfr71,Bfr4,Bfr1,Bfr7,Bfr174,Bfr92,Bfr131,Bfr229,Bfr135,Bfr6,Bfr230],[5,118061030,28617122,287020198,251994796,9905526,248003504,56735395,199854195675,100000002500,95017868,125998273,(-135903799),12620359,8772380,9455875]⟩,⟨[Bfr188,Bfr41,Bfr60,Bfr2,Bfr66,Bfr4,Bfr1,Bfr31,Bfr234,Bfr229,Bfr141,Bfr235,Bfr142,Bfr6,Bfr178,Bfr236],[6,141673236,88702066,77688276,348830854,600000060,68082474,58323730,96836408,232185494,58323730,289173032,(-60454533),10526856,11347050,120000003000]⟩,⟨[Bfr188,Bfr41,Bfr4,Bfr1,Bfr166,Bfr174,Bfr86,Bfr229,Bfr141,Bfr235,Bfr142,Bfr6,Bfr178,Bfr237,Bfr148,Bfr149],[22,519468532,2200000220,249635738,439679230485,320780515,962583276,444088948,177022592,1666052708,(-221666621),38598472,41605850,51304756,392784192,908627386]⟩,⟨[Bfr188,Bfr41,Bfr60,Bfr66,Bfr4,Bfr1,Bfr166,Bfr174,Bfr234,Bfr229,Bfr141,Bfr235,Bfr142,Bfr6,Bfr178,Bfr238],[6,141673236,574656452,5420020,600000060,68082474,119912517405,87485595,38512678,115538034,174971190,289173032,(-60454533),10526856,11347050,142543552]⟩,⟨[Bfr188,Bfr41,Bfr2,Bfr66,Bfr4,Bfr1,Bfr166,Bfr174,Bfr86,Bfr234,Bfr229,Bfr235,Bfr142,Bfr6,Bfr178,Bfr159],[6,141673236,77688276,437532920,600000060,68082474,119912517405,87485595,202916584,213483868,465480414,289173032,(-60454533),10526856,11347050,174971190]⟩,⟨[Bfr188,Bfr41,Bfr181,Bfr60,Bfr2,Bfr66,Bfr4,Bfr1,Bfr7,Bfr174,Bfr234,Bfr229,Bfr141,Bfr235,Bfr161,Bfr178],[6,141673236,10526856,147025796,427630656,290507124,600000060,68082474,239825034810,120000003000,38512678,115538034,174971190,289173032,60454533,11347050]⟩,⟨[Bfr188,Bfr41,Bfr181,Bfr60,Bfr2,Bfr66,Bfr4,Bfr1,Bfr7,Bfr174,Bfr234,Bfr229,Bfr141,Bfr235,Bfr178,Bfr162],[6,141673236,10526856,147025796,427630656,290507124,600000060,68082474,239825034810,120000003000,38512678,115538034,174971190,289173032,11347050,60454533]⟩,⟨[Bfr188,Bfr181,Bfr60,Bfr2,Bfr66,Bfr71,Bfr4,Bfr1,Bfr7,Bfr174,Bfr234,Bfr131,Bfr229,Bfr239,Bfr240,Bfr182],[3,5263428,19694345,119206611,158769093,13515531,179090964,34041237,119912517405,60000001500,12620359,60454533,(-36108987),(-87462190),(-70836618),5673525]⟩,⟨[Bfr188,Bfr181,Bfr60,Bfr2,Bfr66,Bfr71,Bfr4,Bfr1,Bfr7,Bfr174,Bfr234,Bfr131,Bfr229,Bfr241,Bfr242,Bfr182],[3,5263428,19694345,119206611,158769093,13515531,179090964,34041237,119912517405,60000001500,12620359,60454533,(-36108987),(-63849984),23612206,5673525]⟩,⟨[Bfr188,Bfr181,Bfr60,Bfr2,Bfr66,Bfr71,Bfr4,Bfr1,Bfr7,Bfr174,Bfr234,Bfr131,Bfr229,Bfr243,Bfr244,Bfr182],[3,5263428,19694345,119206611,158769093,13515531,179090964,34041237,119912517405,60000001500,12620359,60454533,(-36108987),16625572,70836618,5673525]⟩,⟨[Bfr257,Bfr181,Bfr60,Bfr25,Bfr4,Bfr5,Bfr1,Bfr7,Bfr174,Bfr67,Bfr31,Bfr189,Bfr92,Bfr72,Bfr190,Bfr191],[4,13528024,199598804,313780380,470403044,156624024,71845684,160512932512,80000002000,178149848,178154640,149678440,272261932,16886751,11974260,178154640]⟩,⟨[Bfr257,Bfr181,Bfr60,Bfr25,Bfr4,Bfr5,Bfr1,Bfr7,Bfr174,Bfr67,Bfr31,Bfr189,Bfr92,Bfr75,Bfr178,Bfr191],[4,13528024,199598804,313780380,470403044,156624024,71845684,160512932512,80000002000,178149848,178154640,149678440,272261932,16886751,11974260,178154640]⟩,⟨[Bfr256,Bfr166,Bfr60,Bfr25,Bfr4,Bfr5,Bfr41,Bfr7,Bfr168,Bfr67,Bfr186,Bfr82,Bfr1,Bfr196,Bfr197,Bfr198],[1,37419610,49899701,33906435,132446981,24309786,17961421,40098540688,20000000500,148461002,90030753,(-12805689),3382006,37115550,2993565,37115550]⟩,⟨[Bfr256,Bfr166,Bfr60,Bfr25,Bfr4,Bfr5,Bfr41,Bfr7,Bfr168,Bfr67,Bfr186,Bfr82,Bfr202,Bfr203,Bfr204,Bfr198],[1,37419610,49899701,33906435,132446981,24309786,17961421,40098540688,20000000500,148461002,90030753,(-12805689),37115550,3382006,2993565,37115550]⟩,⟨[Bfr256,Bfr166,Bfr60,Bfr25,Bfr4,Bfr5,Bfr41,Bfr7,Bfr168,Bfr67,Bfr186,Bfr82,Bfr207,Bfr203,Bfr208,Bfr198],[1,37419610,49899701,33906435,132446981,24309786,17961421,40098540688,20000000500,148461002,90030753,(-12805689),37115550,3382006,2993565,37115550]⟩,⟨[Bfr256,Bfr60,Bfr25,Bfr4,Bfr5,Bfr41,Bfr7,Bfr168,Bfr67,Bfr185,Bfr82,Bfr220,Bfr89,Bfr221,Bfr198,Bfr222],[1,49899701,33906435,132446981,24309786,17961421,40098540688,20000000500,148461002,37419610,(-12805689),3382006,16464707,2993565,37115550,27746414]⟩,⟨[Bfr256,Bfr60,Bfr25,Bfr4,Bfr5,Bfr41,Bfr21,Bfr7,Bfr168,Bfr82,Bfr117,Bfr89,Bfr221,Bfr223,Bfr224,Bfr225],[1,49899102,108137535,132446981,24309786,17961421,599,39950079686,20000000500,(-12805689),74230501,16464707,2993565,3382006,5987130,(-37419610)]⟩,⟨[Bfr256,Bfr25,Bfr20,Bfr246,Bfr4,Bfr41,Bfr7,Bfr168,Bfr22,Bfr82,Bfr221,Bfr223,Bfr224,Bfr226,Bfr227,Bfr42],[3,101784144,36529518,36464679,470270301,53884263,119999938161,60000001500,149699103,(-38417067),8980695,10146018,17961390,(-11974511),37419610,737100438]⟩,⟨[Bfr256,Bfr25,Bfr4,Bfr5,Bfr41,Bfr71,Bfr86,Bfr82,Bfr221,Bfr223,Bfr224,Bfr226,Bfr227,Bfr48,Bfr49,Bfr109],[3,397406802,397340943,72929358,53884263,60000001500,72994197,(-38417067),8980695,10146018,17961390,(-11974511),37419610,372388809,149763942,222693300]⟩]
private theorem Bfrk9:FQ.allOk 15 Bfrc9=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc10:List FQ.C:=[⟨[Bfr256,Bfr60,Bfr25,Bfr4,Bfr5,Bfr41,Bfr21,Bfr7,Bfr168,Bfr185,Bfr82,Bfr117,Bfr221,Bfr223,Bfr224,Bfr228],[1,49899102,108137535,132446981,24309786,17961421,599,39950079686,20000000500,20954903,(-12805689),74230501,2993565,3382006,5987130,16464707]⟩,⟨[Bfr257,Bfr41,Bfr181,Bfr60,Bfr25,Bfr4,Bfr1,Bfr7,Bfr174,Bfr67,Bfr31,Bfr92,Bfr131,Bfr229,Bfr134,Bfr201],[4,149678440,13528024,42974780,313780380,313779020,71845684,160199684464,80000002000,334773872,21530616,122583492,156624024,(-178154640),16886751,11974260]⟩,⟨[Bfr257,Bfr41,Bfr60,Bfr25,Bfr4,Bfr1,Bfr7,Bfr174,Bfr67,Bfr31,Bfr92,Bfr131,Bfr229,Bfr135,Bfr6,Bfr230],[4,149678440,42974780,313780380,313779020,71845684,160199684464,80000002000,334773872,21530616,122583492,156624024,(-178154640),16886751,13528024,11974260]⟩,⟨[Bfr257,Bfr41,Bfr181,Bfr60,Bfr25,Bfr4,Bfr1,Bfr7,Bfr174,Bfr31,Bfr92,Bfr131,Bfr229,Bfr137,Bfr194,Bfr263],[12,449035320,40584072,798472084,606567268,606563188,215537052,480599053392,240000006000,399365720,1372072092,637259008,(-1036624728),134353721,35922780,836934680]⟩,⟨[Bfr257,Bfr41,Bfr181,Bfr25,Bfr4,Bfr1,Bfr166,Bfr86,Bfr229,Bfr235,Bfr137,Bfr194,Bfr264,Bfr48,Bfr160,Bfr49],[4,149678440,13528024,1210549744,627027068,71845684,80000002000,583521316,291717432,817160652,(-61425261),11974260,783120120,399279268,291717432,199685256]⟩,⟨[Bfr257,Bfr41,Bfr60,Bfr25,Bfr71,Bfr4,Bfr1,Bfr7,Bfr174,Bfr234,Bfr229,Bfr235,Bfr142,Bfr6,Bfr178,Bfr42],[4,149678440,69078784,235468368,99842628,627027068,71845684,159800318744,80000002000,130520020,291717432,295080572,(-61425261),13528024,11974260,982800584]⟩,⟨[Bfr257,Bfr41,Bfr25,Bfr4,Bfr1,Bfr166,Bfr86,Bfr229,Bfr235,Bfr142,Bfr6,Bfr178,Bfr48,Bfr160,Bfr49,Bfr271],[4,149678440,1210549744,627027068,71845684,80000002000,583521316,291717432,817160652,(-61425261),13528024,11974260,399279268,291717432,199685256,783120120]⟩,⟨[Bfr257,Bfr181,Bfr60,Bfr25,Bfr4,Bfr1,Bfr7,Bfr174,Bfr67,Bfr31,Bfr131,Bfr229,Bfr141,Bfr239,Bfr240,Bfr182],[2,6764012,38374141,162519107,190663012,35922842,80043553062,40000001000,127984517,5136391,61425261,(-66561652),28144585,(-91099630),(-74839220),5987130]⟩,⟨[Bfr257,Bfr181,Bfr60,Bfr25,Bfr4,Bfr1,Bfr7,Bfr174,Bfr67,Bfr31,Bfr131,Bfr229,Bfr141,Bfr241,Bfr242,Bfr182],[6,20292036,115122423,487557321,571989036,107768526,240130659186,120000003000,383953551,15409173,184275783,(-199684956),84433755,(-198459670),74839220,17961390]⟩,⟨[Bfr257,Bfr181,Bfr60,Bfr25,Bfr4,Bfr1,Bfr7,Bfr174,Bfr67,Bfr31,Bfr131,Bfr229,Bfr141,Bfr243,Bfr244,Bfr182],[2,6764012,38374141,162519107,190663012,35922842,80043553062,40000001000,127984517,5136391,61425261,(-66561652),28144585,16260410,74839220,5987130]⟩]
private theorem Bfrk10:FQ.allOk 15 Bfrc10=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc11:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12,Bfr13,Bfr14,Bfr15],[1,36960874,296699255,450,487576844,300,21716055,418892384,178458716,14229108,90432868,287541494,(-218250367),11130582,14631780,3542137]⟩,⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12,Bfr13,Bfr14,Bfr16,Bfr17],[1,36960874,296699255,450,487576844,300,418892384,178458716,14229108,90432868,287541494,(-218250367),11130582,14631780,21716055,3542137]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr2,Bfr20,Bfr4,Bfr6,Bfr21,Bfr7,Bfr8,Bfr22,Bfr9,Bfr11,Bfr23,Bfr24],[4,147843496,44522328,58527120,463336476,2400,1950306776,86864220,361727272,952107192,713834864,600,56916432,1150169576,(-218250967),14168548]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr2,Bfr20,Bfr4,Bfr21,Bfr7,Bfr8,Bfr22,Bfr9,Bfr11,Bfr23,Bfr16,Bfr17],[4,147843496,44522328,58527120,463336476,2400,1950306776,361727272,952107192,713834864,600,56916432,1150169576,(-218250967),86864220,14168548]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr25,Bfr2,Bfr20,Bfr4,Bfr6,Bfr21,Bfr7,Bfr8,Bfr9,Bfr11,Bfr26,Bfr17],[4,147843496,44522328,58527120,600,463336476,2400,1950306776,86864220,361727872,952106592,713834864,56916432,1150169576,218250967,14168548]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr25,Bfr4,Bfr5,Bfr6,Bfr31,Bfr32,Bfr33,Bfr34,Bfr35,Bfr36,Bfr37,Bfr24,Bfr38,Bfr39],[96,3548243904,1068535872,26311406616,41121700076,5685662548,2084741280,719684364,9254462172,1365994368,20625729668,646310004,(-81576391),1404650880,340045152,15659809084,17132036736]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr25,Bfr40,Bfr4,Bfr6,Bfr41,Bfr8,Bfr9,Bfr36,Bfr37,Bfr24,Bfr38,Bfr42,Bfr43],[4,147843496,44522328,600,1150169576,1950306776,86864220,476053296,237781568,56916432,69291427,58527120,14168548,1511897448,1837002676,1150167176]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr25,Bfr4,Bfr6,Bfr41,Bfr8,Bfr33,Bfr34,Bfr36,Bfr37,Bfr24,Bfr44,Bfr45,Bfr42,Bfr46],[4,147843496,44522328,2662067624,1950306776,86864220,476053296,237781568,1150169576,1511897448,(-505793361),58527120,14168548,1150169576,1093253144,325105228,2662069424]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr25,Bfr4,Bfr6,Bfr41,Bfr9,Bfr47,Bfr36,Bfr37,Bfr24,Bfr38,Bfr48,Bfr49,Bfr50],[4,147843496,44522328,600,1950306776,86864220,713834864,56916432,1150169576,69291427,58527120,14168548,361730272,(-463336476),475563136,1150167176]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr25,Bfr4,Bfr6,Bfr41,Bfr8,Bfr51,Bfr36,Bfr37,Bfr24,Bfr38,Bfr52,Bfr53,Bfr42],[4,147843496,44522328,1150167776,1950306776,86864220,476053296,237781568,2400,(-218250367),58527120,14168548,1511897448,56916432,1150169576,1837002676]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr2,Bfr4,Bfr5,Bfr6,Bfr41,Bfr8,Bfr34,Bfr36,Bfr37,Bfr24,Bfr52,Bfr57,Bfr58],[4,147843496,44522328,4999030020,619272964,1331033812,86864220,476053296,237781568,1511897448,159723995,58527120,14168548,56916432,1692764084,1150167776]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr3,Bfr4,Bfr5,Bfr6,Bfr41,Bfr8,Bfr34,Bfr36,Bfr37,Bfr24,Bfr52,Bfr57,Bfr59],[4,147843496,44522328,2499515010,4368545479,81276307,86864220,476053296,237781568,1511897448,159723995,58527120,14168548,56916432,443006579,1349347234]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr60,Bfr25,Bfr4,Bfr5,Bfr6,Bfr41,Bfr8,Bfr33,Bfr34,Bfr36,Bfr37,Bfr24,Bfr61,Bfr62],[12,443530488,133566984,3397696892,2401999692,4757667184,1093253144,260592660,1428159888,713344704,170749296,1137995452,1109157623,175581360,42505644,4869135808,2519942552]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr25,Bfr4,Bfr5,Bfr31,Bfr32,Bfr33,Bfr34,Bfr35,Bfr36,Bfr16,Bfr17,Bfr38,Bfr39],[96,3548243904,1068535872,1404650880,26311406616,41121700076,5685662548,719684364,9254462172,1365994368,20625729668,646310004,(-81576391),2084741280,340045152,15659809084,17132036736]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr25,Bfr40,Bfr4,Bfr41,Bfr8,Bfr9,Bfr36,Bfr16,Bfr17,Bfr38,Bfr42,Bfr43],[4,147843496,44522328,58527120,600,1150169576,1950306776,476053296,237781568,56916432,69291427,86864220,14168548,1511897448,1837002676,1150167176]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr25,Bfr4,Bfr41,Bfr8,Bfr33,Bfr34,Bfr36,Bfr16,Bfr17,Bfr44,Bfr45,Bfr42,Bfr46],[4,147843496,44522328,58527120,2662067624,1950306776,476053296,237781568,1150169576,1511897448,(-505793361),86864220,14168548,1150169576,1093253144,325105228,2662069424]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr25,Bfr4,Bfr41,Bfr9,Bfr47,Bfr36,Bfr16,Bfr17,Bfr38,Bfr48,Bfr49,Bfr50],[4,147843496,44522328,58527120,600,1950306776,713834864,56916432,1150169576,69291427,86864220,14168548,361730272,(-463336476),475563136,1150167176]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr25,Bfr4,Bfr41,Bfr8,Bfr51,Bfr36,Bfr16,Bfr17,Bfr38,Bfr52,Bfr53,Bfr42],[4,147843496,44522328,58527120,1150167776,1950306776,476053296,237781568,2400,(-218250367),86864220,14168548,1511897448,56916432,1150169576,1837002676]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr2,Bfr4,Bfr5,Bfr41,Bfr8,Bfr34,Bfr36,Bfr16,Bfr17,Bfr52,Bfr57,Bfr58],[4,147843496,44522328,58527120,4999030020,619272964,1331033812,476053296,237781568,1511897448,159723995,86864220,14168548,56916432,1692764084,1150167776]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr3,Bfr4,Bfr5,Bfr41,Bfr8,Bfr34,Bfr36,Bfr16,Bfr17,Bfr52,Bfr57,Bfr59],[4,147843496,44522328,58527120,2499515010,4368545479,81276307,476053296,237781568,1511897448,159723995,86864220,14168548,56916432,443006579,1349347234]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr60,Bfr25,Bfr4,Bfr5,Bfr41,Bfr8,Bfr33,Bfr34,Bfr36,Bfr16,Bfr17,Bfr61,Bfr62],[12,443530488,133566984,175581360,3397696892,2401999692,4757667184,1093253144,1428159888,713344704,170749296,1137995452,1109157623,260592660,42505644,4869135808,2519942552]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr60,Bfr2,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr34,Bfr51,Bfr63,Bfr64],[12,443530488,133566984,175581360,3450503328,174859292,4700750752,1150169576,260592660,2856319776,2141504592,170749296,1085189016,2235360392,479171985,42505644]⟩,⟨[Bfr188,Bfr41,Bfr60,Bfr2,Bfr66,Bfr71,Bfr4,Bfr5,Bfr1,Bfr7,Bfr174,Bfr92,Bfr82,Bfr6,Bfr193,Bfr194,Bfr195],[20,472244120,618461580,1148080792,1007979184,543615196,1496007108,503993092,226941580,799416782700,400000010000,380071472,201925744,35089520,135903799,37823500,135903799]⟩,⟨[Bfr188,Bfr41,Bfr60,Bfr2,Bfr66,Bfr71,Bfr4,Bfr5,Bfr1,Bfr7,Bfr174,Bfr92,Bfr82,Bfr199,Bfr200,Bfr201,Bfr195],[20,472244120,618461580,1148080792,1007979184,543615196,1496007108,503993092,226941580,799416782700,400000010000,380071472,201925744,135903799,35089520,37823500,135903799]⟩,⟨[Bfr188,Bfr41,Bfr60,Bfr2,Bfr66,Bfr71,Bfr4,Bfr5,Bfr1,Bfr7,Bfr174,Bfr92,Bfr82,Bfr205,Bfr200,Bfr206,Bfr195],[20,472244120,618461580,1148080792,1007979184,543615196,1496007108,503993092,226941580,799416782700,400000010000,380071472,201925744,135903799,35089520,37823500,135903799]⟩,⟨[Bfr188,Bfr60,Bfr2,Bfr66,Bfr71,Bfr4,Bfr5,Bfr1,Bfr21,Bfr7,Bfr174,Bfr189,Bfr82,Bfr217,Bfr218,Bfr219,Bfr195],[1,22533986,47337128,47043322,22147304,76478174,23521836,11347079,8389093,39970839135,20000000500,23612206,6740650,1754476,32548868,1891175,5536826]⟩,⟨[Bfr257,Bfr41,Bfr60,Bfr25,Bfr4,Bfr5,Bfr1,Bfr7,Bfr174,Bfr67,Bfr31,Bfr92,Bfr82,Bfr6,Bfr193,Bfr194,Bfr195],[1,37419610,49899701,78445095,117600761,39156006,17961421,40128233128,20000000500,44537462,44538660,30645873,16886751,3382006,11134665,2993565,11134665]⟩,⟨[Bfr257,Bfr41,Bfr60,Bfr25,Bfr4,Bfr5,Bfr1,Bfr7,Bfr174,Bfr67,Bfr31,Bfr92,Bfr82,Bfr199,Bfr200,Bfr201,Bfr195],[1,37419610,49899701,78445095,117600761,39156006,17961421,40128233128,20000000500,44537462,44538660,30645873,16886751,11134665,3382006,2993565,11134665]⟩,⟨[Bfr257,Bfr41,Bfr60,Bfr25,Bfr4,Bfr5,Bfr1,Bfr7,Bfr174,Bfr67,Bfr31,Bfr92,Bfr82,Bfr205,Bfr200,Bfr206,Bfr195],[1,37419610,49899701,78445095,117600761,39156006,17961421,40128233128,20000000500,44537462,44538660,30645873,16886751,11134665,3382006,2993565,11134665]⟩,⟨[Bfr257,Bfr60,Bfr25,Bfr4,Bfr5,Bfr1,Bfr7,Bfr174,Bfr67,Bfr31,Bfr189,Bfr82,Bfr117,Bfr217,Bfr218,Bfr219,Bfr195],[3,149699103,249459517,359864399,110405902,53884263,120299953992,60000001500,112426038,112429632,112258830,36536021,35310580,10146018,161823753,8980695,28107408]⟩,⟨[Bfr258,Bfr1,Bfr2,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr259,Bfr260,Bfr86,Bfr131,Bfr132,Bfr261,Bfr78,Bfr13,Bfr262],[4,149678440,499084372,75944060,71845684,159800318744,80000002000,43906,43906,317445032,75942700,275541504,487153850,(-275585410),114317521,13528024,11974260]⟩]
private theorem Bfrk11:FQ.allOk 16 Bfrc11=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc12:List FQ.C:=[⟨[Bfr65,Bfr18,Bfr19,Bfr60,Bfr66,Bfr40,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr67,Bfr9,Bfr68,Bfr69,Bfr64,Bfr70],[1,11130582,14631780,377974312,90432418,79668113,418285267,69291427,21716055,329679191,178458716,91652543,14229108,36960874,214859187,3542137,159723995]⟩,⟨[Bfr65,Bfr18,Bfr19,Bfr60,Bfr2,Bfr71,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr68,Bfr69,Bfr72,Bfr64,Bfr73],[20,222611640,292635600,7559486240,1463264316,2235360392,426712032,7516176488,2662069424,434321100,4760532960,3569174320,284582160,739217480,2378944724,239779877,70842740,2235360392]⟩,⟨[Bfr65,Bfr18,Bfr19,Bfr60,Bfr2,Bfr66,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr68,Bfr69,Bfr74,Bfr17,Bfr70],[12,133566984,175581360,4535691744,174859292,1085189016,4700750752,1150169576,260592660,2856319776,2141504592,170749296,443530488,3215655148,79668113,42505644,2235360392]⟩,⟨[Bfr65,Bfr18,Bfr19,Bfr60,Bfr2,Bfr71,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr68,Bfr69,Bfr75,Bfr17,Bfr73],[20,222611640,292635600,7559486240,1463264316,2235360392,426712032,7516176488,2662069424,434321100,4760532960,3569174320,284582160,739217480,2378944724,239779877,70842740,2235360392]⟩,⟨[Bfr65,Bfr19,Bfr60,Bfr25,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr67,Bfr9,Bfr68,Bfr76,Bfr77,Bfr78,Bfr13,Bfr17],[12,175581360,3555396988,1150171376,4700750752,1150169576,260592660,3766649500,2141504592,910329724,170749296,443530488,1255065636,980294756,(-79668113),133566984,42505644]⟩,⟨[Bfr65,Bfr18,Bfr19,Bfr60,Bfr25,Bfr4,Bfr6,Bfr7,Bfr8,Bfr67,Bfr9,Bfr68,Bfr79,Bfr76,Bfr80,Bfr81,Bfr17],[4,44522328,58527120,1455272308,980295356,1893681836,86864220,2562609508,713834864,1610502916,56916432,147843496,56624940,418355212,923669816,189938497,14168548]⟩,⟨[Bfr65,Bfr1,Bfr25,Bfr20,Bfr4,Bfr6,Bfr21,Bfr7,Bfr8,Bfr9,Bfr82,Bfr94,Bfr95,Bfr96,Bfr97,Bfr42,Bfr53],[1,36960874,287542544,650,487576694,21716055,377974312,238026648,178458716,14229108,(-218250967),141549677,11130582,14631780,3542137,459250669,287542394]⟩,⟨[Bfr65,Bfr1,Bfr60,Bfr5,Bfr6,Bfr21,Bfr7,Bfr8,Bfr9,Bfr82,Bfr94,Bfr95,Bfr96,Bfr97,Bfr42,Bfr101,Bfr102],[3,110882622,575082838,287542394,65148165,558840098,714079944,535376148,42687324,(-79668113),424649031,33391746,43895340,10626411,227582431,1175187688,1462730532]⟩,⟨[Bfr65,Bfr1,Bfr60,Bfr25,Bfr6,Bfr7,Bfr8,Bfr9,Bfr82,Bfr94,Bfr95,Bfr96,Bfr97,Bfr42,Bfr57,Bfr101,Bfr59],[1,36960874,377974312,775119238,21716055,238026648,178458716,14229108,159723995,141549677,11130582,14631780,3542137,459250669,90432568,487576694,377974962]⟩,⟨[Bfr65,Bfr1,Bfr4,Bfr6,Bfr21,Bfr7,Bfr8,Bfr9,Bfr86,Bfr82,Bfr94,Bfr95,Bfr96,Bfr97,Bfr42,Bfr103,Bfr104],[1,36960874,775119888,21716055,377974962,238026648,178458716,14229108,650,(-218250967),141549677,11130582,14631780,3542137,459250019,287543194,287542394]⟩,⟨[Bfr65,Bfr1,Bfr60,Bfr2,Bfr66,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr82,Bfr94,Bfr95,Bfr96,Bfr97,Bfr105],[1,36960874,377974312,387131673,90432418,298589213,188987481,21716055,238026648,178458716,14229108,159723995,141549677,11130582,14631780,3542137,279420049]⟩,⟨[Bfr65,Bfr1,Bfr60,Bfr25,Bfr4,Bfr5,Bfr6,Bfr41,Bfr9,Bfr82,Bfr94,Bfr95,Bfr96,Bfr97,Bfr48,Bfr49,Bfr109],[3,110882622,575082838,287542844,1175187688,287542394,65148165,535376148,42687324,(-79668113),424649031,33391746,43895340,10626411,227582431,356672352,558840098]⟩,⟨[Bfr65,Bfr1,Bfr19,Bfr60,Bfr2,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr69,Bfr86,Bfr131,Bfr132,Bfr133,Bfr78,Bfr13,Bfr17],[4,147843496,58527120,1950303576,4090593708,408948744,86864220,952106592,713834864,56916432,975159324,1209085344,770679016,1618034688,(-770679016),371562913,44522328,14168548]⟩,⟨[Bfr65,Bfr1,Bfr18,Bfr19,Bfr60,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr69,Bfr131,Bfr133,Bfr134,Bfr90],[20,739217480,222611640,292635600,5324125848,1463264316,426712032,5280816096,426709032,434321100,4760532960,3569174320,284582160,1639727244,2235360392,(-2235360392),239779877,70842740]⟩,⟨[Bfr65,Bfr1,Bfr60,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr69,Bfr131,Bfr133,Bfr135,Bfr13,Bfr37,Bfr136],[20,739217480,5324125848,1463264316,426712032,5280816096,426709032,434321100,4760532960,3569174320,284582160,1639727244,2235360392,(-2235360392),239779877,222611640,292635600,70842740]⟩,⟨[Bfr65,Bfr1,Bfr18,Bfr60,Bfr2,Bfr3,Bfr4,Bfr6,Bfr7,Bfr8,Bfr9,Bfr69,Bfr131,Bfr133,Bfr137,Bfr14,Bfr84,Bfr138],[4,147843496,44522328,1007930632,178863788,142236944,1084610488,86864220,952106592,713834864,56916432,441734524,503966616,(-503966616),33732341,58527120,14168548,142236344]⟩,⟨[Bfr65,Bfr1,Bfr18,Bfr60,Bfr2,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr86,Bfr94,Bfr137,Bfr14,Bfr84,Bfr139],[4,147843496,44522328,1873626920,1548526692,1194356852,755949924,86864220,952106592,713834864,56916432,361729672,566198708,159723995,58527120,14168548,1117680196]⟩,⟨[Bfr65,Bfr1,Bfr19,Bfr60,Bfr66,Bfr4,Bfr6,Bfr31,Bfr9,Bfr140,Bfr133,Bfr141,Bfr94,Bfr142,Bfr13,Bfr17,Bfr42,Bfr39],[12,443530488,175581360,3271689304,475561336,5850920328,260592660,475563136,170749296,1264002440,3316444184,134064544,3275474732,(-654752901),133566984,42505644,4023625380,2141504592]⟩,⟨[Bfr65,Bfr1,Bfr19,Bfr71,Bfr4,Bfr6,Bfr41,Bfr8,Bfr9,Bfr140,Bfr133,Bfr94,Bfr142,Bfr13,Bfr17,Bfr42,Bfr148,Bfr149],[28,1034904472,409689840,4200,13652147432,608049540,3332373072,1664470976,398415024,1150174176,5750852680,10864399612,(-1527756769),311656296,99179836,10558684380,2300334352,4832437856]⟩,⟨[Bfr65,Bfr1,Bfr19,Bfr60,Bfr25,Bfr71,Bfr6,Bfr41,Bfr8,Bfr9,Bfr133,Bfr94,Bfr142,Bfr13,Bfr17,Bfr42,Bfr101,Bfr157],[4,147843496,58527120,1511897248,3100476952,180865136,86864220,476053296,237781568,56916432,(-180865136),204468436,114507711,44522328,14168548,1837002676,1950306776,1331034712]⟩,⟨[Bfr65,Bfr1,Bfr19,Bfr60,Bfr66,Bfr4,Bfr6,Bfr41,Bfr8,Bfr33,Bfr140,Bfr133,Bfr94,Bfr142,Bfr13,Bfr17,Bfr42,Bfr159],[12,443530488,175581360,1064622920,2682627720,5850920328,260592660,1428159888,713344704,170749296,2044379416,4877198136,3275474732,(-654752901),133566984,42505644,2828380308,1426689408]⟩,⟨[Bfr65,Bfr1,Bfr19,Bfr60,Bfr25,Bfr4,Bfr6,Bfr41,Bfr9,Bfr133,Bfr141,Bfr94,Bfr142,Bfr13,Bfr17,Bfr48,Bfr160,Bfr49],[12,443530488,175581360,4535691744,788441104,5850920328,260592660,2141504592,170749296,788439304,2662069424,3275474732,(-654752901),133566984,42505644,(-5137269668),788439304,1426689408]⟩,⟨[Bfr65,Bfr1,Bfr18,Bfr19,Bfr60,Bfr25,Bfr4,Bfr6,Bfr7,Bfr8,Bfr9,Bfr33,Bfr140,Bfr133,Bfr141,Bfr94,Bfr161,Bfr17],[24,887060976,267133968,351162720,7787066071,292564791,11701840656,521185320,5712639552,4283009184,48937401,292561191,1284317417,4145513442,2755504014,6550949464,1309505802,85011288]⟩,⟨[Bfr65,Bfr1,Bfr18,Bfr19,Bfr60,Bfr25,Bfr4,Bfr6,Bfr7,Bfr8,Bfr9,Bfr33,Bfr140,Bfr133,Bfr141,Bfr94,Bfr17,Bfr162],[24,887060976,267133968,351162720,7787066071,292564791,11701840656,521185320,5712639552,4283009184,48937401,292561191,1284317417,4145513442,2755504014,6550949464,85011288,1309505802]⟩,⟨[Bfr65,Bfr18,Bfr19,Bfr60,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr140,Bfr131,Bfr133,Bfr141,Bfr163,Bfr120,Bfr24],[24,267133968,351162720,6333619526,292564791,7048943430,292561191,521185320,5712639552,4283009184,341498592,411313549,2326450413,(-1092509766),136492410,(-1320142456),(-887060976),85011288]⟩,⟨[Bfr65,Bfr18,Bfr19,Bfr60,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr140,Bfr131,Bfr133,Bfr141,Bfr121,Bfr122,Bfr24],[24,267133968,351162720,6333619526,292564791,7048943430,292561191,521185320,5712639552,4283009184,341498592,411313549,2326450413,(-1092509766),136492410,(-1024455464),295686992,85011288]⟩,⟨[Bfr65,Bfr18,Bfr19,Bfr60,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr140,Bfr131,Bfr133,Bfr141,Bfr164,Bfr123,Bfr24],[24,267133968,351162720,6333619526,292564791,7048943430,292561191,521185320,5712639552,4283009184,341498592,411313549,2326450413,(-1092509766),136492410,433081480,887060976,85011288]⟩]
private theorem Bfrk12:FQ.allOk 17 Bfrc12=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc13:List FQ.C:=[⟨[Bfr65,Bfr1,Bfr60,Bfr2,Bfr71,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr69,Bfr82,Bfr13,Bfr37,Bfr83,Bfr84,Bfr85],[10,369608740,3779743120,731632158,1117680196,213356016,3758088244,1331034712,217160550,2380266480,1784587160,142291080,819863622,479559754,111305820,146317800,279420049,35421370,279420049]⟩,⟨[Bfr65,Bfr1,Bfr60,Bfr2,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr69,Bfr86,Bfr82,Bfr13,Bfr37,Bfr83,Bfr84,Bfr87],[3,110882622,1405220190,43714823,1175187688,287542394,65148165,714079944,535376148,42687324,693031165,271297254,(-79668113),33391746,43895340,279420049,10626411,279420049]⟩,⟨[Bfr65,Bfr1,Bfr60,Bfr2,Bfr71,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr69,Bfr82,Bfr88,Bfr89,Bfr14,Bfr90,Bfr85],[10,369608740,3779743120,731632158,1117680196,213356016,3758088244,1331034712,217160550,2380266480,1784587160,142291080,819863622,479559754,279420049,111305820,146317800,35421370,279420049]⟩,⟨[Bfr65,Bfr1,Bfr60,Bfr2,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr69,Bfr86,Bfr82,Bfr88,Bfr89,Bfr14,Bfr90,Bfr87],[3,110882622,1405220190,43714823,1175187688,287542394,65148165,714079944,535376148,42687324,693031165,271297254,(-79668113),279420049,33391746,43895340,10626411,279420049]⟩,⟨[Bfr65,Bfr1,Bfr60,Bfr2,Bfr71,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr69,Bfr82,Bfr91,Bfr89,Bfr92,Bfr93,Bfr85],[10,369608740,3779743120,731632158,1117680196,213356016,3758088244,1331034712,217160550,2380266480,1784587160,142291080,819863622,479559754,279420049,111305820,146317800,35421370,279420049]⟩,⟨[Bfr65,Bfr1,Bfr60,Bfr2,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr69,Bfr86,Bfr82,Bfr91,Bfr89,Bfr92,Bfr93,Bfr87],[3,110882622,1405220190,43714823,1175187688,287542394,65148165,714079944,535376148,42687324,693031165,271297254,(-79668113),279420049,33391746,43895340,10626411,279420049]⟩,⟨[Bfr65,Bfr60,Bfr2,Bfr71,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr68,Bfr82,Bfr13,Bfr110,Bfr111,Bfr112,Bfr113,Bfr85],[10,3779743120,731632158,1117680196,213356016,3758088244,1331034712,217160550,2380266480,1784587160,142291080,369608740,479559754,49046311,62259509,146317800,1189472362,35421370,279420049]⟩,⟨[Bfr65,Bfr60,Bfr2,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr68,Bfr86,Bfr82,Bfr110,Bfr111,Bfr112,Bfr113,Bfr87,Bfr114],[3,1405220190,43714823,1175187688,287542394,65148165,714079944,535376148,42687324,110882622,271297254,(-79668113),33391746,43895340,80393223,10626411,279420049,180880141]⟩,⟨[Bfr65,Bfr60,Bfr25,Bfr4,Bfr5,Bfr6,Bfr21,Bfr7,Bfr8,Bfr9,Bfr82,Bfr117,Bfr111,Bfr112,Bfr113,Bfr118,Bfr119,Bfr120],[6,1377748107,575085688,2350375376,575084788,130296330,890097765,1428159888,1070752296,85374648,(-159336226),227582431,87790680,160786446,21252822,66783492,130296324,(-221765244)]⟩,⟨[Bfr65,Bfr25,Bfr20,Bfr4,Bfr6,Bfr21,Bfr7,Bfr8,Bfr9,Bfr82,Bfr111,Bfr113,Bfr118,Bfr119,Bfr121,Bfr122,Bfr42,Bfr53],[3,862627632,1950,1462730082,65148165,1133922936,714079944,535376148,42687324,(-654752901),43895340,10626411,33391746,65148162,(-43432349),36960874,1377752007,862627182]⟩,⟨[Bfr65,Bfr60,Bfr5,Bfr6,Bfr21,Bfr7,Bfr8,Bfr9,Bfr82,Bfr111,Bfr113,Bfr118,Bfr119,Bfr121,Bfr122,Bfr42,Bfr101,Bfr102],[3,575082838,287542394,65148165,558840098,714079944,535376148,42687324,(-79668113),43895340,10626411,33391746,65148162,(-43432349),36960874,227582431,1175187688,1462730532]⟩,⟨[Bfr65,Bfr60,Bfr25,Bfr6,Bfr7,Bfr8,Bfr9,Bfr82,Bfr111,Bfr113,Bfr118,Bfr119,Bfr121,Bfr122,Bfr42,Bfr57,Bfr101,Bfr59],[3,1133922936,2325357714,65148165,714079944,535376148,42687324,479171985,43895340,10626411,33391746,65148162,(-43432349),36960874,1377752007,271297704,1462730082,1133924886]⟩,⟨[Bfr65,Bfr4,Bfr6,Bfr21,Bfr7,Bfr8,Bfr9,Bfr86,Bfr82,Bfr111,Bfr113,Bfr118,Bfr119,Bfr121,Bfr122,Bfr42,Bfr103,Bfr104],[3,2325359664,65148165,1133924886,714079944,535376148,42687324,1950,(-654752901),43895340,10626411,33391746,65148162,(-43432349),36960874,1377750057,862629582,862627182]⟩,⟨[Bfr65,Bfr60,Bfr2,Bfr66,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr82,Bfr111,Bfr113,Bfr118,Bfr119,Bfr121,Bfr122,Bfr105],[3,1133922936,1161395019,271297254,895767639,566962443,65148165,714079944,535376148,42687324,479171985,43895340,10626411,33391746,65148162,(-43432349),36960874,838260147]⟩,⟨[Bfr65,Bfr60,Bfr25,Bfr4,Bfr5,Bfr6,Bfr41,Bfr9,Bfr82,Bfr111,Bfr113,Bfr118,Bfr119,Bfr121,Bfr122,Bfr48,Bfr49,Bfr109],[3,575082838,287542844,1175187688,287542394,65148165,535376148,42687324,(-79668113),43895340,10626411,33391746,65148162,(-43432349),36960874,227582431,356672352,558840098]⟩,⟨[Bfr65,Bfr60,Bfr3,Bfr4,Bfr5,Bfr6,Bfr21,Bfr7,Bfr8,Bfr9,Bfr68,Bfr82,Bfr117,Bfr111,Bfr113,Bfr118,Bfr119,Bfr123],[6,1377748107,575085688,2925461064,575084788,130296330,890097765,1428159888,1070752296,85374648,60978798,(-159336226),227582431,87790680,21252822,66783492,130296324,160786446]⟩]
private theorem Bfrk13:FQ.allOk 18 Bfrc13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stableA64_0_63:Rules53 .a 64 ⟨775119238,287542544,-459250669,218250967,159723995,-377974362,-69291427,14229108,36960874,50,0,150000500,-141549677,21716055,11130582,14631780,3542137⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 0 ζ h.q.hc h.q.hv.1 h.b0 h.bi h.so h.cz un ut yn ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 1 ζ h.q.hc h.q.hv.1 h.b0 h.bi h.so un ut yn ezr erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz re un ut ue yn erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi re un ut ue yn erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz re un ut yn erz z0x0 z0x1
  ·rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 0 h.q.hv.1 ez kwz z0x0 d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 5 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz av uk ay ez az z0x0 z0x1 z0x2 d0x0 d1x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 r (16) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 6 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pole.1 ut yn z0x0 z0x1 z0x2 d0x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 7 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut ay ez z0x0 z0x1 z0x2 d1x1 d2x0 d3x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 8 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 yn kz z0x0 z0x1 z0x2 d0x0 d3x0 d3x5 ve
     ·rcases step53 w (0) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 9 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut kwz z0x0 z0x1 z0x2 d0x0 d2x0 d3x0 d4x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 ya d2x0 d4x1
      ·rcases step53 k (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 10 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 z0x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 11 ζ h.q.hc h.q.hL h.b0 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 z0x2 d2x0 d3x0 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ay ez z0x0 z0x1 z0x2 d1x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ay ez z0x0 z0x1 z0x2 d1x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ay ez z0x0 z0x1 z0x2 d1x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ay ez z0x0 z0x1 z0x2 d1x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ay ez z0x0 z0x1 z0x2 d1x1 d1x2
  ·rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 0 h.q.hv.1 ez kwz z0x0 d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so av uk ay ez az z0x0 z0x1 z0x2 d0x0 d1x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 r (16) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 14 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.pay.pole.1 ut yn z0x0 z0x1 z0x2 d0x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pole.1 ut ay ez z0x0 z0x1 z0x2 d1x1 d2x0 d3x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 16 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pole.1 yn kz z0x0 z0x1 z0x2 d0x0 d3x0 d3x5 ve
     ·rcases step53 w (0) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 17 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pole.1 ut kwz z0x0 z0x1 z0x2 d0x0 d2x0 d3x0 d4x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 ya d2x0 d4x1
      ·rcases step53 k (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 18 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.so h.pay.pole.1 ut ez z0x0 z0x1 z0x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 19 ζ h.q.hc h.q.hL h.q.hX h.b0 h.bi h.so h.pay.pole.1 ut ez z0x0 z0x1 z0x2 d2x0 d3x0 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 ut ay ez z0x0 z0x1 z0x2 d1x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 ut ay ez z0x0 z0x1 z0x2 d1x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 ut ay ez z0x0 z0x1 z0x2 d1x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 ut ay ez z0x0 z0x1 z0x2 d1x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 ut ay ez z0x0 z0x1 z0x2 d1x1 d1x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.so h.cz un ut yn ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.hK h.bi h.so h.cz un ut uv yn cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.bi h.so h.cz un ut yn cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut yn cm hg z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.bi h.so h.cz un ut yn cm hg z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 4 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv yn cm gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv yn cm ef gr hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.bi h.so h.cz un ut yn hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 1 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.cz un ut yn hg ie hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.bi h.so h.cz un ut yn hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.cz un ut yn hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 4 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.bi h.so h.cz un ut yn hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.cz un ut yn hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 6 ζ h.q.hc h.q.hi h.q.hr h.bi h.cz re un ut yn hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases step53 b (0) with d2x0|d2x0
      ·rcases step53 k (0) with d3x0|d3x0
       ·rcases step53 i (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk3 0 h.q.hv.1 h.b0 h.so d1x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 7 ζ h.q.hc h.q.he.2 h.so h.cz re un ut yn hk g0x0 wax0 wax1 wax2 d0x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 8 ζ h.q.hc h.q.he.2 h.q.hi h.cz un ut yn hk g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
      ·rcases step53 w (1) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 9 ζ h.q.hc h.bi h.cz re un ut yn ie hk g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 10 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut yn hk g0x0 wax0 wax1 wax2 d3x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 yn hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 6 ζ h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.bi h.so h.cz un ut yn cm hk hL lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 7 ζ h.q.he.2 h.q.hv.1 h.bi h.so h.cz un ut yn cm ie hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 8 ζ h.q.he.2 h.q.hi h.bi h.so h.cz re un ut yn hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 9 ζ h.q.hi h.q.hr h.bi h.cz re un ut yn hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d4x0
       ·rcases step53 b (0) with d5x0|d5x0
        ·rcases step53 k (0) with d6x0|d6x0
         ·rcases step53 i (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk3 0 h.q.hv.1 h.b0 h.so d4x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 10 ζ h.q.he.2 h.so h.cz re un ut yn hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 11 ζ h.q.he.2 h.q.hi h.cz un ut yn hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d4x0 d5x0 d6x0
        ·rcases step53 w (1) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 12 ζ h.bi h.cz re un ut yn ie hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 13 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut yn hk xmu y d1x0 d1x1 d2x0 d2x1 d6x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 h.q.he.2 vr d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 14 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 yn hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d3x5 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk13 15 ζ h.q.he.2 h.b0 h.bi h.so h.cz re un ut yn cm hk rv xmu y d1x0 d1x1 d2x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.so h.cz un ut yn hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.cz un ut yn hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 14 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.cz un ut yn hg la high.eq wax0 wax1 wax2 wax3
   ·rcases step53 w (83) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.bi h.cz un ut yn hg la high.eq wax0 wax1 wax2 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.so h.cz un ut yn ie g0x0 wax0 wax1 wax2 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 17 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz av yn lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases splitGap53 h.q.hp (by decide) (20) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 18 ζ h.q.hc h.q.hX h.q.ha h.bi h.cz h.pay.pole.1 ut yn lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x2 d2x0
     ·rcases step53 b (0) with d2x0|d2x0
      ·rcases step53 k (53) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 2 h.q.he.2 lm high.eq g0x0 wax0 d0x0 d1x1 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 19 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.cz h.pay.pole.1 ut yn high.eq g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk2 0 h.q.he.2 h.bi d0x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 20 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut ay lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 20 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut ay lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 21 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 yn high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut yn ay lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut yn ay lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 24 ζ h.q.hL h.q.hX h.q.he.2 h.b0 h.bi h.so h.cz un ut yn lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 25 ζ h.q.hL h.q.hX h.q.he.2 h.b0 h.bi h.so h.cz un ut yn lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 26 ζ h.q.hL h.q.hX h.q.he.2 h.b0 h.bi h.so h.cz un ut yn lm la high.eq high.w2 g0x0 g0x1 y
theorem stableA64_1_63:Rules53 .a 64 ⟨100000360,350,-93793538,40303022,37277047,-30923129,-8115182,0,23612206,50,0,20000000500,-35357946,11347079,1754476,0,1891175⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 0 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.so h.cz ez ezr z0x0 z0x1 z0x3 d0x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 z0x3 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 2 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 re ut z0x0 z0x1 z0x3 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 3 ζ h.q.hc h.bi h.cz h.pay.pole.1 ut ez erz z0x0 z0x1 z0x3 d1x0 d2x0 d3x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 0 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 z0x3 d0x1 d2x0 d2x1 d2x5 ve vr
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 z0x3 d0x1 d0x2
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 4 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.so ez ezr z0x0 z0x1 z0x3 z0x4 d0x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 5 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.so h.pay.pole.1 ut ez z0x0 z0x1 z0x3 z0x4 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 6 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 re ut z0x0 z0x1 z0x3 z0x4 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 7 ζ h.q.hc h.bi h.pay.pole.1 ut ez erz z0x0 z0x1 z0x3 z0x4 d1x0 d2x0 d3x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 2 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 z0x0 z0x1 z0x3 z0x4 d0x1 d2x0 d2x1 d2x5 ve vr
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 3 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ez z0x0 z0x1 z0x3 z0x4 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 3 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ez z0x0 z0x1 z0x3 z0x4 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 3 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ez z0x0 z0x1 z0x3 z0x4 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 3 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ez z0x0 z0x1 z0x3 z0x4 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 3 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ez z0x0 z0x1 z0x3 z0x4 d0x1 d0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz un ut erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi un ut erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz un ut ezr erz z0x0 z0x1
  ·rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 0 h.q.hv.1 ez kwz z0x0 d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 11 ζ h.q.hc h.q.hL h.q.he.1 h.bi h.so h.cz uv uk ez z0x0 z0x2 d0x0 d1x0
    ·rcases step53 k (-1) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.so h.cz h.pay.pole.1 ut ez z0x0 z0x2 d0x0 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut z0x2 d0x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 14 ζ h.q.hc h.q.hL h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x2 d2x0 d3x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 15 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz h.pay.pole.1 kz z0x0 z0x2 d0x0 d3x0 d3x5 ve
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x2 d1x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x2 d1x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x2 d1x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x2 d1x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x2 d1x1 d1x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 16 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.so un ut ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 17 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 5 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.hK h.bi h.so h.cz un ut cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 0 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 6 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut cm hg z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 1 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut cm hg z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 7 ζ h.q.hv.2 h.bi h.so h.cz un ut cm ie ef gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 8 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 22 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hg hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hg hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 23 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hg hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 24 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 4 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hg hk wax0 wax1 wax3 d0x0
   ·rcases step53 w (1) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (-1) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 2 h.q.hv.1 h.q.hs re ie hk d0x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 9 ζ h.q.hc h.bi h.so h.cz re un ut hk g0x0 wax0 wax2 d0x0 d1x0 d2x0
     ·have vr:=hv d1x0
      exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 10 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 hk g0x0 wax0 wax2 d1x0 d1x5 vr
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.cz un ut ie hk g0x0 wax0 wax2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 25 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz re un ut cm hk lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 5 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut cm hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 6 ζ h.q.he.2 h.q.hv.1 h.bi h.so h.cz re un ut ie hk g0x0 y d1x0 d1x1 d2x1
     ·rcases step53 w (1) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 k (-1) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 2 h.q.hv.1 h.q.hs re ie hk d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 7 ζ h.bi h.so h.cz re un ut hk y d1x0 d1x1 d2x0 d2x1 d3x0 d4x0 d5x0
       ·have vr:=hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 8 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 hk y d1x0 d1x1 d2x0 d2x1 d4x0 d4x5 vr
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 9 ζ h.q.he.2 h.q.hv.1 h.bi h.so h.cz un ut ie hk y d1x0 d1x1 d2x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 10 ζ h.q.he.2 h.q.hv.1 h.bi h.so h.cz re un ut cm ie hk y d1x0 d1x1 d2x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 11 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so h.cz un ut hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz un ut hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz un ut hg la high.eq wax0 wax1 wax3
   ·rcases step53 r (44) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut g0x0 wax0 wax2 d0x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 14 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 15 ζ h.q.hc h.bi h.cz h.pay.pole.1 ut ie high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1 d0x2 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 16 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 17 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 17 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz un ut lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz un ut lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 20 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz un ut lm la high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 21 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz un ut lm la high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 22 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz un ut lm la high.eq g0x0 g0x1 y
theorem stableA64_2_63:Rules53 .a 64 ⟨313513874,156757107,-245700146,61425261,61425411,-49899751,-11504097,0,37419610,50,0,20000000500,-58431447,17961421,3382006,0,2993565⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 18 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.so h.cz un ut ezr kz z0x1 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 19 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.so un ut ezr kz z0x1 z0x3 z0x4
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi un ut ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 22 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut ezr erz z0x0 z0x1
  ·rcases h.neg hz with d0x0|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (7) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 0 h.q.hv.1 ez kwz z0x0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 23 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut kwz z0x2 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 24 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x2 d0x0 d2x0 d2x3 d2x5 ve
   ·rcases splitGap53 h.q.hp (by decide) (8) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 25 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut z0x0 z0x2 d0x0 d0x1 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk3 1 z0x0 d0x1 d1x0 d2x0 ve
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 26 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut uv z0x0 z0x2 d0x0 d1x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 27 ζ h.q.hc h.q.hL h.q.hi h.bi un ut uv ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk7 28 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz un ut uv ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 13 ζ h.q.hL h.q.he.2 h.q.hi h.q.hK h.bi h.so h.cz un ut uv cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 23 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 14 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hg z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 24 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm hg z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 15 ζ h.q.hi h.bi h.so h.cz un ut uv cm ie gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 16 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 26 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 25 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 27 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 26 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 28 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 27 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 17 ζ h.q.hc h.q.hi h.q.hr h.q.hs h.bi h.cz un ut ue hk g0x0 wax0 wax2 d0x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 18 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pole.1 ie hk g0x0 wax0 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 29 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm hk rv lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 28 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 29 ζ h.q.he.2 h.q.hi h.bi h.so h.cz re un ut hk rv g0x0 y d1x0 d1x1 d2x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 30 ζ h.q.hi h.q.hr h.q.hs h.bi h.cz un ut ue hk y d1x0 d1x1 d2x0 d2x1 d3x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 h.q.he.2 vr d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 31 ζ h.q.hi h.bi h.so h.cz h.pay.pole.1 ie hk y d1x0 d1x1 d2x0 d2x1 d3x0 d3x5 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk10 0 ζ h.q.he.2 h.q.hi h.bi h.so h.cz re un ut cm hk rv y d1x0 d1x1 d2x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 30 ζ h.q.hc h.q.hv.1 h.so h.cz un ut yn ya hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk10 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv av hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk10 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz un ut uv av hg la high.eq wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk10 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut av hg la high.eq wax0 wax2 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut g0x0 wax0 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk10 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax2 d0x0 d1x0 d1x1 d1x5
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk10 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz un ut lm high.eq g0x0 wax0 wax1 wax2 d0x0
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 1 d0x4 d1x0
     ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 0 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d0x0 d0x1 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk10 6 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 3 h.q.he.2 h.q.hi high.w2 d0x0 d0x1 d1x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 4 ie high.w2 d0x0 d0x1 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 4 ie high.w2 d0x0 d0x1 d1x1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv high.w2 high.w5 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk10 7 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv av la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk10 8 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv av la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk10 9 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv av la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsStableA6463

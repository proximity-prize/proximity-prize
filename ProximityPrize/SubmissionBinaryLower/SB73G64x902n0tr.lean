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
theorem SB73G64x902n0tr:Rules53 .g 64 ⟨394091392,394091392,-1108566400,235663364,318619836,-554283200,-158428028,0,16848554,559966848,0,0,-158492760,0,14818353,0,11024372⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[z0x0,erz,ezr,h.q.hc,un,z0x1,z0x3]
  ·linarith only[un,h.q.hc,erz,ezr,h.q.hL,z0x1,z0x0]
  ·linarith only[un,h.q.hc,erz,ezr,h.q.hL,z0x1,z0x0]
  ·linarith only[un,h.q.hc,erz,ezr,h.q.hL,z0x1,z0x0]
  ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,uk,h.q.hL,z0x1,uv,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hi,d0x0,ie,h.q.hK,h.so,h.q.hc,h.b0,h.q.hv.2,uv,h.q.hL,z0x1,hg]
   ·linarith only[z0x0,d0x0,ie,h.so,h.q.hc,h.b0,h.q.hv.2,av,un,h.q.hL,z0x1,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,d0x0,uv,h.q.hL,z0x1,hg]
   ·linarith only[h.so,z0x0,ie,h.q.hv.2,h.q.hc,h.b0,av,d0x0,un,h.q.hL,z0x1,hg]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[d0x0,z0x0]
   ·linarith only[h.so,ie,h.q.he.2,her,gr,h.b0,cm,h.q.hi,uv,d0x1,z0x2,z0x0]
   ·linarith only[hw,ie,h.q.he.2,her,gr,cm,h.q.hi,uv,h.q.hL,z0x2,d0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,cm,uv,h.q.hi,h.q.hL,z0x2,z0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,uv,cm,h.q.hi,h.q.hL,z0x1,z0x0]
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
    ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,ie,av,un,wax0,wax1,lmu,hg]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,ie,uv,wax0,wax1,lmu,hg]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,ie,av,un,wax3,wax0,hg,wax1]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,ie,uv,wax3,wax0,hg,wax1]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,wax0,h.q.hc,h.b0,ie,av,un,hg,d0x0,lmu,wax3]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax0,h.q.hc,h.b0,ie,uv,hg,d0x0,lmu,wax3]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,rv,d0x0,g0x0,h.b0,ie,av,un,cm,lmu,wax2]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[hk,h.q.hs,h.q.he.1,d1x0,g0x0,uk,cm,wax0,h.q.hr,wax2]
     ·have vr:=hv d1x0
      linarith only[h.so,hk,uv,g0x0,h.b0,h.q.hi,ie,d1x0,cm,wax0,rv,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,h.q.hv.2,h.so,d0x0,av,h.b0,ie,cm,un,y,hL,lmu,g0x0]
   ·linarith only[h.so,hk,h.q.hv.2,d0x0,ie,h.b0,cm,uv,y,rv,lmu,re,g0x0]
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
   ·linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·linarith only[av,h.so,ie,un,h.q.hc,h.b0,h.q.hv.2,hg,high.eq,wax1,wax2,wax0]
   ·linarith only[ie,high.eq,h.so,h.q.hv.2,h.q.hc,h.b0,av,hg,un,h.q.hL,wax1,wax0]
   ·linarith only[ie,high.eq,h.b0,h.so,h.q.hv.2,h.q.hc,av,hg,un,wax1,wax3,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
      ·linarith only[h.q.hv.2,h.q.hv.1,h.so,d2x0,h.q.ha,high.eq,h.b0,hg,h.q.he.2,wax0]
      ·rcases step53 r (44) with d3x0|d3x0
       ·linarith only[ie,high.eq,h.b0,h.q.ha,h.so,h.q.hv.1,hg,d2x0,d3x0,wax0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases step53 k (41) with d5x0|d5x0
         ·rcases step53 i (0) with d6x0|d6x0
          ·linarith only[d3x0,d6x0,h.q.hv.1,h.b0,d5x0,h.so,wax0]
          ·rcases h.highCash64 high with ⟨d7x0,d7x1⟩|d7x0|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩
           ·rcases splitGap53 h.modT (by decide) (0) with d8x0|d8x0
            ·linarith only[d8x0,d4x0,d7x0]
            ·rcases step53 k (40) with d9x0|d9x0
             ·linarith only[h.so,h.q.hv.2,d3x0,h.q.hv.1,d9x0,h.b0,wax0]
             ·linarith only[d6x0,d3x0,g0x0,h.q.hv.2,ie,d4x0,cm,h.q.hL,wax2,d9x0,wax0]
           ·linarith only[high.eq,d6x0,cm,d3x0,g0x0,h.q.hv.2,ie,d4x0,h.q.hL,wax2,d7x0,wax0]
           ·linarith only[h.b0,high.eq,d7x1,hg,h.q.hv.1,h.q.he.2,h.so,h.q.hv.2,d0x0,wax0]
           ·linarith only[d0x0,hg,high.eq,h.so,h.q.hv.1,d7x2,h.q.he.2,h.b0,wax0]
         ·linarith only[d3x0,high.eq,d5x0,d0x0,h.q.hc,h.b0,d1x0,h.q.hi,la,av,h.q.hL,wax2,wax0]
        ·linarith only[h.q.he.2,high.eq,h.so,d4x2,h.q.hv.1,h.b0,hg,d0x0,h.q.hv.2,wax0]
     ·linarith only[d0x0,d1x1,high.eq,h.q.he.2,hg,d1x3,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[d0x0,high.eq,h.q.he.1,cm,d1x0,g0x0,h.b0,av,ie,h.q.hL,wax2,h.so,wax0]
     ·linarith only[high.eq,ie,av,h.q.hi,g0x0,d0x0,cm,uv,h.q.hL,wax2,d1x1,wax0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[d1x0,d2x0]
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·rcases step53 k (53) with d4x0|d4x0
        ·rcases step53 e (0) with d5x0|d5x0
         ·linarith only[h.q.hv.1,d5x0,high.eq,g0x0,ie,d4x0,lm,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (21) with d6x0|d6x0
          ·linarith only[hg,d6x0,h.q.hv.2,av,h.q.hv.1,lm,d1x0,d3x0,h.q.he.2]
          ·linarith only[cm,high.w5,d6x0,g0x0,d5x0,um,wax1,wax2,d0x0,wax0]
        ·linarith only[d0x0,wax0,high.eq,h.q.hc,d1x0,h.q.hi,av,d4x0,d3x0,wax1,wax2,h.q.he.1,hg]
       ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
        ·rcases step53 r (42) with d5x0|d5x0
         ·linarith only[ie,h.q.ha,hg,h.q.hv.1,lm,h.q.hv.2,d5x0]
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases step53 k (53) with d7x0|d7x0
           ·rcases step53 i (0) with d8x0|d8x0
            ·linarith only[high.eq,d8x0,d7x0,lm,g0x0,d4x0,d5x0,wax0]
            ·rcases step53 k (52) with d9x0|d9x0
             ·linarith only[d9x0,high.eq,ie,lm,g0x0,h.q.hv.2,h.q.hv.1,wax0]
             ·linarith only[ie,d8x0,wax0,cm,d5x0,d0x0,g0x0,d9x0,d6x0,wax1,wax2]
           ·linarith only[d5x0,h.q.hi,d4x0,wax0,d0x0,h.q.hc,h.q.ha,high.eq,d7x0,av,wax1,wax2]
          ·linarith only[hg,h.q.hv.2,d4x0,lm,h.q.hv.1,d6x2,h.q.he.2]
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 k (53) with d6x0|d6x0
          ·linarith only[cm,d5x0,ie,high.eq,g0x0,d4x0,d6x0,d0x0,wax1,wax2,lm,wax0]
          ·linarith only[h.q.he.1,h.q.hi,wax0,g0x0,d0x0,d6x0,d5x0,wax1,wax2,d4x0,cm]
         ·rcases step53 k (53) with d6x0|d6x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
           ·linarith only[ie,d4x0,lm,high.eq,g0x0,ay,d7x0,d6x0,h.q.hv.1,wax0]
           ·rcases step53 r (44) with d8x0|d8x0
            ·linarith only[ie,hg,lm,ya,d8x0,d4x0,d7x0,h.q.hv.1]
            ·linarith only[ie,cm,um,high.w5,g0x0,d6x0,d8x0,wax1,wax2,d0x0,wax0]
          ·linarith only[hg,h.q.hi,wax0,high.eq,h.q.hc,uv,d6x0,av,d5x0,wax1,wax2,h.q.he.1]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
      ·rcases step53 r (42) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.q.hv.2,d1x1,d3x0,lm,hg,high.eq,h.q.ha]
       ·linarith only[high.eq,d1x2,d0x0,d3x0,cm,g0x0,d1x0,ut,wax1,wax2,d2x0,wax0]
      ·linarith only[d1x1,h.q.he.1,d0x0,d2x0,g0x0,cm,high.eq,d1x0,ut,wax1,wax2,h.q.hi,wax0]
     ·rcases step53 k (53) with d2x0|d2x0
      ·linarith only[lm,d2x0,g0x0,h.q.he.2,d1x1,d0x0,high.eq,wax0]
      ·linarith only[hg,d1x2,h.q.he.2,h.q.hi,h.q.hc,d2x0,d0x0,d1x0,ut,wax1,wax2,high.eq,wax0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·linarith only[lm,h.q.hv.1,high.eq,ay,d1x1,ie,d2x0]
      ·rcases step53 k (53) with d3x0|d3x0
       ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
        ·linarith only[lm,h.q.hv.1,ya,h.q.hv.2,hg,d2x0,d4x0,h.q.he.2]
        ·linarith only[ie,d0x0,d4x0,d3x0,g0x0,high.w5,d1x0,ut,wax1,wax2,cm,wax0]
       ·linarith only[d0x0,d3x0,d1x1,h.q.hi,h.q.hc,h.q.he.1,hg,d1x0,ut,wax1,wax2,wax0,high.eq]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·linarith only[d1x1,ie,high.eq,h.q.hv.1,lm,ay,d2x0]
      ·rcases step53 k (53) with d3x0|d3x0
       ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
        ·linarith only[hg,d4x0,h.q.hv.2,h.q.he.2,lm,d2x0,ya,h.q.hv.1]
        ·linarith only[cm,high.w5,d3x0,g0x0,ie,d4x0,d1x0,ut,wax1,wax2,d0x0,wax0]
       ·linarith only[high.eq,d3x0,ie,d0x0,wax0,h.q.hc,d1x1,d1x0,ut,wax1,wax2,h.q.hi,hg]
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[d1x0,d0x4]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
      ·linarith only[d0x0,h.q.hv.2,d2x0,high.eq,hg,high.w2,d0x1,h.q.he.2]
      ·linarith only[high.eq,av,d2x0,g0x0,h.q.hi,cm,ie,uv,wax1,wax2,d0x1,wax0]
     ·linarith only[h.q.hi,d0x0,d1x2,h.q.he.2,high.w2,d0x1]
     ·linarith only[d0x0,high.w2,ie,d1x1,d0x1]
     ·linarith only[d1x1,ie,d0x0,high.w2,d0x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[d0x0,d1x0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
        ·rcases step53 k (69) with d4x0|d4x0
         ·rcases step53 e (0) with d5x0|d5x0
          ·linarith only[h.q.hv.1,d5x0,high.eq,g0x0,ie,d4x0,lm,wax0]
          ·rcases splitGap53 h.q.hp (by decide) (21) with d6x0|d6x0
           ·linarith only[hg,d0x0,h.q.hv.2,av,lm,h.q.hv.1,d6x0,d3x0,h.q.he.2]
           ·linarith only[cm,um,high.w5,g0x0,d5x0,d6x0,h.q.hL,y7,d2x0,wax0]
         ·linarith only[d0x0,eq7,high.eq,h.q.hc,uv,h.q.hi,av,d4x0,d3x0,h.q.hL,y7,h.q.he.1,hg]
        ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
         ·rcases step53 r (42) with d5x0|d5x0
          ·linarith only[ie,hg,h.q.ha,h.q.hv.1,h.q.hv.2,lm,d5x0]
          ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
           ·rcases step53 k (69) with d7x0|d7x0
            ·rcases step53 i (0) with d8x0|d8x0
             ·linarith only[high.eq,d8x0,d7x0,d4x0,g0x0,d5x0,lm,wax0]
             ·rcases step53 k (68) with d9x0|d9x0
              ·linarith only[d9x0,high.eq,ie,h.q.hv.2,g0x0,lm,h.q.hv.1,wax0]
              ·linarith only[ie,g0x0,eq7,cm,d5x0,d2x0,d8x0,d9x0,d6x0,h.q.hL,y7]
            ·linarith only[d5x0,h.q.hi,d4x0,eq7,d2x0,h.q.hc,h.q.ha,high.eq,d7x0,av,h.q.hL,y7]
           ·linarith only[hg,h.q.hv.2,d4x0,lm,h.q.hv.1,d6x2,h.q.he.2]
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·rcases step53 k (69) with d6x0|d6x0
           ·linarith only[cm,high.eq,ie,g0x0,d4x0,d6x0,d2x0,d5x0,h.q.hL,y7,lm,wax0]
           ·linarith only[h.q.he.1,h.q.hi,eq7,g0x0,d2x0,d6x0,d5x0,h.q.hL,y7,d4x0,cm]
          ·rcases step53 k (69) with d6x0|d6x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
            ·linarith only[ie,high.eq,d4x0,ay,lm,g0x0,d7x0,d6x0,h.q.hv.1,wax0]
            ·rcases step53 r (44) with d8x0|d8x0
             ·linarith only[ie,lm,hg,d8x0,d7x0,d4x0,h.q.hv.1,ya]
             ·linarith only[ie,cm,high.w5,d6x0,g0x0,d8x0,d2x0,um,h.q.hL,y7,wax0]
           ·linarith only[hg,h.q.hi,eq7,high.eq,h.q.hc,uv,d6x0,av,d5x0,h.q.hL,y7,h.q.he.1]
       ·linarith only[d2x4,d0x0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
       ·rcases step53 r (42) with d3x0|d3x0
        ·linarith only[lm,h.q.hv.2,d0x1,d3x0,h.q.hv.1,hg,high.eq,h.q.ha]
        ·linarith only[d1x0,high.eq,d3x0,d0x2,g0x0,cm,d0x0,ut,h.q.hL,y7,d2x0,wax0]
       ·linarith only[d0x1,d1x0,h.q.hi,h.q.he.1,g0x0,cm,high.eq,d0x0,ut,h.q.hL,y7,d2x0,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
       ·linarith only[high.eq,h.q.hv.2,d1x1,d1x0,hg,high.w2,d2x0,h.q.he.2]
       ·linarith only[h.q.hi,ie,av,g0x0,cm,high.eq,d2x0,uv,h.q.hL,y7,d1x1,wax0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (69) with d2x0|d2x0
       ·linarith only[lm,d1x0,g0x0,h.q.he.2,d0x1,d2x0,high.eq,wax0]
       ·linarith only[high.eq,d0x2,h.q.he.2,hg,h.q.hc,d2x0,d1x0,d0x0,ut,h.q.hL,y7,h.q.hi,eq7]
      ·linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·linarith only[h.q.hv.1,high.eq,lm,d0x1,ie,ay,d2x0]
       ·rcases step53 k (69) with d3x0|d3x0
        ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
         ·linarith only[h.q.hv.1,hg,ya,lm,h.q.hv.2,d2x0,d4x0,h.q.he.2]
         ·linarith only[d4x0,cm,ie,high.w5,g0x0,d1x0,d3x0,d0x0,ut,h.q.hL,y7,wax0]
        ·linarith only[h.q.he.1,hg,d0x1,d1x0,h.q.hi,h.q.hc,high.eq,d3x0,d0x0,ut,h.q.hL,y7,eq7]
      ·linarith only[d1x0,high.w2,d0x1,ie,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·linarith only[d0x1,ay,high.eq,h.q.hv.1,lm,ie,d2x0]
       ·rcases step53 k (69) with d3x0|d3x0
        ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
         ·linarith only[d2x0,hg,h.q.hv.2,lm,d4x0,h.q.hv.1,ya,h.q.he.2]
         ·linarith only[d3x0,high.w5,d1x0,d4x0,g0x0,cm,d0x0,ut,h.q.hL,y7,ie,wax0]
        ·linarith only[d3x0,high.eq,ie,d0x1,eq7,h.q.hc,d1x0,d0x0,ut,h.q.hL,y7,h.q.hi,hg]
      ·linarith only[d0x1,d1x0,high.w2,ie,d1x1]
    ·linarith only[ge8,h.q.he.2,h.q.hi,ie,g0x0,cm,high.w2,high.w5,h.q.hL,wax1,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,h.q.hv.2,g0x1,d0x0,h.b0,ie,h.so,un,h.q.hL,y,g0x0]
   ·linarith only[h.so,av,g0x1,high.eq,h.q.hv.2,h.b0,g0x0,ie,un,d0x1,y,d0x0]
   ·linarith only[d0x0,h.q.hi,h.q.he.2,g0x1,ie,g0x0,high.w2,high.w5,h.q.hL,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,h.q.hv.2,d0x0,high.eq,h.b0,ie,h.so,un,h.q.hL,y,g0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·linarith only[g0x0,lm,d1x0,h.q.ha,high.eq,ie,h.so,d0x0,cm,av,d0x1,y,h.b0]
    ·linarith only[g0x0,h.q.hi,uv,high.eq,high.w2,ie,cm,d1x0,d0x1,y,d1x1,d0x0]
   ·linarith only[d0x0,g0x0,h.q.hi,h.q.he.2,ie,cm,high.w2,high.w5,h.q.hL,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,h.q.hv.2,high.w2,g0x1,h.b0,ie,h.so,un,h.q.hL,y,cm]

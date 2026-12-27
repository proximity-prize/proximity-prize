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
theorem SB73P16x236n0:Rules53 .p 16 ⟨17138279413758080,17138279413758080,-34966907842649888,8836134430600312,9516582896591376,-18352717327191688,-6563618171424280,0,1917646124325648,19567155240625296,0,0,-4374920401854298,0,222610341632581,488367496711020,336562757531819⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hi,z0x0,re,erz,ezr,h.q.hc,un,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hi,z0x0,re,erz,ezr,h.q.hc,un,z0x1,z0x2,z0x4]
  ·linarith only[h.q.hv.1,erz,ezr,h.q.hc,h.q.hi,un,h.q.hL,h.q.hX,z0x1,z0x0]
  ·linarith only[h.q.hv.1,erz,ezr,h.q.hc,h.q.hi,un,h.q.hL,h.q.hX,z0x2,z0x0]
  ·linarith only[h.q.hi,h.q.hv.1,erz,h.q.hc,ezr,un,h.q.hL,h.q.hX,z0x1,z0x0]
  ·rcases splitGap53 h.q.hp (by decide) (1) with d0x0|d0x0
   ·linarith only[h.q.hv.1,ez,kwz,d0x0,z0x0]
   ·linarith only[h.so,kz,d0x0,ez,h.q.hc,h.b0,h.q.hi,h.q.hL,z0x1,z0x2,uv,z0x0]
  ·linarith only[h.so,kz,kwz,ez,h.q.hc,h.b0,h.q.hi,uk,h.q.hL,h.q.hX,z0x2,z0x0]
  ·rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·linarith only[d0x0,h.q.hv.1,kwz,ez,z0x0]
   ·linarith only[h.so,kz,d0x0,ez,h.q.hc,h.b0,h.q.hi,h.q.hL,h.q.hX,z0x1,uv,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.he.2,h.b0,z0x0,ie,her,gr,h.q.hi,h.so,uv,h.q.hL,h.q.hX,z0x1,cm]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x1,ie,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d0x0,uv,h.q.hL,h.q.hX,z0x2,hg]
   ·linarith only[h.so,z0x1,ie,h.q.hv.2,h.q.hc,h.b0,av,d0x0,un,h.q.hL,h.q.hX,z0x2,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,d0x0,ie,h.q.hi,h.q.hc,h.b0,hg,h.q.hv.2,uv,z0x1,h.q.hX,z0x2,z0x0]
   ·rcases step53 r (17) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[d0x0,her,h.q.ha,h.q.hi,h.so,h.b0,z0x0,cm,h.q.he.1,av,z0x1,h.q.hX,z0x2,d2x0]
     ·linarith only[d2x3,d0x0,d2x1,z0x0,hg,d1x0]
    ·linarith only[cm,ie,h.q.hi,d1x0,h.so,h.b0,av,h.q.he.2,d0x0,un,z0x1,h.q.hX,z0x2,z0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,d0x0,ie,h.q.hi,h.q.hc,h.b0,hg,h.q.hv.2,uv,h.q.hL,h.q.hX,z0x1,ef]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,h.q.he.2,ie,cm,h.q.hi,hw,her,d1x0,uv,h.q.hL,h.q.hX,z0x1]
    ·linarith only[ef,h.q.hv.2,d1x1,d0x0,hw,h.b0,ie,d1x0,h.q.hi,un,h.q.hL,h.q.hX,z0x1,av]
    ·linarith only[d1x0,d1x1,h.q.hv.2,hw,ef,h.b0,ie,d0x0,h.q.hi,un,h.q.hL,h.q.hX,z0x1,av]
    ·linarith only[d0x0,hw,h.q.hv.2,h.q.hi,d1x1,ef,h.b0,av,ie,un,h.q.hL,h.q.hX,z0x1,d1x0]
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
    ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,ie,av,un,wax0,hX,wax1,lmu,hg]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,ie,uv,wax0,hX,wax1,lmu,hg]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,wax3,h.q.hc,h.b0,ie,av,un,hg,wax0,d0x0,xmu,wax1]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax3,h.q.hc,h.b0,ie,uv,hg,wax0,d0x0,xmu,wax1]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,wax0,h.q.hc,h.b0,ie,av,un,hg,d0x0,xmu,lmu,wax3]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax0,h.q.hc,h.b0,ie,uv,hg,d0x0,xmu,lmu,wax3]
   ·linarith only[ur,hk,h.b0,rv,ie,g0x0,h.q.hi,h.so,wax1,cm,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,h.q.hv.2,h.so,d0x0,av,h.b0,ie,cm,un,y,hX,xmu,lmu,g0x0]
   ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.b0,cm,uv,y,rv,xmu,lmu,ur,g0x0]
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
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 r (15) with d1x0|d1x0
     ·linarith only[h.so,high.eq,h.b0,h.q.ha,h.q.hv.1,hg,d1x0,h.q.hv.2,wax0]
     ·linarith only[h.b0,h.so,av,cm,d1x0,g0x0,ie,h.q.hv.2,hw,wax1,h.q.hX,wax2,high.eq,wax0]
    ·linarith only[d0x3,high.eq,d0x1,hg,hw,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (6) with d2x0|d2x0
      ·linarith only[d2x0,high.eq,h.so,h.q.hv.1,h.q.ha,h.q.hv.2,hg,wax0,h.b0,h.q.he.2]
      ·rcases step53 k (8) with d3x0|d3x0
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·linarith only[d3x0,h.q.hv.1,d2x0,h.so,g0x0,h.b0,cm,ie,d4x0,h.q.hL,h.q.hX,wax1,wax0]
        ·linarith only[h.q.hv.1,high.eq,hg,d4x2,d0x0,h.q.he.2,wax0,h.so,h.q.hv.2,h.b0]
       ·rcases step53 r (14) with d4x0|d4x0
        ·linarith only[high.eq,d3x0,h.q.ha,d4x0,hg,wax0]
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·linarith only[h.q.hi,d0x0,d5x0,d4x0,g0x0,h.b0,d1x0,h.so,cm,h.q.hL,h.q.hX,wax1,wax0]
         ·linarith only[d0x0,wax0,d3x0,d5x2,hg,high.eq,h.q.he.2]
     ·linarith only[d0x0,high.eq,d1x1,h.q.he.2,wax0,hg,d1x3]
    ·linarith only[ie,g0x0,h.q.he.2,h.q.hi,h.so,h.b0,d0x0,cm,uv,h.q.hL,h.q.hX,wax1,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (6) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
      ·linarith only[high.eq,d2x0,h.q.hv.1,h.q.ha,h.so,h.q.he.2,h.q.hv.2,hg,h.b0,wax0]
      ·rcases step53 r (12) with d3x0|d3x0
       ·linarith only[d2x0,high.eq,h.q.hv.1,h.q.ha,hg,d3x0,h.b0,h.so,ie,wax0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases step53 k (9) with d5x0|d5x0
         ·rcases step53 i (0) with d6x0|d6x0
          ·linarith only[d6x0,h.q.hv.1,h.so,d5x0,d3x0,h.b0,wax0]
          ·rcases h.highCash64 high with ⟨d7x0,d7x1⟩|d7x0|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩
           ·rcases splitGap53 h.modT (by decide) (0) with d8x0|d8x0
            ·linarith only[d8x0,d4x0,d7x0]
            ·rcases step53 k (8) with d9x0|d9x0
             ·linarith only[h.so,h.q.hv.2,d3x0,h.q.hv.1,d9x0,h.b0,wax0]
             ·linarith only[d6x0,d3x0,g0x0,h.q.hv.2,ie,d4x0,cm,wax1,wax2,wax3,d9x0,wax0]
           ·linarith only[h.q.hv.2,d6x0,d4x0,cm,d3x0,g0x0,ie,high.eq,wax1,wax2,wax3,d7x0,wax0]
           ·linarith only[h.b0,h.q.he.2,h.q.hv.1,d7x1,hg,wax0,high.eq,h.q.hv.2,d0x0,h.so]
           ·linarith only[d0x0,h.q.he.2,wax0,h.so,d7x2,h.b0,high.eq,hg,h.q.hv.1]
         ·linarith only[d0x0,la,av,d3x0,h.b0,h.q.hc,d1x0,d5x0,h.q.hi,high.eq,wax1,wax2,wax3,wax0]
        ·linarith only[h.q.he.2,h.so,wax0,d4x2,h.b0,h.q.hv.1,hg,d0x0,high.eq,h.q.hv.2]
     ·linarith only[high.eq,d0x0,d1x1,h.q.he.2,d1x3,hg,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[cm,h.q.he.1,d0x0,g0x0,h.q.hi,d1x0,h.b0,d2x0,wax1,wax2,wax3,h.so,wax0]
      ·linarith only[h.so,d0x0,high.eq,d2x2,h.q.hc,h.b0,hg,ie,um,wax1,wax2,wax3,d1x0,wax0]
     ·linarith only[av,ie,high.eq,cm,h.q.hi,g0x0,wax0,d1x0,wax1,wax2,wax3,d1x1,d0x0]
   ·rcases step53 r (12) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (10) with d2x0|d2x0
      ·linarith only[d2x0,h.q.hv.2,h.q.ha,high.eq,h.so,h.b0,hg,h.q.hv.1,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases step53 k (9) with d5x0|d5x0
         ·linarith only[h.q.hv.2,d2x0,h.q.hv.1,h.b0,h.so,d5x0,wax0]
         ·rcases step53 i (0) with d6x0|d6x0
          ·linarith only[d3x0,high.eq,la,h.q.he.2,h.b0,h.q.hv.1,h.q.ha,d6x0,hg,wax0]
          ·linarith only[high.eq,ie,d2x0,av,g0x0,h.q.hv.2,d5x0,d6x0,cm,h.q.hL,wax1,wax2,wax0]
        ·linarith only[h.q.he.2,high.eq,h.q.hv.2,h.so,h.b0,h.q.hv.1,d4x2,hg,d3x0,wax0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
         ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
          ·linarith only[d6x0,d4x0,d5x0]
          ·rcases step53 k (10) with d7x0|d7x0
           ·linarith only[h.b0,d3x0,ie,h.q.hv.1,d7x0,h.so,d0x0,wax0]
           ·linarith only[d1x0,cm,h.q.he.1,d3x0,g0x0,d4x0,d7x0,h.q.hi,h.q.hL,wax1,wax2,wax0]
         ·linarith only[d3x0,high.eq,d4x0,h.q.he.1,h.q.hi,g0x0,d1x0,cm,h.q.hL,wax1,wax2,d5x0,wax0]
         ·linarith only[h.q.hv.1,high.eq,h.so,d5x1,d3x0,d0x0,h.b0,ie,hg,wax0]
         ·linarith only[h.so,high.eq,wax0,d3x0,h.b0,d5x2,h.q.hv.1,hg,d0x0]
        ·linarith only[d0x0,high.eq,h.so,d4x2,h.q.hv.1,h.b0,d3x0,hg,ie,wax0]
     ·linarith only[d0x0,d1x1,high.eq,hg,d1x3,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[ie,d0x0,h.q.hi,g0x0,h.b0,av,d1x0,cm,high.eq,h.q.hL,wax1,wax2,h.so,wax0]
     ·linarith only[ie,d0x0,h.q.hi,uv,g0x0,d1x0,cm,high.eq,h.q.hL,wax1,wax2,d1x1,wax0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[d1x0,d2x0]
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·rcases step53 k (13) with d4x0|d4x0
        ·rcases step53 e (0) with d5x0|d5x0
         ·linarith only[h.q.hv.1,d4x0,ie,high.eq,g0x0,d5x0,lm,wax0]
         ·linarith only[high.eq,d1x0,cm,lm,av,g0x0,uv,d3x0,d5x0,wax1,h.q.hX,wax2,d4x0,wax0]
        ·linarith only[high.eq,av,h.q.he.1,h.q.hc,wax0,d1x0,h.q.hi,d3x0,d4x0,wax1,h.q.hX,wax2,cm,d0x0]
       ·rcases splitGap53 h.q.hp (by decide) (5) with d4x0|d4x0
        ·rcases step53 r (10) with d5x0|d5x0
         ·linarith only[ie,d5x0,hg,h.q.hv.1,lm,h.q.ha,h.q.hv.2]
         ·linarith only[high.eq,cm,d5x0,lm,g0x0,d0x0,h.q.hi,av,d4x0,wax1,h.q.hX,wax2,wax0]
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 k (13) with d6x0|d6x0
          ·linarith only[d6x0,high.w5,d5x0,high.eq,g0x0,ie,d4x0,cm,wax1,h.q.hX,wax2,lm,wax0]
          ·linarith only[cm,d4x0,h.q.hi,g0x0,d5x0,d0x0,h.q.he.1,wax1,h.q.hX,wax2,d6x0,wax0]
         ·rcases step53 T (18) with d6x0|d6x0
          ·rcases step53 k (13) with d7x0|d7x0
           ·linarith only[d4x0,high.eq,ie,d7x0,lm,g0x0,uv,d5x0,wax1,h.q.hX,wax2,cm,wax0]
           ·linarith only[high.eq,av,h.q.he.1,d7x0,h.q.hc,uv,wax0,h.q.hi,wax1,h.q.hX,wax2,d5x0,cm]
          ·rcases step53 k (13) with d7x0|d7x0
           ·linarith only[d5x0,uv,d4x0,lm,g0x0,ie,cm,high.eq,wax1,h.q.hX,wax2,d7x0,wax0]
           ·linarith only[cm,d0x0,h.q.he.1,av,h.q.hc,d5x0,wax0,high.eq,wax1,h.q.hX,wax2,d7x0,h.q.hi]
     ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
      ·rcases step53 r (10) with d3x0|d3x0
       ·linarith only[h.q.hv.1,d1x1,h.q.hv.2,d3x0,h.q.ha,high.eq,hg,lm]
       ·linarith only[high.eq,d2x0,d0x0,d3x0,g0x0,cm,d1x2,h.q.hi,d1x0,ut,wax1,h.q.hX,wax2,wax0]
      ·linarith only[high.eq,d1x1,d0x0,d2x0,g0x0,cm,h.q.he.1,h.q.hi,d1x0,ut,wax1,h.q.hX,wax2,wax0]
     ·rcases step53 k (13) with d2x0|d2x0
      ·linarith only[d2x0,h.q.he.2,d0x0,lm,g0x0,high.eq,d1x1,wax0]
      ·linarith only[d2x0,cm,high.eq,h.q.ha,h.q.hc,d0x0,d1x2,d1x0,ut,wax1,h.q.hX,wax2,h.q.hi,wax0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·linarith only[h.q.hv.1,lm,ay,ie,high.eq,d1x1,d2x0]
      ·rcases step53 k (13) with d3x0|d3x0
       ·linarith only[d2x0,lm,cm,d0x0,ie,high.eq,g0x0,ya,d1x0,ut,wax1,h.q.hX,wax2,d3x0,wax0]
       ·linarith only[d3x0,hg,d0x0,wax0,h.q.hi,h.q.hc,h.q.he.1,d1x1,d1x0,ut,wax1,h.q.hX,wax2,high.eq]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·linarith only[h.q.hv.1,high.eq,ay,lm,ie,d1x1,d2x0]
      ·rcases step53 k (13) with d3x0|d3x0
       ·linarith only[high.eq,cm,d0x0,ie,lm,g0x0,d2x0,d3x0,d1x0,ut,wax1,h.q.hX,wax2,ya,wax0]
       ·linarith only[d3x0,hg,ie,d1x1,high.eq,h.q.hc,d0x0,d1x0,ut,wax1,h.q.hX,wax2,h.q.hi,wax0]
    ·linarith only[d0x0,h.q.hi,high.eq,g0x0,ie,cm,high.w2,uv,wax1,h.q.hX,wax2,d0x1,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
       ·linarith only[d2x0,d1x0]
       ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
        ·rcases step53 k (17) with d4x0|d4x0
         ·rcases step53 e (0) with d5x0|d5x0
          ·linarith only[h.q.hv.1,d4x0,high.eq,g0x0,ie,d5x0,lm,wax0]
          ·linarith only[high.eq,cm,d4x0,lm,g0x0,d5x0,av,d1x0,d3x0,h.q.hL,h.q.hX,wax1,uv,wax0]
         ·linarith only[d0x0,eq7,high.eq,h.q.hc,d1x0,h.q.hi,av,d3x0,d4x0,h.q.hL,h.q.hX,wax1,h.q.he.1,cm]
        ·rcases splitGap53 h.q.hp (by decide) (5) with d4x0|d4x0
         ·rcases step53 r (10) with d5x0|d5x0
          ·linarith only[ie,h.q.hv.1,h.q.ha,hg,h.q.hv.2,lm,d5x0]
          ·linarith only[high.eq,d0x0,d5x0,d4x0,lm,g0x0,h.q.hi,av,cm,h.q.hL,h.q.hX,wax1,wax0]
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·rcases step53 k (17) with d6x0|d6x0
           ·linarith only[d5x0,d6x0,ie,high.eq,g0x0,d4x0,d0x0,cm,h.q.hL,h.q.hX,wax1,lm,wax0]
           ·linarith only[d6x0,eq7,d4x0,g0x0,h.q.he.1,h.q.hi,d5x0,h.q.hL,h.q.hX,wax1,d0x0,cm]
          ·rcases step53 k (17) with d6x0|d6x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
            ·linarith only[ie,d6x0,ay,d4x0,high.eq,g0x0,h.q.hv.1,lm,d7x0,wax0]
            ·rcases step53 r (12) with d8x0|d8x0
             ·linarith only[d4x0,ya,ie,lm,h.q.hv.1,hg,d7x0,d8x0]
             ·linarith only[ie,d8x0,d6x0,high.w5,cm,g0x0,d0x0,um,h.q.hL,h.q.hX,wax1,wax0]
           ·linarith only[d6x0,h.q.he.1,eq7,high.eq,h.q.hc,uv,h.q.hi,d5x0,h.q.hL,h.q.hX,wax1,av,cm]
      ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
       ·rcases step53 r (10) with d3x0|d3x0
        ·linarith only[h.q.hv.1,h.q.hv.2,d3x0,lm,d1x1,hg,high.eq,h.q.ha]
        ·linarith only[d0x0,d1x2,high.eq,d3x0,cm,g0x0,h.q.hi,d1x0,ut,h.q.hL,h.q.hX,wax1,d2x0,wax0]
       ·linarith only[d0x0,h.q.he.1,high.eq,d2x0,g0x0,cm,h.q.hi,d1x0,ut,h.q.hL,h.q.hX,wax1,d1x1,wax0]
      ·rcases step53 k (17) with d2x0|d2x0
       ·linarith only[d2x0,d0x0,g0x0,h.q.he.2,d1x1,lm,high.eq,wax0]
       ·linarith only[d2x0,hg,d1x2,h.q.he.2,h.q.hi,h.q.hc,d0x0,d1x0,ut,h.q.hL,h.q.hX,wax1,high.eq,eq7]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·linarith only[h.q.hv.1,d1x1,high.eq,ay,ie,lm,d2x0]
       ·rcases step53 k (17) with d3x0|d3x0
        ·rcases splitGap53 h.q.hp (by decide) (5) with d4x0|d4x0
         ·linarith only[h.q.hv.1,d2x0,hg,h.q.he.2,lm,ya,d4x0,h.q.hv.2]
         ·linarith only[lm,ie,d4x0,high.eq,d3x0,g0x0,high.w5,d1x0,ut,h.q.hL,h.q.hX,wax1,cm,wax0]
        ·linarith only[d3x0,h.q.he.1,eq7,h.q.hi,h.q.hc,d0x0,hg,d1x0,ut,h.q.hL,h.q.hX,wax1,high.eq,d1x1]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·linarith only[h.q.hv.1,ie,d1x1,ay,high.eq,lm,d2x0]
       ·rcases step53 k (17) with d3x0|d3x0
        ·rcases splitGap53 h.q.hp (by decide) (5) with d4x0|d4x0
         ·linarith only[ya,h.q.he.2,h.q.hv.2,h.q.hv.1,lm,d2x0,d4x0,hg]
         ·linarith only[high.eq,high.w5,lm,d3x0,g0x0,cm,d4x0,d1x0,ut,h.q.hL,h.q.hX,wax1,ie,wax0]
        ·linarith only[d3x0,eq7,hg,high.eq,h.q.hc,d0x0,d1x1,d1x0,ut,h.q.hL,h.q.hX,wax1,ie,h.q.hi]
     ·linarith only[d0x0,h.q.hi,high.eq,g0x0,ie,cm,high.w2,uv,h.q.hL,h.q.hX,wax1,d0x1,wax0]
    ·linarith only[ge8,h.q.hi,h.q.he.2,ie,g0x0,cm,high.w2,uv,h.q.hL,h.q.hX,wax1,high.w5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,h.q.he.1,g0x1,high.w2,h.b0,ie,h.so,un,h.q.hL,h.q.hX,y,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,h.q.hv.2,d0x0,high.eq,h.b0,ie,h.so,un,h.q.hL,h.q.hX,y,g0x0]
   ·linarith only[ie,av,h.q.he.1,high.eq,high.w2,h.b0,cm,h.so,un,d0x1,d0x2,y,g0x0]
   ·linarith only[g0x0,h.q.hi,h.q.he.2,ie,high.w5,d0x0,cm,high.w2,h.q.hL,h.q.hX,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,h.q.he.1,high.w2,g0x1,h.b0,ie,h.so,un,h.q.hL,h.q.hX,y,cm]

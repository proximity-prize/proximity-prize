import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem JoinG73p128x302:Rules53 .g 128 ⟨192256,192256,-538624,119084,150228,-269312,-73172,0,6590,538624,0,0,-80920,0,7963,0,5452⟩:=by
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
   ·linarith only[h.q.hi,d0x0,ie,h.q.he.2,h.so,h.q.hc,h.b0,uk,h.q.hL,z0x1,h.q.hK,hg]
   ·linarith only[z0x0,d0x0,ie,h.so,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hi,av,h.q.hL,z0x1,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.hi,h.q.hc,h.b0,ie,d0x0,uv,h.q.hL,z0x1,h.q.he.1,hg]
   ·rcases splitGap53 h.q.hp (by decide) (70) with d1x0|d1x0
    ·rcases step53 r (140) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.1,z0x0,h.so,h.q.ha,h.q.hv.2,h.b0,d0x0,d2x0,hg]
     ·linarith only[hg,z0x0,d2x0,h.q.hv.2,h.so,h.q.hc,h.b0,av,d0x0,un,h.q.hL,z0x1,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·linarith only[cm,z0x0,h.so,ie,d1x0,d2x0,h.b0,h.q.hi,h.q.he.1,h.q.hL,z0x1,d3x0]
      ·linarith only[hg,z0x0,ie,d3x2,h.so,h.q.hc,h.b0,h.q.he.1,d0x0,uv,h.q.hL,z0x1,d3x0]
     ·linarith only[h.q.hi,z0x0,d2x1,h.q.ha,d0x0,ie,h.b0,h.so,h.q.he.1,av,h.q.hL,z0x1,d2x0]
     ·linarith only[d2x1,h.q.he.1,h.so,h.q.ha,d0x0,z0x0,h.b0,ie,h.q.hi,av,h.q.hL,z0x1,d2x0]
     ·linarith only[z0x0,h.q.he.1,h.so,h.q.ha,d2x1,d0x0,h.b0,ie,h.q.hi,av,h.q.hL,z0x1,d2x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[h.so,ie,her,gr,h.b0,h.q.he.1,h.q.hi,h.q.hc,d0x1,z0x2,um,z0x0]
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
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,av,wax0,wax1,lmu,hg]
    ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.b0,ie,uv,wax0,wax1,lmu,h.q.he.1,hg]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,av,wax3,wax0,hg,wax1]
    ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.b0,ie,uv,wax3,wax0,hg,h.q.he.1,wax1]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,wax0,h.q.hc,h.b0,ie,h.q.hi,av,hg,d0x0,lmu,wax3]
    ·linarith only[h.so,hk,h.q.hi,wax0,h.q.hc,h.b0,ie,uv,hg,d0x0,lmu,h.q.he.1,wax3]
   ·linarith only[re,h.q.hr,h.b0,ur,ie,g0x0,h.q.hi,h.so,hk,cm,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,ie,cm,av,y,hL,lmu,g0x0]
   ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.b0,h.q.he.1,cm,y,ue,lmu,h.q.hr,g0x0]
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
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·linarith only[hw,av,un,ie,h.so,h.q.hc,h.b0,h.q.hv.1,hg,high.eq,wax1,wax2,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (57) with d0x0|d0x0
    ·rcases step53 k (69) with d1x0|d1x0
     ·exfalso;linarith only[d1x0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,wax0]
     ·linarith only[high.eq,la,av,h.q.he.2,h.q.hc,h.b0,d1x0,hg,d0x0,un,h.q.hL,wax1,wax0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·exfalso;linarith only[d2x0,d1x0,d3x0]
       ·rcases step53 k (70) with d4x0|d4x0
        ·linarith only[d1x0,d4x0,d0x0,g0x0,cm,h.so,h.q.hv.1,h.b0,h.q.hL,wax1,ie,wax0]
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·linarith only[d0x0,d5x0,h.q.hi,g0x0,cm,d4x0,d1x0,h.q.hL,wax1,h.q.he.1,wax0]
         ·exfalso;linarith only[d5x4,d2x0]
      ·linarith only[d0x0,high.eq,h.q.hi,d2x0,g0x0,wax0,ie,h.q.he.1,h.q.hL,wax1,d1x0,cm]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exfalso;linarith only[ay,d2x1,d3x0]
       ·rcases step53 r (116) with d4x0|d4x0
        ·exfalso;linarith only[h.so,wax0,d2x1,h.q.hv.1,ie,h.b0,high.eq,hg,d0x0,d4x0]
        ·linarith only[d4x0,ie,d1x0,h.so,wax0,g0x0,h.b0,high.eq,cm,h.q.hL,wax1,h.q.hi,d2x1]
      ·exfalso;linarith only[h.q.hv.2,high.eq,h.so,h.q.he.2,hw,h.b0,d2x2,hg,h.q.hv.1,wax0]
     ·linarith only[hg,h.so,high.eq,d1x2,uv,h.q.hc,h.b0,wax0,h.q.he.1,ie,d1x0,h.q.hL,wax1]
   ·linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hc,ie,hg,av,un,wax1,wax3,wax0]
   ·rcases step53 r (89) with d0x0|d0x0
    ·linarith only[h.q.hv.1,h.so,d0x0,h.q.ha,high.eq,h.q.hc,h.b0,hg,ie,av,h.q.hL,wax2,wax0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (83) with d3x0|d3x0
       ·rcases step53 e (0) with d4x0|d4x0
        ·exfalso;linarith only[d4x0,h.b0,ie,d0x0,h.q.hv.1,d3x0,h.so,wax0]
        ·linarith only[d4x0,d2x0,g0x0,h.b0,cm,d0x0,h.so,d1x0,h.q.hL,wax2,wax0]
       ·linarith only[h.q.he.1,h.q.hi,d0x0,d1x0,g0x0,d2x0,cm,d3x0,h.q.hL,wax2,wax0]
      ·linarith only[ie,high.eq,h.q.hi,h.so,d2x1,h.q.hc,d2x0,h.b0,hg,d1x0,h.q.hL,wax2,wax0]
     ·rcases step53 r (91) with d2x0|d2x0
      ·linarith only[high.eq,h.so,d1x2,h.q.hv.1,h.q.hc,d2x0,ie,hg,h.b0,um,h.q.hL,wax2,wax0]
      ·linarith only[d2x0,h.so,uv,g0x0,cm,h.q.he.1,h.b0,d1x0,h.q.hL,wax2,wax0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·rcases splitGap53 h.q.hp (by decide) (43) with d4x0|d4x0
        ·linarith only[uv,cm,d4x0,ie,d0x0,av,lm,high.eq,d3x0,wax1,wax2,h.q.hc,wax0]
        ·linarith only[cm,uv,high.w5,g0x0,ie,d4x0,h.q.hi,h.q.he.1,wax1,wax2,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (42) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,hg,high.w2,lm,h.q.hv.1,d4x0,av,wax1,wax2,wax0]
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 k (106) with d6x0|d6x0
          ·linarith only[d6x0,cm,high.eq,ie,d4x0,g0x0,lm,h.q.hv.1,d5x0,wax1,wax2,wax0]
          ·linarith only[d4x0,h.q.hi,h.q.he.1,wax0,cm,g0x0,d2x0,d6x0,d5x0,wax1,wax2]
         ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
          ·linarith only[d2x0,cm,d5x2,ie,d6x0,h.q.hc,high.eq,lm,um,wax1,wax2,wax0]
          ·linarith only[d6x0,cm,high.w5,h.q.hi,g0x0,ie,d2x0,um,wax1,wax2,wax0]
      ·exfalso;linarith only[d2x4,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
     ·linarith only[av,h.q.hv.2,d0x1,lm,h.q.hc,hg,h.q.he.2,un,wax1,wax2,d1x0,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[high.eq,d2x0,h.q.he.1,h.q.hi,g0x0,d0x1,cm,d0x0,ut,wax1,wax2,d1x0,wax0]
      ·linarith only[high.eq,high.w2,d2x0,h.q.hi,g0x0,ie,cm,uv,wax1,wax2,d2x1,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[cm,h.q.ha,lm,g0x0,h.q.hi,d0x1,d1x0,d0x0,ut,wax1,wax2,high.eq,wax0]
     ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,high.eq,lm,d0x1,d2x0,ay,ie]
      ·rcases step53 k (106) with d3x0|d3x0
       ·linarith only[h.q.he.2,cm,ya,lm,d3x0,g0x0,d2x0,high.eq,d0x0,ut,wax1,wax2,ie,wax0]
       ·linarith only[h.q.he.1,hg,d0x1,d1x0,h.q.hi,h.q.hc,high.eq,d3x0,d0x0,ut,wax1,wax2,wax0]
     ·exfalso;linarith only[d1x0,high.w2,d0x1,ie,d1x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,d0x1,ay,high.eq,lm,ie,d2x0]
      ·rcases step53 k (106) with d3x0|d3x0
       ·linarith only[h.q.he.2,d3x0,lm,high.eq,g0x0,cm,ya,d2x0,d0x0,ut,wax1,wax2,ie,wax0]
       ·linarith only[d3x0,high.eq,ie,d0x1,wax0,h.q.hc,d1x0,d0x0,ut,wax1,wax2,h.q.hi,hg]
     ·exfalso;linarith only[d0x1,d1x0,high.w2,ie,d1x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
        ·rcases splitGap53 h.q.hp (by decide) (43) with d4x0|d4x0
         ·linarith only[uv,cm,d4x0,ie,d0x0,av,lm,high.eq,d3x0,h.q.hL,y7,h.q.hc,wax0]
         ·linarith only[cm,uv,high.w5,g0x0,ie,d4x0,h.q.hi,h.q.he.1,h.q.hL,y7,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (42) with d4x0|d4x0
         ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,hg,high.w2,d4x0,lm,h.q.hv.1,av,h.q.hL,y7,wax0]
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·rcases step53 k (138) with d6x0|d6x0
           ·linarith only[d6x0,cm,high.eq,ie,d4x0,g0x0,lm,h.q.hv.1,d5x0,h.q.hL,y7,wax0]
           ·linarith only[d6x0,h.q.he.1,eq7,cm,g0x0,d2x0,d4x0,d5x0,h.q.hL,y7,h.q.hi]
          ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
           ·linarith only[d2x0,cm,d5x2,ie,d6x0,h.q.hc,high.eq,lm,um,h.q.hL,y7,wax0]
           ·linarith only[d6x0,cm,high.w5,h.q.hi,g0x0,ie,d2x0,um,h.q.hL,y7,wax0]
       ·exfalso;linarith only[d2x4,d0x0]
     ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
      ·linarith only[lm,h.q.hv.2,d0x1,av,h.q.hc,hg,h.q.he.2,un,h.q.hL,y7,d1x0,wax0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·linarith only[d0x1,d2x0,cm,h.q.he.1,g0x0,h.q.hi,high.eq,d0x0,ut,h.q.hL,y7,d1x0,wax0]
       ·linarith only[ie,high.w2,cm,d2x0,g0x0,h.q.hi,high.eq,uv,h.q.hL,y7,d2x1,wax0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[cm,h.q.ha,lm,g0x0,h.q.hi,d0x1,d1x0,d0x0,ut,h.q.hL,y7,high.eq,wax0]
      ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exfalso;linarith only[h.q.hv.1,high.eq,lm,ie,d0x1,ay,d2x0]
       ·rcases step53 k (138) with d3x0|d3x0
        ·linarith only[h.q.he.2,ya,high.eq,lm,g0x0,d3x0,cm,d2x0,d0x0,ut,h.q.hL,y7,ie,wax0]
        ·linarith only[h.q.he.1,hg,d0x1,h.q.hi,h.q.hc,high.eq,d3x0,d0x0,ut,h.q.hL,y7,d1x0,eq7]
      ·exfalso;linarith only[d1x0,d0x1,high.w2,ie,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exfalso;linarith only[h.q.hv.1,d0x1,ay,high.eq,lm,ie,d2x0]
       ·rcases step53 k (138) with d3x0|d3x0
        ·linarith only[h.q.he.2,cm,d3x0,lm,g0x0,high.eq,ya,d2x0,d0x0,ut,h.q.hL,y7,ie,wax0]
        ·linarith only[high.eq,ie,d0x1,d3x0,h.q.hc,eq7,d1x0,d0x0,ut,h.q.hL,y7,h.q.hi,hg]
      ·exfalso;linarith only[d1x0,d0x1,high.w2,ie,d1x1]
    ·linarith only[ge8,high.eq,lm,h.q.hi,ie,g0x0,cm,high.w2,av,h.q.hL,wax1,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hi,high.eq,h.q.he.1,g0x1,h.q.ha,d0x0,h.b0,ie,h.so,av,h.q.hL,y,g0x0]
   ·linarith only[h.so,av,g0x1,high.eq,h.q.he.1,h.b0,g0x0,ie,un,d0x1,y,d0x0]
   ·linarith only[d0x0,h.q.hi,lm,g0x1,ie,high.eq,g0x0,high.w2,av,h.q.hL,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hi,g0x1,h.q.he.1,d0x0,h.q.ha,high.eq,h.b0,ie,h.so,av,h.q.hL,y,g0x0]
   ·linarith only[g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,ie,h.q.ha,h.so,d0x1,y,g0x0]
   ·linarith only[d0x0,g0x0,h.q.hi,lm,high.eq,ie,cm,high.w2,av,h.q.hL,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,h.q.he.1,h.q.hi,g0x1,lm,h.b0,ie,h.so,un,h.q.hL,y,g0x0]
theorem JoinG73p256x314:Rules53 .g 256 ⟨773120,773120,-2154496,479792,597456,-1077248,-293328,0,24290,2154496,0,0,-321098,0,30422,1349,21707⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[z0x0,erz,ezr,h.q.hc,un,z0x1,z0x2,z0x3]
  ·linarith only[un,h.q.hc,erz,ezr,h.q.hL,h.q.hX,z0x1,z0x0]
  ·linarith only[un,h.q.hc,erz,ezr,h.q.hL,h.q.hX,z0x1,z0x0]
  ·linarith only[un,h.q.hc,erz,ezr,h.q.hL,h.q.hX,z0x1,z0x0]
  ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,uk,h.q.hL,h.q.hX,z0x1,uv,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hi,d0x0,ie,h.q.he.2,h.so,h.q.hc,h.b0,uk,h.q.hL,h.q.hX,z0x1,h.q.hK,hg]
   ·linarith only[h.q.hK,d0x0,ie,h.so,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hi,av,h.q.hL,h.q.hX,z0x1,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.hi,h.q.hc,h.b0,ie,d0x0,uv,h.q.hL,h.q.hX,z0x1,h.q.he.1,hg]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases step53 r (281) with d2x0|d2x0
     ·linarith only[h.q.hv.1,z0x0,ie,h.so,h.q.ha,h.q.hc,h.b0,av,d0x0,d2x0,h.q.hL,d1x0,z0x1,hg]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 k (115) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exfalso;linarith only[ie,z0x0,d7x0,d6x0,h.so,h.b0,h.q.hv.1,d2x0]
          ·linarith only[d7x0,cm,h.so,d3x0,h.b0,d5x0,d4x0,h.q.hL,d1x0,z0x1,z0x0,d2x0]
         ·linarith only[cm,z0x0,d5x0,h.q.hi,ie,d2x0,d3x0,d6x0,d4x0,h.q.hL,d1x0,z0x1]
        ·linarith only[hg,z0x0,d5x0,h.q.hi,h.so,h.q.hc,h.b0,d5x1,d0x0,d4x0,h.q.hL,d1x0,z0x1,ie]
       ·rcases step53 r (283) with d5x0|d5x0
        ·linarith only[hg,z0x0,ie,d4x2,h.so,h.q.hc,h.b0,h.q.hv.1,d0x0,d5x0,h.q.hL,d1x0,z0x1,um]
        ·linarith only[cm,z0x0,h.q.he.1,d5x0,d3x0,h.b0,uv,h.so,h.q.hL,d1x0,z0x1,d4x0]
      ·linarith only[h.q.hi,z0x0,d3x1,h.q.ha,d0x0,ie,h.b0,h.so,h.q.he.1,av,h.q.hL,d1x0,z0x1,d3x0]
      ·linarith only[d3x1,h.q.he.1,h.so,h.q.ha,d0x0,z0x0,h.b0,ie,h.q.hi,av,h.q.hL,d1x0,z0x1,d3x0]
      ·linarith only[z0x0,h.q.he.1,h.so,h.q.ha,d3x1,d0x0,h.b0,ie,h.q.hi,av,h.q.hL,d1x0,z0x1,d3x0]
    ·linarith only[h.q.hi,z0x0,cm,ie,h.q.ha,d0x0,h.b0,h.so,h.q.he.1,av,h.q.hL,h.q.hX,z0x1,d1x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[h.so,ie,her,gr,h.b0,h.q.he.1,h.q.hi,h.q.hc,d0x1,h.q.hX,z0x2,um,z0x0]
   ·linarith only[hw,ie,h.q.he.2,her,gr,cm,h.q.hi,uv,h.q.hL,h.q.hX,z0x2,d0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,cm,uv,h.q.hi,h.q.hL,h.q.hX,z0x2,z0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,uv,cm,h.q.hi,h.q.hL,h.q.hX,z0x1,z0x0]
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
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,av,wax0,hX,wax1,lmu,hg]
    ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.b0,ie,uv,wax0,hX,wax1,lmu,h.q.he.1,hg]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,av,wax3,wax0,hg,xmu,wax1]
    ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.b0,ie,uv,wax3,wax0,hg,xmu,h.q.he.1,wax1]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,wax0,h.q.hc,h.b0,ie,h.q.hi,av,hg,d0x0,xmu,lmu,wax3]
    ·linarith only[h.so,hk,h.q.hi,wax0,h.q.hc,h.b0,ie,uv,hg,d0x0,xmu,lmu,h.q.he.1,wax3]
   ·linarith only[re,h.q.hr,h.b0,ur,ie,g0x0,h.q.hi,h.so,hk,wax1,cm,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,ie,cm,av,y,hX,hL,lmu,g0x0]
   ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.b0,h.q.he.1,cm,y,ue,xmu,lmu,h.q.hr,g0x0]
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
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·linarith only[hw,av,un,ie,h.so,h.q.hc,h.b0,h.q.hv.1,hg,high.eq,wax1,h.q.hX,wax2,wax0]
   ·rcases step53 r (230) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (114) with d1x0|d1x0
     ·exfalso;linarith only[d1x0,high.eq,h.q.he.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,h.q.hv.2,wax0]
     ·exfalso;linarith only[d1x0,high.eq,h.so,h.q.ha,d0x0,h.b0,wax0,hg,h.q.hv.1,ie]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
       ·linarith only[d3x0,d1x0,d0x0,wax0,g0x0,h.b0,d2x0,h.so,cm,h.q.hL,h.q.hX,wax1]
       ·rcases step53 k (141) with d4x0|d4x0
        ·linarith only[d3x0,cm,d1x0,d4x0,ie,g0x0,h.b0,h.so,h.q.hL,h.q.hX,wax1,h.q.hv.1,wax0]
        ·linarith only[h.q.he.1,d3x0,wax0,h.q.hi,g0x0,d2x0,d1x0,cm,h.q.hL,h.q.hX,wax1,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
       ·exfalso;linarith only[d3x0,wax0,h.q.he.2,d2x3,d2x1,hg,high.eq]
       ·linarith only[d3x0,wax0,uv,d2x0,h.q.hi,g0x0,cm,high.eq,h.q.hL,h.q.hX,wax1,d2x1,ie]
     ·rcases step53 k (141) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·exfalso;linarith only[h.so,h.q.hv.1,ie,d2x0,h.b0,hg,d1x2,high.eq,d3x0,wax0]
       ·linarith only[hg,uv,h.q.hv.2,h.so,h.q.hc,h.b0,d3x0,d1x2,high.eq,d1x0,h.q.hL,h.q.hX,wax1,wax0]
      ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
       ·exfalso;linarith only[d1x1,d3x0]
       ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
        ·exfalso;linarith only[d4x0,d1x1]
        ·rcases step53 r (232) with d5x0|d5x0
         ·exfalso;linarith only[d5x0,d1x2,d2x0,hg,high.eq,wax0]
         ·linarith only[h.q.hi,d2x0,uv,cm,g0x0,h.q.he.1,d5x0,h.q.hL,h.q.hX,wax1,d1x0,wax0]
   ·linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hc,ie,hg,av,un,wax1,wax2,wax3,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·rcases step53 k (165) with d1x0|d1x0
     ·exfalso;linarith only[high.eq,h.q.hv.1,h.q.hv.2,h.q.ha,h.so,h.b0,hg,d1x0,wax0]
     ·linarith only[la,h.b0,av,d1x0,high.eq,h.q.hc,h.q.he.2,hg,d0x0,un,h.q.hL,wax1,wax2,wax0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·exfalso;linarith only[d2x0,d1x0,d3x0]
       ·rcases step53 k (166) with d4x0|d4x0
        ·linarith only[d1x0,h.b0,h.so,d0x0,g0x0,cm,h.q.hv.1,d4x0,h.q.hL,wax1,wax2,ie,wax0]
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·linarith only[d0x0,cm,g0x0,d5x0,d4x0,d1x0,h.q.hi,h.q.hL,wax1,wax2,h.q.he.1,wax0]
         ·exfalso;linarith only[d5x4,d2x0]
      ·linarith only[ie,high.eq,d0x0,d2x0,cm,g0x0,h.q.he.1,h.q.hi,h.q.hL,wax1,wax2,d1x0,wax0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exfalso;linarith only[d3x0,ay,d2x1]
       ·rcases step53 r (180) with d4x0|d4x0
        ·exfalso;linarith only[high.eq,h.so,h.q.hv.1,ie,h.b0,d4x0,hg,d2x1,d0x0,wax0]
        ·linarith only[high.eq,d1x0,h.so,ie,g0x0,h.b0,d4x0,cm,d2x1,h.q.hL,wax1,wax2,h.q.hi,wax0]
      ·linarith only[h.q.he.2,high.eq,h.so,h.q.hc,h.b0,d2x2,hg,d1x0,h.q.hL,wax1,wax2,h.q.hv.1,wax0]
     ·linarith only[h.b0,high.eq,h.so,d1x2,ie,h.q.hc,h.q.he.1,hg,d1x0,h.q.hL,wax1,wax2,uv,wax0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·rcases step53 k (213) with d4x0|d4x0
        ·rcases step53 e (0) with d5x0|d5x0
         ·exfalso;linarith only[h.q.hv.1,d5x0,high.eq,g0x0,ie,d4x0,lm,wax0]
         ·linarith only[high.eq,cm,d0x0,lm,g0x0,d5x0,h.q.hv.2,av,d3x0,wax1,h.q.hX,wax2,uv,wax0]
        ·rcases step53 r (172) with d5x0|d5x0
         ·exfalso;linarith only[h.q.hv.1,av,high.eq,d5x0,wax0,d0x0,d4x0,d3x0,hg]
         ·linarith only[d0x0,cm,h.q.he.1,uv,h.q.hi,g0x0,d4x0,d3x0,wax1,h.q.hX,wax2,wax0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
        ·rcases step53 r (170) with d5x0|d5x0
         ·exfalso;linarith only[ie,hg,h.q.ha,h.q.hv.1,h.q.hv.2,lm,d5x0]
         ·linarith only[high.eq,cm,d2x0,d5x0,d4x0,g0x0,lm,av,wax1,h.q.hX,wax2,h.q.hv.2,wax0]
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 k (213) with d6x0|d6x0
          ·linarith only[cm,high.eq,ie,g0x0,d4x0,d6x0,h.q.hv.1,d5x0,wax1,h.q.hX,wax2,lm,wax0]
          ·linarith only[h.q.he.1,h.q.hi,wax0,g0x0,d2x0,d6x0,d5x0,wax1,h.q.hX,wax2,d4x0,cm]
         ·rcases step53 k (213) with d6x0|d6x0
          ·linarith only[ie,cm,high.eq,d4x0,lm,g0x0,d6x0,h.q.hv.1,um,wax1,h.q.hX,wax2,wax0]
          ·rcases step53 r (172) with d7x0|d7x0
           ·exfalso;linarith only[hg,d6x0,d5x2,high.eq,d7x0,wax0]
           ·linarith only[h.q.he.1,h.q.hi,wax0,d7x0,uv,d6x0,g0x0,d5x0,wax1,h.q.hX,wax2,cm]
      ·exfalso;linarith only[d2x4,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (85) with d1x0|d1x0
     ·rcases step53 r (170) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,d0x1,d2x0,lm,hg,high.eq,h.q.ha]
      ·linarith only[high.eq,d2x0,d0x2,cm,g0x0,high.w2,d0x0,ut,wax1,h.q.hX,wax2,d1x0,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[high.eq,d2x0,h.q.he.1,h.q.hi,g0x0,d0x1,cm,d0x0,ut,wax1,h.q.hX,wax2,d1x0,wax0]
      ·linarith only[ie,d2x0,high.eq,g0x0,h.q.hi,cm,d1x0,uv,wax1,h.q.hX,wax2,d2x1,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[cm,h.q.ha,lm,g0x0,h.q.hi,d0x1,d1x0,d0x0,ut,wax1,h.q.hX,wax2,high.eq,wax0]
     ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,high.eq,lm,ie,d0x1,ay,d2x0]
      ·rcases step53 k (213) with d3x0|d3x0
       ·linarith only[d0x1,ya,high.eq,lm,g0x0,d3x0,cm,d2x0,d0x0,ut,wax1,h.q.hX,wax2,ie,wax0]
       ·linarith only[h.q.he.1,hg,d0x1,h.q.hi,h.q.hc,high.eq,d3x0,d0x0,ut,wax1,h.q.hX,wax2,d1x0,wax0]
     ·exfalso;linarith only[d1x0,d0x1,high.w2,ie,d1x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exfalso;linarith only[d0x1,ay,high.eq,h.q.hv.1,lm,ie,d2x0]
      ·rcases step53 k (213) with d3x0|d3x0
       ·linarith only[cm,d3x0,lm,high.eq,g0x0,d0x1,ya,d2x0,d0x0,ut,wax1,h.q.hX,wax2,ie,wax0]
       ·linarith only[d3x0,high.eq,ie,d0x1,wax0,h.q.hc,d1x0,d0x0,ut,wax1,h.q.hX,wax2,h.q.hi,hg]
     ·exfalso;linarith only[d0x1,d1x0,high.w2,ie,d1x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
        ·rcases step53 k (277) with d4x0|d4x0
         ·linarith only[cm,d0x0,high.eq,g0x0,ie,av,d4x0,d3x0,h.q.hL,h.q.hX,y7,lm,wax0]
         ·linarith only[av,h.q.he.1,high.eq,h.q.hc,uv,h.q.hi,d0x0,d4x0,d3x0,h.q.hL,h.q.hX,y7,eq7,cm]
        ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
         ·linarith only[high.eq,cm,h.q.ha,d2x0,d4x0,h.q.hc,ie,lm,av,h.q.hL,h.q.hX,y7,wax0]
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·linarith only[cm,d2x0,h.q.he.1,high.eq,g0x0,d4x0,d5x0,h.q.hL,h.q.hX,y7,lm,wax0]
          ·rcases step53 k (277) with d6x0|d6x0
           ·linarith only[ie,cm,h.q.hv.1,d4x0,high.eq,g0x0,lm,d6x0,um,h.q.hL,h.q.hX,y7,wax0]
           ·linarith only[h.q.hc,d6x0,eq7,high.eq,d2x0,h.q.he.1,av,d5x0,h.q.hL,h.q.hX,y7,h.q.hi,cm]
       ·exfalso;linarith only[d0x0,d2x4]
     ·rcases splitGap53 h.q.hp (by decide) (85) with d1x0|d1x0
      ·linarith only[h.q.ha,high.w2,d0x1,lm,h.q.hv.1,h.q.hc,cm,av,h.q.hL,h.q.hX,y7,d1x0,wax0]
      ·linarith only[d0x1,h.q.hi,cm,d0x2,g0x0,ie,high.eq,d0x0,ut,h.q.hL,h.q.hX,y7,d1x0,wax0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[cm,h.q.ha,lm,g0x0,h.q.hi,d0x1,d1x0,d0x0,ut,h.q.hL,h.q.hX,y7,high.eq,wax0]
      ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[h.q.hi,d1x0,high.eq,lm,g0x0,d0x1,cm,d0x0,ut,h.q.hL,h.q.hX,y7,ie,wax0]
      ·exfalso;linarith only[d1x0,d0x1,high.w2,ie,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[h.q.hi,cm,d0x1,d1x0,g0x0,high.eq,lm,d0x0,ut,h.q.hL,h.q.hX,y7,ie,wax0]
      ·exfalso;linarith only[d1x0,d0x1,high.w2,ie,d1x1]
    ·linarith only[ge8,lm,h.q.hi,av,g0x0,high.eq,cm,high.w2,ie,h.q.hL,h.q.hX,wax1,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hi,high.eq,h.q.he.1,g0x1,h.q.ha,d0x0,h.b0,ie,h.so,av,h.q.hL,h.q.hX,y,g0x0]
   ·linarith only[h.so,av,g0x1,high.eq,h.q.he.1,h.b0,g0x0,ie,un,d0x1,h.q.hX,y,d0x0]
   ·linarith only[d0x0,h.q.hi,lm,g0x1,ie,high.eq,g0x0,high.w2,av,h.q.hL,h.q.hX,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hi,g0x1,h.q.he.1,d0x0,h.q.ha,high.eq,h.b0,ie,h.so,av,h.q.hL,h.q.hX,y,g0x0]
   ·linarith only[g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,ie,h.q.ha,h.so,d0x1,d0x2,y,g0x0]
   ·linarith only[d0x0,g0x0,h.q.hi,lm,high.eq,ie,cm,high.w2,av,h.q.hL,h.q.hX,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,h.q.he.1,h.q.hi,g0x1,lm,h.b0,ie,h.so,un,h.q.hL,h.q.hX,y,g0x0]
theorem JoinG73p256x316:Rules53 .g 256 ⟨1546240,1546240,-4328448,953496,1210728,-2164224,-592744,0,49390,2782208,0,0,-641274,0,60996,1207,43741⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[z0x0,erz,ezr,h.q.hc,un,z0x1,z0x2,z0x3]
  ·linarith only[un,h.q.hc,erz,ezr,h.q.hL,h.q.hX,z0x1,z0x0]
  ·linarith only[un,h.q.hc,erz,ezr,h.q.hL,h.q.hX,z0x1,z0x0]
  ·linarith only[un,h.q.hc,erz,ezr,h.q.hL,h.q.hX,z0x1,z0x0]
  ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,uk,h.q.hL,h.q.hX,z0x1,uv,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hi,d0x0,ie,h.q.hK,h.so,h.q.hc,h.b0,h.q.hv.2,uv,h.q.hL,h.q.hX,z0x1,hg]
   ·linarith only[z0x0,d0x0,ie,h.so,h.q.hc,h.b0,h.q.hv.2,av,un,h.q.hL,h.q.hX,z0x1,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,d0x0,uv,h.q.hL,h.q.hX,z0x1,hg]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·linarith only[h.so,z0x0,ie,h.q.hv.2,h.q.hc,h.b0,av,d0x0,un,h.q.hL,d1x0,z0x1,hg]
    ·linarith only[av,z0x0,cm,ie,d0x0,h.b0,h.so,h.q.hv.2,un,h.q.hL,h.q.hX,z0x1,d1x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[h.so,ie,h.q.he.2,her,gr,h.b0,cm,h.q.hi,uv,d0x1,h.q.hX,z0x2,z0x0]
   ·linarith only[hw,ie,h.q.he.2,her,gr,cm,h.q.hi,uv,h.q.hL,h.q.hX,z0x2,d0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,cm,uv,h.q.hi,h.q.hL,h.q.hX,z0x2,z0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,uv,cm,h.q.hi,h.q.hL,h.q.hX,z0x1,z0x0]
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
    ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,ie,av,un,wax3,wax0,hg,xmu,wax1]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,ie,uv,wax3,wax0,hg,xmu,wax1]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,wax0,h.q.hc,h.b0,ie,av,un,hg,d0x0,xmu,lmu,wax3]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax0,h.q.hc,h.b0,ie,uv,hg,d0x0,xmu,lmu,wax3]
   ·linarith only[ur,hk,h.b0,rv,ie,g0x0,h.q.hi,h.so,wax1,cm,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,h.q.hv.2,h.so,d0x0,av,h.b0,ie,cm,un,y,hX,hL,lmu,g0x0]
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
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·linarith only[av,un,ie,h.so,h.q.hc,h.b0,h.q.hv.2,hg,high.eq,wax1,h.q.hX,wax2,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (115) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
      ·exfalso;linarith only[d2x0,high.eq,h.q.he.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,h.q.hv.2,wax0]
      ·rcases step53 k (140) with d3x0|d3x0
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·linarith only[h.q.hv.1,h.so,d3x0,g0x0,h.b0,d2x0,cm,ie,d4x0,h.q.hL,h.q.hX,wax1,wax0]
        ·exfalso;linarith only[h.so,h.q.hv.1,high.eq,h.q.he.2,d4x2,h.q.hv.2,h.b0,d0x0,hg,wax0]
       ·rcases step53 r (230) with d4x0|d4x0
        ·exfalso;linarith only[high.eq,h.q.ha,wax0,d3x0,d4x0,hg]
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·linarith only[d0x0,d5x0,d4x0,wax0,g0x0,h.b0,d1x0,h.so,cm,h.q.hL,h.q.hX,wax1]
         ·exfalso;linarith only[d3x0,d0x0,wax0,d5x2,hg,high.eq,h.q.he.2]
     ·exfalso;linarith only[d0x0,high.eq,d1x1,h.q.he.2,d1x3,hg,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.he.1,d0x0,d2x0,wax0,g0x0,h.b0,d1x0,h.q.hL,h.q.hX,wax1,h.so,cm]
      ·linarith only[d0x0,h.so,high.eq,d2x2,wax0,h.q.hc,h.b0,d1x0,hg,um,h.q.hL,h.q.hX,wax1,ie]
     ·linarith only[d0x0,d1x0,h.q.hi,wax0,g0x0,cm,ie,uv,h.q.hL,h.q.hX,wax1,d1x1,high.eq]
   ·linarith only[h.b0,high.eq,h.so,h.q.hv.2,h.q.hc,ie,hg,av,un,wax1,wax2,wax3,wax0]
   ·rcases step53 r (180) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (178) with d2x0|d2x0
      ·exfalso;linarith only[h.b0,h.q.hv.1,h.q.hv.2,h.q.ha,high.eq,h.so,hg,d2x0,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (89) with d3x0|d3x0
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases step53 k (165) with d5x0|d5x0
         ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,d5x0,h.b0,d2x0,h.so,wax0]
         ·rcases step53 i (0) with d6x0|d6x0
          ·exfalso;linarith only[h.q.he.2,high.eq,d3x0,la,h.q.ha,d6x0,h.b0,h.q.hv.1,hg,wax0]
          ·linarith only[cm,high.eq,d6x0,d5x0,ie,g0x0,d2x0,d1x0,av,h.q.hL,wax1,wax2,wax0]
        ·exfalso;linarith only[d3x0,high.eq,h.q.hv.1,d4x2,h.b0,h.q.hv.2,h.so,hg,h.q.he.2,wax0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
         ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
          ·exfalso;linarith only[d5x0,d4x0,d6x0]
          ·rcases step53 k (166) with d7x0|d7x0
           ·exfalso;linarith only[h.b0,d0x0,h.so,d3x0,h.q.hv.1,ie,d7x0,wax0]
           ·linarith only[d1x0,d3x0,g0x0,d4x0,d7x0,cm,h.q.he.1,h.q.hL,wax1,wax2,h.q.hi,wax0]
         ·linarith only[cm,high.eq,d4x0,h.q.hi,d3x0,g0x0,d1x0,h.q.he.1,h.q.hL,wax1,wax2,d5x0,wax0]
         ·exfalso;linarith only[high.eq,h.so,ie,h.b0,d0x0,hg,d3x0,d5x1,h.q.hv.1,wax0]
         ·exfalso;linarith only[h.q.hv.1,h.q.he.2,d0x0,h.so,h.b0,d5x2,hg,high.eq,wax0]
        ·exfalso;linarith only[ie,high.eq,h.so,h.b0,d3x0,h.q.hv.1,hg,d4x2,d0x0,wax0]
     ·exfalso;linarith only[d1x1,high.eq,d0x0,hg,d1x3,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.he.1,um,d0x0,g0x0,h.b0,d1x0,cm,h.q.hL,wax1,wax2,h.so,wax0]
     ·linarith only[ie,high.eq,h.q.hi,d0x0,g0x0,d1x0,cm,uv,h.q.hL,wax1,wax2,d1x1,wax0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·rcases step53 k (213) with d4x0|d4x0
        ·rcases step53 e (0) with d5x0|d5x0
         ·exfalso;linarith only[h.q.hv.1,d5x0,high.eq,g0x0,ie,d4x0,lm,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (85) with d6x0|d6x0
          ·exfalso;linarith only[hg,d6x0,h.q.hv.2,d0x0,av,h.q.hv.1,lm,d3x0,h.q.he.2]
          ·linarith only[cm,um,high.w5,g0x0,d5x0,d6x0,wax1,h.q.hX,wax2,d2x0,wax0]
        ·rcases step53 r (172) with d5x0|d5x0
         ·exfalso;linarith only[h.q.hv.1,av,high.eq,d5x0,wax0,d0x0,d4x0,d3x0,hg]
         ·linarith only[d0x0,cm,h.q.he.1,uv,h.q.hi,g0x0,d4x0,d3x0,wax1,h.q.hX,wax2,wax0,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
        ·rcases step53 r (170) with d5x0|d5x0
         ·exfalso;linarith only[ie,hg,h.q.ha,h.q.hv.1,h.q.hv.2,lm,d5x0]
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases step53 k (213) with d7x0|d7x0
           ·rcases step53 i (0) with d8x0|d8x0
            ·exfalso;linarith only[high.eq,d8x0,d7x0,d4x0,g0x0,d5x0,lm,wax0]
            ·rcases step53 k (212) with d9x0|d9x0
             ·exfalso;linarith only[d9x0,high.eq,ie,h.q.hv.2,g0x0,lm,h.q.hv.1,wax0]
             ·linarith only[ie,g0x0,wax0,cm,d5x0,d2x0,d8x0,d9x0,d6x0,wax1,h.q.hX,wax2]
           ·linarith only[d5x0,h.q.ha,d4x0,wax0,d2x0,h.q.hc,h.q.hi,high.eq,d7x0,av,wax1,h.q.hX,wax2]
          ·exfalso;linarith only[hg,d6x2,d4x0,h.q.hv.2,lm,h.q.he.2,h.q.hv.1]
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 k (213) with d6x0|d6x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
           ·exfalso;linarith only[ay,high.eq,ie,d7x0,g0x0,d4x0,d6x0,h.q.hv.1,lm,wax0]
           ·rcases step53 r (172) with d8x0|d8x0
            ·exfalso;linarith only[hg,ie,lm,d8x0,d7x0,h.q.hv.1,d4x0,ya]
            ·linarith only[d8x0,cm,high.w5,ie,g0x0,d2x0,d5x0,wax1,h.q.hX,wax2,d6x0,wax0]
          ·linarith only[h.q.he.1,h.q.hi,wax0,g0x0,d2x0,d6x0,d5x0,wax1,h.q.hX,wax2,d4x0,cm]
         ·rcases step53 k (213) with d6x0|d6x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
           ·exfalso;linarith only[ie,high.eq,d4x0,ay,lm,g0x0,d7x0,d6x0,h.q.hv.1,wax0]
           ·rcases step53 r (172) with d8x0|d8x0
            ·exfalso;linarith only[ie,lm,hg,d8x0,d7x0,d4x0,h.q.hv.1,ya]
            ·rcases step53 e (0) with d9x0|d9x0
             ·exfalso;linarith only[ie,high.w5,d6x0,d9x0,g0x0,d8x0,h.q.hv.1,wax0]
             ·linarith only[cm,high.w5,d8x0,g0x0,d9x0,um,wax1,h.q.hX,wax2,d2x0,wax0]
          ·rcases step53 r (172) with d7x0|d7x0
           ·exfalso;linarith only[hg,d6x0,d5x2,high.eq,d7x0,wax0]
           ·linarith only[h.q.he.1,h.q.hi,wax0,d7x0,uv,d6x0,g0x0,d5x0,wax1,h.q.hX,wax2,cm]
      ·exfalso;linarith only[d2x4,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
      ·rcases step53 r (170) with d3x0|d3x0
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,d0x1,d3x0,lm,hg,high.eq,h.q.ha]
       ·linarith only[high.eq,d1x0,d0x2,d3x0,cm,g0x0,d0x0,ut,wax1,h.q.hX,wax2,d2x0,wax0]
      ·linarith only[high.eq,d1x0,h.q.he.1,h.q.hi,g0x0,d0x1,cm,d0x0,ut,wax1,h.q.hX,wax2,d2x0,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
      ·exfalso;linarith only[d1x0,h.q.hv.2,d1x1,high.eq,hg,high.w2,d2x0,h.q.he.2]
      ·linarith only[ie,d1x0,high.eq,g0x0,h.q.hi,cm,d2x0,uv,wax1,h.q.hX,wax2,d1x1,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (213) with d2x0|d2x0
      ·exfalso;linarith only[lm,d1x0,g0x0,h.q.he.2,d0x1,d2x0,high.eq,wax0]
      ·linarith only[high.eq,d0x2,h.q.he.2,hg,h.q.hc,d2x0,d1x0,d0x0,ut,wax1,h.q.hX,wax2,h.q.hi,wax0]
     ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,high.eq,lm,ie,d0x1,ay,d2x0]
      ·rcases step53 k (213) with d3x0|d3x0
       ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
        ·exfalso;linarith only[h.q.hv.1,d4x0,ya,lm,h.q.hv.2,hg,d2x0,h.q.he.2]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
         ·exfalso;linarith only[h.q.hv.1,d3x0,ay,d4x0,g0x0,lm,high.eq,d5x0,ie,wax0]
         ·rcases step53 r (172) with d6x0|d6x0
          ·exfalso;linarith only[d4x0,ya,d6x0,hg,lm,h.q.hv.1,d5x0,ie]
          ·linarith only[cm,d3x0,high.w5,g0x0,d6x0,d1x0,d0x0,ut,wax1,h.q.hX,wax2,ie,wax0]
       ·linarith only[h.q.he.1,hg,d0x1,h.q.hi,h.q.hc,high.eq,d3x0,d0x0,ut,wax1,h.q.hX,wax2,d1x0,wax0]
     ·exfalso;linarith only[d1x0,d0x1,high.w2,ie,d1x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exfalso;linarith only[d0x1,ay,high.eq,h.q.hv.1,lm,ie,d2x0]
      ·rcases step53 k (213) with d3x0|d3x0
       ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
        ·exfalso;linarith only[d2x0,hg,h.q.hv.2,lm,h.q.hv.1,ya,h.q.he.2,d4x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
         ·exfalso;linarith only[high.eq,d3x0,h.q.hv.1,ay,g0x0,lm,d5x0,ie,d4x0,wax0]
         ·rcases step53 r (172) with d6x0|d6x0
          ·exfalso;linarith only[ie,d4x0,d6x0,hg,h.q.hv.1,ya,lm,d5x0]
          ·linarith only[high.w5,d6x0,cm,g0x0,d1x0,d3x0,d0x0,ut,wax1,h.q.hX,wax2,ie,wax0]
       ·linarith only[d3x0,high.eq,ie,d0x1,wax0,h.q.hc,d1x0,d0x0,ut,wax1,h.q.hX,wax2,h.q.hi,hg]
     ·exfalso;linarith only[d0x1,d1x0,high.w2,ie,d1x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
        ·rcases step53 k (277) with d4x0|d4x0
         ·rcases step53 e (0) with d5x0|d5x0
          ·exfalso;linarith only[h.q.hv.1,d5x0,high.eq,g0x0,ie,d4x0,lm,wax0]
          ·rcases splitGap53 h.q.hp (by decide) (85) with d6x0|d6x0
           ·exfalso;linarith only[hg,d6x0,h.q.hv.2,d0x0,av,h.q.hv.1,lm,d3x0,h.q.he.2]
           ·linarith only[cm,um,high.w5,g0x0,d5x0,d6x0,h.q.hL,h.q.hX,y7,d2x0,wax0]
         ·linarith only[av,h.q.he.1,high.eq,h.q.hc,uv,h.q.hi,d0x0,d4x0,d3x0,h.q.hL,h.q.hX,y7,eq7,cm]
        ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
         ·rcases step53 r (170) with d5x0|d5x0
          ·exfalso;linarith only[ie,hg,h.q.ha,h.q.hv.1,h.q.hv.2,lm,d5x0]
          ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
           ·linarith only[high.eq,cm,d2x0,d5x0,d4x0,g0x0,lm,d6x0,h.q.hL,h.q.hX,y7,wax0]
           ·exfalso;linarith only[hg,d6x2,d4x0,h.q.hv.2,lm,h.q.he.2,h.q.hv.1]
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·rcases step53 k (277) with d6x0|d6x0
           ·linarith only[cm,d2x0,ie,high.eq,g0x0,d6x0,d4x0,d5x0,h.q.hL,h.q.hX,y7,lm,wax0]
           ·linarith only[h.q.he.1,d6x0,eq7,g0x0,d2x0,d4x0,d5x0,h.q.hL,h.q.hX,y7,h.q.hi,cm]
          ·rcases step53 k (277) with d6x0|d6x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
            ·exfalso;linarith only[ie,h.q.hv.1,d4x0,ay,high.eq,g0x0,lm,d6x0,d7x0,wax0]
            ·rcases step53 r (172) with d8x0|d8x0
             ·exfalso;linarith only[ie,h.q.hv.1,hg,lm,d8x0,d4x0,d7x0,ya]
             ·linarith only[ie,cm,d2x0,high.w5,d6x0,g0x0,d8x0,um,h.q.hL,h.q.hX,y7,wax0]
           ·linarith only[h.q.hc,d6x0,eq7,high.eq,d2x0,h.q.he.1,av,d5x0,h.q.hL,h.q.hX,y7,h.q.hi,cm]
       ·exfalso;linarith only[d0x0,d2x4]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
       ·rcases step53 r (170) with d3x0|d3x0
        ·exfalso;linarith only[lm,h.q.hv.2,d0x1,d3x0,h.q.hv.1,hg,high.eq,h.q.ha]
        ·linarith only[d1x0,high.eq,d3x0,d0x2,g0x0,cm,d0x0,ut,h.q.hL,h.q.hX,y7,d2x0,wax0]
       ·linarith only[d0x1,d1x0,cm,h.q.he.1,g0x0,h.q.hi,high.eq,d0x0,ut,h.q.hL,h.q.hX,y7,d2x0,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
       ·exfalso;linarith only[high.eq,h.q.hv.2,d1x1,d1x0,hg,high.w2,d2x0,h.q.he.2]
       ·linarith only[h.q.hi,cm,d1x0,g0x0,ie,high.eq,d2x0,uv,h.q.hL,h.q.hX,y7,d1x1,wax0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (277) with d2x0|d2x0
       ·exfalso;linarith only[lm,d1x0,g0x0,h.q.he.2,d0x1,d2x0,high.eq,wax0]
       ·linarith only[high.eq,d0x2,h.q.he.2,hg,h.q.hc,d2x0,d1x0,d0x0,ut,h.q.hL,h.q.hX,y7,h.q.hi,eq7]
      ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exfalso;linarith only[h.q.hv.1,high.eq,lm,ie,d0x1,ay,d2x0]
       ·rcases step53 k (277) with d3x0|d3x0
        ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
         ·exfalso;linarith only[h.q.hv.1,lm,ya,h.q.he.2,h.q.hv.2,hg,d2x0,d4x0]
         ·linarith only[lm,high.eq,d4x0,high.w5,g0x0,cm,d3x0,d0x0,ut,h.q.hL,h.q.hX,y7,ie,wax0]
        ·linarith only[h.q.he.1,hg,d0x1,h.q.hi,h.q.hc,high.eq,d3x0,d0x0,ut,h.q.hL,h.q.hX,y7,d1x0,eq7]
      ·exfalso;linarith only[d1x0,d0x1,high.w2,ie,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exfalso;linarith only[h.q.hv.1,d0x1,ay,high.eq,lm,ie,d2x0]
       ·rcases step53 k (277) with d3x0|d3x0
        ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
         ·exfalso;linarith only[h.q.hv.1,hg,h.q.hv.2,lm,d2x0,ya,h.q.he.2,d4x0]
         ·linarith only[d3x0,lm,high.w5,d4x0,cm,g0x0,high.eq,d0x0,ut,h.q.hL,h.q.hX,y7,ie,wax0]
        ·linarith only[high.eq,d1x0,ie,d0x1,d3x0,h.q.hc,eq7,d0x0,ut,h.q.hL,h.q.hX,y7,h.q.hi,hg]
      ·exfalso;linarith only[d1x0,d0x1,high.w2,ie,d1x1]
    ·linarith only[ge8,lm,h.q.hi,high.w5,g0x0,high.eq,cm,high.w2,ie,h.q.hL,h.q.hX,wax1,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,h.q.hv.2,g0x1,d0x0,h.b0,ie,h.so,un,h.q.hL,h.q.hX,y,g0x0]
   ·linarith only[h.so,av,g0x1,high.eq,h.q.hv.2,h.b0,g0x0,ie,un,d0x1,h.q.hX,y,d0x0]
   ·linarith only[d0x0,h.q.hi,lm,g0x1,ie,high.eq,g0x0,high.w2,high.w5,h.q.hL,h.q.hX,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,h.q.hv.2,d0x0,high.eq,h.b0,ie,h.so,un,h.q.hL,h.q.hX,y,g0x0]
   ·linarith only[g0x0,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,ie,cm,h.so,d0x1,d0x2,y,h.q.ha]
   ·linarith only[d0x0,g0x0,h.q.hi,lm,high.eq,ie,cm,high.w2,high.w5,h.q.hL,h.q.hX,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,h.q.he.1,high.w2,g0x1,h.b0,ie,h.so,un,h.q.hL,h.q.hX,y,g0x0]
theorem JoinG73p256x338:Rules53 .g 256 ⟨1731899392,300099584,-4801593344,1074685472,1326111200,-2400796672,-657213920,0,44119437,1548093440,0,276301824,-701898516,0,65159508,2704682,48127382⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[erz,h.so,h.q.hc,h.bi,h.q.hv.1,ezr,d1x0,h.q.he.2,z0x1,z0x2,z0x3,ez,d0x0]
    ·linarith only[ez,z0x0,re,erz,ezr,h.q.hc,h.bi,h.so,un,z0x1,z0x2,z0x3,d1x0]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hs,h.q.hv.2,re,h.q.hc,h.so,h.q.hv.1,z0x0,uk,ut,z0x1,z0x2,z0x3,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·linarith only[z0x0,d2x0,erz,ezr,h.q.hc,h.bi,d3x0,d1x0,h.pay.pole.1,re,z0x1,z0x2,z0x3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·linarith only[d0x1,z0x0,d4x0,d2x0,h.q.hc,h.bi,ay,ez,d0x0,ut,z0x1,z0x2,z0x3,erz,d3x0]
       ·rcases step53 e (0) with d5x0|d5x0
        ·linarith only[d1x0,d5x0,h.so,z0x0,h.q.hc,h.bi,d2x0,d3x0,d0x0,ut,z0x1,z0x2,z0x3]
        ·linarith only[z0x0,erz,d5x0,h.q.hc,h.bi,ez,h.q.hv.1,ue,ut,z0x1,z0x2,z0x3,h.oddLimit,d4x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[z0x0,d0x1,ez,vr,h.q.hv.2,h.q.hc,h.bi,h.q.hi,uv,ut,z0x1,z0x2,z0x3,d2x1]
   ·linarith only[h.so,d0x1,ez,z0x0,h.q.hc,h.bi,erz,d0x2,h.pay.pole.1,un,z0x1,z0x2,z0x3,ezr]
   ·linarith only[d0x2,ez,z0x0,ut,h.q.hc,h.bi,av,h.q.hi,h.q.he.1,h.so,z0x1,z0x2,z0x3,d0x1]
   ·linarith only[d0x2,ez,z0x0,ut,h.q.hc,h.bi,av,h.q.hi,h.q.he.1,h.so,z0x1,z0x2,z0x3,d0x1]
   ·linarith only[d0x2,ez,z0x0,h.q.hc,h.bi,erz,h.q.he.1,d0x0,ut,z0x1,z0x2,z0x3,h.so,d0x1]
   ·linarith only[d0x2,ez,z0x0,h.q.hc,h.q.he.1,h.so,h.bi,erz,d0x0,ut,z0x1,z0x2,z0x3,d0x1]
  ·linarith only[ez,h.q.hv.1,ezr,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,ut,h.q.hL,h.q.hX,z0x1,z0x0]
  ·linarith only[ez,h.q.hr,ezr,h.q.hc,h.bi,erz,h.q.hv.2,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
  ·linarith only[ez,h.q.hr,ezr,h.q.hc,h.bi,erz,h.q.hv.2,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,z0x0]
  ·linarith only[h.q.he.2,ez,kwz,h.q.hc,h.bi,h.q.hv.1,kz,uk,ut,h.q.hL,h.q.hX,z0x1,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hi,d0x0,h.q.he.2,h.q.hK,h.so,h.q.hc,h.bi,h.q.hv.2,uv,ut,h.q.hL,h.q.hX,z0x1,hg]
   ·linarith only[z0x0,d0x0,h.q.he.2,h.so,h.q.ha,h.q.hc,h.bi,h.q.hv.2,av,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.bi,h.q.he.2,d0x0,uv,ut,h.q.hL,h.q.hX,z0x1,hg]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases step53 k (114) with d2x0|d2x0
     ·linarith only[h.q.hv.2,h.b0,d2x0,h.q.he.2,h.q.ha,h.so,h.q.hc,h.q.hv.1,d0x0,av,ut,h.q.hL,d1x0,z0x1,hg]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.so,z0x0,h.q.he.2,h.q.ha,d2x0,h.q.hc,h.bi,av,d0x0,h.pay.pole.1,d3x0,h.q.hL,d1x0,z0x1,hg]
      ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.2,av,h.q.hc,h.bi,d3x1,d0x0,h.pay.pole.1,ut,h.q.hL,d1x0,z0x1,hg]
    ·linarith only[av,z0x0,cm,h.q.he.2,h.q.ha,d0x0,h.bi,h.so,h.q.hv.2,h.pay.pole.1,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d1x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[h.so,ie,h.q.he.2,her,gr,h.bi,cm,h.q.hi,uv,ut,d0x1,h.q.hX,z0x2,z0x0]
   ·linarith only[hw,ie,h.q.he.2,her,gr,h.bi,cm,h.q.hi,uv,ut,h.q.hL,h.q.hX,z0x2,d0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,h.bi,ut,cm,uv,h.q.hi,h.q.hL,h.q.hX,z0x2,z0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,h.bi,uv,cm,h.q.hi,ut,h.q.hL,h.q.hX,z0x1,z0x0]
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
    ·linarith only[hk,h.q.hv.2,h.so,h.q.ha,d0x0,h.q.hc,h.bi,h.q.he.2,av,h.pay.pole.1,h.q.hv.1,wax0,hX,wax1,lmu,hg]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.bi,h.q.he.2,uv,ut,wax0,hX,wax1,lmu,hg]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,h.q.ha,d0x0,h.q.hc,h.bi,h.q.he.2,av,h.pay.pole.1,h.q.hv.1,wax3,wax0,hg,xmu,wax1]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.bi,h.q.he.2,uv,ut,wax3,wax0,hg,xmu,wax1]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,h.q.ha,wax0,h.q.hc,h.bi,h.q.he.2,av,h.pay.pole.1,h.q.hv.1,hg,d0x0,xmu,lmu,wax3]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax0,h.q.hc,h.bi,h.q.he.2,uv,ut,hg,d0x0,xmu,lmu,wax3]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,rv,d0x0,g0x0,h.bi,h.q.he.2,av,h.pay.pole.1,un,re,cm,xmu,lmu,wax2]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
       ·linarith only[h.so,hk,h.q.he.2,d1x0,d0x0,g0x0,h.bi,h.q.hv.2,d2x0,ut,wax1,cm,wax0,d3x0,wax2]
       ·rcases step53 k (-1) with d4x0|d4x0
        ·exfalso;linarith only[h.q.hv.2,re,h.q.hv.1,ie,h.b0,h.so,hk,d4x0]
        ·rcases step53 b (0) with d5x0|d5x0
         ·linarith only[re,d1x0,d5x0,hk,g0x0,h.bi,h.so,d4x0,uk,ut,wax1,cm,wax0,wax2]
         ·linarith only[re,d4x0,d2x0,ie,g0x0,h.bi,h.q.he.2,hk,ut,wax1,cm,wax0,d5x0,wax2]
      ·linarith only[uk,hk,h.q.he.2,d2x1,g0x0,h.bi,uv,h.q.hv.2,wax1,cm,wax0,ur,d2x0,wax2]
     ·have vr:=hv d1x0
      rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[h.so,hk,h.q.hv.2,d0x0,g0x0,h.bi,h.q.hi,h.q.he.2,uv,ut,wax1,cm,wax0,d2x0,wax2]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·exfalso;linarith only[vr,h.q.he.2,d3x0]
       ·linarith only[d3x0,ie,h.q.hi,h.q.he.2,g0x0,h.bi,h.so,uv,ut,wax1,cm,wax0,hk,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,h.q.hv.2,h.so,h.q.ha,d0x0,av,h.bi,h.q.he.2,cm,h.pay.pole.1,h.q.hv.1,y,hX,hL,lmu,g0x0]
   ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.he.2,h.bi,cm,re,ut,y,rv,xmu,lmu,uv,g0x0]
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
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·linarith only[av,h.so,h.pay.pole.1,la,h.q.he.2,h.q.hc,ut,h.q.hv.2,hg,high.eq,wax1,h.q.hX,wax2,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (115) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
      ·exfalso;linarith only[d2x0,high.eq,h.q.he.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,h.q.hv.2,wax0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
         ·exfalso;linarith only[d4x0,d3x0,d5x0]
         ·linarith only[d5x0,h.so,h.q.he.2,d1x0,g0x0,d3x0,h.bi,cm,d2x0,ie,h.q.hL,h.q.hX,wax1,wax0]
        ·rcases step53 k (140) with d5x0|d5x0
         ·exfalso;linarith only[h.q.hv.1,high.eq,h.so,d5x0,g0x0,h.b0,d2x0,ie,d4x0,wax0]
         ·linarith only[high.eq,d5x0,h.q.he.2,wax0,g0x0,h.bi,d1x0,la,cm,d3x0,ut,h.q.hL,h.q.hX,wax1,d2x0]
        ·linarith only[wax0,d4x1,h.so,h.q.hv.2,h.q.hc,h.q.hv.1,high.eq,hg,h.q.he.2,ut,h.q.hL,h.q.hX,wax1,d3x0,d0x0]
        ·exfalso;linarith only[high.eq,h.so,h.q.he.2,d0x0,h.b0,d4x2,hg,h.q.hv.1,wax0]
       ·exfalso;linarith only[d0x0,h.so,high.eq,d3x2,wax0,h.b0,h.q.hv.1,hg,h.q.hv.2,h.q.he.2]
     ·exfalso;linarith only[d0x0,high.eq,d1x1,h.q.he.2,d1x3,hg,wax0]
    ·linarith only[d0x0,h.so,h.q.hi,cm,g0x0,h.bi,wax0,uv,ut,h.q.hL,h.q.hX,wax1,h.q.hv.2,ie]
   ·linarith only[high.eq,h.so,h.q.hv.2,la,h.q.hc,h.q.he.2,hg,av,h.pay.pole.1,ut,wax1,wax2,wax3,wax0]
   ·rcases step53 r (180) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (178) with d2x0|d2x0
      ·exfalso;linarith only[h.b0,h.q.hv.1,h.q.hv.2,h.q.ha,high.eq,h.so,hg,d2x0,wax0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 k (165) with d4x0|d4x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,d4x0,h.b0,d2x0,h.so,wax0]
        ·linarith only[h.q.he.2,high.eq,d4x0,h.q.hv.2,h.q.hc,h.bi,d1x0,la,hg,av,ut,h.q.hL,wax1,wax2,wax0]
       ·exfalso;linarith only[h.q.hv.2,high.eq,h.so,d3x2,h.b0,h.q.hv.1,d0x0,hg,wax0]
     ·exfalso;linarith only[d1x1,high.eq,d0x0,hg,d1x3,wax0]
    ·linarith only[h.q.he.2,h.q.hv.2,d0x0,h.q.hi,g0x0,h.bi,cm,uv,ut,h.q.hL,wax1,wax2,h.so,wax0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·exfalso;linarith only[d0x0,d2x0]
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
        ·exfalso;linarith only[hg,h.q.hv.2,d0x0,d4x0,h.q.hv.1,lm,av,d3x0,h.q.he.2]
        ·linarith only[ie,cm,d0x0,g0x0,h.bi,d4x0,high.w5,uv,d3x0,wax1,h.q.hX,wax2,h.q.he.2,wax0]
       ·linarith only[cm,h.q.hv.2,d3x0,high.eq,d1x0,g0x0,h.bi,lm,high.w2,h.q.he.2,av,wax1,h.q.hX,wax2,wax0]
     ·exfalso;linarith only[d0x0,d1x4]
    ·rcases splitGap53 h.q.hp (by decide) (84) with d1x0|d1x0
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,lm,hg,h.q.he.2,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 a (0) with d3x0|d3x0
       ·rcases step53 r (170) with d4x0|d4x0
        ·exfalso;linarith only[h.q.ha,d4x0,high.eq,d0x1,hg,d1x0]
        ·linarith only[h.q.hi,d4x0,av,d3x0,high.eq,g0x0,h.bi,cm,d1x0,h.pay.pole.1,un,wax1,h.q.hX,wax2,wax0]
       ·linarith only[d3x0,d2x0,d0x2,d1x0,high.eq,g0x0,h.bi,d0x1,cm,d0x0,ut,wax1,h.q.hX,wax2,wax0]
      ·linarith only[h.q.he.2,high.w2,d2x0,high.eq,g0x0,h.bi,h.q.hv.2,cm,uv,ut,wax1,h.q.hX,wax2,d2x1,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 b (0) with d2x0|d2x0
      ·linarith only[cm,h.q.ha,lm,g0x0,d2x0,h.q.he.2,d0x1,d1x0,av,ut,wax1,h.q.hX,wax2,high.eq,wax0]
      ·exfalso;linarith only[h.bi,d1x0,h.q.he.2,d0x1,d2x0]
     ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·exfalso;linarith only[h.q.hv.1,high.eq,lm,ie,d0x1,ay,d1x0]
     ·rcases step53 k (212) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,high.eq,d2x0,lm,g0x0,h.q.hv.2,ie,wax0]
      ·linarith only[d0x2,cm,d0x1,ie,g0x0,h.bi,high.eq,d2x0,d0x0,ut,wax1,h.q.hX,wax2,lm,wax0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·exfalso;linarith only[d0x1,ay,high.eq,h.q.hv.1,lm,ie,d1x0]
     ·rcases step53 k (212) with d2x0|d2x0
      ·exfalso;linarith only[lm,h.q.hv.2,d2x0,high.eq,g0x0,h.q.hv.1,ie,wax0]
      ·linarith only[high.eq,ie,lm,wax0,g0x0,h.bi,d0x1,d0x2,d0x0,ut,wax1,h.q.hX,wax2,d2x0,cm]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lm,h.q.hv.2,high.eq,g0x0,h.bi,h.q.he.2,cm,high.w2,uv,ut,h.q.hL,h.q.hX,y7,high.w5,wax0]
    ·linarith only[ge8,lm,ut,h.q.hv.2,g0x0,h.bi,h.q.he.2,cm,high.w2,high.w5,high.eq,h.q.hL,h.q.hX,wax1,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,h.q.hv.2,g0x1,ut,d0x0,la,h.q.he.2,h.so,h.pay.pole.1,h.q.hL,h.q.hX,y,g0x0]
   ·linarith only[h.so,la,av,g0x1,high.eq,h.q.hv.2,g0x0,h.q.he.2,h.pay.pole.1,ut,d0x1,h.q.hX,y,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[g0x1,h.q.hv.2,high.w2,lm,av,h.bi,h.q.he.2,g0x0,high.eq,d1x0,d2x0,h.q.hL,h.q.hX,y,d0x0]
     ·exfalso;linarith only[d1x0,d2x4]
    ·linarith only[d1x2,g0x1,h.q.hv.1,high.eq,h.q.he.2,h.bi,g0x0,ie,av,ut,h.q.hL,h.q.hX,y,high.w2,d0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[g0x1,g0x0,h.q.ha,lm,h.bi,h.q.he.2,d1x1,d2x0,av,ut,h.q.hL,h.q.hX,y,high.eq,d0x0]
     ·exfalso;linarith only[d1x2,h.q.hi,high.w2,h.q.he.2,d2x0,d2x1]
    ·linarith only[h.q.he.2,g0x0,high.eq,lm,d1x1,d1x2,h.bi,g0x1,d1x0,ut,h.q.hL,h.q.hX,y,ie,d0x0]
    ·linarith only[g0x1,h.q.he.2,d1x1,high.eq,d1x2,h.bi,g0x0,lm,d1x0,ut,h.q.hL,h.q.hX,y,ie,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,h.q.hv.2,d0x0,ut,high.eq,la,h.q.he.2,h.so,h.pay.pole.1,h.q.hL,h.q.hX,y,g0x0]
   ·linarith only[g0x1,la,av,h.q.hv.2,high.eq,high.w2,h.q.he.2,g0x0,h.so,ut,d0x1,d0x2,y,d0x0]
   ·linarith only[d0x0,g0x0,lm,h.q.he.2,high.eq,h.bi,high.w5,cm,high.w2,h.q.hv.2,ut,h.q.hL,h.q.hX,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,h.q.hv.2,high.w2,g0x1,lm,la,h.q.he.2,h.so,h.bi,ut,h.q.hL,h.q.hX,y,g0x0]
theorem JoinG73p256x361:Rules53 .g 256 ⟨149575262208,149575262208,-419873515520,92387985840,117548771920,-209936757760,-57187276368,0,4073727925,144985747456,0,0,-62133052084,0,5909514496,117893546,4237923718⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[z0x0,erz,ezr,h.q.hc,un,z0x1,z0x2,z0x3]
  ·linarith only[un,h.q.hc,erz,ezr,h.q.hL,h.q.hX,z0x1,z0x0]
  ·linarith only[un,h.q.hc,erz,ezr,h.q.hL,h.q.hX,z0x1,z0x0]
  ·linarith only[un,h.q.hc,erz,ezr,h.q.hL,h.q.hX,z0x1,z0x0]
  ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,uk,h.q.hL,h.q.hX,z0x1,uv,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hi,d0x0,h.q.he.2,h.q.hK,h.so,h.q.hc,h.b0,h.q.hv.2,uv,h.q.hL,h.q.hX,z0x1,hg]
   ·linarith only[z0x0,d0x0,h.q.he.2,h.so,h.q.hc,h.b0,h.q.hv.2,av,un,h.q.hL,h.q.hX,z0x1,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,d0x0,uv,h.q.hL,h.q.hX,z0x1,hg]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.2,h.q.hc,h.b0,av,d0x0,un,h.q.hL,d1x0,z0x1,hg]
    ·linarith only[av,z0x0,cm,h.q.he.2,d0x0,h.b0,h.so,h.q.hv.2,un,h.q.hL,h.q.hX,z0x1,d1x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[h.so,ie,h.q.he.2,her,gr,h.b0,cm,h.q.hi,uv,d0x1,h.q.hX,z0x2,z0x0]
   ·linarith only[hw,ie,h.q.he.2,her,gr,cm,h.q.hi,uv,h.q.hL,h.q.hX,z0x2,d0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,cm,uv,h.q.hi,h.q.hL,h.q.hX,z0x2,z0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,uv,cm,h.q.hi,h.q.hL,h.q.hX,z0x1,z0x0]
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
    ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,un,wax0,hX,wax1,lmu,hg]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,uv,wax0,hX,wax1,lmu,hg]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,un,wax3,wax0,hg,xmu,wax1]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,uv,wax3,wax0,hg,xmu,wax1]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,wax0,h.q.hc,h.b0,h.q.he.2,av,un,hg,d0x0,xmu,lmu,wax3]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax0,h.q.hc,h.b0,h.q.he.2,uv,hg,d0x0,xmu,lmu,wax3]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,rv,d0x0,g0x0,h.b0,h.q.he.2,av,un,cm,xmu,lmu,wax2]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[d1x0,hk,h.so,ue,g0x0,h.b0,uk,ie,wax1,cm,wax0,re,wax2]
     ·have vr:=hv d1x0
      rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[h.so,hk,h.q.hv.2,d0x0,g0x0,h.b0,h.q.hi,h.q.he.2,uv,wax1,cm,wax0,d2x0,wax2]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·exfalso;linarith only[vr,h.q.he.2,d3x0]
       ·linarith only[d3x0,ie,h.q.hi,h.q.he.2,g0x0,h.b0,h.so,uv,wax1,cm,wax0,hk,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,h.q.hv.2,h.so,d0x0,av,h.b0,h.q.he.2,cm,un,y,hX,hL,lmu,g0x0]
   ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.he.2,h.b0,cm,uv,y,rv,xmu,lmu,re,g0x0]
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
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·linarith only[av,h.so,la,h.q.he.2,h.q.hc,h.b0,h.q.hv.2,hg,high.eq,wax1,h.q.hX,wax2,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (115) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
      ·exfalso;linarith only[d2x0,high.eq,h.q.he.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,h.q.hv.2,wax0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 k (140) with d4x0|d4x0
        ·linarith only[h.q.he.2,h.so,d4x0,g0x0,h.b0,d2x0,cm,ie,d3x0,h.q.hL,h.q.hX,wax1,wax0]
        ·linarith only[high.eq,d4x0,d3x0,wax0,h.q.hc,h.b0,d1x0,la,h.q.hi,h.q.he.2,h.q.hL,h.q.hX,wax1,d2x0]
       ·exfalso;linarith only[d0x0,h.so,high.eq,d3x2,wax0,h.b0,h.q.hv.1,hg,h.q.hv.2,h.q.he.2]
     ·exfalso;linarith only[d0x0,high.eq,d1x1,h.q.he.2,d1x3,hg,wax0]
    ·linarith only[d0x0,h.so,h.q.hi,cm,g0x0,h.b0,wax0,uv,h.q.hL,h.q.hX,wax1,h.q.hv.2,ie]
   ·linarith only[h.b0,high.eq,h.so,h.q.hv.2,h.q.hc,h.q.he.2,hg,av,un,wax1,wax2,wax3,wax0]
   ·rcases step53 r (180) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (178) with d2x0|d2x0
      ·exfalso;linarith only[h.b0,h.q.hv.1,h.q.hv.2,h.q.ha,high.eq,h.so,hg,d2x0,wax0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 k (165) with d4x0|d4x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,d4x0,h.b0,d2x0,h.so,wax0]
        ·rcases step53 i (0) with d5x0|d5x0
         ·rcases splitGap53 h.q.hp (by decide) (89) with d6x0|d6x0
          ·exfalso;linarith only[h.q.he.2,high.eq,d6x0,la,h.q.ha,d5x0,h.b0,h.q.hv.1,hg,wax0]
          ·linarith only[cm,d3x0,d6x0,g0x0,h.b0,d1x0,h.q.he.1,h.q.hL,wax1,wax2,h.so,wax0]
         ·linarith only[cm,high.eq,d5x0,d4x0,h.q.he.2,g0x0,d2x0,d1x0,av,h.q.hL,wax1,wax2,wax0]
       ·exfalso;linarith only[h.q.hv.2,high.eq,h.so,d3x2,h.b0,h.q.hv.1,d0x0,hg,wax0]
     ·exfalso;linarith only[d1x1,high.eq,d0x0,hg,d1x3,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.he.2,um,d0x0,g0x0,h.b0,d1x0,cm,h.q.hL,wax1,wax2,h.so,wax0]
     ·linarith only[h.q.he.2,high.eq,h.q.hi,d0x0,g0x0,d1x0,cm,uv,h.q.hL,wax1,wax2,d1x1,wax0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
        ·exfalso;linarith only[hg,h.q.hv.2,d0x0,d4x0,h.q.hv.1,lm,av,d3x0,h.q.he.2]
        ·rcases step53 k (213) with d5x0|d5x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
          ·exfalso;linarith only[h.q.hv.1,d4x0,ay,high.eq,g0x0,ie,d6x0,d5x0,lm,wax0]
          ·rcases step53 r (172) with d7x0|d7x0
           ·exfalso;linarith only[h.q.hv.1,hg,d4x0,d7x0,lm,ie,d6x0,ya]
           ·linarith only[uv,cm,high.w5,d7x0,g0x0,h.q.he.2,d0x0,d3x0,wax1,h.q.hX,wax2,wax0]
         ·linarith only[d0x0,d4x0,g0x0,uv,h.q.hi,h.q.he.2,d5x0,d3x0,wax1,h.q.hX,wax2,wax0,cm]
       ·rcases splitGap53 h.q.hp (by decide) (84) with d4x0|d4x0
        ·exfalso;linarith only[hg,h.q.ha,h.q.hv.2,h.q.hv.1,lm,h.q.he.2,d4x0]
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 r (170) with d6x0|d6x0
          ·exfalso;linarith only[ie,lm,hg,h.q.hv.1,h.q.ha,d6x0,d4x0]
          ·rcases step53 k (212) with d7x0|d7x0
           ·exfalso;linarith only[high.eq,lm,ie,g0x0,d7x0,h.q.hv.2,h.q.hv.1,wax0]
           ·rcases step53 i (0) with d8x0|d8x0
            ·rcases step53 k (213) with d9x0|d9x0
             ·exfalso;linarith only[lm,ie,d9x0,d8x0,high.eq,g0x0,h.q.hv.1,wax0]
             ·linarith only[h.q.he.2,h.q.hi,wax0,h.q.ha,high.eq,h.q.hc,d2x0,d9x0,d5x0,wax1,h.q.hX,wax2,cm]
            ·linarith only[d8x0,cm,d2x0,h.q.he.2,d4x0,g0x0,wax0,d7x0,d5x0,wax1,h.q.hX,wax2]
         ·rcases splitGap53 h.q.hp (by decide) (85) with d6x0|d6x0
          ·exfalso;linarith only[hg,d5x2,d6x0,h.q.hv.2,lm,h.q.he.2,h.q.hv.1]
          ·rcases step53 k (213) with d7x0|d7x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
            ·exfalso;linarith only[ie,high.eq,d6x0,ay,lm,g0x0,d8x0,d7x0,h.q.hv.1,wax0]
            ·rcases step53 r (172) with d9x0|d9x0
             ·exfalso;linarith only[ie,lm,hg,d9x0,d8x0,d6x0,h.q.hv.1,ya]
             ·linarith only[h.q.he.2,cm,high.w5,g0x0,d9x0,d2x0,um,wax1,h.q.hX,wax2,wax0]
           ·linarith only[cm,h.q.hi,wax0,g0x0,uv,d7x0,h.q.he.2,d5x0,wax1,h.q.hX,wax2,d6x0]
      ·exfalso;linarith only[d2x4,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,lm,hg,h.q.he.2,d2x0]
      ·rcases step53 r (170) with d3x0|d3x0
       ·exfalso;linarith only[h.q.ha,d3x0,high.eq,d0x1,hg,d2x0]
       ·rcases step53 e (0) with d4x0|d4x0
        ·rcases splitGap53 h.q.hp (by decide) (85) with d5x0|d5x0
         ·exfalso;linarith only[d4x0,d3x0,d5x0]
         ·linarith only[d4x0,h.q.hi,high.eq,g0x0,d0x1,cm,ie,d0x0,ut,wax1,h.q.hX,wax2,d5x0,wax0]
        ·linarith only[d4x0,d1x0,d0x2,d2x0,high.eq,g0x0,cm,d0x0,ut,wax1,h.q.hX,wax2,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
      ·exfalso;linarith only[d1x0,h.q.hv.2,d1x1,high.eq,hg,high.w2,d2x0,h.q.he.2]
      ·linarith only[ie,h.q.he.2,high.eq,g0x0,h.q.hi,cm,d2x0,uv,wax1,h.q.hX,wax2,d1x1,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 i (0) with d2x0|d2x0
      ·rcases step53 k (213) with d3x0|d3x0
       ·exfalso;linarith only[d1x0,lm,g0x0,d2x0,d0x1,d3x0,high.eq,wax0]
       ·linarith only[h.q.hi,high.eq,h.q.ha,d3x0,h.q.hc,d1x0,h.q.he.2,d0x0,ut,wax1,h.q.hX,wax2,cm,wax0]
      ·exfalso;linarith only[d2x0,h.q.he.2,d0x1,d1x0]
     ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,high.eq,lm,ie,d0x1,ay,d2x0]
      ·rcases step53 k (212) with d3x0|d3x0
       ·exfalso;linarith only[h.q.hv.1,high.eq,d3x0,lm,g0x0,h.q.hv.2,ie,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
        ·exfalso;linarith only[hg,high.eq,d0x1,d4x0,d3x0,wax0]
        ·linarith only[d1x0,h.q.he.1,wax0,g0x0,high.eq,lm,d0x0,ut,wax1,h.q.hX,wax2,d4x0,cm]
     ·exfalso;linarith only[d1x0,d0x1,high.w2,ie,d1x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exfalso;linarith only[d0x1,ay,high.eq,h.q.hv.1,lm,ie,d2x0]
      ·rcases step53 k (212) with d3x0|d3x0
       ·exfalso;linarith only[lm,h.q.hv.2,d3x0,high.eq,g0x0,h.q.hv.1,ie,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
        ·exfalso;linarith only[wax0,d3x0,d4x0,high.eq,hg,d0x1]
        ·linarith only[high.eq,d1x0,ie,d4x0,h.q.hi,g0x0,lm,d0x0,ut,wax1,h.q.hX,wax2,cm,wax0]
     ·exfalso;linarith only[d0x1,d1x0,high.w2,ie,d1x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
        ·linarith only[h.q.hv.2,cm,d0x0,high.eq,g0x0,h.q.he.2,av,uv,d3x0,h.q.hL,h.q.hX,y7,lm,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (84) with d4x0|d4x0
         ·exfalso;linarith only[hg,h.q.ha,h.q.hv.2,h.q.hv.1,d4x0,lm,h.q.he.2]
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·rcases step53 r (170) with d6x0|d6x0
           ·exfalso;linarith only[ie,lm,d4x0,hg,h.q.hv.1,d6x0,h.q.ha]
           ·linarith only[d6x0,cm,d2x0,high.eq,g0x0,lm,d5x0,h.q.hL,h.q.hX,y7,h.q.he.2,wax0]
          ·linarith only[ie,cm,d2x0,high.eq,g0x0,h.q.he.2,lm,d5x2,um,h.q.hL,h.q.hX,y7,wax0]
       ·exfalso;linarith only[d0x0,d2x4]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
       ·exfalso;linarith only[lm,h.q.hv.2,h.q.ha,h.q.hv.1,hg,h.q.he.2,d2x0]
       ·rcases step53 r (170) with d3x0|d3x0
        ·exfalso;linarith only[d0x1,h.q.ha,hg,d3x0,high.eq,d2x0]
        ·linarith only[d1x0,cm,lm,d0x2,g0x0,d3x0,high.eq,d0x0,ut,h.q.hL,h.q.hX,y7,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
       ·exfalso;linarith only[high.eq,h.q.hv.2,d1x1,d1x0,hg,high.w2,d2x0,h.q.he.2]
       ·linarith only[h.q.hi,cm,h.q.he.2,g0x0,ie,high.eq,d2x0,uv,h.q.hL,h.q.hX,y7,d1x1,wax0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 i (0) with d2x0|d2x0
       ·linarith only[d2x0,cm,h.q.ha,lm,g0x0,d1x0,h.q.he.2,d0x0,ut,h.q.hL,h.q.hX,y7,high.eq,wax0]
       ·exfalso;linarith only[d2x0,h.q.he.2,d0x1,d1x0]
      ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[h.q.he.2,d1x0,high.eq,lm,g0x0,d0x1,cm,d0x0,ut,h.q.hL,h.q.hX,y7,ie,wax0]
      ·exfalso;linarith only[d1x0,d0x1,high.w2,ie,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[h.q.he.2,cm,d0x1,d1x0,g0x0,high.eq,lm,d0x0,ut,h.q.hL,h.q.hX,y7,ie,wax0]
      ·exfalso;linarith only[d1x0,d0x1,high.w2,ie,d1x1]
    ·linarith only[ge8,h.q.hv.2,h.q.hi,g0x0,h.q.he.2,cm,high.w2,high.w5,h.q.hL,h.q.hX,wax1,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,h.q.hv.2,g0x1,d0x0,h.b0,h.q.he.2,h.so,un,h.q.hL,h.q.hX,y,g0x0]
   ·linarith only[h.so,av,g0x1,high.eq,h.q.hv.2,h.b0,g0x0,h.q.he.2,un,d0x1,h.q.hX,y,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hv.2,g0x1,high.eq,d3x0,g0x0,lm,h.q.he.2,un,av,h.q.hL,h.q.hX,y,d0x0]
      ·exfalso;linarith only[d3x4,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hv.2,d2x0,g0x1,lm,high.eq,h.q.he.2,g0x0,h.q.ha,d1x0,ut,h.q.hL,h.q.hX,y,d0x0]
     ·linarith only[d2x0,high.w2,g0x1,high.eq,h.q.hi,g0x0,h.q.he.2,uv,h.q.hL,h.q.hX,y,d2x1,d0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[g0x1,g0x0,h.q.ha,lm,h.q.he.2,d1x1,d2x0,d1x0,ut,h.q.hL,h.q.hX,y,high.eq,d0x0]
     ·exfalso;linarith only[d1x2,h.q.hi,high.w2,h.q.he.2,d2x0,d2x1]
    ·linarith only[h.q.hi,g0x0,high.eq,lm,d1x1,d1x2,g0x1,d1x0,ut,h.q.hL,h.q.hX,y,ie,d0x0]
    ·linarith only[g0x1,h.q.hi,d1x1,high.eq,d1x2,g0x0,lm,d1x0,ut,h.q.hL,h.q.hX,y,ie,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,h.q.hv.2,d0x0,high.eq,h.b0,h.q.he.2,h.so,un,h.q.hL,h.q.hX,y,g0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (255) with d2x0|d2x0
     ·exfalso;linarith only[h.q.he.2,h.q.hv.2,d2x0,h.q.ha,lm,g0x0,h.q.hv.1]
     ·linarith only[g0x0,h.so,d1x0,ie,high.eq,d2x0,h.b0,cm,av,d0x1,d0x2,y,h.q.he.2,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (256) with d2x0|d2x0
     ·exfalso;linarith only[d2x0,h.q.hv.2,d1x1,high.eq,d1x0,h.q.he.2,g0x0,high.w2]
     ·linarith only[d2x0,g0x1,h.q.hv.2,high.eq,g0x0,ie,h.q.hi,uv,d0x1,d0x2,y,d1x1,d0x0]
   ·linarith only[d0x0,g0x0,h.q.hi,h.q.hv.2,h.q.he.2,high.w5,cm,high.w2,h.q.hL,h.q.hX,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,h.q.hv.2,high.w2,g0x1,h.b0,h.q.he.2,h.so,un,h.q.hL,h.q.hX,y,g0x0]
theorem JoinG73p512x321:Rules53 .g 512 ⟨1042786304,1042786304,-2930854912,645485036,819942420,-1465427456,-397301268,0,28936558,1872544768,0,0,-436678088,0,42053003,0,29829564⟩:=by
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
   ·linarith only[h.q.hK,d0x0,ie,h.so,h.q.hi,h.q.hc,h.b0,h.q.hv.2,av,un,h.q.hL,z0x1,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,d0x0,uv,h.q.hL,z0x1,hg]
   ·rcases step53 r (564) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (562) with d3x0|d3x0
      ·exfalso;linarith only[h.so,z0x0,h.q.ha,h.q.hv.2,h.b0,d3x0,d0x0,h.q.hv.1,hg]
      ·rcases splitGap53 h.q.hp (by decide) (281) with d4x0|d4x0
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
         ·rcases step53 i (0) with d7x0|d7x0
          ·exfalso;linarith only[hg,z0x0,h.q.he.2,d7x0,h.q.ha,h.so,h.b0,h.q.hv.1,d0x0,d4x0]
          ·rcases step53 k (229) with d8x0|d8x0
           ·exfalso;linarith only[h.q.hv.2,z0x0,d8x0,h.so,h.b0,h.q.hv.1,d3x0]
           ·linarith only[cm,z0x0,ie,d7x0,d8x0,d5x0,h.q.hv.2,d0x0,av,h.q.hL,z0x1,d3x0]
         ·exfalso;linarith only[hg,z0x0,d6x2,h.q.hv.1,h.b0,h.q.he.2,d0x0,h.so,h.q.hv.2,d4x0]
        ·exfalso;linarith only[gr,d1x0,d5x0]
        ·exfalso;linarith only[gr,d1x0,d5x0]
        ·exfalso;linarith only[d1x0,gr,d5x0]
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
         ·rcases step53 k (230) with d7x0|d7x0
          ·exfalso;linarith only[ie,z0x0,d7x0,h.q.hv.1,h.so,h.b0,d1x0,d4x0]
          ·linarith only[cm,z0x0,h.q.hi,h.q.he.1,d5x0,d6x0,d2x0,h.q.hL,z0x1,d7x0,d4x0]
         ·exfalso;linarith only[hg,z0x0,d6x2,h.so,h.b0,d0x0,h.q.hv.1,ie,d1x0,d4x0]
        ·exfalso;linarith only[gr,d1x0,d5x0]
        ·exfalso;linarith only[gr,d1x0,d5x0]
        ·exfalso;linarith only[gr,d1x0,d5x0]
     ·exfalso;linarith only[z0x0,d1x0,d2x1,d0x0,d2x3,hg]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[cm,um,d3x0,d2x0,h.b0,z0x0,h.q.he.1,h.q.hL,z0x1,h.so,d1x0]
      ·rcases step53 k (232) with d4x0|d4x0
       ·exfalso;linarith only[z0x0,d4x0,d3x3,d1x0]
       ·linarith only[cm,z0x0,h.q.hi,h.q.he.2,ie,d1x0,d2x0,d4x0,uv,h.q.hL,z0x1]
     ·linarith only[av,z0x0,d2x1,d0x0,ie,h.b0,h.so,h.q.hv.2,un,h.q.hL,z0x1,d2x0]
     ·linarith only[d2x1,h.q.hv.2,h.so,d0x0,z0x0,h.b0,ie,av,un,h.q.hL,z0x1,d2x0]
     ·linarith only[z0x0,h.q.hv.2,h.so,d2x1,d0x0,h.b0,ie,av,un,h.q.hL,z0x1,d2x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,z0x0]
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
    ·linarith only[hk,h.q.he.1,h.so,rv,d0x0,g0x0,h.b0,ie,av,un,cm,lmu,wax2]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[ie,h.q.hs,h.q.he.1,d1x0,g0x0,hk,ur,cm,wax0,h.q.hr,wax2]
     ·have vr:=hv d1x0
      linarith only[h.so,hk,uv,g0x0,h.b0,h.q.hi,ie,d1x0,cm,wax0,rv,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,h.q.hv.2,h.so,d0x0,av,h.b0,ie,cm,un,y,hL,lmu,g0x0]
   ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.b0,cm,uv,y,rv,lmu,ur,g0x0]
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
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·linarith only[av,un,ie,h.so,h.q.hc,h.b0,h.q.hv.2,hg,high.eq,wax1,wax2,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (230) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (229) with d2x0|d2x0
      ·exfalso;linarith only[d2x0,high.eq,h.q.he.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,h.q.hv.2,wax0]
      ·rcases step53 r (460) with d3x0|d3x0
       ·exfalso;linarith only[hg,h.q.hv.1,high.eq,h.q.ha,wax0,h.so,d2x0,d3x0,h.b0,ie]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases step53 k (281) with d5x0|d5x0
         ·rcases step53 i (0) with d6x0|d6x0
          ·exfalso;linarith only[d6x0,h.q.hv.1,h.so,d5x0,d3x0,h.b0,wax0]
          ·rcases h.highCash64 high with ⟨d7x0,d7x1⟩|d7x0|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩
           ·rcases splitGap53 h.modT (by decide) (0) with d8x0|d8x0
            ·exfalso;linarith only[d8x0,d7x0,d4x0]
            ·rcases step53 k (280) with d9x0|d9x0
             ·exfalso;linarith only[d9x0,d3x0,h.so,h.q.hv.1,h.b0,h.q.hv.2,wax0]
             ·linarith only[d4x0,d6x0,cm,ie,g0x0,d3x0,h.q.hv.2,h.q.hL,wax1,d9x0,wax0]
           ·linarith only[h.q.hv.2,d6x0,d4x0,cm,d3x0,g0x0,ie,high.eq,h.q.hL,wax1,d7x0,wax0]
           ·exfalso;linarith only[h.q.hv.1,h.q.he.2,h.so,d7x1,h.q.hv.2,h.b0,high.eq,hg,d0x0,wax0]
           ·exfalso;linarith only[h.q.he.2,high.eq,h.so,h.q.hv.1,h.b0,d7x2,hg,d0x0,wax0]
         ·linarith only[d0x0,av,la,wax0,h.q.hc,h.b0,d1x0,d5x0,h.q.hi,high.eq,h.q.hL,wax1,d3x0]
        ·exfalso;linarith only[h.q.hv.2,h.so,d0x0,h.q.hv.1,wax0,h.b0,d4x2,hg,high.eq,h.q.he.2]
     ·exfalso;linarith only[high.eq,d0x0,d1x1,d1x3,h.q.he.2,hg,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.he.1,d0x0,d2x0,wax0,g0x0,h.b0,d1x0,h.q.hL,wax1,h.so,cm]
      ·linarith only[d0x0,h.so,high.eq,d2x2,wax0,h.q.hc,h.b0,d1x0,hg,um,h.q.hL,wax1,ie]
     ·linarith only[av,d0x0,high.eq,h.q.hi,wax0,g0x0,ie,d1x0,h.q.hL,wax1,d1x1,cm]
   ·linarith only[h.b0,high.eq,h.so,h.q.hv.2,h.q.hc,ie,hg,av,un,wax1,wax3,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (179) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (178) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,h.q.he.2,h.q.ha,high.eq,h.b0,hg,d2x0,wax0]
      ·rcases step53 k (332) with d3x0|d3x0
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·linarith only[h.q.hv.1,h.so,ie,g0x0,h.b0,d3x0,cm,d2x0,d4x0,h.q.hL,wax2,wax0]
        ·exfalso;linarith only[high.eq,d0x0,h.q.hv.1,d4x2,hg,h.so,h.b0,h.q.he.2,h.q.hv.2,wax0]
       ·rcases step53 r (358) with d4x0|d4x0
        ·exfalso;linarith only[hg,high.eq,d4x0,h.q.ha,d3x0,wax0]
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·linarith only[h.so,d4x0,g0x0,h.b0,d1x0,cm,d0x0,d5x0,h.q.hL,wax2,wax0]
         ·exfalso;linarith only[high.eq,h.q.he.2,d5x2,d0x0,hg,d3x0,wax0]
     ·exfalso;linarith only[d1x1,high.eq,d1x3,h.q.he.2,hg,d0x0,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[d0x0,d1x0,d2x0,g0x0,h.q.he.1,h.b0,cm,h.q.hL,wax2,h.so,wax0]
      ·linarith only[high.eq,h.so,d2x2,h.b0,h.q.hc,d0x0,um,ie,d1x0,h.q.hL,wax2,hg,wax0]
     ·linarith only[ie,cm,g0x0,d0x0,h.q.hi,d1x0,av,high.eq,h.q.hL,wax2,d1x1,wax0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·rcases splitGap53 h.q.hp (by decide) (171) with d4x0|d4x0
        ·rcases step53 r (342) with d5x0|d5x0
         ·exfalso;linarith only[hg,h.q.hv.2,ie,d0x0,av,d5x0,lm,h.q.hv.1,d3x0]
         ·linarith only[cm,d4x0,high.w5,d5x0,g0x0,um,wax1,wax2,d2x0,wax0]
        ·linarith only[cm,uv,high.w5,g0x0,h.q.he.1,d4x0,d0x0,d3x0,wax1,wax2,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (170) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.q.hv.1,high.w2,d4x0,lm,h.q.he.2,av,wax1,wax2,wax0]
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 k (426) with d6x0|d6x0
          ·linarith only[d6x0,cm,ie,high.eq,g0x0,d4x0,h.q.he.2,lm,d5x0,wax1,wax2,wax0]
          ·linarith only[d6x0,h.q.he.1,wax0,cm,g0x0,d2x0,d4x0,d5x0,wax1,wax2,h.q.hi]
         ·rcases splitGap53 h.q.hp (by decide) (171) with d6x0|d6x0
          ·rcases step53 r (342) with d7x0|d7x0
           ·exfalso;linarith only[hg,d5x2,d4x0,h.q.hv.1,ie,lm,d7x0]
           ·linarith only[d2x0,cm,d7x0,d6x0,g0x0,high.eq,lm,um,wax1,wax2,wax0]
          ·linarith only[d6x0,cm,d2x0,high.w5,g0x0,h.q.hi,ie,um,wax1,wax2,wax0]
      ·exfalso;linarith only[d0x0,d2x4]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
      ·linarith only[av,h.q.hv.2,d0x1,lm,h.q.hc,hg,h.q.he.2,un,wax1,wax2,d2x0,wax0]
      ·linarith only[h.q.hi,d1x0,h.q.he.1,high.eq,g0x0,d0x1,cm,d0x0,ut,wax1,wax2,d2x0,wax0]
     ·linarith only[d1x0,high.w2,h.q.hi,high.eq,g0x0,cm,ie,uv,wax1,wax2,d1x1,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
      ·exfalso;linarith only[hg,lm,d1x0,h.q.he.2,d0x1,h.q.ha,d2x0]
      ·linarith only[high.eq,d2x0,cm,g0x0,h.q.hi,d0x1,d1x0,d0x0,ut,wax1,wax2,lm,wax0]
     ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,high.eq,lm,ie,d0x1,ay,d2x0]
      ·rcases step53 k (426) with d3x0|d3x0
       ·linarith only[h.q.he.2,ya,high.eq,lm,g0x0,d3x0,cm,d2x0,d0x0,ut,wax1,wax2,ie,wax0]
       ·linarith only[h.q.he.1,hg,d0x1,h.q.hi,h.q.hc,high.eq,d3x0,d0x0,ut,wax1,wax2,d1x0,wax0]
     ·exfalso;linarith only[d1x0,d0x1,high.w2,ie,d1x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exfalso;linarith only[d0x1,ay,high.eq,h.q.hv.1,lm,ie,d2x0]
      ·rcases step53 k (426) with d3x0|d3x0
       ·linarith only[cm,d3x0,lm,high.eq,g0x0,h.q.he.2,ya,d2x0,d0x0,ut,wax1,wax2,ie,wax0]
       ·linarith only[d3x0,high.eq,ie,d0x1,wax0,h.q.hc,d1x0,d0x0,ut,wax1,wax2,h.q.hi,hg]
     ·exfalso;linarith only[d0x1,d1x0,high.w2,ie,d1x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
        ·rcases splitGap53 h.q.hp (by decide) (171) with d4x0|d4x0
         ·rcases step53 r (342) with d5x0|d5x0
          ·exfalso;linarith only[hg,h.q.hv.2,ie,d0x0,av,d5x0,lm,h.q.hv.1,d3x0]
          ·linarith only[cm,d4x0,high.w5,d5x0,g0x0,um,h.q.hL,y7,d2x0,wax0]
         ·linarith only[cm,uv,high.w5,g0x0,h.q.he.1,d4x0,d0x0,d3x0,h.q.hL,y7,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (170) with d4x0|d4x0
         ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.q.hv.1,high.w2,d4x0,lm,av,h.q.he.2,h.q.hL,y7,wax0]
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·rcases step53 k (554) with d6x0|d6x0
           ·linarith only[d6x0,cm,ie,high.eq,g0x0,d4x0,h.q.he.2,d5x0,lm,h.q.hL,y7,wax0]
           ·linarith only[d6x0,h.q.he.1,eq7,cm,g0x0,d2x0,d4x0,d5x0,h.q.hL,y7,h.q.hi]
          ·rcases splitGap53 h.q.hp (by decide) (171) with d6x0|d6x0
           ·rcases step53 r (342) with d7x0|d7x0
            ·exfalso;linarith only[hg,d5x2,d4x0,h.q.hv.1,ie,lm,d7x0]
            ·linarith only[d2x0,cm,d7x0,d6x0,g0x0,high.eq,lm,um,h.q.hL,y7,wax0]
           ·linarith only[d6x0,cm,d2x0,high.w5,g0x0,h.q.hi,um,ie,h.q.hL,y7,wax0]
       ·exfalso;linarith only[d0x0,d2x4]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
       ·linarith only[lm,h.q.hv.2,d0x1,av,h.q.hc,hg,h.q.he.2,un,h.q.hL,y7,d2x0,wax0]
       ·linarith only[d0x1,d1x0,cm,h.q.he.1,g0x0,h.q.hi,high.eq,d0x0,ut,h.q.hL,y7,d2x0,wax0]
      ·linarith only[high.eq,high.w2,h.q.hi,d1x0,g0x0,cm,ie,uv,h.q.hL,y7,d1x1,wax0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
       ·exfalso;linarith only[hg,lm,d1x0,h.q.he.2,d0x1,h.q.ha,d2x0]
       ·linarith only[high.eq,d2x0,cm,g0x0,h.q.hi,d0x1,d1x0,d0x0,ut,h.q.hL,y7,lm,wax0]
      ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exfalso;linarith only[h.q.hv.1,high.eq,lm,ie,d0x1,ay,d2x0]
       ·rcases step53 k (554) with d3x0|d3x0
        ·linarith only[h.q.he.2,ya,high.eq,lm,g0x0,d3x0,cm,d2x0,d0x0,ut,h.q.hL,y7,ie,wax0]
        ·linarith only[h.q.he.1,hg,d0x1,h.q.hi,h.q.hc,high.eq,d3x0,d0x0,ut,h.q.hL,y7,d1x0,eq7]
      ·exfalso;linarith only[d1x0,d0x1,high.w2,ie,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exfalso;linarith only[h.q.hv.1,d0x1,ay,high.eq,lm,ie,d2x0]
       ·rcases step53 k (554) with d3x0|d3x0
        ·linarith only[h.q.he.2,cm,d3x0,lm,g0x0,high.eq,ya,d2x0,d0x0,ut,h.q.hL,y7,ie,wax0]
        ·linarith only[high.eq,ie,d0x1,d3x0,h.q.hc,eq7,d1x0,d0x0,ut,h.q.hL,y7,h.q.hi,hg]
      ·exfalso;linarith only[d1x0,d0x1,high.w2,ie,d1x1]
    ·linarith only[ge8,lm,h.q.hi,high.w5,g0x0,high.eq,cm,high.w2,ie,h.q.hL,wax1,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,h.q.hv.2,g0x1,d0x0,h.b0,ie,h.so,un,h.q.hL,y,g0x0]
   ·linarith only[h.so,av,g0x1,high.eq,h.q.hv.2,h.b0,g0x0,ie,un,d0x1,y,d0x0]
   ·linarith only[d0x0,h.q.hi,lm,g0x1,ie,high.eq,g0x0,high.w2,high.w5,h.q.hL,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,h.q.hv.2,d0x0,high.eq,h.b0,ie,h.so,un,h.q.hL,y,g0x0]
   ·linarith only[g0x0,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,ie,cm,h.so,d0x1,y,h.q.ha]
   ·linarith only[d0x0,g0x0,h.q.hi,lm,high.eq,ie,cm,high.w2,high.w5,h.q.hL,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,h.q.he.1,high.w2,g0x1,h.b0,ie,h.so,un,h.q.hL,y,g0x0]
theorem JoinG73p512x338:Rules53 .g 512 ⟨107527772848230400,0,-301280646565324800,66558962283745800,84081360998916600,-150640323282662400,-40968810564484600,0,2699205161424491,74777351141520384,0,21556275217216000,-44477084255235782,0,4328095883456650,0,3025407376533900⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[h.so,h.q.hc,h.bi,h.q.hv.1,ezr,d1x0,z0x0,z0x1,z0x3,ez,d0x0]
    ·linarith only[z0x0,ez,re,ezr,h.q.hc,h.bi,h.so,un,z0x1,z0x3,d1x0]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hv.2,re,h.q.hc,h.so,h.q.hv.1,z0x0,ut,z0x1,z0x3,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·linarith only[z0x0,d2x0,ezr,h.q.hc,h.bi,d3x0,d1x0,h.pay.pole.1,re,z0x1,z0x3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·linarith only[d0x1,z0x0,d4x0,d2x0,h.q.hc,h.bi,ay,ez,ut,z0x1,z0x3,erz,d3x0]
       ·rcases step53 e (0) with d5x0|d5x0
        ·linarith only[d1x0,d5x0,z0x0,h.q.hc,h.bi,d2x0,d3x0,ut,z0x1,z0x3]
        ·linarith only[z0x0,erz,d5x0,h.q.hc,h.bi,ez,h.q.hv.1,ut,z0x1,z0x3,h.oddLimit,d4x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[z0x0,d0x1,ez,vr,h.q.hv.2,h.q.hc,h.bi,h.q.hi,ut,z0x1,z0x3,d2x1]
   ·linarith only[h.so,d0x1,ez,z0x0,h.q.hc,h.bi,h.q.hi,d0x2,h.pay.pole.1,ut,z0x1,z0x3,ezr]
   ·linarith only[d0x2,ez,z0x0,ut,h.q.hc,h.bi,h.q.hi,h.q.he.1,h.so,z0x1,z0x3,d0x1]
   ·linarith only[d0x2,ez,z0x0,ut,h.q.hc,h.bi,h.q.hi,h.q.he.1,h.so,z0x1,z0x3,d0x1]
   ·linarith only[d0x2,ez,z0x0,h.q.hc,h.bi,erz,h.q.he.1,ut,z0x1,z0x3,h.so,d0x1]
   ·linarith only[d0x2,ez,z0x0,h.q.hc,h.bi,h.so,h.q.he.1,erz,ut,z0x1,z0x3,d0x1]
  ·linarith only[ez,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,ut,h.q.hL,z0x1,h.q.hv.1,z0x0]
  ·linarith only[ez,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,ut,h.q.hL,z0x1,h.q.hv.1,z0x0]
  ·linarith only[ez,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,ut,h.q.hL,z0x1,h.q.hv.1,z0x0]
  ·linarith only[h.q.hv.1,ez,kwz,h.q.hc,h.bi,kz,ut,h.q.hL,z0x1,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hi,d0x0,h.q.he.2,h.q.hK,h.so,h.q.hc,h.bi,h.q.hv.2,ut,h.q.hL,z0x1,hg]
   ·linarith only[z0x0,d0x0,h.q.he.2,h.so,h.q.ha,h.q.hc,h.bi,h.q.hv.2,h.q.hv.1,ut,h.q.hL,z0x1,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.bi,h.q.he.2,d0x0,ut,h.q.hL,z0x1,hg]
   ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.2,h.q.hv.1,h.q.hc,h.bi,av,d0x0,h.pay.pole.1,un,h.q.hL,z0x1,hg]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[h.so,ie,h.q.he.2,her,gr,h.bi,cm,h.q.hi,ut,d0x1,z0x2,z0x0]
   ·linarith only[hw,ie,h.q.he.2,her,gr,h.bi,cm,h.q.hi,ut,h.q.hL,z0x2,d0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,h.bi,ut,cm,h.q.hi,h.q.hL,z0x2,z0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,h.bi,cm,h.q.hi,ut,h.q.hL,z0x1,z0x0]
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
    ·linarith only[hk,h.q.hv.2,h.so,h.q.ha,d0x0,h.q.hc,h.bi,h.q.he.2,h.q.hv.1,ut,wax0,wax1,lmu,hg]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.bi,h.q.he.2,ut,wax0,wax1,lmu,hg]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,h.q.ha,d0x0,h.q.hc,h.bi,h.q.he.2,h.q.hv.1,ut,wax3,wax0,hg,wax1]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.bi,h.q.he.2,ut,wax3,wax0,hg,wax1]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,h.q.ha,wax0,h.q.hc,h.bi,h.q.he.2,h.q.hv.1,ut,hg,d0x0,lmu,wax3]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax0,h.q.hc,h.bi,h.q.he.2,ut,hg,d0x0,lmu,wax3]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,rv,d0x0,g0x0,h.bi,h.q.he.2,av,h.pay.pole.1,un,re,cm,lmu,wax2]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
       ·linarith only[h.so,hk,h.q.he.2,d1x0,d0x0,g0x0,h.bi,h.q.hv.2,ut,cm,wax0,d3x0,wax2]
       ·rcases step53 k (-1) with d4x0|d4x0
        ·exfalso;linarith only[h.q.hv.2,re,h.q.hv.1,ie,h.b0,h.so,hk,d4x0]
        ·linarith only[re,d1x0,h.q.he.2,hk,g0x0,h.bi,d4x0,ut,cm,wax0,wax2]
      ·linarith only[uk,hk,h.q.he.2,d2x1,g0x0,h.bi,uv,h.q.hv.2,cm,wax0,ur,d2x0,wax2]
     ·have vr:=hv d1x0
      rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[h.so,hk,h.q.hv.2,d0x0,g0x0,h.bi,h.q.hi,h.q.he.2,ut,cm,wax0,d2x0,wax2]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·exfalso;linarith only[vr,h.q.he.2,d3x0]
       ·linarith only[d3x0,ie,h.q.hi,h.q.he.2,g0x0,h.bi,h.so,ut,cm,wax0,hk,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,h.q.hv.2,h.so,h.q.ha,d0x0,h.q.hv.1,h.bi,h.q.he.2,cm,ut,y,hL,lmu,g0x0]
   ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.he.2,h.bi,cm,re,ut,y,rv,lmu,g0x0]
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
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·linarith only[hw,h.so,h.q.hv.1,la,h.q.he.2,h.q.hc,ut,h.q.hv.2,hg,high.eq,wax1,wax2,wax0]
   ·linarith only[h.q.he.2,high.eq,h.so,h.q.hv.2,la,h.q.hc,h.bi,hg,h.q.hv.1,ut,h.q.hL,wax1,wax0]
   ·linarith only[h.bi,high.eq,h.so,h.q.hv.2,la,h.q.hc,h.q.he.2,hg,h.q.hv.1,ut,wax1,wax3,wax0]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (358) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (178) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,h.q.he.2,h.q.ha,high.eq,h.b0,hg,d2x0,wax0]
      ·exfalso;linarith only[h.q.hv.1,high.eq,d2x0,hg,h.q.ha,h.so,d1x0,ie,h.b0,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
        ·exfalso;linarith only[d3x0,d4x0,d0x0]
        ·linarith only[d1x0,d4x0,h.so,d2x0,g0x0,h.bi,h.q.he.2,cm,h.q.hL,wax2,h.q.hv.2,wax0]
       ·linarith only[h.q.he.2,high.eq,d1x0,g0x0,h.bi,d2x0,cm,ut,h.q.hL,wax2,d3x0,wax0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·exfalso;linarith only[d4x0,ay,d3x1]
        ·rcases step53 k (332) with d5x0|d5x0
         ·linarith only[high.eq,h.q.hv.2,d5x0,d3x1,h.q.hc,h.q.he.2,d1x0,h.q.hv.1,ut,h.q.hL,wax2,h.so,hg]
         ·linarith only[ut,high.eq,h.q.he.2,d5x0,h.q.hc,h.bi,d2x0,cm,d3x1,h.q.hL,wax2,wax0]
       ·linarith only[h.so,h.q.he.2,h.b0,h.q.hc,h.q.hv.1,d3x2,hg,ut,h.q.hL,wax2,high.eq,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
       ·exfalso;linarith only[h.q.he.2,high.eq,d2x1,d3x0,d2x3,hg,wax0]
       ·linarith only[high.eq,d3x0,h.q.hv.2,g0x0,h.bi,h.q.hi,ie,cm,ut,h.q.hL,wax2,d2x1,wax0]
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x1,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (179) with d2x0|d2x0
      ·exfalso;linarith only[h.so,hg,d2x0,high.eq,d0x2,h.q.he.2,h.q.hv.2,h.q.hv.1,h.b0,wax0]
      ·linarith only[d2x0,h.so,cm,d0x1,g0x0,h.bi,uv,h.q.he.2,d0x0,ie,h.q.hL,wax2,wax0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[av,h.q.hv.2,high.w2,lm,g0x0,h.bi,h.q.he.2,cm,high.eq,d0x0,wax1,wax2,uv,wax0]
    ·linarith only[d0x2,h.q.he.2,h.q.hv.1,high.eq,g0x0,h.bi,cm,ie,ut,wax1,wax2,high.w2,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[cm,h.q.ha,lm,g0x0,h.bi,h.q.he.2,d0x1,d1x0,ut,wax1,wax2,high.eq,wax0]
     ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·linarith only[h.q.he.2,d0x2,high.eq,lm,g0x0,h.bi,d0x1,cm,ut,wax1,wax2,ie,wax0]
    ·linarith only[d0x2,cm,d0x1,high.eq,g0x0,h.bi,h.q.he.2,lm,ut,wax1,wax2,ie,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[lm,h.q.hv.2,high.eq,g0x0,h.bi,h.q.he.2,cm,high.w2,ut,h.q.hL,y7,high.w5,wax0]
    ·linarith only[ge8,lm,ut,h.q.hv.2,g0x0,h.bi,h.q.he.2,cm,high.w2,high.w5,high.eq,h.q.hL,wax1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hv.1,high.eq,h.q.hv.2,g0x1,h.bi,d0x0,la,h.q.he.2,h.so,ut,h.q.hL,y,g0x0]
   ·linarith only[h.so,la,g0x1,high.eq,h.q.hv.2,h.bi,g0x0,h.q.he.2,h.q.hv.1,ut,d0x1,y,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·linarith only[h.q.hv.2,g0x1,d1x0,high.eq,g0x0,h.bi,h.q.he.2,av,uv,d4x0,h.q.hL,y,lm,d0x0]
       ·linarith only[g0x1,h.q.hv.2,d4x0,high.eq,d2x0,g0x0,h.bi,lm,high.w2,h.q.he.2,h.q.hL,y,d0x0]
     ·exfalso;linarith only[d1x0,d2x4]
    ·rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,h.q.he.2,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.he.2,d3x0,g0x1,d2x0,high.eq,h.bi,d1x1,g0x0,ut,h.q.hL,y,d0x0]
      ·linarith only[h.q.he.2,high.w2,g0x1,high.eq,d3x0,h.bi,h.q.hv.2,g0x0,ut,h.q.hL,y,d3x1,d0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·linarith only[g0x1,g0x0,h.q.ha,lm,d3x0,h.q.he.2,d1x1,d2x0,ut,h.q.hL,y,high.eq,d0x0]
      ·exfalso;linarith only[h.bi,d2x0,h.q.he.2,d1x1,d3x0]
     ·exfalso;linarith only[d1x2,h.q.hi,high.w2,h.q.he.2,d2x0,d2x1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.1,high.eq,lm,ie,d1x1,ay,d2x0]
     ·rcases step53 k (724) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,high.eq,d3x0,lm,h.q.hv.2,g0x0,ie,d0x0]
      ·linarith only[d3x0,g0x0,d1x2,high.eq,ie,lm,h.bi,g0x1,ut,h.q.hL,y,d1x1,h.q.he.2]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
     ·exfalso;linarith only[d1x1,ay,high.eq,h.q.hv.1,lm,ie,d2x0]
     ·rcases step53 k (724) with d3x0|d3x0
      ·exfalso;linarith only[g0x0,h.q.hv.2,d3x0,high.eq,lm,h.q.hv.1,ie,d0x0]
      ·linarith only[g0x1,high.eq,h.q.he.2,lm,ie,h.bi,d1x1,d1x2,ut,h.q.hL,y,d3x0,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hv.1,g0x1,h.q.hv.2,d0x0,h.bi,high.eq,la,h.q.he.2,h.so,ut,h.q.hL,y,g0x0]
   ·linarith only[g0x1,la,h.q.hv.2,high.eq,h.q.hv.1,h.bi,h.q.he.2,g0x0,h.so,ut,d0x1,y,d0x0]
   ·linarith only[d0x0,g0x0,lm,h.q.he.2,high.eq,h.bi,high.w5,cm,high.w2,h.q.hv.2,ut,h.q.hL,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.eq,h.q.hv.2,high.w2,g0x1,lm,la,h.q.he.2,h.so,h.bi,ut,h.q.hL,y,g0x0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

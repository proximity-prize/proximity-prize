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
theorem BillPJoin73h256p132:Rules53 .p 256 ⟨891392,891392,-2183168,534412,557172,-1091584,-356980,0,58188,1291776,0,0,-265642,0,10387,22338,26180⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,un,ezr,erz,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,un,ezr,erz,z0x0,z0x1,z0x2,z0x4]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,un,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.oddLimit,yn,ez,ezr,erz,z0x0,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.oddLimit,yn,ez,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,uv,ez,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,um,kwz,z0x0,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,uv,ez,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.b0,h.so,uv,hg,ie,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,av,hg,ie,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.2,h.b0,h.so,uv,hg,gr,z0x1,z0x2]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,uv,hg,ie,z0x0,z0x1,z0x2,d0x0]
   ·rcases step53 r (257) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.b0,h.so,av,ie,her,z0x0,z0x1,z0x2,d0x0,d2x0]
     ·linarith only[hg,z0x0,d0x0,d1x0,d2x1,d2x3]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,un,av,cm,ie,z0x0,z0x1,z0x2,d0x0,d1x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,uv,cm,ie,ef,gr,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,av,hg,ie,hs,lmu,xmu,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.limit,av,hg,ie,hk,hX,lmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,av,hg,ie,hs,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,uv,hg,ie,hs,xmu,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,av,hg,ie,hs,lmu,xmu,wax0,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,um,hg,ie,hk,lmu,xmu,wax0,wax3,d0x0]
   ·linarith only[h.q.hi,h.b0,h.so,ur,cm,ie,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.q.hK,h.q.hs,av,cm,ie,hs,hX,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.limit,av,cm,ie,hs,rv,lmu,xmu,g0x0,y,d0x0]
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
   ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.b0,h.so,av,hg,ie,hw,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases step53 r (255) with d0x0|d0x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0]
    ·linarith only[h.q.hX,h.q.he.2,h.b0,h.so,av,cm,ie,hw,high.eq,g0x0,wax0,wax1,wax2,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,av,hg,ie,la,high.eq,wax0,wax1]
   ·rcases splitGap53 h.q.hp (by decide) (101) with d0x0|d0x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,hg,la,high.eq,wax0,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (204) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d2x0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (102) with d4x0|d4x0
        ·rcases step53 k (153) with d5x0|d5x0
         ·rcases step53 i (0) with d6x0|d6x0
          ·linarith only[h.q.hc,h.b0,h.so,la,high.eq,wax0,wax1,wax2,wax3,d2x0,d3x0,d4x0,d5x0,d6x0]
          ·rcases h.highCash64 high with ⟨d7x0,d7x1⟩|d7x0|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩
           ·rcases splitGap53 h.modT (by decide) (0) with d8x0|d8x0
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,av,hg,high.eq,wax0,d4x0,d7x0,d8x0]
            ·rcases step53 k (152) with d9x0|d9x0
             ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,d2x0,d9x0]
             ·linarith only[cm,g0x0,wax0,wax1,wax2,wax3,d1x0,d2x0,d3x0,d4x0,d6x0,d9x0]
           ·linarith only[cm,ie,high.eq,g0x0,wax0,wax1,wax2,wax3,d1x0,d2x0,d3x0,d6x0,d7x0]
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d4x0,d7x1]
           ·linarith only[h.q.hc,h.q.hv.2,h.b0,h.so,av,hg,high.eq,wax0,wax1,wax2,wax3,d0x0,d5x0,d7x2]
         ·linarith only[h.q.hi,av,cm,high.eq,g0x0,wax0,wax1,wax2,wax3,d1x0,d2x0,d4x0,d5x0]
        ·linarith only[h.q.he.1,h.b0,h.so,cm,g0x0,wax0,wax1,wax2,wax3,d1x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hv.2,h.b0,h.so,av,hg,ie,high.eq,wax0,wax1,wax2,wax3,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (102) with d2x0|d2x0
      ·linarith only[h.q.he.2,hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hc,h.q.hi,av,ie,high.eq,g0x0,wax0,wax1,wax2,wax3,d1x0,d1x1,d2x0]
   ·rcases step53 r (178) with d0x0|d0x0
    ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (89) with d2x0|d2x0
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 k (165) with d4x0|d4x0
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,d0x0,d4x0]
        ·rcases step53 i (0) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,av,hg,la,high.eq,wax0,wax1,wax2,d2x0,d5x0]
         ·linarith only[h.q.hL,av,cm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d4x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d2x0,d3x2]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
         ·linarith only[d3x0,d4x0,d5x0]
         ·rcases step53 k (166) with d6x0|d6x0
          ·linarith only[h.q.hL,h.q.hv.1,h.b0,h.so,cm,ie,g0x0,wax0,wax1,wax2,d2x0,d3x0,d6x0]
          ·linarith only[h.q.hL,h.q.he.1,h.q.hi,cm,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0,d6x0]
        ·linarith only[h.q.hL,h.q.hi,cm,ie,high.eq,g0x0,wax0,wax1,wax2,d2x0,d3x0,d4x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
         ·linarith only[ay,d4x1,d5x0]
         ·rcases step53 k (166) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,ut,ie,high.eq,wax0,wax1,wax2,d2x0,d4x0,d4x1,d6x0]
          ·linarith only[h.q.hL,h.q.he.1,h.q.hi,ut,cm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d4x0,d4x1,d6x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.so,av,hg,high.eq,wax0,wax1,wax2,d2x0,d4x2]
       ·rcases step53 r (180) with d4x0|d4x0
        ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d2x0,d3x2,d4x0]
        ·linarith only[h.q.hL,h.q.he.1,h.b0,h.so,uv,cm,g0x0,wax0,wax1,wax2,d3x0,d4x0]
     ·rcases step53 r (180) with d2x0|d2x0
      ·linarith only[hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,uv,cm,ie,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,uv,cm,ie,high.w2,high.w5,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
       ·rcases step53 k (277) with d3x0|d3x0
        ·rcases step53 e (0) with d4x0|d4x0
         ·linarith only[h.q.hv.1,av,ie,lm,high.w5,g0x0,wax0,d0x0,d2x0,d3x0,d4x0]
         ·rcases splitGap53 h.q.hp (by decide) (85) with d5x0|d5x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,av,hg,lm,high.w5,wax0,wax1,d0x0,d2x0,d5x0]
          ·linarith only[h.q.hL,h.q.hX,uv,cm,high.w5,g0x0,wax0,wax1,d0x0,d2x0,d4x0,d5x0]
        ·rcases step53 r (172) with d4x0|d4x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,av,hg,high.eq,high.w5,wax1,eq7,d0x0,d2x0,d3x0,d4x0]
         ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,uv,cm,g0x0,wax1,eq7,d0x0,d2x0,d3x0,d4x0]
       ·rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
        ·rcases step53 r (170) with d4x0|d4x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,av,hg,ie,lm,high.w5,wax0,wax1,d4x0]
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·rcases step53 k (276) with d6x0|d6x0
           ·linarith only[h.q.hL,h.q.hX,h.q.he.2,av,cm,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d6x0]
           ·rcases step53 i (0) with d7x0|d7x0
            ·rcases step53 T (192) with d8x0|d8x0
             ·rcases step53 k (277) with d9x0|d9x0
              ·linarith only[lm,high.eq,g0x0,wax0,d3x0,d4x0,d7x0,d9x0]
              ·linarith only[h.q.hL,h.q.hX,h.q.hi,cm,g0x0,wax1,eq7,d1x0,d3x0,d4x0,d5x0,d9x0]
             ·rcases step53 k (277) with d9x0|d9x0
              ·linarith only[lm,high.eq,g0x0,wax0,d3x0,d4x0,d7x0,d9x0]
              ·linarith only[h.q.hL,h.q.hX,h.q.hi,cm,g0x0,wax1,eq7,d1x0,d3x0,d4x0,d5x0,d9x0]
            ·linarith only[h.q.hL,h.q.hX,cm,g0x0,wax1,eq7,d1x0,d3x0,d4x0,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,av,hg,lm,high.w5,wax0,wax1,d3x0,d5x2]
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·rcases step53 k (277) with d5x0|d5x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
           ·linarith only[h.q.hL,h.q.hX,ay,cm,ie,lm,high.eq,g0x0,wax0,wax1,d3x0,d4x0,d5x0,d6x0]
           ·rcases step53 r (172) with d7x0|d7x0
            ·linarith only[h.q.hc,h.q.hL,h.q.hX,ya,hg,ie,lm,high.w5,wax0,wax1,d3x0,d4x0,d6x0,d7x0]
            ·linarith only[h.q.hL,h.q.hX,cm,ie,high.w5,g0x0,wax0,wax1,d1x0,d4x0,d5x0,d7x0]
          ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,cm,g0x0,wax1,eq7,d1x0,d3x0,d4x0,d5x0]
         ·rcases splitGap53 h.modT (by decide) (47) with d5x0|d5x0
          ·rcases step53 k (277) with d6x0|d6x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
            ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d3x0,d6x0,d7x0]
            ·rcases step53 r (172) with d8x0|d8x0
             ·linarith only[h.q.hc,h.q.hL,h.q.hX,av,ya,hg,ie,lm,high.w5,wax0,wax1,d3x0,d7x0,d8x0]
             ·rcases step53 e (0) with d9x0|d9x0
              ·linarith only[h.q.hL,h.q.hX,av,cm,ie,lm,high.w5,g0x0,wax0,wax1,d6x0,d8x0,d9x0]
              ·linarith only[h.q.hL,h.q.hX,uv,cm,high.w5,g0x0,wax0,wax1,d1x0,d3x0,d9x0]
           ·rcases step53 r (172) with d7x0|d7x0
            ·linarith only[hg,high.eq,eq7,d4x2,d6x0,d7x0]
            ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,um,cm,g0x0,wax1,eq7,d1x0,d6x0,d7x0]
          ·rcases step53 k (277) with d6x0|d6x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
            ·linarith only[h.q.hv.1,ay,ie,high.eq,high.w5,g0x0,wax0,d3x0,d6x0,d7x0]
            ·rcases step53 r (172) with d8x0|d8x0
             ·linarith only[h.q.hc,h.q.hL,h.q.hX,av,ya,hg,ie,lm,high.w5,wax0,wax1,d3x0,d7x0,d8x0]
             ·rcases step53 e (0) with d9x0|d9x0
              ·linarith only[h.q.hL,h.q.hX,um,cm,ie,high.w5,g0x0,wax0,wax1,d6x0,d8x0,d9x0]
              ·linarith only[h.q.hL,h.q.hX,uv,cm,high.w5,g0x0,wax0,wax1,d1x0,d3x0,d9x0]
           ·rcases step53 r (172) with d7x0|d7x0
            ·linarith only[hg,high.eq,eq7,d4x2,d6x0,d7x0]
            ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,um,cm,g0x0,wax1,eq7,d1x0,d6x0,d7x0]
      ·linarith only[d0x0,d1x4]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
       ·rcases step53 r (170) with d3x0|d3x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.ha,av,hg,lm,wax0,wax1,d0x1,d3x0]
        ·linarith only[h.q.hL,h.q.hX,ut,cm,high.eq,g0x0,wax0,wax1,d0x0,d0x2,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,ut,cm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,av,high.eq,high.w2,wax0,wax1,d1x0,d1x1,d2x0]
       ·linarith only[h.q.hL,h.q.hX,h.q.hi,ut,cm,ie,high.eq,g0x0,wax0,wax1,d0x0,d1x1,d2x0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (277) with d2x0|d2x0
       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,ut,av,hg,high.eq,wax1,eq7,d0x0,d0x2,d1x0,d2x0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d2x0]
       ·rcases step53 k (277) with d3x0|d3x0
        ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,av,ya,hg,ie,lm,high.w5,wax0,wax1,d2x0,d4x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
          ·linarith only[h.q.hL,h.q.hX,ut,ay,cm,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d3x0,d4x0,d5x0]
          ·rcases step53 r (172) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,ut,ya,ie,lm,high.w5,wax0,wax1,d0x0,d3x0,d4x0,d5x0,d6x0]
           ·linarith only[h.q.hL,h.q.hX,ut,cm,ie,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d3x0,d6x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,ut,hg,high.eq,wax1,eq7,d0x0,d0x1,d1x0,d3x0]
      ·linarith only[ie,high.w2,d0x1,d1x0,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d2x0]
       ·rcases step53 k (277) with d3x0|d3x0
        ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,d2x0,d4x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
          ·linarith only[h.q.hv.1,ay,ie,high.eq,high.w5,g0x0,wax0,d3x0,d4x0,d5x0]
          ·rcases step53 r (172) with d6x0|d6x0
           ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,ya,hg,lm,d5x0,d6x0]
           ·linarith only[h.q.hL,h.q.hX,ut,cm,ie,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d3x0,d6x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,ut,hg,high.eq,wax1,eq7,d0x0,d0x1,d1x0,d3x0]
      ·linarith only[h.q.he.1,ie,d0x2,d1x0]
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,un,uv,cm,ie,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,av,ie,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.b0,h.so,av,ie,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,uv,ie,high.w2,high.w5,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,av,ie,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,av,cm,ie,high.eq,high.w2,y,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,uv,ie,high.w2,high.w5,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,av,cm,ie,high.eq,high.w2,g0x1,y]

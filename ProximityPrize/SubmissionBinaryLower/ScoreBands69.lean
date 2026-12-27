import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem certG64new8732:Rules53 .g 64 ⟨8757433,15626886,-24569925,5229199,7056364,-12284962,-3527985,0,412951,14078670,0,5000000000,-3516629,20,328781,0,244617⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[z0x0,ezr,h.so,erz,h.q.hi,h.b0,h.cz,z0x1,z0x3,h.q.hv.1,un,h.q.hc,ut]
  ·linarith only[z0x0,ezr,erz,h.q.hL,h.q.hi,h.b0,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,z0x1,ut]
  ·linarith only[z0x0,ezr,erz,h.q.hL,h.q.hi,h.b0,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,z0x1,ut]
  ·linarith only[ezr,erz,h.q.hL,h.q.hi,h.b0,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,z0x1,ut,z0x0]
  ·linarith only[ez,h.q.hL,kwz,h.q.hi,h.b0,h.cz,un,h.q.hc,kz,ut,z0x1,z0x0,h.q.he.2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[z0x1,h.so,h.q.hv.2,ie,uv,h.q.hL,h.b0,h.cz,un,hg,ut,h.q.hK,d0x0,cm]
   ·linarith only[z0x1,d0x0,h.so,h.q.hv.2,ie,av,h.q.hL,h.b0,h.cz,h.q.ha,un,hg,ut,z0x0,cm]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·linarith only[z0x0,h.so,h.q.hv.2,ie,uv,h.q.hL,h.b0,h.cz,un,hg,z0x1,ut,d1x0,cm]
    ·linarith only[z0x0,d1x0,h.so,h.q.hv.2,ie,av,h.q.hL,h.b0,h.cz,h.q.ha,un,hg,z0x1,ut,cm]
   ·linarith only[z0x0,h.so,ie,uv,h.q.hL,h.q.hi,h.b0,h.cz,un,z0x1,d0x0,ut,cm,gr]
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[z0x0,d0x0]
   ·linarith only[her,h.so,ie,uv,h.q.hi,h.b0,h.cz,d0x1,un,z0x0,ut,z0x2,cm,gr]
   ·linarith only[her,ie,uv,h.q.hL,h.q.hi,h.b0,h.cz,un,ut,d0x0,z0x2,cm,gr,hw]
  ·linarith only[her,ie,uv,h.q.hL,h.q.hi,h.b0,h.cz,un,z0x2,ut,z0x0,cm,gr,hw]
  ·linarith only[her,ie,uv,h.q.hL,h.q.hi,h.b0,h.cz,un,z0x1,ut,z0x0,cm,gr,hw]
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
    ·linarith only[h.so,h.q.hv.2,ie,av,h.b0,h.cz,hL,h.q.ha,un,h.q.hc,hg,wax1,ut,hs,d0x0,wax0]
    ·linarith only[hk,h.so,h.q.hv.2,ie,uv,h.b0,h.cz,hL,un,h.q.hc,hg,wax1,ut,d0x0,wax0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.so,h.q.hv.2,ie,av,h.b0,h.cz,h.q.ha,un,h.q.hc,hg,wax1,wax3,ut,hs,d0x0,wax0]
    ·linarith only[hk,h.so,h.q.hv.2,ie,uv,h.b0,h.cz,un,h.q.hc,hg,wax1,wax3,ut,d0x0,wax0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.so,h.q.hv.2,ie,av,h.b0,h.cz,h.q.ha,un,h.q.hc,hg,wax1,ut,hs,d0x0,wax3,wax0]
    ·linarith only[hk,h.so,h.q.hv.2,ie,uv,h.b0,h.cz,un,h.q.hc,hg,wax1,ut,wax3,d0x0,wax0]
   ·linarith only[g0x0,hk,h.so,h.q.hi,h.b0,h.cz,un,h.q.he.1,h.q.hc,rv,ut,wax0,wax2,h.q.hs]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[y,h.so,h.q.hv.2,ie,av,h.b0,h.cz,hL,h.q.ha,un,g0x0,ut,hs,d0x0,cm,lmu]
   ·linarith only[y,h.so,ie,uv,h.b0,h.cz,un,g0x0,rv,ut,hs,d0x0,cm,lmu,h.q.he.2]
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
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·linarith only[wax0,high.eq,h.so,h.q.hv.2,ie,la,h.b0,h.cz,wax1,h.q.hv.1,un,h.q.hc,hg,wax2,ut]
   ·linarith only[wax0,high.eq,h.so,h.q.hv.2,ie,la,h.q.hL,h.b0,h.cz,h.q.hv.1,un,h.q.hc,hg,wax1,ut]
   ·linarith only[wax0,high.eq,h.so,h.q.hv.2,ie,la,h.b0,h.cz,wax1,h.q.hv.1,un,h.q.hc,hg,wax3,ut]
   ·rcases splitGap53 h.q.hp (by decide) (21) with d0x0|d0x0
    ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.ha,hg,d0x0,h.q.he.2]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (44) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (22) with d3x0|d3x0
       ·rcases step53 w (83) with d4x0|d4x0
        ·linarith only[wax0,g0x0,d2x0,h.q.hL,h.q.hi,h.b0,h.cz,un,h.q.hc,wax2,ut,d3x0,d1x0,d4x0]
        ·rcases step53 i (0) with d5x0|d5x0
         ·exfalso;linarith only[wax0,d4x0,h.so,h.b0,h.q.hv.1,d3x0,d5x0,h.q.he.2]
         ·rcases h.highCash64 high with ⟨d6x0,d6x1⟩|d6x0|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
          ·linarith only[wax0,g0x0,high.eq,d2x0,h.so,h.q.hv.2,av,h.q.hL,h.b0,h.cz,h.q.hc,d6x0,wax2,d3x0,d1x0]
          ·linarith only[wax0,g0x0,high.eq,d5x0,d2x0,h.q.hL,h.b0,h.cz,un,h.q.hc,wax2,ut,d3x0,d6x0,d1x0]
          ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,d6x1,hg,d3x0,h.q.he.2]
          ·exfalso;linarith only[wax0,high.eq,h.so,h.b0,h.q.hv.1,hg,d6x2,d3x0,h.q.he.2]
       ·linarith only[wax0,g0x0,h.so,h.q.hL,h.q.hi,h.b0,h.cz,un,h.q.he.1,h.q.hc,wax2,d3x0,ut,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (22) with d2x0|d2x0
      ·exfalso;linarith only[wax0,high.eq,d1x1,d1x3,hg,d2x0,h.q.he.2]
      ·linarith only[wax0,g0x0,d1x1,d1x0,high.eq,ie,h.q.hL,h.q.hi,h.b0,h.cz,h.q.hc,h.pay.pole.1,wax2,d2x0,d1x5]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[wax0,g0x0,high.eq,lm,ie,av,h.b0,h.cz,wax1,h.q.he.1,h.q.hc,d1x0,wax2,d0x0,high.w2]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
      ·rcases step53 r (42) with d3x0|d3x0
       ·exfalso;linarith only[high.eq,lm,h.q.hv.2,d1x1,h.q.hv.1,h.q.ha,hg,d3x0]
       ·linarith only[wax0,g0x0,high.eq,d3x0,h.b0,h.cz,wax1,h.q.ha,h.q.hc,h.pay.pole.1,wax2,ut,d1x2,d2x0,d0x0]
      ·linarith only[wax0,g0x0,high.eq,d1x1,h.q.hi,h.b0,h.cz,wax1,h.q.he.1,h.q.hc,h.pay.pole.1,wax2,d2x0,ut,d0x0]
     ·rcases step53 k (53) with d2x0|d2x0
      ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x0,d1x1,d2x0]
      ·linarith only[wax0,high.eq,d2x0,h.q.hi,h.b0,h.cz,wax1,h.q.ha,h.q.hc,h.pay.pole.1,hg,wax2,ut,d1x2,d0x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exfalso;linarith only[high.eq,lm,ie,h.q.hv.1,d1x1,d2x0,ay]
      ·rcases step53 p (391) with d3x0|d3x0
       ·rcases step53 r (43) with d4x0|d4x0
        ·exfalso;linarith only[lm,h.q.hv.2,ie,h.q.hv.1,hg,d2x0,ya,d4x0]
        ·rcases step53 k (53) with d5x0|d5x0
         ·rcases step53 e (0) with d6x0|d6x0
          ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d5x0,d6x0]
          ·linarith only[wax0,g0x0,high.eq,lm,d6x0,d4x0,h.b0,h.cz,wax1,h.q.hc,h.pay.pole.1,wax2,ut,d1x2,d0x0]
         ·linarith only[wax0,g0x0,high.eq,d5x0,h.q.hi,h.b0,h.cz,wax1,h.q.he.1,h.q.hc,h.pay.pole.1,wax2,ut,d1x3,d3x0,d0x0]
       ·rcases step53 w (86) with d4x0|d4x0
        ·exfalso;linarith only[high.eq,h.q.he.1,hg,d2x0,d1x1,ya,d4x0]
        ·rcases step53 r (44) with d5x0|d5x0
         ·rcases step53 e (0) with d6x0|d6x0
          ·exfalso;linarith only[high.eq,g0x0,lm,d4x0,ie,h.q.hv.1,d5x0,d6x0]
          ·rcases splitGap53 h.q.hp (by decide) (21) with d7x0|d7x0
           ·exfalso;linarith only[high.eq,lm,d4x0,h.q.hv.2,h.q.hv.1,d2x0,d7x0,ya,h.q.he.2]
           ·linarith only[d5x0,d6x0,d7x0]
         ·linarith only[wax0,g0x0,d5x0,h.q.hi,h.b0,h.cz,wax1,h.q.he.1,h.q.hc,h.pay.pole.1,wax2,ut,high.w5,d0x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exfalso;linarith only[high.eq,lm,ie,h.q.hv.1,d1x1,d2x0,ay]
      ·rcases step53 p (391) with d3x0|d3x0
       ·rcases step53 r (43) with d4x0|d4x0
        ·exfalso;linarith only[lm,h.q.hv.2,ie,h.q.hv.1,hg,d2x0,ya,d4x0]
        ·rcases step53 k (53) with d5x0|d5x0
         ·rcases step53 e (0) with d6x0|d6x0
          ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d5x0,d6x0]
          ·linarith only[wax0,g0x0,high.eq,lm,d6x0,d4x0,h.b0,h.cz,wax1,h.q.hc,h.pay.pole.1,wax2,ut,d1x2,d0x0]
         ·linarith only[wax0,g0x0,high.eq,d5x0,h.q.hi,h.b0,h.cz,wax1,h.q.he.1,h.q.hc,h.pay.pole.1,wax2,ut,d1x3,d3x0,d0x0]
       ·rcases step53 w (86) with d4x0|d4x0
        ·exfalso;linarith only[high.eq,h.q.he.1,hg,d2x0,d1x1,ya,d4x0]
        ·rcases step53 r (44) with d5x0|d5x0
         ·rcases step53 e (0) with d6x0|d6x0
          ·exfalso;linarith only[high.eq,g0x0,lm,d4x0,ie,h.q.hv.1,d5x0,d6x0]
          ·rcases splitGap53 h.q.hp (by decide) (21) with d7x0|d7x0
           ·exfalso;linarith only[high.eq,lm,d4x0,h.q.hv.2,h.q.hv.1,d2x0,d7x0,ya,h.q.he.2]
           ·linarith only[d5x0,d6x0,d7x0]
         ·linarith only[wax0,g0x0,d5x0,h.q.hi,h.b0,h.cz,wax1,h.q.he.1,h.q.hc,h.pay.pole.1,wax2,ut,high.w5,d0x0]
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[d0x4,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
      ·exfalso;linarith only[d0x0,high.eq,d0x1,h.q.hv.2,hg,d2x0,h.q.he.2,high.w2]
      ·linarith only[wax0,g0x0,d0x1,d0x0,high.eq,ie,h.q.hi,h.b0,h.cz,wax1,h.q.hc,h.pay.pole.1,wax2,d2x0,d0x5]
     ·exfalso;linarith only[d0x0,d0x1,h.q.hi,d1x2,h.q.he.2,high.w2]
     ·exfalso;linarith only[d0x0,d0x1,ie,d1x1,high.w2]
     ·exfalso;linarith only[d0x0,d0x1,ie,d1x1,high.w2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[g0x0,high.eq,lm,ie,uv,h.q.hL,h.q.hi,h.b0,h.cz,h.q.hc,d0x0,y7,high.w5,wax0,high.w2]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
       ·rcases step53 r (42) with d3x0|d3x0
        ·exfalso;linarith only[high.eq,lm,h.q.hv.2,d0x1,h.q.hv.1,h.q.ha,hg,d3x0]
        ·linarith only[g0x0,high.eq,d3x0,h.q.hL,h.b0,h.cz,h.q.ha,h.pay.pole.1,y7,ut,wax0,d0x2,cm,d2x0,d1x0]
       ·linarith only[g0x0,high.eq,h.q.hL,d0x1,h.q.hi,h.b0,h.cz,h.q.he.1,h.q.hc,h.pay.pole.1,y7,d2x0,ut,wax0,d1x0]
      ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
       ·exfalso;linarith only[d1x0,high.eq,d1x1,h.q.hv.2,hg,d2x0,h.q.he.2,high.w2]
       ·linarith only[g0x0,d1x1,d1x0,high.eq,ie,h.q.hL,h.q.hi,h.b0,h.cz,h.q.hc,h.pay.pole.1,y7,d2x0,wax0,d1x5]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (69) with d2x0|d2x0
       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0]
       ·linarith only[eq7,high.eq,d2x0,h.q.hL,h.q.hi,h.b0,h.cz,h.q.ha,h.q.hc,h.pay.pole.1,hg,y7,ut,d0x2,d1x0]
      ·exfalso;linarith only[d1x0,d1x1,h.q.hi,d0x2,h.q.he.2,high.w2]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exfalso;linarith only[high.eq,lm,ie,h.q.hv.1,d0x1,d2x0,ay]
       ·rcases step53 p (1031) with d3x0|d3x0
        ·rcases step53 r (43) with d4x0|d4x0
         ·exfalso;linarith only[lm,h.q.hv.2,ie,h.q.hv.1,hg,d2x0,ya,d4x0]
         ·rcases step53 k (69) with d5x0|d5x0
          ·rcases step53 e (0) with d6x0|d6x0
           ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d5x0,d6x0]
           ·linarith only[g0x0,high.eq,lm,d6x0,d4x0,h.q.hL,h.b0,h.cz,h.q.hc,h.pay.pole.1,y7,ut,wax0,d0x2,d1x0]
          ·linarith only[eq7,g0x0,high.eq,d5x0,h.q.hL,h.q.hi,h.b0,h.cz,h.q.he.1,h.q.hc,h.pay.pole.1,y7,ut,d0x3,d3x0,d1x0]
        ·rcases step53 w (86) with d4x0|d4x0
         ·exfalso;linarith only[high.eq,h.q.he.1,hg,d2x0,d0x1,ya,d4x0]
         ·rcases step53 r (44) with d5x0|d5x0
          ·rcases step53 e (0) with d6x0|d6x0
           ·exfalso;linarith only[high.eq,g0x0,lm,d4x0,ie,h.q.hv.1,d5x0,d6x0]
           ·rcases splitGap53 h.q.hp (by decide) (21) with d7x0|d7x0
            ·exfalso;linarith only[high.eq,lm,d4x0,h.q.hv.2,h.q.hv.1,d2x0,d7x0,ya,h.q.he.2]
            ·linarith only[d5x0,d6x0,d7x0]
          ·linarith only[g0x0,d5x0,h.q.hL,h.q.hi,h.b0,h.cz,h.q.he.1,h.q.hc,h.pay.pole.1,y7,ut,high.w5,wax0,d1x0]
      ·exfalso;linarith only[d1x0,d1x1,ie,d0x1,high.w2]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exfalso;linarith only[high.eq,lm,ie,h.q.hv.1,d0x1,d2x0,ay]
       ·rcases step53 p (1031) with d3x0|d3x0
        ·rcases step53 r (43) with d4x0|d4x0
         ·exfalso;linarith only[lm,h.q.hv.2,ie,h.q.hv.1,hg,d2x0,ya,d4x0]
         ·rcases step53 k (69) with d5x0|d5x0
          ·rcases step53 e (0) with d6x0|d6x0
           ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d5x0,d6x0]
           ·linarith only[g0x0,high.eq,lm,d6x0,d4x0,h.q.hL,h.b0,h.cz,h.q.hc,h.pay.pole.1,y7,ut,wax0,d0x2,d1x0]
          ·linarith only[eq7,g0x0,high.eq,d5x0,h.q.hL,h.q.hi,h.b0,h.cz,h.q.he.1,h.q.hc,h.pay.pole.1,y7,ut,d0x3,d3x0,d1x0]
        ·rcases step53 w (86) with d4x0|d4x0
         ·exfalso;linarith only[high.eq,h.q.he.1,hg,d2x0,d0x1,ya,d4x0]
         ·rcases step53 r (44) with d5x0|d5x0
          ·rcases step53 e (0) with d6x0|d6x0
           ·exfalso;linarith only[high.eq,g0x0,lm,d4x0,ie,h.q.hv.1,d5x0,d6x0]
           ·rcases splitGap53 h.q.hp (by decide) (21) with d7x0|d7x0
            ·exfalso;linarith only[high.eq,lm,d4x0,h.q.hv.2,h.q.hv.1,d2x0,d7x0,ya,h.q.he.2]
            ·linarith only[d5x0,d6x0,d7x0]
          ·linarith only[g0x0,d5x0,h.q.hL,h.q.hi,h.b0,h.cz,h.q.he.1,h.q.hc,h.pay.pole.1,y7,ut,high.w5,wax0,d1x0]
      ·exfalso;linarith only[d1x0,d1x1,ie,d0x1,high.w2]
    ·linarith only[g0x0,ie,uv,h.q.hL,h.q.hi,h.b0,h.cz,un,h.q.hc,wax1,ut,high.w5,ge8,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[g0x0,high.eq,g0x1,h.so,h.q.hv.2,ie,la,h.q.hL,h.b0,h.cz,h.q.hv.1,un,y,ut,d0x0]
   ·linarith only[d0x0,g0x0,high.eq,g0x1,h.so,h.q.hv.2,ie,la,h.b0,h.cz,d0x1,h.q.hv.1,un,y,ut]
   ·linarith only[g0x0,g0x1,ie,uv,h.q.hL,h.q.hi,h.b0,h.cz,un,y,d0x0,ut,high.w5,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[g0x0,high.eq,h.so,h.q.hv.2,ie,la,h.q.hL,h.b0,h.cz,h.q.hv.1,un,y,g0x1,ut,d0x0]
   ·linarith only[d0x0,g0x0,lm,h.so,la,h.b0,h.cz,d0x1,h.q.hv.1,un,h.q.he.1,y,g0x1,ut,high.w2]
   ·linarith only[g0x0,ie,uv,h.q.hL,h.q.hi,h.b0,h.cz,un,y,d0x0,g0x1,ut,high.w5,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.eq,h.so,ie,la,h.q.hL,h.b0,h.cz,h.q.hv.1,un,h.q.he.1,y,ut,g0x1,cm,high.w2]

theorem certG64new8792:Rules53 .g 64 ⟨11400971,2506679,-30632811,6922424,8394582,-15316406,-4478297,0,391555,17865810,0,5000000000,-4189957,20,347967,0,310904⟩:=by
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
   ·linarith only[z0x0,ezr,ez,h.so,erz,h.cz,z0x1,z0x3,un,h.q.hc,d0x0,h.bi,re]
   ·rcases step53 r (0) with d1x0|d1x0
    ·rcases step53 k (-1) with d2x0|d2x0
     ·linarith only[z0x0,ez,h.so,h.cz,z0x1,z0x3,h.q.hv.1,h.q.hr,h.q.hc,h.pay.pole.1,ut,d2x0,re]
     ·linarith only[z0x0,ezr,d2x0,h.q.hi,h.cz,z0x1,z0x3,un,h.q.hc,h.pay.pole.1,h.bi,d1x0,re]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·linarith only[z0x0,ez,d1x0,erz,h.cz,z0x1,z0x3,h.q.hc,h.pay.pole.1,ut,d3x0,h.bi,ay,d2x0,d0x1]
      ·rcases step53 e (0) with d4x0|d4x0
       ·linarith only[z0x0,d1x0,h.so,h.q.hv.2,h.cz,z0x1,z0x3,h.q.hc,h.pay.pole.1,ut,h.bi,d2x0,d4x0]
       ·linarith only[z0x0,ez,d1x0,d4x0,erz,h.cz,z0x1,z0x3,h.q.hv.1,h.q.hc,h.pay.pole.1,ut,h.bi]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[z0x0,d2x1,d2x0,ve,h.q.hi,h.cz,z0x1,z0x3,h.q.hc,h.pay.pole.1,vr,h.bi,d0x1,d2x5]
   ·linarith only[z0x0,ezr,ez,h.so,d0x1,d0x2,erz,h.cz,z0x1,z0x3,un,h.q.hc,h.pay.pole.1,h.bi]
   ·linarith only[z0x0,ezr,ez,h.so,d0x1,d0x2,erz,h.cz,z0x1,z0x3,un,h.q.hc,h.pay.pole.1,h.bi]
   ·linarith only[z0x0,ezr,ez,h.so,d0x1,d0x2,erz,h.cz,z0x1,z0x3,un,h.q.hc,h.pay.pole.1,h.bi]
   ·linarith only[z0x0,ezr,ez,h.so,d0x1,d0x2,erz,h.cz,z0x1,z0x3,un,h.q.hc,h.pay.pole.1,h.bi]
   ·linarith only[z0x0,ezr,ez,h.so,d0x1,d0x2,erz,h.cz,z0x1,z0x3,un,h.q.hc,h.pay.pole.1,h.bi]
  ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,z0x1,ut,h.bi]
  ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,z0x1,ut,h.bi]
  ·linarith only[ezr,h.q.hv.2,erz,h.q.hL,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,z0x1,ut,z0x0,h.bi]
  ·linarith only[ez,h.so,h.q.hL,kwz,h.q.hi,h.cz,un,h.q.hc,kz,ut,z0x1,z0x0,h.bi]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[z0x1,h.so,h.q.hv.2,ie,uv,h.q.hL,h.cz,un,hg,ut,h.q.hK,d0x0,cm,h.bi]
   ·linarith only[z0x1,d0x0,h.so,h.q.hv.2,ie,av,h.q.hL,h.cz,h.q.ha,un,hg,ut,z0x0,cm,h.bi]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·linarith only[z0x0,h.so,h.q.hv.2,ie,uv,h.q.hL,h.cz,un,hg,z0x1,ut,d1x0,cm,h.bi]
    ·rcases splitGap53 h.q.hp (by decide) (34) with d2x0|d2x0
     ·exfalso;linarith only[z0x0,d1x0,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.ha,hg,d2x0,h.q.he.2]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[z0x0,d1x0,h.so,ie,h.q.hL,h.cz,h.q.ha,un,hg,z0x1,d2x0,ut,cm,h.bi,d3x0]
      ·linarith only[z0x0,d3x1,d3x0,d1x0,h.so,h.q.hv.2,ie,h.q.hL,h.cz,h.pay.pole.1,hg,z0x1,cm,h.bi,d3x5]
   ·linarith only[z0x0,h.so,h.q.hv.2,ie,uv,h.q.hL,h.cz,un,z0x1,d0x0,ut,cm,h.bi,gr]
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[z0x0,d0x0]
   ·linarith only[her,h.so,ie,uv,h.q.hi,h.cz,d0x1,un,z0x0,ut,z0x2,cm,h.bi,gr]
   ·linarith only[her,ie,uv,h.q.hL,h.q.hi,h.cz,un,ut,d0x0,z0x2,cm,h.bi,gr,hw]
  ·linarith only[her,ie,uv,h.q.hL,h.q.hi,h.cz,un,z0x2,ut,z0x0,cm,h.bi,gr,hw]
  ·linarith only[her,ie,uv,h.q.hL,h.q.hi,h.cz,un,z0x1,ut,z0x0,cm,h.bi,gr,hw]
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
    ·linarith only[hk,h.so,h.q.hv.2,ie,av,h.cz,hL,h.q.ha,un,h.q.hc,hg,wax1,ut,d0x0,h.bi,wax0]
    ·linarith only[h.so,h.q.hv.2,ie,uv,h.cz,hL,un,h.q.hc,hg,wax1,ut,hs,d0x0,h.bi,wax0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.so,h.q.hv.2,ie,av,h.cz,h.q.ha,un,h.q.hc,hg,wax1,wax3,ut,d0x0,h.bi,wax0]
    ·linarith only[h.so,h.q.hv.2,ie,uv,h.cz,un,h.q.hc,hg,wax1,wax3,ut,hs,d0x0,h.bi,wax0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.so,h.q.hv.2,ie,av,h.cz,h.q.ha,un,h.q.hc,hg,wax1,ut,d0x0,wax3,h.bi,wax0]
    ·linarith only[h.so,h.q.hv.2,ie,uv,h.cz,un,h.q.hc,hg,wax1,ut,hs,wax3,d0x0,h.bi,wax0]
   ·linarith only[g0x0,hk,h.so,ie,h.cz,un,h.q.hc,rv,ut,hs,wax0,wax2,h.bi,re]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,y,h.so,h.q.hv.2,ie,av,h.cz,hL,h.q.ha,un,g0x0,ut,d0x0,cm,lmu,h.bi]
   ·linarith only[hk,y,h.so,h.q.hv.2,ie,h.cz,un,g0x0,rv,ut,d0x0,cm,lmu,h.bi,re]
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
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·linarith only[wax0,high.eq,h.so,h.q.hv.2,ie,av,la,h.cz,wax1,h.q.ha,un,h.q.hc,hg,wax2,ut]
   ·linarith only[wax0,high.eq,h.so,h.q.hv.2,ie,av,la,h.q.hL,h.cz,h.q.ha,un,h.q.hc,hg,wax1,ut]
   ·linarith only[wax0,high.eq,h.so,h.q.hv.2,ie,av,la,h.cz,wax1,h.q.ha,un,h.q.hc,hg,wax3,ut]
   ·rcases splitGap53 h.q.hp (by decide) (21) with d0x0|d0x0
    ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.ha,hg,d0x0,h.q.he.2]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (44) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d2x0]
      ·linarith only[wax0,g0x0,d2x0,h.so,h.q.hv.2,ie,h.q.hL,h.cz,un,h.q.hc,wax2,ut,h.bi,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (22) with d2x0|d2x0
      ·exfalso;linarith only[wax0,high.eq,d1x1,d1x3,hg,d2x0,h.q.he.2]
      ·linarith only[wax0,g0x0,d1x1,d1x0,high.eq,ie,h.q.hL,h.q.hi,h.cz,h.q.hc,h.pay.pole.1,wax2,d2x0,h.bi,d1x5]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[wax0,g0x0,high.eq,lm,h.q.hv.2,ie,av,h.cz,wax1,h.q.hc,d1x0,wax2,h.bi,d0x0,high.w2]
     ·rcases splitGap53 h.q.hp (by decide) (20) with d2x0|d2x0
      ·exfalso;linarith only[lm,h.q.hv.2,h.q.hv.1,h.q.ha,hg,d2x0,h.q.he.2]
      ·rcases step53 r (42) with d3x0|d3x0
       ·exfalso;linarith only[high.eq,d1x1,h.q.ha,hg,d2x0,d3x0]
       ·rcases step53 e (0) with d4x0|d4x0
        ·linarith only[wax0,g0x0,high.eq,d3x0,d1x1,h.q.hi,h.cz,wax1,h.q.hc,h.pay.pole.1,wax2,ut,h.bi,d0x0,d4x0]
        ·linarith only[wax0,g0x0,high.eq,d4x0,d3x0,d1x1,h.cz,wax1,h.q.hc,h.pay.pole.1,wax2,ut,d1x2,h.bi,d0x0]
     ·rcases step53 b (0) with d2x0|d2x0
      ·linarith only[wax0,g0x0,high.eq,lm,h.q.hi,h.cz,wax1,h.q.ha,h.q.hc,h.pay.pole.1,d1x1,wax2,ut,d2x0,d0x0]
      ·linarith only[h.q.he.2,h.bi,d0x0,d1x1,d2x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exfalso;linarith only[high.eq,lm,ie,h.q.hv.1,d1x1,d2x0,ay]
      ·rcases step53 k (52) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d3x0]
       ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
        ·exfalso;linarith only[wax0,high.eq,d3x0,hg,d1x1,d4x0]
        ·linarith only[wax0,g0x0,high.eq,lm,ie,h.cz,wax1,h.q.he.1,h.q.hc,h.pay.pole.1,wax2,d4x0,ut,h.bi,d0x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exfalso;linarith only[high.eq,lm,ie,h.q.hv.1,d1x1,d2x0,ay]
      ·rcases step53 k (52) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d3x0]
       ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
        ·exfalso;linarith only[wax0,high.eq,d3x0,hg,d1x1,d4x0]
        ·linarith only[wax0,g0x0,high.eq,lm,ie,h.cz,wax1,h.q.he.1,h.q.hc,h.pay.pole.1,wax2,d4x0,ut,h.bi,d0x0]
    ·linarith only[wax0,g0x0,d0x1,d0x0,high.eq,h.q.hv.2,ie,h.cz,wax1,h.q.hc,h.pay.pole.1,wax2,h.bi,d0x5,high.w2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[g0x0,high.eq,lm,h.q.hv.2,ie,uv,h.q.hL,h.cz,h.q.hc,d0x0,y7,high.w5,wax0,h.bi,high.w2]
     ·linarith only[g0x0,high.eq,h.q.hv.2,ie,h.q.hL,d0x1,h.cz,h.q.hc,h.pay.pole.1,y7,ut,wax0,d0x2,h.bi,high.w2]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[g0x0,high.eq,lm,h.q.hL,yn,h.cz,h.q.hc,h.pay.pole.1,d0x1,y7,ut,wax0,ya,h.bi,d1x0,h.q.he.2]
      ·exfalso;linarith only[d1x0,d1x1,h.q.hi,d0x2,h.q.he.2,high.w2]
     ·linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.q.hi,h.cz,h.q.hc,h.pay.pole.1,y7,ut,wax0,d0x1,d0x2,h.bi]
     ·linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.q.hi,h.cz,h.q.hc,h.pay.pole.1,y7,ut,wax0,d0x1,d0x2,h.bi]
    ·linarith only[g0x0,h.q.hv.2,ie,uv,h.q.hL,h.cz,un,h.q.hc,wax1,ut,high.w5,ge8,h.bi,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[g0x0,high.eq,g0x1,h.so,h.q.hv.2,ie,la,h.q.hL,h.cz,h.q.ha,un,y,ut,d1x0,d0x0]
    ·linarith only[d1x0,g0x0,high.eq,g0x1,h.so,h.q.hv.2,ie,la,h.cz,d1x1,h.q.ha,un,y,ut,d0x0]
    ·linarith only[g0x0,high.eq,g0x1,lm,h.q.hv.2,ie,h.q.hL,h.cz,h.q.ha,un,y,d1x0,ut,h.bi,d0x0]
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[g0x0,d0x1,d0x0,high.eq,g0x1,h.so,h.q.hv.2,ie,h.q.hL,h.cz,h.pay.pole.1,y,d1x0,h.bi,d0x5]
    ·linarith only[d1x0,g0x0,d0x1,d0x0,high.eq,g0x1,h.so,h.q.hv.2,ie,h.cz,d1x1,h.pay.pole.1,y,h.bi,d0x5]
    ·linarith only[g0x0,d0x1,d0x0,high.eq,g0x1,h.q.hv.2,ie,h.q.hL,h.cz,h.pay.pole.1,y,d1x0,h.bi,d0x5,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[g0x0,high.eq,h.so,h.q.hv.2,ie,av,la,h.q.hL,h.cz,h.q.ha,un,y,g0x1,ut,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[d0x0,g0x0,high.eq,h.so,h.q.hv.2,ie,av,la,h.cz,d0x1,h.q.hv.1,d2x0,y,g0x1,h.bi]
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·exfalso;linarith only[g0x0,lm,h.q.hv.2,h.q.hv.1,h.q.ha,d3x0,h.q.he.2]
      ·linarith only[d0x0,g0x0,high.eq,h.so,d2x1,h.cz,d0x1,h.q.ha,h.pay.pole.1,y,d3x0,g0x1,ut,h.bi,d1x0]
     ·linarith only[d0x0,g0x0,high.eq,lm,la,h.cz,d0x1,h.pay.pole.1,d2x1,y,g0x1,ut,h.bi,d1x0,h.q.he.2]
     ·linarith only[d0x0,g0x0,high.eq,lm,h.so,h.q.hv.2,ie,h.cz,d0x1,h.q.hv.1,h.pay.pole.1,y,g0x1,ut,d2x1]
     ·linarith only[d0x0,g0x0,high.eq,lm,h.so,h.q.hv.2,ie,h.cz,d0x1,h.q.hv.1,h.pay.pole.1,y,g0x1,ut,d2x1]
    ·linarith only[d0x0,g0x0,d1x1,d1x0,high.eq,h.q.hv.2,ie,h.cz,d0x1,h.pay.pole.1,y,g0x1,h.bi,d1x5,high.w2]
   ·linarith only[g0x0,h.q.hv.2,ie,uv,h.q.hL,h.cz,un,y,d0x0,g0x1,ut,high.w5,h.bi,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.eq,lm,h.so,h.q.hv.2,ie,la,h.q.hL,h.cz,un,y,ut,g0x0,g0x1,h.bi,high.w2]

theorem certP128tall84 {P:ℤ} (hp0:128≤P):Rules53 .p P ⟨150000450,87518778,-134840195,33166443,34254254,-67420097,-21485530,0,2522329,50,0,5000000000,-16368365,4438472,564222,1343151,1680345⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[z0x0,ezr,h.so,erz,h.q.hi,h.cz,z0x1,z0x2,z0x3,h.q.hv.1,un,h.q.hc,ut,h.bi]
  ·linarith only[z0x0,ezr,h.so,erz,h.q.hi,z0x1,z0x2,h.q.hv.1,un,h.q.hc,hmin,z0x4,ut,h.bi,z0x3]
  ·linarith only[z0x0,ezr,erz,h.q.hi,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,hmin,h.q.hX,z0x1,ut,h.q.hL,h.bi]
  ·linarith only[z0x0,ezr,erz,h.q.hi,h.q.hv.1,un,h.q.he.1,h.q.hc,hmin,h.q.hX,z0x2,ut,h.q.hL,h.bi,z0x1]
  ·linarith only[ezr,erz,h.q.hi,h.cz,un,h.q.he.1,h.q.hc,hmin,h.q.hX,z0x1,z0x0,ut,h.q.hL,h.bi,hz.hw]
  ·linarith only[z0x0,ez,h.so,kwz,h.q.hi,h.cz,un,h.q.hc,hmin,z0x2,ut,h.q.hL,z0x1,h.bi,h.q.he.2]
  ·linarith only[z0x0,ez,kwz,h.q.hi,un,h.q.hc,hmin,h.q.hX,z0x2,kz,ut,h.q.hL,h.bi,z0x1,h.q.he.2]
  ·rcases splitMultiple53 hwke (by decide) (-1) with d0x0|d0x0
   ·exfalso;linarith only[ez,kwz,h.q.hv.1,d0x0]
   ·linarith only[ez,z0x1,h.so,h.q.hi,h.cz,un,h.q.hc,hmin,h.q.hX,d0x0,kz,ut,z0x0,h.q.hL,h.bi]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[z0x1,h.so,uv,h.q.hi,h.cz,un,h.q.hc,hmin,h.q.hX,ut,h.q.hK,h.q.hL,d0x0,h.bi,hg,h.q.he.2]
   ·linarith only[z0x1,d0x0,h.so,av,uv,h.q.hi,h.cz,un,h.q.hc,hmin,h.q.hX,ut,z0x0,h.q.hL,h.bi,hg,h.q.he.2]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,uv,h.q.hi,h.cz,un,h.q.hc,hmin,h.q.hX,z0x2,ut,z0x1,h.q.hL,d0x0,h.bi,hg,h.q.he.2]
   ·linarith only[d0x0,h.so,av,uv,h.q.hi,h.cz,un,h.q.hc,hmin,h.q.hX,z0x2,ut,z0x1,h.q.hL,h.bi,hg,h.q.he.2]
  ·rcases hf with d0x0|d0x0
   ·linarith only[z0x0,h.so,uv,h.q.hi,h.cz,z0x1,un,h.q.hc,hmin,h.q.hX,z0x2,ut,d0x0,h.bi,hg,h.q.he.2]
   ·rcases step53 r (129) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0,her,h.q.hi,h.cz,z0x1,un,h.q.hc,hmin,h.q.hX,z0x2,ut,h.bi,d2x0,h.q.he.2,ef]
      ·linarith only[hmin,gr,d1x0,d3x0]
      ·linarith only[hmin,gr,d1x0,d3x0]
      ·linarith only[hmin,gr,d1x0,d3x0]
     ·linarith only[hmin,hg,z0x0,d0x0,d1x0,d2x1,d2x3]
    ·rcases splitMultiple53 h.hd (by decide) (8) with d2x0|d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases splitMultiple53 hwke (by decide) (96) with d4x0|d4x0
       ·exfalso;linarith only[z0x0,d1x0,hmin,d4x0,h.q.he.2]
       ·rcases step53 w (128) with d5x0|d5x0
        ·linarith only[z0x0,d3x0,ie,uv,h.q.hi,h.cz,z0x1,un,h.q.hc,h.q.hX,z0x2,d4x0,ut,h.bi,d2x0,d5x0]
        ·linarith only[z0x0,d3x0,d5x0,h.so,h.q.hi,h.cz,z0x1,un,h.q.hc,h.q.hX,z0x2,d4x0,ut,h.bi,d2x0,h.q.he.2]
      ·linarith only[z0x0,d3x0,d3x1,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,hmin,h.q.hX,z0x2,ut,h.bi,h.q.he.2]
      ·linarith only[z0x0,d3x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,hmin,h.q.hX,z0x2,d3x1,ut,h.bi,h.q.he.2]
      ·linarith only[z0x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,hmin,h.q.hX,z0x2,ut,d3x0,d3x1,h.bi,h.q.he.2]
     ·rcases step53 r (145) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·linarith only[z0x0,d5x0,her,h.q.hi,h.cz,z0x1,un,h.q.hc,h.q.hX,z0x2,d2x0,ut,h.bi,d4x0,h.q.he.2,ef]
        ·linarith only[gr,d2x0,d3x0,d5x0]
        ·linarith only[gr,d2x0,d3x0,d5x0]
        ·linarith only[gr,d2x0,d3x0,d5x0]
       ·linarith only[hg,z0x0,d0x0,d2x0,d3x0,d4x1,d4x3]
      ·rcases splitMultiple53 h.hd (by decide) (9) with d4x0|d4x0
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·rcases splitMultiple53 hwke (by decide) (108) with d6x0|d6x0
         ·exfalso;linarith only[z0x0,d3x0,d2x0,d6x0,h.q.he.2]
         ·rcases step53 w (144) with d7x0|d7x0
          ·linarith only[z0x0,d5x0,ie,uv,h.q.hi,h.cz,z0x1,un,h.q.hc,h.q.hX,z0x2,d6x0,ut,h.bi,d4x0,d7x0]
          ·linarith only[z0x0,d5x0,d7x0,h.so,h.q.hi,h.cz,z0x1,un,h.q.hc,h.q.hX,z0x2,d6x0,ut,h.bi,d4x0,h.q.he.2]
        ·linarith only[z0x0,d5x0,d5x1,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d2x0,ut,h.bi,h.q.he.2]
        ·linarith only[z0x0,d5x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d2x0,d5x1,ut,h.bi,h.q.he.2]
        ·linarith only[z0x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d2x0,ut,d5x0,d5x1,h.bi,h.q.he.2]
       ·rcases step53 r (161) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.bucket hg with d7x0|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩
          ·linarith only[z0x0,d7x0,her,h.q.hi,h.cz,z0x1,un,h.q.hc,h.q.hX,z0x2,d4x0,ut,h.bi,d6x0,h.q.he.2,ef]
          ·linarith only[gr,d4x0,d5x0,d7x0]
          ·linarith only[gr,d4x0,d5x0,d7x0]
          ·linarith only[gr,d4x0,d5x0,d7x0]
         ·linarith only[hg,z0x0,d0x0,d4x0,d5x0,d6x1,d6x3]
        ·rcases splitMultiple53 h.hd (by decide) (10) with d6x0|d6x0
         ·rcases h.bucket hg with d7x0|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩
          ·rcases splitMultiple53 hwke (by decide) (120) with d8x0|d8x0
           ·exfalso;linarith only[z0x0,d5x0,d4x0,d8x0,h.q.he.2]
           ·rcases step53 w (160) with d9x0|d9x0
            ·linarith only[z0x0,d7x0,ie,uv,h.q.hi,h.cz,z0x1,un,h.q.hc,h.q.hX,z0x2,d8x0,ut,h.bi,d6x0,d9x0]
            ·linarith only[z0x0,d7x0,d9x0,h.so,h.q.hi,h.cz,z0x1,un,h.q.hc,h.q.hX,z0x2,d8x0,ut,h.bi,d6x0,h.q.he.2]
          ·linarith only[z0x0,d7x0,d7x1,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d4x0,ut,h.bi,h.q.he.2]
          ·linarith only[z0x0,d7x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d4x0,d7x1,ut,h.bi,h.q.he.2]
          ·linarith only[z0x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d4x0,ut,d7x0,d7x1,h.bi,h.q.he.2]
         ·rcases step53 r (177) with d7x0|d7x0
          ·rcases h.vCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4,d8x5⟩
           ·linarith only[z0x0,d0x0,her,h.q.hi,h.cz,z0x1,h.q.ha,un,h.q.hX,z0x2,d6x0,ut,cm,h.bi,d8x0,h.q.he.2,ef]
           ·linarith only[hg,z0x0,d0x0,d6x0,d7x0,d8x1,d8x3]
          ·rcases splitMultiple53 h.hd (by decide) (11) with d8x0|d8x0
           ·rcases h.bucket hg with d9x0|⟨d9x0,d9x1⟩|⟨d9x0,d9x1⟩|⟨d9x0,d9x1⟩
            ·rcases splitMultiple53 hwke (by decide) (132) with d10x0|d10x0
             ·linarith only[h.q.he.2,z0x0,d6x0,d7x0,d10x0]
             ·linarith only[z0x0,d9x0,h.so,uv,h.q.hi,h.cz,z0x1,un,h.q.hc,h.q.hX,z0x2,d10x0,ut,h.bi,d8x0,h.q.he.2]
            ·linarith only[z0x0,d9x0,d9x1,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d6x0,ut,h.bi,h.q.he.2]
            ·linarith only[z0x0,d9x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d6x0,d9x1,ut,h.bi,h.q.he.2]
            ·linarith only[z0x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d6x0,ut,d9x0,d9x1,h.bi,h.q.he.2]
           ·rcases step53 r (193) with d9x0|d9x0
            ·rcases h.vCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4,d10x5⟩
             ·linarith only[z0x0,d0x0,her,h.q.hi,h.cz,z0x1,h.q.ha,un,h.q.hX,z0x2,d8x0,ut,cm,h.bi,d10x0,h.q.he.2,ef]
             ·linarith only[hg,z0x0,d0x0,d8x0,d9x0,d10x1,d10x3]
            ·rcases splitMultiple53 h.hd (by decide) (12) with d10x0|d10x0
             ·rcases h.bucket hg with d11x0|⟨d11x0,d11x1⟩|⟨d11x0,d11x1⟩|⟨d11x0,d11x1⟩
              ·rcases splitMultiple53 hwke (by decide) (144) with d12x0|d12x0
               ·linarith only[h.q.he.2,z0x0,d8x0,d9x0,d12x0]
               ·linarith only[z0x0,d11x0,h.so,uv,h.q.hi,h.cz,z0x1,un,h.q.hc,h.q.hX,z0x2,d12x0,ut,h.bi,d10x0,h.q.he.2]
              ·linarith only[z0x0,d11x0,d11x1,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d8x0,ut,h.bi,h.q.he.2]
              ·linarith only[z0x0,d11x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d8x0,d11x1,ut,h.bi,h.q.he.2]
              ·linarith only[z0x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d8x0,ut,d11x0,d11x1,h.bi,h.q.he.2]
             ·rcases step53 r (209) with d11x0|d11x0
              ·rcases h.vCases with d12x0|⟨d12x0,d12x1,d12x2,d12x3,d12x4,d12x5⟩
               ·linarith only[z0x0,d0x0,her,h.q.hi,h.cz,z0x1,h.q.ha,un,h.q.hX,z0x2,d10x0,ut,cm,h.bi,d12x0,h.q.he.2,ef]
               ·linarith only[hg,z0x0,d0x0,d10x0,d11x0,d12x1,d12x3]
              ·rcases splitMultiple53 h.hd (by decide) (13) with d12x0|d12x0
               ·rcases h.bucket hg with d13x0|⟨d13x0,d13x1⟩|⟨d13x0,d13x1⟩|⟨d13x0,d13x1⟩
                ·rcases splitMultiple53 hwke (by decide) (156) with d14x0|d14x0
                 ·linarith only[h.q.he.2,z0x0,d10x0,d11x0,d14x0]
                 ·linarith only[z0x0,d13x0,h.so,uv,h.q.hi,h.cz,z0x1,un,h.q.hc,h.q.hX,z0x2,d14x0,ut,h.bi,d12x0,h.q.he.2]
                ·linarith only[z0x0,d13x0,d13x1,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d10x0,ut,h.bi,h.q.he.2]
                ·linarith only[z0x0,d13x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d10x0,d13x1,ut,h.bi,h.q.he.2]
                ·linarith only[z0x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d10x0,ut,d13x0,d13x1,h.bi,h.q.he.2]
               ·rcases step53 r (225) with d13x0|d13x0
                ·rcases h.vCases with d14x0|⟨d14x0,d14x1,d14x2,d14x3,d14x4,d14x5⟩
                 ·linarith only[z0x0,d0x0,her,h.q.hi,h.cz,z0x1,h.q.ha,un,h.q.hX,z0x2,d12x0,ut,cm,h.bi,d14x0,h.q.he.2,ef]
                 ·linarith only[hg,z0x0,d0x0,d12x0,d13x0,d14x1,d14x3]
                ·rcases splitMultiple53 h.hd (by decide) (14) with d14x0|d14x0
                 ·rcases h.bucket hg with d15x0|⟨d15x0,d15x1⟩|⟨d15x0,d15x1⟩|⟨d15x0,d15x1⟩
                  ·rcases splitMultiple53 hwke (by decide) (168) with d16x0|d16x0
                   ·linarith only[h.q.he.2,z0x0,d12x0,d13x0,d16x0]
                   ·linarith only[z0x0,d15x0,h.so,uv,h.q.hi,h.cz,z0x1,un,h.q.hc,h.q.hX,z0x2,d16x0,ut,h.bi,d14x0,h.q.he.2]
                  ·linarith only[z0x0,d15x0,d15x1,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d12x0,ut,h.bi,h.q.he.2]
                  ·linarith only[z0x0,d15x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d12x0,d15x1,ut,h.bi,h.q.he.2]
                  ·linarith only[z0x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d12x0,ut,d15x0,d15x1,h.bi,h.q.he.2]
                 ·rcases step53 r (241) with d15x0|d15x0
                  ·rcases h.vCases with d16x0|⟨d16x0,d16x1,d16x2,d16x3,d16x4,d16x5⟩
                   ·linarith only[z0x0,d0x0,her,h.q.hi,h.cz,z0x1,h.q.ha,un,h.q.hX,z0x2,d14x0,ut,cm,h.bi,d16x0,h.q.he.2,ef]
                   ·linarith only[hg,z0x0,d0x0,d14x0,d15x0,d16x1,d16x3]
                  ·rcases splitMultiple53 h.hd (by decide) (15) with d16x0|d16x0
                   ·rcases h.bucket hg with d17x0|⟨d17x0,d17x1⟩|⟨d17x0,d17x1⟩|⟨d17x0,d17x1⟩
                    ·rcases splitMultiple53 hwke (by decide) (180) with d18x0|d18x0
                     ·linarith only[h.q.he.2,z0x0,d14x0,d15x0,d18x0]
                     ·linarith only[z0x0,d17x0,h.so,uv,h.q.hi,h.cz,z0x1,un,h.q.hc,h.q.hX,z0x2,d18x0,ut,h.bi,d16x0,h.q.he.2]
                    ·linarith only[z0x0,d17x0,d17x1,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d14x0,ut,h.bi,h.q.he.2]
                    ·linarith only[z0x0,d17x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d14x0,d17x1,ut,h.bi,h.q.he.2]
                    ·linarith only[z0x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d14x0,ut,d17x0,d17x1,h.bi,h.q.he.2]
                   ·rcases step53 r (257) with d17x0|d17x0
                    ·rcases h.vCases with d18x0|⟨d18x0,d18x1,d18x2,d18x3,d18x4,d18x5⟩
                     ·linarith only[z0x0,d0x0,her,h.q.hi,h.cz,z0x1,h.q.ha,un,h.q.hX,z0x2,d16x0,ut,cm,h.bi,d18x0,h.q.he.2,ef]
                     ·linarith only[hg,z0x0,d0x0,d16x0,d17x0,d18x1,d18x3]
                    ·rcases splitMultiple53 h.hd (by decide) (16) with d18x0|d18x0
                     ·rcases h.bucket hg with d19x0|⟨d19x0,d19x1⟩|⟨d19x0,d19x1⟩|⟨d19x0,d19x1⟩
                      ·rcases splitMultiple53 hwke (by decide) (192) with d20x0|d20x0
                       ·linarith only[h.q.he.2,z0x0,d16x0,d17x0,d20x0]
                       ·linarith only[z0x0,d19x0,h.so,uv,h.q.hi,h.cz,z0x1,un,h.q.hc,h.q.hX,z0x2,d20x0,ut,h.bi,d18x0,h.q.he.2]
                      ·linarith only[z0x0,d19x0,d19x1,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d16x0,ut,h.bi,h.q.he.2]
                      ·linarith only[z0x0,d19x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d16x0,d19x1,ut,h.bi,h.q.he.2]
                      ·linarith only[z0x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d16x0,ut,d19x0,d19x1,h.bi,h.q.he.2]
                     ·rcases step53 r (273) with d19x0|d19x0
                      ·rcases h.vCases with d20x0|⟨d20x0,d20x1,d20x2,d20x3,d20x4,d20x5⟩
                       ·linarith only[z0x0,d0x0,her,h.q.hi,h.cz,z0x1,h.q.ha,un,h.q.hX,z0x2,d18x0,ut,cm,h.bi,d20x0,h.q.he.2,ef]
                       ·linarith only[hg,z0x0,d0x0,d18x0,d19x0,d20x1,d20x3]
                      ·rcases splitMultiple53 h.hd (by decide) (17) with d20x0|d20x0
                       ·rcases h.bucket hg with d21x0|⟨d21x0,d21x1⟩|⟨d21x0,d21x1⟩|⟨d21x0,d21x1⟩
                        ·rcases splitMultiple53 hwke (by decide) (204) with d22x0|d22x0
                         ·linarith only[h.q.he.2,z0x0,d18x0,d19x0,d22x0]
                         ·linarith only[z0x0,d21x0,h.so,uv,h.q.hi,h.cz,z0x1,un,h.q.hc,h.q.hX,z0x2,d22x0,ut,h.bi,d20x0,h.q.he.2]
                        ·linarith only[z0x0,d21x0,d21x1,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d18x0,ut,h.bi,h.q.he.2]
                        ·linarith only[z0x0,d21x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d18x0,d21x1,ut,h.bi,h.q.he.2]
                        ·linarith only[z0x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d18x0,ut,d21x0,d21x1,h.bi,h.q.he.2]
                       ·rcases step53 r (289) with d21x0|d21x0
                        ·rcases h.vCases with d22x0|⟨d22x0,d22x1,d22x2,d22x3,d22x4,d22x5⟩
                         ·linarith only[z0x0,d0x0,her,h.q.hi,h.cz,z0x1,h.q.ha,un,h.q.hX,z0x2,d20x0,ut,cm,h.bi,d22x0,h.q.he.2,ef]
                         ·linarith only[hg,z0x0,d0x0,d20x0,d21x0,d22x1,d22x3]
                        ·rcases splitMultiple53 h.hd (by decide) (18) with d22x0|d22x0
                         ·rcases h.bucket hg with d23x0|⟨d23x0,d23x1⟩|⟨d23x0,d23x1⟩|⟨d23x0,d23x1⟩
                          ·rcases splitMultiple53 hwke (by decide) (216) with d24x0|d24x0
                           ·linarith only[h.q.he.2,z0x0,d20x0,d21x0,d24x0]
                           ·linarith only[z0x0,d23x0,h.so,uv,h.q.hi,h.cz,z0x1,un,h.q.hc,h.q.hX,z0x2,d24x0,ut,h.bi,d22x0,h.q.he.2]
                          ·linarith only[z0x0,d23x0,d23x1,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d20x0,ut,h.bi,h.q.he.2]
                          ·linarith only[z0x0,d23x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d20x0,d23x1,ut,h.bi,h.q.he.2]
                          ·linarith only[z0x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d20x0,ut,d23x0,d23x1,h.bi,h.q.he.2]
                         ·rcases step53 r (305) with d23x0|d23x0
                          ·rcases h.vCases with d24x0|⟨d24x0,d24x1,d24x2,d24x3,d24x4,d24x5⟩
                           ·linarith only[z0x0,d0x0,her,h.q.hi,h.cz,z0x1,h.q.ha,un,h.q.hX,z0x2,d22x0,ut,cm,h.bi,d24x0,h.q.he.2,ef]
                           ·linarith only[hg,z0x0,d0x0,d22x0,d23x0,d24x1,d24x3]
                          ·rcases splitMultiple53 h.hd (by decide) (19) with d24x0|d24x0
                           ·rcases h.bucket hg with d25x0|⟨d25x0,d25x1⟩|⟨d25x0,d25x1⟩|⟨d25x0,d25x1⟩
                            ·rcases splitMultiple53 hwke (by decide) (228) with d26x0|d26x0
                             ·linarith only[h.q.he.2,z0x0,d22x0,d23x0,d26x0]
                             ·linarith only[z0x0,d25x0,h.so,uv,h.q.hi,h.cz,z0x1,un,h.q.hc,h.q.hX,z0x2,d26x0,ut,h.bi,d24x0,h.q.he.2]
                            ·linarith only[z0x0,d25x0,d25x1,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d22x0,ut,h.bi,h.q.he.2]
                            ·linarith only[z0x0,d25x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d22x0,d25x1,ut,h.bi,h.q.he.2]
                            ·linarith only[z0x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d22x0,ut,d25x0,d25x1,h.bi,h.q.he.2]
                           ·rcases step53 r (321) with d25x0|d25x0
                            ·rcases h.vCases with d26x0|⟨d26x0,d26x1,d26x2,d26x3,d26x4,d26x5⟩
                             ·linarith only[z0x0,d0x0,her,h.q.hi,h.cz,z0x1,h.q.ha,un,h.q.hX,z0x2,d24x0,ut,cm,h.bi,d26x0,h.q.he.2,ef]
                             ·linarith only[hg,z0x0,d0x0,d24x0,d25x0,d26x1,d26x3]
                            ·rcases splitMultiple53 h.hd (by decide) (20) with d26x0|d26x0
                             ·rcases h.bucket hg with d27x0|⟨d27x0,d27x1⟩|⟨d27x0,d27x1⟩|⟨d27x0,d27x1⟩
                              ·linarith only[z0x0,d27x0,d25x0,h.so,uv,h.q.hi,h.cz,z0x1,un,h.q.hc,h.q.hX,z0x2,ut,h.bi,d26x0,h.q.he.2]
                              ·linarith only[z0x0,d27x0,d27x1,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d24x0,ut,h.bi,h.q.he.2]
                              ·linarith only[z0x0,d27x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d24x0,d27x1,ut,h.bi,h.q.he.2]
                              ·linarith only[z0x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d24x0,ut,d27x0,d27x1,h.bi,h.q.he.2]
                             ·rcases step53 r (337) with d27x0|d27x0
                              ·rcases h.vCases with d28x0|⟨d28x0,d28x1,d28x2,d28x3,d28x4,d28x5⟩
                               ·linarith only[z0x0,d0x0,her,h.q.hi,h.cz,z0x1,h.q.ha,un,h.q.hX,z0x2,d26x0,ut,cm,h.bi,d28x0,h.q.he.2,ef]
                               ·linarith only[hg,z0x0,d0x0,d26x0,d27x0,d28x1,d28x3]
                              ·rcases splitMultiple53 h.hd (by decide) (21) with d28x0|d28x0
                               ·rcases h.bucket hg with d29x0|⟨d29x0,d29x1⟩|⟨d29x0,d29x1⟩|⟨d29x0,d29x1⟩
                                ·linarith only[z0x0,d29x0,d27x0,h.so,uv,h.q.hi,h.cz,z0x1,un,h.q.hc,h.q.hX,z0x2,ut,h.bi,d28x0,h.q.he.2]
                                ·linarith only[z0x0,d29x0,d29x1,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d26x0,ut,h.bi,h.q.he.2]
                                ·linarith only[z0x0,d29x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d26x0,d29x1,ut,h.bi,h.q.he.2]
                                ·linarith only[z0x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,d26x0,ut,d29x0,d29x1,h.bi,h.q.he.2]
                               ·rcases step53 r (353) with d29x0|d29x0
                                ·rcases h.vCases with d30x0|⟨d30x0,d30x1,d30x2,d30x3,d30x4,d30x5⟩
                                 ·linarith only[z0x0,d0x0,her,h.q.hi,h.cz,z0x1,h.q.ha,un,h.q.hX,z0x2,d28x0,ut,cm,h.bi,d30x0,h.q.he.2,ef]
                                 ·linarith only[hg,z0x0,d0x0,d28x0,d29x0,d30x1,d30x3]
                                ·rcases splitMultiple53 h.hd (by decide) (22) with d30x0|d30x0
                                 ·linarith only[z0x0,d29x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,ut,cm,h.bi,d30x0,h.q.he.2]
                                 ·rcases step53 r (369) with d31x0|d31x0
                                  ·rcases h.vCases with d32x0|⟨d32x0,d32x1,d32x2,d32x3,d32x4,d32x5⟩
                                   ·linarith only[z0x0,d0x0,her,h.q.hi,h.cz,z0x1,h.q.ha,un,h.q.hX,z0x2,d30x0,ut,cm,h.bi,d32x0,h.q.he.2,ef]
                                   ·linarith only[hg,z0x0,d0x0,d30x0,d31x0,d32x1,d32x3]
                                  ·rcases splitMultiple53 h.hd (by decide) (23) with d32x0|d32x0
                                   ·linarith only[z0x0,d31x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,ut,cm,h.bi,d32x0,h.q.he.2]
                                   ·rcases step53 r (385) with d33x0|d33x0
                                    ·linarith only[z0x0,d0x0,h.so,av,h.q.hi,h.cz,z0x1,un,h.q.hc,h.q.hX,z0x2,d32x0,ut,h.bi,hg,d33x0,h.q.he.2]
                                    ·rcases splitMultiple53 h.hd (by decide) (24) with d34x0|d34x0
                                     ·linarith only[z0x0,d33x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hX,z0x2,ut,cm,h.bi,d34x0,h.q.he.2]
                                     ·linarith only[z0x0,d0x0,h.so,av,uv,h.q.hi,h.cz,z0x1,un,h.q.hc,h.q.hX,z0x2,d34x0,ut,h.bi,hg,h.q.he.2]
  ·linarith only[uv,h.q.hi,h.cz,un,hmin,h.q.hX,z0x1,ut,z0x0,h.q.hL,cm,h.bi,gr,h.q.he.2,ef,hw]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.so,av,uv,h.q.hi,h.cz,hL,un,h.q.hc,hmin,wax1,ut,hs,d0x0,hX,h.bi,hg,wax0,h.q.he.2]
    ·linarith only[hk,h.so,uv,h.q.hi,h.cz,hL,un,h.q.hc,hmin,wax1,ut,d0x0,xmu,h.bi,hg,wax0,h.q.he.2]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.so,av,uv,h.q.hi,h.cz,wax2,un,h.q.hc,hmin,wax3,wax1,ut,hs,d0x0,h.bi,hg,wax0,h.q.he.2]
    ·linarith only[hk,h.so,uv,h.q.hi,h.cz,un,h.q.hc,hmin,wax3,wax1,ut,d0x0,xmu,h.bi,hg,wax0,h.q.he.2]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.so,av,uv,h.q.hi,h.cz,un,h.q.hc,hmin,ut,hs,d0x0,wax3,lmu,h.bi,hg,wax2,wax0,h.q.he.2]
    ·linarith only[hk,h.so,uv,h.q.hi,h.cz,un,h.q.hc,hmin,ut,wax3,d0x0,xmu,lmu,h.bi,hg,wax0,h.q.he.2]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·linarith only[g0x0,hk,h.q.hi,h.cz,h.q.hr,un,h.q.hc,hmin,ut,wax1,wax0,wax2,h.bi,d0x0,re,d1x0]
     ·rcases step53 k (0) with d2x0|d2x0
      ·rcases step53 b (0) with d3x0|d3x0
       ·rcases step53 i (0) with d4x0|d4x0
        ·exfalso;linarith only[d1x0,h.so,h.b0,h.q.hv.1,d4x0,d2x0]
        ·linarith only[g0x0,hk,d4x0,h.so,h.cz,un,h.q.hc,hmin,ut,wax1,wax0,wax2,d3x0,d0x0,h.q.he.2,re]
       ·linarith only[g0x0,hk,d3x0,h.so,h.cz,un,h.q.hc,hmin,ut,wax1,wax0,wax2,h.bi,d0x0,h.q.he.2,re]
      ·linarith only[g0x0,hk,d2x0,d1x0,h.q.hi,h.cz,un,h.q.hc,hmin,ut,wax1,wax0,wax2,h.bi,d0x0,h.q.he.2]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,vr,d1x0]
     ·rcases step53 k (2) with d2x0|d2x0
      ·exfalso;linarith only[d0x0,hk,ie,h.q.hi,d0x3,d1x0,d2x0]
      ·linarith only[g0x0,d0x0,hk,d2x0,h.q.hi,h.cz,h.q.hc,h.pay.pole.1,hmin,d1x0,wax1,wax0,wax2,h.bi,d0x5,h.q.he.2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,y,h.so,av,uv,h.q.hi,h.cz,un,hmin,g0x0,ut,d0x0,hX,cm,xmu,lmu,h.bi,h.q.he.2]
   ·linarith only[hk,y,h.so,uv,h.q.hi,h.cz,un,hmin,g0x0,rv,ut,d0x0,cm,xmu,lmu,h.bi,h.q.he.2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hmin,hg]
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hmin,hg]
   ·linarith only[wax0,high.eq,h.so,hw,la,h.b0,h.cz,wax1,h.q.hv.1,un,h.q.hc,hmin,h.q.hX,wax2,ut,hg,h.q.he.2]
   ·linarith only[wax0,high.eq,h.so,uv,la,h.q.hi,h.cz,un,h.q.hc,hmin,h.q.hX,wax1,ut,h.q.hL,h.bi,hg,h.q.he.2]
   ·rcases splitMultiple53 hgap (by decide) (12) with d0x0|d0x0
    ·linarith only[wax0,high.eq,h.so,d0x0,uv,h.q.hi,h.cz,wax1,un,h.q.hc,hmin,wax3,ut,wax2,h.bi,hg,h.q.he.2]
    ·rcases splitMultiple53 h.hd (by decide) (8) with d1x0|d1x0
     ·linarith only[wax0,g0x0,high.eq,av,la,h.q.hi,h.b0,h.cz,wax1,un,h.q.hc,wax3,ut,d0x0,wax2,d1x0,h.q.he.2]
     ·rcases splitMultiple53 hgre (by decide) (-30) with d2x0|d2x0
      ·rcases splitMultiple53 hrp (by decide) (-15) with d3x0|d3x0
       ·rcases splitMultiple53 h.hd (by decide) (9) with d4x0|d4x0
        ·exfalso;linarith only[high.eq,g0x0,d2x0,d3x0,d4x0]
        ·rcases splitMultiple53 hgre (by decide) (-33) with d5x0|d5x0
         ·rcases splitMultiple53 hkpe (by decide) (25) with d6x0|d6x0
          ·linarith only[wax0,g0x0,high.eq,d6x0,h.so,d5x0,ie,h.b0,h.cz,wax1,un,h.q.hc,wax3,d4x0,ut,wax2,h.bi]
          ·rcases splitMultiple53 h.hd (by decide) (10) with d7x0|d7x0
           ·linarith only[wax0,g0x0,high.eq,h.so,uv,h.q.hi,h.cz,wax1,un,h.q.hc,wax3,ut,d6x0,wax2,h.bi,d7x0,h.q.he.2]
           ·rcases splitMultiple53 hgap (by decide) (17) with d8x0|d8x0
            ·linarith only[wax0,high.eq,h.so,d8x0,uv,h.q.hi,h.cz,wax1,un,h.q.hc,wax3,d7x0,ut,wax2,h.bi,hg,h.q.he.2]
            ·rcases splitMultiple53 hkpe (by decide) (28) with d9x0|d9x0
             ·linarith only[wax0,high.eq,d9x0,av,la,h.b0,h.cz,wax1,un,h.q.hc,wax3,ut,d8x0,wax2,h.bi,hg,h.q.he.2]
             ·rcases splitMultiple53 h.hd (by decide) (11) with d10x0|d10x0
              ·exfalso;linarith only[wax0,d8x0,d9x0,h.q.he.2,d10x0]
              ·linarith only[wax0,high.eq,h.so,av,uv,h.q.hi,h.cz,wax1,un,h.q.hc,wax3,d10x0,ut,wax2,h.bi,hg,h.q.he.2]
         ·linarith only[wax0,high.eq,av,la,h.q.hi,h.b0,h.cz,wax1,un,h.q.hc,wax3,d4x0,d5x0,ut,wax2,hg,h.q.he.2]
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·linarith only[wax0,h.so,h.q.hi,h.cz,wax1,un,h.q.hc,wax3,d1x0,d3x0,ut,wax2,h.bi,hg,d4x0,h.q.he.2]
        ·linarith only[wax0,g0x0,d4x1,d4x0,high.eq,d2x0,ie,h.q.hi,h.cz,wax1,h.q.hc,h.pay.pole.1,wax3,d3x0,wax2,h.bi,d4x5]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith only[wax0,high.eq,h.so,la,h.q.hi,h.cz,wax1,un,h.q.hc,wax3,d1x0,ut,wax2,h.bi,hg,d3x0,h.q.he.2]
       ·exfalso;linarith only[wax0,high.eq,d3x1,d3x3,d1x0,d2x0,h.q.he.2,hg]
   ·linarith only[wax0,high.eq,h.so,uv,la,h.q.hi,h.cz,wax1,un,h.q.hc,hmin,wax2,ut,h.q.hL,h.bi,hg,h.q.he.2]
   ·linarith only[wax0,g0x0,uv,h.q.hi,h.cz,wax1,un,h.q.hc,hmin,h.q.hX,wax2,ut,high.w5,h.bi,h.q.he.2,high.w2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[g0x0,ie,uv,h.q.hi,h.cz,h.q.hc,hmin,d0x0,h.q.hX,wax1,high.w5,wax0,h.q.hL,h.bi,h.q.he.2,high.w2]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[g0x0,high.eq,lm,h.q.hi,h.cz,h.q.ha,h.q.hc,h.pay.pole.1,hmin,h.q.hX,wax1,ut,wax0,h.q.hL,d0x2,h.bi,d1x0]
      ·linarith only[g0x0,d1x1,d1x0,high.eq,h.q.hi,h.cz,h.q.hc,h.pay.pole.1,hmin,h.q.hX,wax1,wax0,h.q.hL,h.bi,d1x5,h.q.he.2,high.w2]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[g0x0,high.eq,lm,h.q.hi,h.cz,h.q.ha,h.q.hc,h.pay.pole.1,hmin,h.q.hX,wax1,ut,wax0,h.q.hL,h.bi,d1x0,h.q.he.2]
      ·exfalso;linarith only[d1x0,d1x1,h.q.hi,d0x2,h.q.he.2,high.w2]
     ·linarith only[g0x0,high.eq,lm,ie,h.q.hi,h.cz,h.q.hc,h.pay.pole.1,hmin,h.q.hX,wax1,ut,wax0,h.q.hL,d0x1,d0x2,h.bi]
     ·linarith only[g0x0,high.eq,lm,ie,h.q.hi,h.cz,h.q.hc,h.pay.pole.1,hmin,h.q.hX,wax1,ut,wax0,h.q.hL,d0x1,d0x2,h.bi]
    ·linarith only[g0x0,uv,h.q.hi,h.cz,un,h.q.hc,hmin,h.q.hX,wax1,ut,high.w5,ge8,h.q.hL,h.bi,h.q.he.2,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[g0x0,high.eq,g0x1,h.so,uv,la,h.q.hi,h.cz,un,hmin,h.q.hX,y,ut,d0x0,h.q.hL,h.bi,h.q.he.2]
   ·linarith only[d0x0,g0x0,high.eq,g0x1,h.so,uv,la,h.q.hi,h.cz,d0x1,un,hmin,h.q.hX,y,ut,h.bi,h.q.he.2]
   ·linarith only[g0x0,g0x1,uv,h.q.hi,h.cz,un,hmin,h.q.hX,y,d0x0,ut,high.w5,h.q.hL,h.bi,h.q.he.2,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[g0x0,high.eq,h.so,uv,la,h.q.hi,h.cz,un,hmin,h.q.hX,y,ut,d0x0,h.q.hL,cm,h.bi,h.q.he.2]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitMultiple53 hgap (by decide) (64) with d2x0|d2x0
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[d0x0,g0x0,lm,h.so,d2x0,av,h.q.hi,h.cz,d0x1,hmin,d3x0,y,d0x2,cm,h.bi,d1x0,h.q.he.2]
      ·rcases h.mains60 high with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·linarith only[d0x0,g0x0,lm,h.so,d2x0,av,h.q.hi,h.cz,d0x1,hmin,d4x0,y,d0x2,cm,h.bi,d3x0,d1x0]
       ·linarith only[d0x0,g0x0,lm,h.so,d2x0,h.q.hi,h.cz,d0x1,h.pay.pole.1,hmin,y,ut,d0x2,d4x2,cm,h.bi,d1x0]
       ·rcases step53 e (0) with d5x0|d5x0
        ·linarith only[h.q.hi,d1x0,d4x1,d5x0]
        ·linarith only[d0x0,g0x0,high.eq,d5x0,d2x0,h.q.hi,h.cz,d0x1,h.pay.pole.1,hmin,y,ut,d0x2,cm,h.bi,d3x0,d1x0]
       ·exfalso;linarith only[high.eq,lm,ie,h.q.hv.1,d4x1,d3x0]
       ·exfalso;linarith only[high.eq,lm,ie,h.q.hv.1,d4x1,d3x0]
      ·linarith only[d0x0,g0x0,high.eq,h.so,h.q.hi,h.cz,d0x1,h.pay.pole.1,hmin,d3x1,y,ut,d0x2,d3x2,cm,h.bi,d1x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·linarith only[ay,d3x1,d4x0]
       ·rcases splitMultiple53 htri (by decide) (1) with d5x0|d5x0
        ·linarith only[d0x0,g0x0,high.eq,h.so,h.cz,d0x1,h.q.hv.1,h.pay.pole.1,hmin,y,d4x0,ut,d0x2,d5x0,cm,ya,h.bi,h.q.he.2]
        ·linarith only[d0x0,g0x0,h.so,h.q.hi,h.cz,d0x1,h.pay.pole.1,hmin,y,d5x0,ut,d0x2,cm,h.bi,d1x0,h.q.he.2]
     ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
      ·exfalso;linarith only[high.eq,g0x0,lm,h.q.hv.2,h.q.hv.1,h.q.ha,d2x0,h.q.he.2,d3x0]
      ·rcases splitMultiple53 hgap (by decide) (72) with d4x0|d4x0
       ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·linarith only[d0x0,g0x0,lm,h.so,d4x0,av,h.q.hi,h.cz,d0x1,d5x0,y,d3x0,d0x2,cm,h.bi,d1x0,h.q.he.2]
        ·rcases h.mains60 high with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
         ·linarith only[d0x0,g0x0,lm,h.so,d4x0,av,h.q.hi,h.cz,d0x1,d6x0,y,d3x0,d0x2,cm,h.bi,d5x0,d1x0]
         ·linarith only[d0x0,g0x0,lm,h.so,d4x0,h.q.hi,h.cz,d0x1,h.pay.pole.1,y,d3x0,ut,d0x2,d6x2,cm,h.bi,d1x0]
         ·linarith only[d0x0,g0x0,high.eq,d4x0,h.q.hi,h.cz,d0x1,h.pay.pole.1,d6x1,y,d3x0,ut,d0x2,cm,h.bi,d5x0,d1x0]
         ·exfalso;linarith only[high.eq,lm,ie,h.q.hv.1,d6x1,d5x0]
         ·exfalso;linarith only[high.eq,lm,ie,h.q.hv.1,d6x1,d5x0]
        ·linarith only[d0x0,g0x0,high.eq,h.so,h.q.hi,h.cz,d0x1,h.pay.pole.1,d5x1,y,d3x0,ut,d0x2,d5x2,cm,h.bi,d1x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·linarith only[ay,d5x1,d6x0]
         ·rcases splitMultiple53 htri (by decide) (1) with d7x0|d7x0
          ·linarith only[d0x0,g0x0,high.eq,h.so,h.cz,d0x1,h.q.hv.1,h.pay.pole.1,y,d3x0,d6x0,ut,d0x2,d7x0,cm,ya,h.bi,h.q.he.2]
          ·linarith only[d0x0,g0x0,h.so,h.q.hi,h.cz,d0x1,h.pay.pole.1,y,d3x0,d7x0,ut,d0x2,cm,h.bi,d1x0,h.q.he.2]
       ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
        ·exfalso;linarith only[high.eq,g0x0,lm,h.q.hv.2,h.q.hv.1,h.q.ha,d4x0,h.q.he.2,d5x0]
        ·rcases splitMultiple53 hgap (by decide) (80) with d6x0|d6x0
         ·rcases h.highCash64 high with ⟨d7x0,d7x1⟩|d7x0|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩
          ·linarith only[d0x0,g0x0,lm,h.so,d6x0,av,h.q.hi,h.cz,d0x1,d7x0,y,d5x0,d0x2,cm,h.bi,d1x0,h.q.he.2]
          ·rcases h.mains60 high with ⟨d8x0,d8x1⟩|⟨d8x0,d8x1,d8x2,d8x3⟩|⟨d8x0,d8x1,d8x2,d8x3⟩|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
           ·linarith only[d0x0,g0x0,lm,h.so,d6x0,av,h.q.hi,h.cz,d0x1,d8x0,y,d5x0,d0x2,cm,h.bi,d7x0,d1x0]
           ·linarith only[d0x0,g0x0,lm,h.so,d6x0,h.q.hi,h.cz,d0x1,h.pay.pole.1,y,d5x0,ut,d0x2,d8x2,cm,h.bi,d1x0]
           ·linarith only[d0x0,g0x0,high.eq,d6x0,h.q.hi,h.cz,d0x1,h.pay.pole.1,d8x1,y,d5x0,ut,d0x2,cm,h.bi,d7x0,d1x0]
           ·exfalso;linarith only[high.eq,lm,ie,h.q.hv.1,d8x1,d7x0]
           ·exfalso;linarith only[high.eq,lm,ie,h.q.hv.1,d8x1,d7x0]
          ·linarith only[d0x0,g0x0,high.eq,h.so,h.q.hi,h.cz,d0x1,h.pay.pole.1,d7x1,y,d5x0,ut,d0x2,d7x2,cm,h.bi,d1x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
           ·linarith only[ay,d7x1,d8x0]
           ·rcases splitMultiple53 htri (by decide) (1) with d9x0|d9x0
            ·linarith only[d0x0,g0x0,high.eq,h.so,h.cz,d0x1,h.q.hv.1,h.pay.pole.1,y,d5x0,d8x0,ut,d0x2,d9x0,cm,ya,h.bi,h.q.he.2]
            ·linarith only[d0x0,g0x0,h.so,h.q.hi,h.cz,d0x1,h.pay.pole.1,y,d5x0,d9x0,ut,d0x2,cm,h.bi,d1x0,h.q.he.2]
         ·rcases splitMultiple53 h.hd (by decide) (10) with d7x0|d7x0
          ·exfalso;linarith only[high.eq,g0x0,lm,h.q.hv.2,h.q.hv.1,h.q.ha,d6x0,h.q.he.2,d7x0]
          ·rcases splitMultiple53 hgap (by decide) (88) with d8x0|d8x0
           ·rcases h.highCash64 high with ⟨d9x0,d9x1⟩|d9x0|⟨d9x0,d9x1,d9x2,d9x3⟩|⟨d9x0,d9x1,d9x2,d9x3⟩
            ·linarith only[d0x0,g0x0,lm,h.so,d8x0,av,h.q.hi,h.cz,d0x1,d9x0,y,d7x0,d0x2,cm,h.bi,d1x0,h.q.he.2]
            ·linarith only[d0x0,g0x0,lm,h.so,d8x0,h.q.hi,h.cz,d0x1,un,y,d7x0,ut,d0x2,cm,h.bi,d9x0,d1x0]
            ·linarith only[d0x0,g0x0,high.eq,h.so,h.q.hi,h.cz,d0x1,h.pay.pole.1,d9x1,y,d7x0,ut,d0x2,d9x2,cm,h.bi,d1x0]
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d10x0|d10x0
             ·linarith only[ay,d9x1,d10x0]
             ·rcases splitMultiple53 htri (by decide) (1) with d11x0|d11x0
              ·linarith only[d0x0,g0x0,high.eq,h.so,h.cz,d0x1,h.q.hv.1,h.pay.pole.1,y,d7x0,d10x0,ut,d0x2,d11x0,cm,ya,h.bi,h.q.he.2]
              ·linarith only[d0x0,g0x0,h.so,h.q.hi,h.cz,d0x1,h.pay.pole.1,y,d7x0,d11x0,ut,d0x2,cm,h.bi,d1x0,h.q.he.2]
           ·rcases splitMultiple53 h.hd (by decide) (11) with d9x0|d9x0
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,d8x0,d9x0]
            ·rcases splitMultiple53 hgap (by decide) (96) with d10x0|d10x0
             ·rcases h.highCash64 high with ⟨d11x0,d11x1⟩|d11x0|⟨d11x0,d11x1,d11x2,d11x3⟩|⟨d11x0,d11x1,d11x2,d11x3⟩
              ·linarith only[d0x0,g0x0,lm,h.so,d10x0,av,h.q.hi,h.cz,d0x1,d11x0,y,d9x0,d0x2,cm,h.bi,d1x0,h.q.he.2]
              ·linarith only[d0x0,g0x0,lm,h.so,d10x0,h.q.hi,h.cz,d0x1,un,y,d9x0,ut,d0x2,cm,h.bi,d11x0,d1x0]
              ·linarith only[d0x0,g0x0,high.eq,h.so,h.q.hi,h.cz,d0x1,h.pay.pole.1,d11x1,y,d9x0,ut,d0x2,d11x2,cm,h.bi,d1x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d12x0|d12x0
               ·linarith only[ay,d11x1,d12x0]
               ·rcases splitMultiple53 htri (by decide) (1) with d13x0|d13x0
                ·linarith only[d0x0,g0x0,high.eq,h.so,h.cz,d0x1,h.q.hv.1,h.pay.pole.1,y,d9x0,d12x0,ut,d0x2,d13x0,cm,ya,h.bi,h.q.he.2]
                ·linarith only[d0x0,g0x0,h.so,h.q.hi,h.cz,d0x1,h.pay.pole.1,y,d9x0,d13x0,ut,d0x2,cm,h.bi,d1x0,h.q.he.2]
             ·rcases splitMultiple53 h.hd (by decide) (12) with d11x0|d11x0
              ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,d10x0,d11x0]
              ·rcases splitMultiple53 hgap (by decide) (104) with d12x0|d12x0
               ·rcases h.highCash64 high with ⟨d13x0,d13x1⟩|d13x0|⟨d13x0,d13x1,d13x2,d13x3⟩|⟨d13x0,d13x1,d13x2,d13x3⟩
                ·linarith only[d0x0,g0x0,lm,h.so,d12x0,av,h.q.hi,h.cz,d0x1,d13x0,y,d11x0,d0x2,cm,h.bi,d1x0,h.q.he.2]
                ·linarith only[d0x0,g0x0,lm,h.so,d12x0,h.q.hi,h.cz,d0x1,un,y,d11x0,ut,d0x2,cm,h.bi,d13x0,d1x0]
                ·linarith only[d0x0,g0x0,high.eq,h.so,h.q.hi,h.cz,d0x1,h.pay.pole.1,d13x1,y,d11x0,ut,d0x2,d13x2,cm,h.bi,d1x0]
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d14x0|d14x0
                 ·linarith only[ay,d13x1,d14x0]
                 ·rcases splitMultiple53 htri (by decide) (1) with d15x0|d15x0
                  ·linarith only[d0x0,g0x0,high.eq,h.so,h.cz,d0x1,h.q.hv.1,h.pay.pole.1,y,d11x0,d14x0,ut,d0x2,d15x0,cm,ya,h.bi,h.q.he.2]
                  ·linarith only[d0x0,g0x0,h.so,h.q.hi,h.cz,d0x1,h.pay.pole.1,y,d11x0,d15x0,ut,d0x2,cm,h.bi,d1x0,h.q.he.2]
               ·rcases splitMultiple53 h.hd (by decide) (13) with d13x0|d13x0
                ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,d12x0,d13x0]
                ·rcases splitMultiple53 hgap (by decide) (112) with d14x0|d14x0
                 ·rcases h.highCash64 high with ⟨d15x0,d15x1⟩|d15x0|⟨d15x0,d15x1,d15x2,d15x3⟩|⟨d15x0,d15x1,d15x2,d15x3⟩
                  ·linarith only[d0x0,g0x0,lm,h.so,d14x0,av,h.q.hi,h.cz,d0x1,d15x0,y,d13x0,d0x2,cm,h.bi,d1x0,h.q.he.2]
                  ·linarith only[d0x0,g0x0,lm,h.so,d14x0,h.q.hi,h.cz,d0x1,un,y,d13x0,ut,d0x2,cm,h.bi,d15x0,d1x0]
                  ·linarith only[d0x0,g0x0,high.eq,h.so,h.q.hi,h.cz,d0x1,h.pay.pole.1,d15x1,y,d13x0,ut,d0x2,d15x2,cm,h.bi,d1x0]
                  ·linarith only[d0x0,g0x0,high.eq,h.so,h.q.hi,h.cz,d0x1,h.pay.pole.1,d15x1,y,d13x0,ut,d0x2,cm,h.bi,d1x0,h.q.he.2]
                 ·rcases splitMultiple53 h.hd (by decide) (14) with d15x0|d15x0
                  ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,d14x0,d15x0]
                  ·rcases splitMultiple53 hgap (by decide) (120) with d16x0|d16x0
                   ·rcases h.highCash64 high with ⟨d17x0,d17x1⟩|d17x0|⟨d17x0,d17x1,d17x2,d17x3⟩|⟨d17x0,d17x1,d17x2,d17x3⟩
                    ·linarith only[d0x0,g0x0,lm,h.so,d16x0,av,h.q.hi,h.cz,d0x1,d17x0,y,d15x0,d0x2,cm,h.bi,d1x0,h.q.he.2]
                    ·linarith only[d0x0,g0x0,lm,h.so,d16x0,h.q.hi,h.cz,d0x1,un,y,d15x0,ut,d0x2,cm,h.bi,d17x0,d1x0]
                    ·linarith only[d0x0,g0x0,high.eq,h.so,h.q.hi,h.cz,d0x1,h.pay.pole.1,d17x1,y,d15x0,ut,d0x2,d17x2,cm,h.bi,d1x0]
                    ·linarith only[d0x0,g0x0,high.eq,h.so,h.q.hi,h.cz,d0x1,h.pay.pole.1,d17x1,y,d15x0,ut,d0x2,cm,h.bi,d1x0,h.q.he.2]
                   ·rcases splitMultiple53 h.hd (by decide) (15) with d17x0|d17x0
                    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,d16x0,d17x0]
                    ·rcases splitMultiple53 hgap (by decide) (128) with d18x0|d18x0
                     ·rcases h.highCash64 high with ⟨d19x0,d19x1⟩|d19x0|⟨d19x0,d19x1,d19x2,d19x3⟩|⟨d19x0,d19x1,d19x2,d19x3⟩
                      ·linarith only[d0x0,g0x0,lm,h.so,d18x0,av,h.q.hi,h.cz,d0x1,d19x0,y,d17x0,d0x2,cm,h.bi,d1x0,h.q.he.2]
                      ·linarith only[d0x0,g0x0,lm,h.so,d18x0,h.q.hi,h.cz,d0x1,un,y,d17x0,ut,d0x2,cm,h.bi,d19x0,d1x0]
                      ·linarith only[d0x0,g0x0,high.eq,h.so,h.q.hi,h.cz,d0x1,h.pay.pole.1,d19x1,y,d17x0,ut,d0x2,d19x2,cm,h.bi,d1x0]
                      ·linarith only[d0x0,g0x0,high.eq,h.so,h.q.hi,h.cz,d0x1,h.pay.pole.1,d19x1,y,d17x0,ut,d0x2,cm,h.bi,d1x0,h.q.he.2]
                     ·rcases splitMultiple53 h.hd (by decide) (16) with d19x0|d19x0
                      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,d18x0,d19x0]
                      ·rcases splitMultiple53 hkpe (by decide) (136) with d20x0|d20x0
                       ·linarith only[d0x0,g0x0,lm,d20x0,la,yn,h.q.hi,h.cz,d0x1,un,y,d19x0,ut,d0x2,cm,ya,h.bi,d1x0]
                       ·rcases splitMultiple53 h.hd (by decide) (17) with d21x0|d21x0
                        ·linarith only[d0x0,g0x0,lm,h.so,h.q.hi,h.cz,d0x1,un,y,g0x1,ut,d20x0,d0x2,h.bi,d21x0,d1x0,h.q.he.2]
                        ·rcases splitMultiple53 hgap (by decide) (144) with d22x0|d22x0
                         ·linarith only[d0x0,g0x0,lm,h.so,d22x0,h.q.hi,h.cz,d0x1,un,y,d21x0,ut,d0x2,cm,h.bi,d1x0,h.q.he.2]
                         ·rcases splitMultiple53 h.hd (by decide) (18) with d23x0|d23x0
                          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,d22x0,d23x0]
                          ·rcases splitMultiple53 hgap (by decide) (152) with d24x0|d24x0
                           ·linarith only[d0x0,g0x0,lm,h.so,d24x0,h.q.hi,h.cz,d0x1,un,y,d23x0,ut,d0x2,cm,h.bi,d1x0,h.q.he.2]
                           ·rcases splitMultiple53 h.hd (by decide) (19) with d25x0|d25x0
                            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,d24x0,d25x0]
                            ·rcases splitMultiple53 hkpe (by decide) (160) with d26x0|d26x0
                             ·linarith only[d0x0,g0x0,lm,d26x0,la,yn,h.q.hi,h.cz,d0x1,un,y,d25x0,ut,d0x2,cm,ya,h.bi,d1x0]
                             ·rcases splitMultiple53 h.hd (by decide) (20) with d27x0|d27x0
                              ·linarith only[d0x0,g0x0,lm,h.so,h.q.hi,h.cz,d0x1,un,y,g0x1,ut,d26x0,d0x2,h.bi,d27x0,d1x0,h.q.he.2]
                              ·linarith only[d0x0,g0x0,high.eq,lm,la,h.q.hi,h.cz,d0x1,un,y,d27x0,ut,d0x2,cm,h.bi,d1x0,h.q.he.2]
    ·rcases splitMultiple53 hgap (by decide) (63) with d2x0|d2x0
     ·linarith only[d0x0,g0x0,d1x1,d1x0,high.eq,d2x0,ie,h.q.hi,h.cz,d0x1,h.pay.pole.1,hmin,y,d0x2,cm,h.bi,d1x5]
     ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
      ·exfalso;linarith only[d1x0,high.eq,g0x0,d1x1,h.q.hv.2,d2x0,h.q.he.2,high.w2,d3x0]
      ·rcases splitMultiple53 hgap (by decide) (71) with d4x0|d4x0
       ·linarith only[d0x0,g0x0,d1x1,d1x0,high.eq,d4x0,ie,h.q.hi,h.cz,d0x1,h.pay.pole.1,y,d3x0,d0x2,cm,h.bi,d1x5]
       ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
        ·exfalso;linarith only[d1x0,high.eq,g0x0,d1x1,h.q.hv.2,d4x0,h.q.he.2,high.w2,d5x0]
        ·rcases splitMultiple53 hgap (by decide) (79) with d6x0|d6x0
         ·linarith only[d0x0,g0x0,d1x1,d1x0,high.eq,d6x0,ie,h.q.hi,h.cz,d0x1,h.pay.pole.1,y,d5x0,d0x2,cm,h.bi,d1x5]
         ·rcases splitMultiple53 h.hd (by decide) (10) with d7x0|d7x0
          ·exfalso;linarith only[d1x0,high.eq,g0x0,d1x1,h.q.hv.2,d6x0,h.q.he.2,high.w2,d7x0]
          ·rcases splitMultiple53 hgap (by decide) (87) with d8x0|d8x0
           ·linarith only[d0x0,g0x0,d1x1,d1x0,high.eq,d8x0,ie,h.q.hi,h.cz,d0x1,h.pay.pole.1,y,d7x0,d0x2,cm,h.bi,d1x5]
           ·rcases splitMultiple53 h.hd (by decide) (11) with d9x0|d9x0
            ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d1x0,d1x1,d8x0,d9x0]
            ·rcases splitMultiple53 hgap (by decide) (95) with d10x0|d10x0
             ·linarith only[d0x0,g0x0,d1x1,d1x0,high.eq,d10x0,ie,h.q.hi,h.cz,d0x1,h.pay.pole.1,y,d9x0,d0x2,cm,h.bi,d1x5]
             ·rcases splitMultiple53 h.hd (by decide) (12) with d11x0|d11x0
              ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d1x0,d1x1,d10x0,d11x0]
              ·rcases splitMultiple53 hgap (by decide) (103) with d12x0|d12x0
               ·linarith only[d0x0,g0x0,d1x1,d1x0,high.eq,d12x0,ie,h.q.hi,h.cz,d0x1,h.pay.pole.1,y,d11x0,d0x2,cm,h.bi,d1x5]
               ·rcases splitMultiple53 h.hd (by decide) (13) with d13x0|d13x0
                ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d1x0,d1x1,d12x0,d13x0]
                ·rcases splitMultiple53 hgap (by decide) (111) with d14x0|d14x0
                 ·linarith only[d0x0,g0x0,d1x1,d1x0,high.eq,d14x0,ie,h.q.hi,h.cz,d0x1,h.pay.pole.1,y,d13x0,d0x2,cm,h.bi,d1x5]
                 ·rcases splitMultiple53 h.hd (by decide) (14) with d15x0|d15x0
                  ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d1x0,d1x1,d14x0,d15x0]
                  ·rcases splitMultiple53 hgap (by decide) (119) with d16x0|d16x0
                   ·linarith only[d0x0,g0x0,d1x1,d1x0,high.eq,d16x0,ie,h.q.hi,h.cz,d0x1,h.pay.pole.1,y,d15x0,d0x2,cm,h.bi,d1x5]
                   ·rcases splitMultiple53 h.hd (by decide) (15) with d17x0|d17x0
                    ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d1x0,d1x1,d16x0,d17x0]
                    ·rcases splitMultiple53 hgap (by decide) (127) with d18x0|d18x0
                     ·linarith only[d0x0,g0x0,d1x1,d1x0,high.eq,d18x0,ie,h.q.hi,h.cz,d0x1,h.pay.pole.1,y,d17x0,d0x2,cm,h.bi,d1x5]
                     ·rcases splitMultiple53 h.hd (by decide) (16) with d19x0|d19x0
                      ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d1x0,d1x1,d18x0,d19x0]
                      ·rcases splitMultiple53 hrp (by decide) (-136) with d20x0|d20x0
                       ·rcases splitMultiple53 h.hd (by decide) (17) with d21x0|d21x0
                        ·exfalso;linarith only[d1x0,high.eq,g0x0,d1x1,h.q.hv.2,d20x0,h.q.he.2,high.w2,d21x0]
                        ·rcases splitMultiple53 hrp (by decide) (-144) with d22x0|d22x0
                         ·rcases splitMultiple53 h.hd (by decide) (18) with d23x0|d23x0
                          ·exfalso;linarith only[d1x0,high.eq,g0x0,d1x1,h.q.hv.2,d22x0,h.q.he.2,high.w2,d23x0]
                          ·rcases splitMultiple53 hrp (by decide) (-152) with d24x0|d24x0
                           ·rcases splitMultiple53 h.hd (by decide) (19) with d25x0|d25x0
                            ·exfalso;linarith only[d1x0,high.eq,g0x0,d1x1,h.q.hv.2,d24x0,h.q.he.2,high.w2,d25x0]
                            ·rcases splitMultiple53 hrp (by decide) (-160) with d26x0|d26x0
                             ·rcases splitMultiple53 h.hd (by decide) (20) with d27x0|d27x0
                              ·exfalso;linarith only[d1x0,high.eq,g0x0,d1x1,h.q.hv.2,d26x0,h.q.he.2,high.w2,d27x0]
                              ·rcases splitMultiple53 hrp (by decide) (-168) with d28x0|d28x0
                               ·rcases splitMultiple53 h.hd (by decide) (21) with d29x0|d29x0
                                ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d1x0,d1x1,d28x0,d29x0]
                                ·rcases splitMultiple53 hrp (by decide) (-176) with d30x0|d30x0
                                 ·rcases splitMultiple53 h.hd (by decide) (22) with d31x0|d31x0
                                  ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d1x0,d1x1,d30x0,d31x0]
                                  ·rcases splitMultiple53 hrp (by decide) (-184) with d32x0|d32x0
                                   ·rcases splitMultiple53 h.hd (by decide) (23) with d33x0|d33x0
                                    ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d1x0,d1x1,d32x0,d33x0]
                                    ·rcases splitMultiple53 hrp (by decide) (-192) with d34x0|d34x0
                                     ·rcases splitMultiple53 h.hd (by decide) (24) with d35x0|d35x0
                                      ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d1x0,d1x1,d34x0,d35x0]
                                      ·linarith only[d0x0,g0x0,d1x1,d1x0,high.eq,h.q.hi,h.cz,d0x1,h.pay.pole.1,y,d35x0,d0x2,cm,h.bi,d1x5,h.q.he.2,high.w2]
                                     ·linarith only[d0x0,g0x0,d1x1,d1x0,high.eq,ie,h.q.hi,h.cz,d0x1,h.pay.pole.1,y,d33x0,d34x0,d0x2,cm,h.bi,d1x5]
                                   ·linarith only[d0x0,g0x0,d1x1,d1x0,high.eq,ie,h.q.hi,h.cz,d0x1,h.pay.pole.1,y,d31x0,d32x0,d0x2,cm,h.bi,d1x5]
                                 ·linarith only[d0x0,g0x0,d1x1,d1x0,high.eq,ie,h.q.hi,h.cz,d0x1,h.pay.pole.1,y,d29x0,d30x0,d0x2,cm,h.bi,d1x5]
                               ·linarith only[d0x0,g0x0,d1x1,d1x0,high.eq,ie,h.q.hi,h.cz,d0x1,h.pay.pole.1,y,d27x0,d28x0,d0x2,cm,h.bi,d1x5]
                             ·linarith only[d0x0,g0x0,d1x1,d1x0,high.eq,ie,h.q.hi,h.cz,d0x1,h.pay.pole.1,y,d25x0,d26x0,d0x2,cm,h.bi,d1x5]
                           ·linarith only[d0x0,g0x0,d1x1,d1x0,high.eq,ie,h.q.hi,h.cz,d0x1,h.pay.pole.1,y,d23x0,d24x0,d0x2,cm,h.bi,d1x5]
                         ·linarith only[d0x0,g0x0,d1x1,d1x0,high.eq,ie,h.q.hi,h.cz,d0x1,h.pay.pole.1,y,d21x0,d22x0,d0x2,cm,h.bi,d1x5]
                       ·linarith only[d0x0,g0x0,d1x1,d1x0,high.eq,ie,h.q.hi,h.cz,d0x1,h.pay.pole.1,y,d19x0,d20x0,d0x2,cm,h.bi,d1x5]
   ·linarith only[g0x0,uv,h.q.hi,h.cz,un,hmin,h.q.hX,y,d0x0,ut,high.w5,h.q.hL,cm,h.bi,h.q.he.2,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.eq,h.so,uv,la,h.q.hi,h.cz,un,hmin,h.q.hX,y,ut,g0x1,h.q.hL,cm,h.bi,h.q.he.2,high.w2]

theorem certF128fresh428 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨31253521,15626886,-24569925,5493721,6791841,-12284962,-2111486,0,2125247,50,0,5000000000,-4785072,20,310782,0,118067⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[t0,ezr,erz,h.q.hi,h.cz,l0,y0,h.q.hv.1,un,h.q.hc,kz,ut,h.bi]
  ·linarith only[ezr,erz,h.q.hi,h.cz,h.q.hr,un,h.q.he.1,h.q.hc,hmin,y0,ut,h.q.hL,h.bi,t0]
  ·have tf:4*(k-r+w)≤ -H:=by omega
   rcases splitMultiple53 hwke (by decide) (-1) with d0x0|d0x0
   ·exfalso;linarith only[ez,kwz,h.q.hv.1,d0x0]
   ·linarith only[ez,kwz,h.q.hi,h.cz,un,h.q.hc,hmin,y0,d0x0,kz,ut,tf,h.q.hL,h.bi]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[h.so,d1x0,av,uv,h.q.hi,h.cz,un,h.q.hc,hmin,ut,h.q.hL,z0x1,d0x0,h.bi,hg,h.q.he.2]
    ·linarith only[h.so,uv,h.q.hi,h.cz,un,h.q.hc,hmin,ut,z0x0,h.q.hL,d1x0,z0x1,h.bi,hg,h.q.he.2]
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[h.so,d1x0,av,uv,h.q.hi,h.cz,un,h.q.hc,hmin,ut,z0x0,h.q.hL,z0x1,h.bi,hg,h.q.he.2]
    ·linarith only[h.so,uv,h.q.hi,h.cz,un,h.q.hc,hmin,ut,z0x0,h.q.hL,d1x0,z0x1,h.bi,hg,h.q.he.2]
  ·linarith only[h.so,her,uv,z0x0,h.q.hi,h.cz,un,hmin,z0x1,ut,h.q.hL,cm,h.bi,gr,h.q.he.2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.so,av,uv,h.q.hi,h.cz,hL,un,h.q.hc,hmin,wax1,ut,d0x0,h.bi,hg,wax0,h.q.he.2]
    ·linarith only[hk,h.so,uv,h.q.hi,h.cz,hL,un,h.q.hc,hmin,wax1,ut,d0x0,h.bi,hg,wax0,h.q.he.2]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.so,av,uv,h.q.hi,h.cz,un,h.q.hc,hmin,wax3,wax1,ut,d0x0,h.bi,hg,wax0,h.q.he.2]
    ·linarith only[hk,h.so,uv,h.q.hi,h.cz,un,h.q.hc,hmin,wax3,wax1,ut,d0x0,h.bi,hg,wax0,h.q.he.2]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.so,av,uv,h.q.hi,h.cz,un,h.q.hc,hmin,ut,d0x0,wax3,lmu,h.bi,hg,wax0,h.q.he.2]
    ·rcases splitGap53 h.q.hp (by decide) (31) with d1x0|d1x0
     ·linarith only[hk,h.so,h.q.hv.2,h.cz,un,h.q.hc,hmin,ut,wax3,d0x0,lmu,d1x0,h.bi,hg,wax0,h.q.he.2]
     ·rcases splitMultiple53 h.hd (by decide) (8) with d2x0|d2x0
      ·linarith only[g0x0,hk,h.so,uv,h.q.hi,h.cz,un,h.q.hc,d1x0,wax1,ut,wax3,h.bi,d2x0,h.q.he.2]
      ·rcases splitGap53 h.q.hp (by decide) (35) with d3x0|d3x0
       ·linarith only[hk,h.so,h.q.hv.2,h.cz,un,h.q.hc,d2x0,ut,wax3,d0x0,lmu,d3x0,h.bi,hg,wax0,h.q.he.2]
       ·rcases splitMultiple53 h.hd (by decide) (9) with d4x0|d4x0
        ·linarith only[g0x0,hk,h.so,uv,h.q.hi,h.cz,un,h.q.hc,d3x0,wax1,ut,wax3,h.bi,d4x0,h.q.he.2]
        ·rcases splitGap53 h.q.hp (by decide) (39) with d5x0|d5x0
         ·linarith only[hk,h.so,h.q.hv.2,h.cz,un,h.q.hc,d4x0,ut,wax3,d0x0,lmu,d5x0,h.bi,hg,wax0,h.q.he.2]
         ·rcases splitMultiple53 h.hd (by decide) (10) with d6x0|d6x0
          ·linarith only[g0x0,hk,h.so,uv,h.q.hi,h.cz,un,h.q.hc,d5x0,wax1,ut,wax3,h.bi,d6x0,h.q.he.2]
          ·linarith only[hk,h.so,uv,h.q.hi,h.cz,un,h.q.hc,d6x0,ut,wax3,d0x0,lmu,h.bi,hg,wax0,h.q.he.2]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·linarith only[g0x0,hk,h.q.hi,h.cz,h.q.hr,un,h.q.hc,hmin,ut,wax2,wax0,h.bi,d0x0,re,d1x0]
     ·rcases step53 k (0) with d2x0|d2x0
      ·linarith only[g0x0,d1x0,h.so,h.cz,h.q.hv.1,un,h.q.hc,hmin,ut,wax2,wax0,h.bi,d2x0,h.q.he.2,re]
      ·linarith only[g0x0,hk,d2x0,d1x0,h.q.hi,h.cz,un,h.q.hc,hmin,ut,wax2,wax0,h.bi,d0x0,h.q.he.2]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,vr,d1x0]
     ·rcases step53 k (2) with d2x0|d2x0
      ·exfalso;linarith only[d0x0,hk,ie,h.q.hi,d0x3,d1x0,d2x0]
      ·linarith only[g0x0,d0x0,hk,d2x0,h.q.hi,h.cz,h.q.hc,h.pay.pole.1,hmin,d1x0,wax2,wax0,h.bi,d0x5,h.q.he.2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[y,h.so,av,uv,h.q.hi,h.cz,un,hmin,g0x0,rv,ut,hs,d0x0,cm,lmu,h.bi,h.q.he.2]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[hk,y,h.so,uv,h.q.hi,h.cz,un,hmin,g0x0,ut,d0x0,cm,lmu,h.bi,d1x0,h.q.he.2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[hmin,g0x0,d2x0]
     ·linarith only[hk,d2x1,y,h.so,ue,h.q.hi,h.cz,un,hmin,g0x0,rv,ut,d1x0,d1x1,h.bi,h.q.he.2]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·linarith only[d2x0,hk,y,h.q.hi,h.cz,un,hmin,ut,d1x0,d1x1,d0x0,cm,h.bi,d3x0,re,d4x0]
       ·rcases step53 k (0) with d5x0|d5x0
        ·linarith only[d2x0,d4x0,y,h.so,h.cz,h.q.hv.1,un,hmin,ut,d1x0,d1x1,cm,h.bi,d5x0,h.q.he.2,re]
        ·linarith only[d2x0,hk,d5x0,d4x0,y,h.q.hi,h.cz,un,hmin,ut,d1x0,d1x1,cm,h.bi,d3x0,h.q.he.2]
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·linarith only[h.q.he.2,vr,d4x0]
       ·rcases step53 k (2) with d5x0|d5x0
        ·exfalso;linarith only[d3x0,hk,ie,h.q.hi,d3x3,d4x0,d5x0]
        ·linarith only[d2x0,d3x0,hk,d5x0,y,h.q.hi,h.cz,h.pay.pole.1,hmin,d4x0,d1x0,d1x1,cm,h.bi,d3x5,h.q.he.2]
     ·linarith only[hk,y,h.so,ue,h.q.hi,h.cz,un,hmin,rv,ut,d1x0,d1x1,d2x1,cm,h.bi,h.q.he.2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hmin,hg]
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hmin,hg]
   ·linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,la,h.cz,wax1,h.q.hv.1,un,h.q.hc,hmin,wax2,ut,hg,h.q.he.2]
   ·linarith only[wax0,high.eq,h.so,av,uv,h.q.hi,h.cz,un,h.q.hc,hmin,wax1,ut,h.q.hL,h.bi,hg,h.q.he.2]
   ·linarith only[wax0,high.eq,h.so,av,uv,h.q.hi,h.cz,wax1,un,h.q.hc,hmin,wax3,ut,h.bi,hg,h.q.he.2]
   ·linarith only[wax0,high.eq,h.so,av,uv,h.q.hi,h.cz,un,h.q.hc,hmin,wax2,ut,h.q.hL,h.bi,hg,h.q.he.2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[wax0,g0x0,high.eq,lm,uv,h.q.hi,h.cz,wax1,h.q.hc,hmin,d0x0,wax2,high.w5,h.bi,h.q.he.2,high.w2]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[wax0,g0x0,high.eq,lm,h.q.hi,h.cz,wax1,h.q.ha,h.q.hc,h.pay.pole.1,hmin,wax2,ut,d0x2,h.bi,d1x0]
     ·linarith only[wax0,g0x0,d1x1,d1x0,high.eq,h.q.hi,h.cz,wax1,h.q.hc,h.pay.pole.1,hmin,wax2,h.bi,d1x5,h.q.he.2,high.w2]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[wax0,g0x0,high.eq,lm,h.q.hi,h.cz,wax1,h.q.ha,h.q.hc,h.pay.pole.1,hmin,wax2,ut,h.bi,d1x0,h.q.he.2]
     ·exfalso;linarith only[d1x0,d1x1,h.q.hi,d0x2,h.q.he.2,high.w2]
    ·linarith only[wax0,g0x0,high.eq,lm,ie,h.q.hi,h.cz,wax1,h.q.hc,h.pay.pole.1,hmin,wax2,ut,d0x1,d0x2,h.bi]
    ·linarith only[wax0,g0x0,high.eq,lm,ie,h.q.hi,h.cz,wax1,h.q.hc,h.pay.pole.1,hmin,wax2,ut,d0x1,d0x2,h.bi]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[g0x0,uv,h.q.hi,h.cz,un,h.q.hc,hmin,y7,ut,high.w5,wax0,h.q.hL,h.bi,h.q.he.2,high.w2]
    ·linarith only[g0x0,uv,h.q.hi,h.cz,un,h.q.hc,hmin,wax1,ut,high.w5,ge8,h.q.hL,h.bi,h.q.he.2,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g0x0,high.eq,g0x1,h.so,av,uv,h.q.hi,h.cz,un,hmin,y,ut,h.q.hL,h.bi,h.q.he.2,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g0x0,high.eq,h.so,av,uv,h.q.hi,h.cz,un,hmin,y,ut,h.q.hL,cm,h.bi,h.q.he.2,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.eq,h.so,av,uv,h.q.hi,h.cz,un,hmin,y,ut,g0x0,g0x1,h.q.hL,h.bi,h.q.he.2,high.w2]

theorem certE256fresh644 {P:ℤ} (hp0:256≤P):EvenRules53 P ⟨11101732,549685,-16613490,4737872,3569474,-1179304,-4732785,888994,1152523,50,0,5000000000,7057,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith only[d0x0,ezr,h.so,h.q.hv.2,yn,h.q.hc,h.q.hv.1,h.q.hr,un,d1x0,h.bi]
   ·rcases step53 k (-1) with d2x0|d2x0
    ·linarith only[d0x0,ez,h.so,h.q.hv.2,yn,h.pay.pole.1,h.q.hc,h.q.hv.1,h.q.hr,ut,d2x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 e (0) with d4x0|d4x0
      ·rcases step53 b (0) with d5x0|d5x0
       ·linarith only[d0x0,yn,h.q.hi,h.pay.pole.1,h.q.hc,h.q.hr,ut,h.q.hs,d5x0,d3x0,d4x0]
       ·rcases step53 r (0) with d6x0|d6x0
        ·linarith only[d0x0,d2x0,d5x0,yn,h.pay.pole.1,h.q.hc,ut,h.bi,d3x0,d6x0,d4x0]
        ·linarith only[d0x0,d2x0,d5x0,d6x0,h.pay.pole.1,h.q.hc,ut,h.bi,d3x0,d1x1,d4x0,ay]
      ·linarith only[d0x0,ez,d4x0,erz,yn,h.pay.pole.1,h.q.hc,h.q.hv.1,ut,h.bi,d1x1,ay]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      linarith only[d0x0,d3x0,ve,d3x1,yn,h.q.hi,h.pay.pole.1,h.q.hc,vr,h.bi,d1x1,d3x5]
   ·linarith only[d0x0,ez,h.so,d1x1,h.q.hv.2,d1x2,h.pay.pole.1,h.q.hc,h.q.hv.1,ut,h.bi,ay]
   ·linarith only[d0x0,ez,h.so,d1x1,h.q.hv.2,d1x2,h.pay.pole.1,h.q.hc,h.q.hv.1,ut,h.bi,ay]
   ·linarith only[d0x0,ez,h.so,d1x1,h.q.hv.2,d1x2,h.pay.pole.1,h.q.hc,h.q.hv.1,ut,h.bi,ay]
   ·linarith only[d0x0,ez,h.so,d1x1,h.q.hv.2,d1x2,h.pay.pole.1,h.q.hc,h.q.hv.1,ut,h.bi,ay]
   ·linarith only[d0x0,ez,h.so,d1x1,h.q.hv.2,d1x2,h.pay.pole.1,h.q.hc,h.q.hv.1,ut,h.bi,ay]
  ·linarith only[h.q.hv.2,erz,yn,h.q.hc,h.q.hv.1,un,h.q.he.1,hmin,ut,az,h.bi,d0x0,ay]
  ·linarith only[ez,h.so,h.q.hv.2,kwz,yn,h.q.hc,h.q.hv.1,un,hmin,d0x0,ut,h.bi]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  rcases splitMultiple53 hb0 (by omega) (0) with d0x0|d0x0
  ·rcases step53 w (1) with d1x0|d1x0
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitMultiple53 hb0 (by omega) (-1) with d3x0|d3x0
     ·linarith only[h.so,h.q.hv.2,yn,h.q.hc,un,hmin,d3x0,ut,h.q.hK,h.bi,hg,d2x0,h.q.he.2]
     ·rcases step53 e (0) with d4x0|d4x0
      ·linarith only[ie,yn,h.q.hc,h.q.hr,un,hmin,d0x0,ut,h.q.hs,h.bi,hg,d2x0,d4x0]
      ·rcases step53 b (0) with d5x0|d5x0
       ·linarith only[d4x0,h.so,yn,h.q.hi,h.q.hc,un,hmin,d0x0,ut,d5x0,hg,d2x0,re]
       ·linarith only[h.q.hc,h.bi,re,un,ut,yn,hmin,hg,d1x0,d2x0,d3x0,d4x0,d5x0]
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by omega) (-1) with d4x0|d4x0
      ·linarith only[d2x0,h.so,h.q.hv.2,yn,h.pay.pole.1,h.q.hc,un,hmin,d4x0,h.bi,hg,uk,h.q.he.2]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,hmin,hg,d2x0,d2x2,d2x5,d3x0,d4x0]
     ·linarith only[d2x0,d3x0,h.so,h.q.hv.2,yn,h.pay.pole.1,h.q.hc,hmin,d0x0,h.bi,hg,d2x5,h.q.he.2]
   ·rcases splitMultiple53 hwke (by decide) (0) with d2x0|d2x0
    ·exfalso;linarith only[d1x0,h.so,h.q.hv.2,h.b0,h.q.hv.1,d2x0,h.q.he.2]
    ·linarith only[h.so,h.q.hv.2,ie,yn,h.q.hc,h.q.hv.1,un,hmin,d2x0,d0x0,ut,h.bi,hg]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,un,ut,uv,yn,hmin,hg,hw,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases h.mains60 high.toHigh53 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
   ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases splitMultiple53 hb0 (by omega) (2) with d3x0|d3x0
     ·linarith only[high.eq,h.so,h.q.hv.2,ie,la,yn,h.q.hc,h.q.hv.1,d1x0,hmin,d3x0,h.bi,hg,d2x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·linarith only[h.q.hc,h.q.hv.2,h.bi,yn,ay,hmin,ie,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[d4x1,d4x0,high.eq,lm,h.so,h.q.hv.2,ie,la,yn,h.q.hv.1,d1x0,hmin,h.bi,d2x0]
      ·linarith only[d4x0,high.eq,lm,h.so,h.q.hv.2,ie,la,h.q.hv.1,d1x0,hmin,cm,h.bi,d2x0,ay]
      ·linarith only[high.eq,lm,h.so,h.q.hv.2,ie,la,yn,h.q.hv.1,d1x0,hmin,d4x1,cm,h.bi,d2x0]
    ·rcases splitMultiple53 hb0 (by omega) (2) with d3x0|d3x0
     ·linarith only[high.eq,h.so,h.q.hv.2,h.q.hc,h.q.hv.1,d1x0,hmin,d2x2,d3x0,h.bi,hg,um,h.q.he.2,ay]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·linarith only[h.q.hc,h.q.hv.2,h.bi,um,ay,hmin,ie,lm,high.eq,d0x0,d1x0,d2x2,d3x0,d4x0]
      ·linarith only[d4x1,d4x0,high.eq,lm,h.so,h.q.hv.2,h.q.hv.1,d1x0,hmin,d2x2,h.bi,um,h.q.he.2,ay]
      ·linarith only[d4x0,high.eq,lm,h.so,h.q.hv.2,h.q.hv.1,d1x0,hmin,d2x2,cm,h.bi,um,h.q.he.2,ay]
      ·linarith only[high.eq,lm,h.so,h.q.hv.2,h.q.hv.1,d1x0,hmin,d2x2,d4x1,cm,h.bi,um,h.q.he.2,ay]
   ·rcases splitMultiple53 hb0 (by omega) (2) with d2x0|d2x0
    ·linarith only[high.eq,h.so,h.q.hv.2,ie,la,yn,h.pay.pole.1,h.q.hc,h.q.hv.1,hmin,d2x0,ut,h.bi,hg]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitMultiple53 hgap (by decide) (43) with d4x0|d4x0
      ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,yn,ay,hmin,high.eq,d0x0,d1x1,d1x2,d2x0,d3x0,d4x0]
      ·rcases splitMultiple53 hkpe (by decide) (54) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.ha,high.eq,d1x1,d2x0,d3x0,d4x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·exfalso;linarith only[high.eq,d3x0,d1x1,h.q.ha,d4x0,h.q.he.2,d6x0]
        ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,yn,high.eq,high.w2,d0x0,d1x1,d1x2,d2x0,d3x0,d6x0]
     ·linarith only[d3x1,d3x0,high.eq,h.so,h.q.hv.2,la,d1x1,yn,h.pay.pole.1,hmin,ut,h.bi,d0x0,h.q.he.2]
     ·rcases splitMultiple53 hb0 (by omega) (7) with d4x0|d4x0
      ·linarith only[d3x0,high.eq,h.so,h.q.hv.2,ie,la,h.pay.pole.1,h.q.hv.1,hmin,d4x0,ut,cm,h.bi,ay]
      ·rcases splitMultiple53 hkpe (by decide) (128) with d5x0|d5x0
       ·linarith only[d3x0,high.eq,d5x0,h.so,ie,la,yn,h.pay.pole.1,h.q.hv.1,hmin,ut,cm,h.bi,high.w2]
       ·rcases splitMultiple53 htri (by decide) (-1) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by omega) (8) with d7x0|d7x0
         ·rcases splitMultiple53 h.hd (by decide) (16) with d8x0|d8x0
          ·linarith only[h.q.he.2,high.eq,d3x0,d5x0,d6x0,d7x0,d8x0]
          ·rcases step53 b (0) with d9x0|d9x0
           ·linarith only[h.q.hv.1,h.q.ha,h.pay.pole.1,ut,yn,cm,high.eq,high.w2,d1x2,d3x0,d4x0,d6x0,d8x0,d9x0]
           ·exfalso;linarith only[high.eq,d3x0,d9x0,h.q.hv.2,la,h.q.hv.1,h.q.ha,d7x0,d6x0,h.q.he.2]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,yn,cm,hmin,ie,high.eq,high.w2,d1x2,d3x0,d7x0]
        ·rcases splitMultiple53 h.hd (by decide) (16) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x1,d1x2,d3x0,d3x1,d4x0,d5x0,d7x0]
         ·rcases splitMultiple53 hrp (by decide) (-137) with d8x0|d8x0
          ·rcases splitMultiple53 h.hd (by decide) (17) with d9x0|d9x0
           ·linarith only[h.q.he.2,d3x0,d6x0,d8x0,d9x0]
           ·rcases splitMultiple53 hrp (by decide) (-145) with d10x0|d10x0
            ·rcases splitMultiple53 h.hd (by decide) (18) with d11x0|d11x0
             ·linarith only[h.q.he.2,d3x0,d6x0,d10x0,d11x0]
             ·rcases splitMultiple53 hrp (by decide) (-153) with d12x0|d12x0
              ·rcases splitMultiple53 h.hd (by decide) (19) with d13x0|d13x0
               ·linarith only[h.q.he.2,d3x0,d6x0,d12x0,d13x0]
               ·rcases splitMultiple53 hrp (by decide) (-161) with d14x0|d14x0
                ·rcases splitMultiple53 h.hd (by decide) (20) with d15x0|d15x0
                 ·linarith only[h.q.he.2,d3x0,d6x0,d14x0,d15x0]
                 ·rcases splitMultiple53 hrp (by decide) (-169) with d16x0|d16x0
                  ·rcases splitMultiple53 h.hd (by decide) (21) with d17x0|d17x0
                   ·linarith only[h.q.he.2,d3x0,d6x0,d16x0,d17x0]
                   ·rcases splitMultiple53 hrp (by decide) (-177) with d18x0|d18x0
                    ·rcases splitMultiple53 h.hd (by decide) (22) with d19x0|d19x0
                     ·linarith only[h.q.he.2,d3x0,d6x0,d18x0,d19x0]
                     ·rcases splitMultiple53 hrp (by decide) (-185) with d20x0|d20x0
                      ·rcases splitMultiple53 h.hd (by decide) (23) with d21x0|d21x0
                       ·linarith only[h.q.he.2,d3x0,d6x0,d20x0,d21x0]
                       ·rcases splitMultiple53 hrp (by decide) (-193) with d22x0|d22x0
                        ·rcases splitMultiple53 h.hd (by decide) (24) with d23x0|d23x0
                         ·linarith only[h.q.he.2,d3x0,d6x0,d22x0,d23x0]
                         ·rcases splitMultiple53 hrp (by decide) (-201) with d24x0|d24x0
                          ·rcases splitMultiple53 h.hd (by decide) (25) with d25x0|d25x0
                           ·linarith only[h.q.he.2,d3x0,d6x0,d24x0,d25x0]
                           ·rcases splitMultiple53 hrp (by decide) (-209) with d26x0|d26x0
                            ·rcases splitMultiple53 h.hd (by decide) (26) with d27x0|d27x0
                             ·linarith only[h.q.he.2,d3x0,d6x0,d26x0,d27x0]
                             ·linarith only[h.q.hv.2,h.bi,h.pay.pole.1,ut,yn,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d6x0,d27x0]
                            ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d25x0,d26x0]
                          ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d23x0,d24x0]
                        ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d21x0,d22x0]
                      ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d19x0,d20x0]
                    ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d17x0,d18x0]
                  ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d15x0,d16x0]
                ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d13x0,d14x0]
              ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d11x0,d12x0]
            ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d9x0,d10x0]
          ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d7x0,d8x0]
     ·linarith only[high.eq,h.so,h.q.hv.2,la,d1x1,yn,h.pay.pole.1,hmin,ut,d3x1,cm,h.bi,d0x0,h.q.he.2]
   ·rcases splitMultiple53 hb0 (by omega) (2) with d2x0|d2x0
    ·linarith only[high.eq,h.so,h.q.hi,h.pay.pole.1,h.q.hc,h.q.hv.1,hmin,d2x0,ut,d1x2,h.bi,hg,h.q.he.2,ay]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,yn,ay,hmin,lm,high.eq,d0x0,d1x1,d2x0,d3x0]
     ·linarith only[d3x1,d3x0,high.eq,lm,h.so,la,yn,h.pay.pole.1,d1x1,hmin,ut,h.bi,d0x0,h.q.he.2]
     ·rcases splitMultiple53 hb0 (by omega) (7) with d4x0|d4x0
      ·linarith only[d3x0,high.eq,h.so,h.q.hi,h.pay.pole.1,h.q.hv.1,hmin,d4x0,ut,d1x2,cm,h.bi,h.q.he.2,ay]
      ·rcases step53 b (0) with d5x0|d5x0
       ·linarith only[h.q.hi,h.pay.pole.1,ut,yn,ay,cm,hmin,lm,high.eq,d0x0,d1x1,d3x0,d4x0,d5x0]
       ·linarith only[h.q.he.2,h.bi,d0x0,d1x1,d5x0]
     ·linarith only[high.eq,lm,h.so,la,yn,h.pay.pole.1,d1x1,hmin,ut,d3x1,cm,h.bi,d0x0,h.q.he.2]
   ·rcases splitMultiple53 hb0 (by omega) (2) with d2x0|d2x0
    ·linarith only[high.eq,h.so,h.q.hv.2,ie,hw,h.pay.pole.1,h.q.hc,h.q.hv.1,hmin,d2x0,ut,d1x1,hg,ay]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitMultiple53 htri (by decide) (0) with d4x0|d4x0
      ·exfalso;linarith only[high.eq,lm,h.q.hv.2,ie,h.q.hv.1,d1x1,d4x0]
      ·rcases splitMultiple53 hkpe (by decide) (54) with d5x0|d5x0
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,hmin,ie,lm,high.eq,d0x0,d2x0,d3x0,d4x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d2x0,d3x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,d0x0,d2x0,d3x0,d4x0,d6x0]
     ·linarith only[d3x1,d3x0,high.eq,lm,h.so,h.q.hv.2,ie,h.pay.pole.1,h.q.hv.1,hmin,ut,d1x1,h.bi,ay]
     ·rcases splitMultiple53 hb0 (by omega) (8) with d4x0|d4x0
      ·linarith only[d3x0,high.eq,h.so,h.q.hv.2,ie,h.pay.pole.1,h.q.hv.1,hmin,d4x0,ut,d1x1,cm,h.bi,ay]
      ·linarith only[h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,cm,hmin,ie,lm,high.eq,d0x0,d1x1,d3x0,d4x0]
     ·linarith only[high.eq,lm,h.so,h.q.hv.2,ie,h.pay.pole.1,h.q.hv.1,hmin,ut,d3x1,d1x1,cm,h.bi,ay]
   ·rcases splitMultiple53 hb0 (by omega) (2) with d2x0|d2x0
    ·linarith only[high.eq,h.so,h.q.hv.2,ie,hw,h.pay.pole.1,h.q.hc,h.q.hv.1,hmin,d2x0,ut,d1x1,hg,ay]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitMultiple53 htri (by decide) (0) with d4x0|d4x0
      ·exfalso;linarith only[high.eq,lm,h.q.hv.2,ie,h.q.hv.1,d1x1,d4x0]
      ·rcases splitMultiple53 hkpe (by decide) (54) with d5x0|d5x0
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,hmin,ie,lm,high.eq,d0x0,d2x0,d3x0,d4x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d2x0,d3x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,d0x0,d2x0,d3x0,d4x0,d6x0]
     ·linarith only[d3x1,d3x0,high.eq,lm,h.so,h.q.hv.2,ie,h.pay.pole.1,h.q.hv.1,hmin,ut,d1x1,h.bi,ay]
     ·rcases splitMultiple53 hb0 (by omega) (8) with d4x0|d4x0
      ·linarith only[d3x0,high.eq,h.so,h.q.hv.2,ie,h.pay.pole.1,h.q.hv.1,hmin,d4x0,ut,d1x1,cm,h.bi,ay]
      ·linarith only[h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,cm,hmin,ie,lm,high.eq,d0x0,d1x1,d3x0,d4x0]
     ·linarith only[high.eq,lm,h.so,h.q.hv.2,ie,h.pay.pole.1,h.q.hv.1,hmin,ut,d3x1,d1x1,cm,h.bi,ay]
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·linarith only[d0x0,high.eq,d0x1,h.so,h.q.hv.2,yn,h.pay.pole.1,h.q.hc,hmin,d1x0,h.bi,hg,d0x5,h.q.he.2]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,ay,hmin,high.eq,high.w2,d0x0,d0x1,d0x5,d1x0,d2x0]
    ·linarith only[d2x1,d2x0,d0x0,high.eq,h.so,h.q.hv.2,yn,h.pay.pole.1,hmin,h.bi,d0x5,h.q.he.2,high.w2,ay]
    ·linarith only[d2x0,d0x0,high.eq,h.so,h.q.hv.2,yn,h.pay.pole.1,hmin,cm,h.bi,d0x5,h.q.he.2,high.w2,ay]
    ·linarith only[d0x0,high.eq,d0x1,h.so,h.q.hv.2,yn,h.pay.pole.1,hmin,d2x1,cm,h.bi,d0x5,h.q.he.2,high.w2]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39
theorem range256next69 {P:ℤ} {z y j c x:ℚ}
 (band:Band53 P z y j c x) (level:Levels53 P) (big:256≤P):
 (y=512∧j≤1∧z=0∧c≤0∧x≤0) ∨ (1024≤y∧2*j+896≤y) ∨ 4096≤y:=by
 have zn:=band.zn
 have mn:=band.mn
 unfold Levels53 at level
 rcases level with hp|hp|hp|hp|hp|hp|hp
 · omega
 · omega
 · omega
 · rcases band.p256 hp with a|⟨a,b,_⟩|⟨a,b⟩|⟨a,_,b⟩|⟨a,_,b⟩|⟨a,_⟩|a
   · exact Or.inl a
   · right;left;constructor <;> linarith only[a,b]
   · right;left;constructor <;> linarith only[a,b]
   · right;left;constructor <;> linarith only[a,b]
   · right;left;constructor <;> linarith only[a,b]
   · exact Or.inr (.inr a)
   · right;right;linarith only[a]
 · rcases band.p512 hp with ⟨a,b,_⟩|⟨a,b,_⟩|⟨a,b⟩|⟨a,_⟩|a
   · right;left;constructor <;> linarith only[a,b]
   · right;left;constructor <;> linarith only[a,b]
   · right;left;constructor <;> linarith only[a,b]
   · right;right;linarith only[a]
   · right;right;linarith only[a]
 · rcases band.p1024 hp with ⟨a,b,_⟩|a
   · right;left;constructor <;> linarith only[a,b]
   · exact Or.inr (.inr a)
 · rw[hp] at mn
   norm_num at mn
   right;right;linarith only[zn,mn]
theorem range128next69 {P:ℤ} {z y j c x:ℚ}
 (band:Band53 P z y j c x) (level:Levels53 P) (hp:128≤P):
 2*j≤y+120 ∨ 6400≤y:=by
 have zn:=band.zn
 have mn:=band.mn
 have rg:P=128 ∨ 256≤P:=by unfold Levels53 at level;omega
 rcases rg with h128|big
 ·rcases band.p128 h128 with ⟨a,b,_⟩|⟨a,b,_⟩|⟨a,b⟩|⟨_,_,b⟩|⟨_,_,b,_⟩|a
  ·left;linarith only[a,b]
  ·left;linarith only[a,b]
  ·left;linarith only[a,b]
  ·left;linarith only[b]
  ·left;linarith only[b,zn]
  ·exact Or.inr a
 have f:=band.fine256 big
 have pp:256≤(P:ℚ):=by exact_mod_cast big
 left
 rcases band.over256 level big with h|h
 ·linarith only[h]
 ·linarith only[h,pp,mn,f]

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Strong53
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

section
set_option linter.all false

section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payP167:Rules53 .p 16 ⟨463444129,179775701,-388814458,100000200,120385583,-149794431,-79775281,0,23916583,190404483,0,100000000,-51845857,20,2487961,3130016,5417335⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,ezr,erz,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ezr,erz,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,un,ut,ezr,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,un,ut,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,un,ut,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·linarith only[h.q.hv.1,ez,kwz,z0x0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.bi,h.so,h.cz,un,ut,ez,kz,z0x0,z0x1,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,cm,ie,gr,her,z0x1]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,ie,gr,her,z0x1,z0x2]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,z0x0,z0x1,z0x2,d0x0]
   ·linarith only[h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,ie,ef,z0x0,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,un,ut,uv,cm,ie,gr,her,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hg,ie,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hs,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.cz,un,ut,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.ha,h.bi,h.so,h.cz,un,ut,av,cm,ie,hs,hX,lmu,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,cm,ie,hs,rv,lmu,xmu,g0x0,y,d0x0]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.so,h.cz,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (14) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.so,h.cz,un,ut,hg,ie,la,high.eq,wax0,wax1,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,g0x0,wax0,wax1,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,d1x0,d1x1,d1x5]
   ·rcases splitGap53 h.q.hp (by decide) (6) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,un,ut,av,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.b0,h.bi,h.so,h.cz,un,ut,ie,g0x0,wax0,wax1,wax2,wax3,d0x0]
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.bi,h.cz,un,ut,hg,ie,la,high.eq,wax0,wax1,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (10) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.so,h.cz,un,ut,ie,g0x0,wax0,wax1,wax2,d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x5]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d1x0]
      ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
       ·rcases step53 r (10) with d3x0|d3x0
        ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d1x1,d3x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,d0x0,d1x2,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,d0x0,d1x1,d2x0]
      ·rcases step53 k (17) with d2x0|d2x0
       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x0,d1x1,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,wax1,eq7,d0x0,d1x2,d2x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d1x1,d2x0]
       ·rcases step53 p (231) with d3x0|d3x0
        ·rcases step53 w (22) with d4x0|d4x0
         ·linarith only[h.q.he.1,h.q.hv.1,ya,hg,ie,high.eq,wax0,d1x3,d2x0,d3x0,d4x0]
         ·rcases step53 r (12) with d5x0|d5x0
          ·rcases step53 e (0) with d6x0|d6x0
           ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d4x0,d5x0,d6x0]
           ·rcases splitGap53 h.q.hp (by decide) (5) with d7x0|d7x0
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,lm,high.eq,d2x0,d4x0,d7x0]
            ·linarith only[d5x0,d6x0,d7x0]
          ·rcases splitGap53 h.q.hp (by decide) (6) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,high.w5,g0x0,wax0,wax1,d0x0,d1x2,d5x0,d6x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.w5,g0x0,wax0,wax1,d0x0,d6x0]
        ·rcases step53 w (22) with d4x0|d4x0
         ·linarith only[h.q.he.1,ya,hg,high.eq,d1x1,d2x0,d4x0]
         ·rcases step53 r (12) with d5x0|d5x0
          ·rcases step53 e (0) with d6x0|d6x0
           ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d4x0,d5x0,d6x0]
           ·rcases splitGap53 h.q.hp (by decide) (5) with d7x0|d7x0
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,lm,high.eq,d2x0,d4x0,d7x0]
            ·linarith only[d5x0,d6x0,d7x0]
          ·rcases splitGap53 h.q.hp (by decide) (6) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,high.w5,g0x0,wax1,eq7,d0x0,d1x2,d5x0,d6x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.w5,g0x0,wax0,wax1,d0x0,d6x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d1x1,d2x0]
       ·rcases step53 p (231) with d3x0|d3x0
        ·rcases step53 w (22) with d4x0|d4x0
         ·linarith only[h.q.he.1,h.q.hv.1,ya,hg,ie,high.eq,wax0,d1x3,d2x0,d3x0,d4x0]
         ·rcases step53 r (12) with d5x0|d5x0
          ·rcases step53 e (0) with d6x0|d6x0
           ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d4x0,d5x0,d6x0]
           ·rcases splitGap53 h.q.hp (by decide) (5) with d7x0|d7x0
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,lm,high.eq,d2x0,d4x0,d7x0]
            ·linarith only[d5x0,d6x0,d7x0]
          ·rcases splitGap53 h.q.hp (by decide) (6) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,high.w5,g0x0,wax0,wax1,d0x0,d1x2,d5x0,d6x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.w5,g0x0,wax0,wax1,d0x0,d6x0]
        ·rcases step53 w (22) with d4x0|d4x0
         ·linarith only[h.q.he.1,ya,hg,high.eq,d1x1,d2x0,d4x0]
         ·rcases step53 r (12) with d5x0|d5x0
          ·rcases step53 e (0) with d6x0|d6x0
           ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d4x0,d5x0,d6x0]
           ·rcases splitGap53 h.q.hp (by decide) (5) with d7x0|d7x0
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,lm,high.eq,d2x0,d4x0,d7x0]
            ·linarith only[d5x0,d6x0,d7x0]
          ·rcases splitGap53 h.q.hp (by decide) (6) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,high.w5,g0x0,wax1,eq7,d0x0,d1x2,d5x0,d6x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.w5,g0x0,wax0,wax1,d0x0,d6x0]
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·linarith only[d0x4,d1x0]
      ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
       ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d0x0,d0x1,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x5,d2x0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d1x2]
      ·linarith only[ie,high.w2,d0x0,d0x1,d1x1]
      ·linarith only[ie,high.w2,d0x0,d0x1,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,un,ut,uv,ie,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.bi,h.so,h.cz,un,ut,lm,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.b0,h.bi,h.so,h.cz,un,ut,av,ie,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.he.1,h.q.ha,h.b0,h.bi,h.so,h.cz,un,ut,lm,high.eq,high.w2,g0x0,g0x1,y,d0x1,d0x2]
   ·linarith only[h.q.hL,h.q.hX,h.b0,h.bi,h.cz,un,ut,uv,ie,high.w2,high.w5,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,cm,lm,la,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option linter.unusedVariables false

theorem passP167 {x:ℕ→ℚ} {z back joint cr xr sr:ℚ}
 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
 (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (fee:Fee53 .p ((x 18-x 19)/2) (x 15-2*x 19) (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) sr)
 (prices:∀ d:Line53,Eligible53 .p 16 d → 0≤d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr)
 (hy:11200≤x 15-2*x 19) (ly:x 15-2*x 19<31000) (cap:320*joint≤2097152+133*(x 15-2*x 19)):Tight71 x z:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 have joint72:=((band.joint16 rfl).resolve_left (not_le.mpr ly)).2
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have row:=prices ⟨463444129,179775701,-388814458,100000200,120385583,-149794431,-79775281,0,23916583,190404483,0,100000000,-51845857,20,2487961,3130016,5417335⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payP167⟩
 norm_num[Line53.total,Line53.offset] at row
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with sig|sig
 ·rw[max_eq_left sig] at fee
  constructor
  ·linarith only[b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,band.cap,band.cc,band.xx,fee,cap,mn,row]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p10,b.r0,gate.short63,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p10,b.r0,gate.cross3,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,gate.short41b,band.cap,band.cc,band.xx,fee,cap,mn,row]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p10,b.r0,gate.cross3,gate.cross15,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p10,b.r0,gate.cross3,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p10,b.r0,gate.cross3,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p10,b.r0,gate.short41b,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,b.r3,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.hz,b.n1,b.n3,b.r0,b.r3,gate.short41b,gate.cross15,mn,ly,fee,row,band.cc,band.xx,cap]
  ·rcases joint72 with hj|hj
   ·linarith only[sig,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,mn,ly,cap,band.cc,band.xx,row,fee,hj]
   ·linarith only[sig,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,mn,ly,cap,band.cc,band.xx,row,fee,hj]
  ·by_contra! bad
   obtain ⟨bad0,bad1⟩:=bad
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,b.r3,gate.cross3,mn,bad0,ly,fee,row,band.cc,band.xx,cap]
 ·rw[max_eq_right sig] at fee
  constructor
  ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cap,band.cc,band.xx,fee,cap,mn,row,sig]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,gate.short63,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cap,band.cc,band.xx,fee,cap,mn,row,sig]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,gate.cross3,gate.cross15,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.p10,gate.short41b,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[b.hz,b.n1,b.n3,b.p11,b.p13,b.p16,b.p17,b.r1,gate.short41b,gate.cross15,band.cc,band.xx,fee,ly,cap,mn,row,sig]
  ·rcases joint72 with hj|hj
   ·linarith only[sig,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,mn,ly,cap,band.cc,band.xx,row,fee,hj]
   ·linarith only[sig,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,mn,ly,cap,band.cc,band.xx,row,fee,hj]
  ·by_contra! bad
   obtain ⟨bad0,bad1⟩:=bad
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,gate.cross3,mn,bad0,ly,fee,row,band.cc,band.xx,cap]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end

section
set_option Elab.async false

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem jpayE64x1215:EvenRules53 64 ⟨43166142909,15793429186,-21165737236,7905994172,5950377656,-9982261912,-7887432214,0,1918493000,1498204654,0,50000000200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ezr,erz,d0x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,erz,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.b0,h.bi,h.so,un,ut,ez,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (-1) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,un,ut,hg,d1x0,d3x0]
     ·rcases step53 b (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hs,h.so,un,ut,ue,hg,d2x0,d3x0,d4x0]
      ·rcases splitMultiple53 hb0 (by decide) (0) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,re,un,ut,hg,d1x0,d4x0,d5x0]
       ·linarith only[h.q.hv.1,h.q.hv.2,hw,d2x0,d5x0]
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,hg,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,hw,d0x0,d4x0]
     ·rcases step53 k (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,hg,d3x0,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (1) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,hg,hw,d1x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,hg,d0x0,d5x0]
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (-1) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,uk,hg,d1x0,d5x0]
       ·linarith only[d1x2,d1x3,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d1x0,d1x2,d3x0,d4x0]
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.he.2,d1x3,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,hg,d0x0,d1x0,d4x0]
    ·linarith only[h.q.hv.2,hw,d0x0,d1x0,d2x0]
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,hg,d0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,hg,hw,d1x0,d2x0]
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,hg,hw,d0x0,d3x0]
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d3x0,d3x3,d4x0]
      ·linarith only[h.q.hv.2,hw,d2x0,d3x0,d4x0]
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,hg,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,hg,hw,d3x0,d4x0]
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,hg,hw,d2x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d3x0,d4x0,d5x0,d5x3]
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,ut,uv,hg,hw,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,hg,hw,d5x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (25) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,un,ut,cm,hg,la,high.eq,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,cm,hg,d0x0,d1x0,d2x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,un,lm,high.eq,high.w5,d0x0,d1x0,d2x0,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (20) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d4x0]
      ·linarith only[h.q.hc,h.q.ha,h.bi,h.pay.pole.1,un,lm,high.eq,d0x0,d1x0,d2x0,d3x2,d4x0]
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·linarith only[d3x0,d4x0]
      ·rcases step53 k (53) with d5x0|d5x0
       ·linarith only[h.q.he.2,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,lm,high.eq,d0x0,d2x0,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d3x1,d4x1,d4x2]
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·linarith only[h.q.he.2,hg,lm,d0x0,d3x1,d4x1,d5x0]
       ·rcases step53 p (152) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·linarith only[ay,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d4x3,d5x0,d6x0,d7x0]
         ·rcases step53 k (53) with d8x0|d8x0
          ·linarith only[h.q.he.2,high.w5,d0x0,d1x0,d2x0,d3x1,d5x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (22) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,high.eq,high.w5,d0x0,d2x0,d4x3,d6x0,d8x0,d9x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d9x0,d10x0]
            ·rcases step53 b (0) with d11x0|d11x0
             ·rcases step53 k (54) with d12x0|d12x0
              ·linarith only[h.q.hc,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d10x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d11x0,d12x0]
             ·linarith only[h.q.he.2,h.bi,d0x0,d3x1,d11x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d5x0,d7x0]
         ·rcases step53 k (53) with d8x0|d8x0
          ·linarith only[h.q.he.2,high.w5,d0x0,d1x0,d2x0,d3x1,d5x0,d8x0]
          ·rcases splitGap53 h.q.hp (by decide) (22) with d9x0|d9x0
           ·rcases step53 p (156) with d10x0|d10x0
            ·rcases step53 a (4) with d11x0|d11x0
             ·linarith only[h.q.he.2,high.eq,d0x0,d2x0,d3x1,d4x3,d5x0,d8x0,d10x0,d11x0]
             ·linarith only[h.q.he.2,hg,high.eq,high.w5,d0x0,d3x1,d9x0,d11x0]
            ·rcases step53 w (87) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,hg,d0x0,d5x0,d8x0,d11x0]
             ·linarith only[h.q.he.2,high.w5,d0x0,d2x0,d3x1,d9x0,d11x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d10x0|d10x0
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,high.eq,d0x0,d1x0,d2x0,d3x1,d9x0,d10x0]
            ·rcases step53 b (0) with d11x0|d11x0
             ·rcases step53 k (54) with d12x0|d12x0
              ·linarith only[h.q.hc,h.pay.pole.1,un,ya,high.eq,high.w5,d0x0,d1x0,d2x0,d3x1,d10x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d11x0,d12x0]
             ·linarith only[h.q.he.2,h.bi,d0x0,d3x1,d11x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d3x1,d5x0]
       ·rcases step53 k (53) with d6x0|d6x0
        ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d1x0,d2x0,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d2x0,d4x0,d5x0,d6x0]
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,d4x0,d5x0]
       ·rcases step53 k (52) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d5x0,d6x0]
        ·rcases step53 a (4) with d7x0|d7x0
         ·rcases step53 r (44) with d8x0|d8x0
          ·linarith only[h.q.hv.1,ya,hg,ie,lm,d4x0,d5x0,d8x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d3x1,d7x0,d8x0]
         ·rcases step53 p (377) with d8x0|d8x0
          ·rcases step53 b (0) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.hv.1,h.pay.pole.1,un,ie,high.eq,high.w5,d1x0,d2x0,d3x3,d7x0,d8x0,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (22) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.bi,ay,ie,high.eq,d2x0,d3x3,d5x0,d6x0,d8x0,d9x0,d11x0]
             ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,high.eq,high.w5,d10x0,d11x0]
            ·rcases step53 k (53) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d9x0,d11x0]
          ·rcases step53 b (0) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (22) with d10x0|d10x0
            ·linarith only[h.q.hc,h.pay.pole.1,un,hg,high.eq,high.w5,d0x0,d3x2,d6x0,d7x0,d9x0,d10x0]
            ·rcases step53 w (88) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.pay.pole.1,un,hg,d0x0,d1x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d3x2,d9x0,d11x0]
           ·rcases splitGap53 h.q.hp (by decide) (22) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d2x0,d5x0,d6x0,d9x0,d11x0]
             ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,high.eq,high.w5,d10x0,d11x0]
            ·rcases step53 k (53) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d9x0,d11x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·linarith only[h.q.hv.1,h.q.hv.2,hg,ie,lm,high.eq,d3x1,d5x0]
       ·rcases step53 k (53) with d6x0|d6x0
        ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d1x0,d2x0,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,ay,lm,high.eq,d0x0,d2x0,d4x0,d5x0,d6x0]
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,lm,d4x0,d5x0]
       ·rcases step53 k (52) with d6x0|d6x0
        ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d5x0,d6x0]
        ·rcases step53 a (4) with d7x0|d7x0
         ·rcases step53 r (44) with d8x0|d8x0
          ·linarith only[h.q.hv.1,ya,hg,ie,lm,d4x0,d5x0,d8x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x0,d3x1,d7x0,d8x0]
         ·rcases step53 p (377) with d8x0|d8x0
          ·rcases step53 b (0) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.hv.1,h.pay.pole.1,un,ie,high.eq,high.w5,d1x0,d2x0,d3x3,d7x0,d8x0,d9x0]
           ·rcases splitGap53 h.q.hp (by decide) (22) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.bi,ay,ie,high.eq,d2x0,d3x3,d5x0,d6x0,d8x0,d9x0,d11x0]
             ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,high.eq,high.w5,d10x0,d11x0]
            ·rcases step53 k (53) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d9x0,d11x0]
          ·rcases step53 b (0) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (22) with d10x0|d10x0
            ·linarith only[h.q.hc,h.pay.pole.1,un,hg,high.eq,high.w5,d0x0,d3x2,d6x0,d7x0,d9x0,d10x0]
            ·rcases step53 w (88) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.pay.pole.1,un,hg,d0x0,d1x0,d9x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d3x2,d9x0,d11x0]
           ·rcases splitGap53 h.q.hp (by decide) (22) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d11x0|d11x0
             ·linarith only[h.q.hc,h.bi,h.pay.pole.1,un,ay,ie,high.eq,d0x0,d2x0,d5x0,d6x0,d9x0,d11x0]
             ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,hg,high.eq,high.w5,d10x0,d11x0]
            ·rcases step53 k (53) with d11x0|d11x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,d1x0,d2x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,un,high.w5,d0x0,d1x0,d2x0,d9x0,d11x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,lm,la,high.eq,d0x0,d2x0,d2x1]
    ·rcases step53 w (256) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,d2x0,d4x0]
      ·rcases splitMultiple53 hb0 (by decide) (7) with d5x0|d5x0
       ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,la,high.eq,d2x0,d2x1,d5x0]
       ·linarith only[h.q.hi,h.bi,h.so,un,ut,d0x0,d2x0,d2x1,d3x0,d4x0,d5x0]
     ·rcases step53 k (128) with d4x0|d4x0
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·linarith only[h.q.he.2,h.bi,h.so,un,lm,high.eq,d0x0,d2x0,d2x1,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d3x0,d5x0]
       ·linarith only[h.q.he.2,h.bi,h.so,h.pay.pole.1,un,high.eq,d0x0,d2x0,d2x1,d3x0,d5x1,d5x2]
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·linarith only[d5x0,d6x0]
        ·linarith only[h.q.he.2,h.bi,h.so,h.pay.pole.1,un,high.eq,d0x0,d2x0,d2x1,d3x0,d5x1,d6x2]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
         ·linarith only[ay,d5x1,d7x0]
         ·rcases step53 b (0) with d8x0|d8x0
          ·linarith only[h.q.he.2,h.q.hv.1,h.so,h.pay.pole.1,un,lm,d2x0,d2x1,d3x0,d4x0,d5x1,d8x0]
          ·linarith only[h.q.he.2,h.bi,d0x0,d6x1,d8x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
         ·linarith only[ay,d5x1,d7x0]
         ·rcases step53 r (128) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,d2x0,d5x1,d8x0]
          ·rcases step53 w (257) with d9x0|d9x0
           ·linarith only[h.q.hv.1,h.b0,h.so,ie,high.eq,d2x0,d4x0,d6x1,d8x0,d9x0]
           ·rcases step53 r (129) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d9x0,d10x0]
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,un,d2x0,d2x1,d4x0,d9x0,d10x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
         ·linarith only[ay,d5x1,d7x0]
         ·rcases step53 r (128) with d8x0|d8x0
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,d2x0,d5x1,d8x0]
          ·rcases step53 w (257) with d9x0|d9x0
           ·linarith only[h.q.hv.1,h.b0,h.so,ie,high.eq,d2x0,d4x0,d6x1,d8x0,d9x0]
           ·rcases step53 r (129) with d10x0|d10x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d9x0,d10x0]
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,un,d2x0,d2x1,d4x0,d9x0,d10x0]
      ·rcases step53 r (130) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (64) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.bi,un,ut,lm,high.eq,d0x0,d2x0,d2x1,d3x0,d4x0,d6x0]
        ·linarith only[h.q.hi,h.bi,un,ut,high.w5,d0x0,d2x0,d2x1,d4x0,d5x0,d6x0]
       ·rcases step53 w (258) with d6x0|d6x0
        ·linarith only[h.q.he.2,h.q.hi,h.bi,un,ut,d0x0,d2x0,d2x1,d4x0,d5x0,d6x0]
        ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,high.w5,d0x0,d2x0,d2x1,d6x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,cm,lm,la,high.eq,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases step53 w (76) with d2x0|d2x0
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,hg,high.eq,d0x0,d0x1,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,high.eq,d0x0,d0x1,d1x0,d2x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,high.eq,high.w2,d0x0,d0x1,d2x0,d2x1]
    ·rcases splitGap53 h.q.hp (by decide) (64) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,d0x0,d0x1,d2x0,d3x0]
     ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,un,ie,high.eq,d0x0,d0x1,d2x0,d2x1,d3x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,un,cm,high.eq,high.w2,d0x0,d0x1,d2x1]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
end

section
set_option linter.all false

section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payP067:Rules53 .p 16 ⟨462809532,179775701,-368229252,100000200,120385583,-220385183,-79775281,0,23916583,260995235,0,100000000,-51845857,20,2487961,3130016,5417335⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,ezr,erz,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ezr,erz,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,un,ut,ezr,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,z0x0,z0x1]
  ·rcases splitGap53 h.q.hp (by decide) (1) with d0x0|d0x0
   ·linarith only[h.q.hv.1,ez,kwz,z0x0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,ez,kz,z0x0,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,un,ut,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·linarith only[h.q.hv.1,ez,kwz,z0x0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.bi,h.so,h.cz,un,ut,ez,kz,z0x0,z0x1,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,cm,ie,gr,her,z0x1]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,ie,gr,her,z0x1,z0x2]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,z0x0,z0x1,z0x2,d0x0]
   ·linarith only[h.q.hX,h.q.hi,h.bi,h.cz,un,ut,av,cm,hg,ie,ef,gr,z0x0,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,un,ut,uv,cm,ie,gr,her,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hg,ie,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hs,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.cz,un,ut,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.ha,h.bi,h.so,h.cz,un,ut,av,cm,ie,hs,hX,lmu,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.cz,un,ut,cm,hs,rv,lmu,xmu,g0x0,y,d0x0]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.so,h.cz,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (14) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.so,h.cz,un,ut,hg,ie,la,high.eq,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hg,ie,high.eq,wax0,wax1,d0x0]
   ·rcases splitGap53 h.q.hp (by decide) (6) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.bi,h.cz,un,ut,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.b0,h.bi,h.so,h.cz,un,ut,ie,g0x0,wax0,wax1,wax2,wax3,d0x0]
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.bi,h.cz,un,ut,hg,ie,la,high.eq,wax0,wax1,wax2,d0x0]
    ·rcases step53 k (10) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.so,h.cz,un,ut,ie,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d2x0,d2x1,d2x5]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d1x0]
      ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
       ·rcases step53 r (10) with d3x0|d3x0
        ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d1x1,d3x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,d0x0,d1x2,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,d0x0,d1x1,d2x0]
      ·rcases step53 k (17) with d2x0|d2x0
       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x0,d1x1,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,wax1,eq7,d0x0,d1x2,d2x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d1x1,d2x0]
       ·rcases step53 p (231) with d3x0|d3x0
        ·rcases step53 w (22) with d4x0|d4x0
         ·linarith only[h.q.he.1,h.q.hv.1,ya,hg,ie,high.eq,wax0,d1x3,d2x0,d3x0,d4x0]
         ·rcases step53 r (12) with d5x0|d5x0
          ·rcases step53 e (0) with d6x0|d6x0
           ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d4x0,d5x0,d6x0]
           ·rcases splitGap53 h.q.hp (by decide) (5) with d7x0|d7x0
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,lm,high.eq,d2x0,d4x0,d7x0]
            ·linarith only[d5x0,d6x0,d7x0]
          ·rcases splitGap53 h.q.hp (by decide) (6) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,high.w5,g0x0,wax0,wax1,d0x0,d1x2,d5x0,d6x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.w5,g0x0,wax0,wax1,d0x0,d6x0]
        ·rcases step53 w (22) with d4x0|d4x0
         ·linarith only[h.q.he.1,ya,hg,high.eq,d1x1,d2x0,d4x0]
         ·rcases step53 r (12) with d5x0|d5x0
          ·rcases step53 e (0) with d6x0|d6x0
           ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d4x0,d5x0,d6x0]
           ·rcases splitGap53 h.q.hp (by decide) (5) with d7x0|d7x0
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,lm,high.eq,d2x0,d4x0,d7x0]
            ·linarith only[d5x0,d6x0,d7x0]
          ·rcases splitGap53 h.q.hp (by decide) (6) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,high.w5,g0x0,wax1,eq7,d0x0,d1x2,d5x0,d6x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.w5,g0x0,wax0,wax1,d0x0,d6x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d1x1,d2x0]
       ·rcases step53 p (231) with d3x0|d3x0
        ·rcases step53 w (22) with d4x0|d4x0
         ·linarith only[h.q.he.1,h.q.hv.1,ya,hg,ie,high.eq,wax0,d1x3,d2x0,d3x0,d4x0]
         ·rcases step53 r (12) with d5x0|d5x0
          ·rcases step53 e (0) with d6x0|d6x0
           ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d4x0,d5x0,d6x0]
           ·rcases splitGap53 h.q.hp (by decide) (5) with d7x0|d7x0
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,lm,high.eq,d2x0,d4x0,d7x0]
            ·linarith only[d5x0,d6x0,d7x0]
          ·rcases splitGap53 h.q.hp (by decide) (6) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,high.w5,g0x0,wax0,wax1,d0x0,d1x2,d5x0,d6x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.w5,g0x0,wax0,wax1,d0x0,d6x0]
        ·rcases step53 w (22) with d4x0|d4x0
         ·linarith only[h.q.he.1,ya,hg,high.eq,d1x1,d2x0,d4x0]
         ·rcases step53 r (12) with d5x0|d5x0
          ·rcases step53 e (0) with d6x0|d6x0
           ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d4x0,d5x0,d6x0]
           ·rcases splitGap53 h.q.hp (by decide) (5) with d7x0|d7x0
            ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,ya,lm,high.eq,d2x0,d4x0,d7x0]
            ·linarith only[d5x0,d6x0,d7x0]
          ·rcases splitGap53 h.q.hp (by decide) (6) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pole.1,ut,high.w5,g0x0,wax1,eq7,d0x0,d1x2,d5x0,d6x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.w5,g0x0,wax0,wax1,d0x0,d6x0]
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·linarith only[d0x4,d1x0]
      ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
       ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d0x0,d0x1,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x5,d2x0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d1x2]
      ·linarith only[ie,high.w2,d0x0,d0x1,d1x1]
      ·linarith only[ie,high.w2,d0x0,d0x1,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,un,ut,uv,ie,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.bi,h.so,h.cz,un,ut,lm,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.bi,h.so,h.cz,un,ut,av,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.he.1,h.q.ha,h.b0,h.bi,h.so,h.cz,un,ut,lm,high.eq,high.w2,g0x0,g0x1,y,d0x1,d0x2]
   ·linarith only[h.q.hL,h.q.hX,h.b0,h.bi,h.cz,un,ut,uv,ie,high.w2,high.w5,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,cm,lm,la,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option linter.unusedVariables false

theorem passP067 {x:ℕ→ℚ} {z back joint cr xr sr:ℚ}
 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
 (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (fee:Fee53 .p ((x 18-x 19)/2) (x 15-2*x 19) (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) sr)
 (prices:∀ d:Line53,Eligible53 .p 16 d → 0≤d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr)
 (ly:x 15-2*x 19≤11200) (cap:joint≤x 15-2*x 19):Tight71 x z:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have row:=prices ⟨462809532,179775701,-368229252,100000200,120385583,-220385183,-79775281,0,23916583,260995235,0,100000000,-51845857,20,2487961,3130016,5417335⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payP067⟩
 norm_num[Line53.total,Line53.offset] at row
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with sig|sig
 ·rw[max_eq_left sig] at fee
  constructor
  ·linarith only[gate.short41b,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cap,band.cc,band.xx,fee,ly,mn,row]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p10,b.r0,gate.short63,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p10,b.r0,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,band.cap,band.cc,band.xx,fee,ly,mn,row]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p10,b.tight42,b.r0,gate.cross15,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p10,b.r0,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p10,b.r0,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p10,b.r0,gate.short41b,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,b.r3,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.hz,b.n3,b.tight42,b.r0,b.r3,gate.short41b,gate.cross13,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p10,b.r0,gate.short63,mn,ly,fee,row,band.cc,band.xx,cap]
  ·by_contra! bad
   obtain ⟨bad0,bad1⟩:=bad
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,b.r3,gate.cross3,mn,bad0,ly,fee,row,band.cc,band.xx,cap]
 ·rw[max_eq_right sig] at fee
  constructor
  ·linarith only[gate.short41b,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,fee,ly,mn,row,sig]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,gate.short63,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cap,band.cc,band.xx,fee,ly,mn,row,sig]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,b.tight42,gate.cross15,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.p10,gate.short41b,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.hz,b.n3,b.tight42,b.r0,gate.short41b,gate.cross13,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,gate.short63,mn,ly,fee,row,band.cc,band.xx,cap]
  ·by_contra! bad
   obtain ⟨bad0,bad1⟩:=bad
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,gate.cross3,mn,bad0,ly,fee,row,band.cc,band.xx,cap]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem certJoin70P64u298low:Rules53 .p 64 ⟨34805262,2399847,-30426064,7450674,7762958,17529310,-4931132,2357837,852111,50,0,5000000000,-3821275,1085719,248994,89960,425911⟩:=by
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
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.so,h.cz,un,yn,ezr,z0x0,z0x1,z0x2,z0x3,d0x0]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.cz,h.pay.pole.1,ut,yn,z0x0,z0x1,z0x2,z0x3,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pole.1,ut,yn,z0x0,z0x1,z0x2,z0x3,d1x0,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,z0x0,z0x1,z0x2,z0x3,d0x1,d2x0,d2x1,d2x5,vr]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,yn,kz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,yn,kz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,yn,kz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,yn,kz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,yn,kz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.so,un,ut,yn,ezr,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,un,ut,yn,erz,hz.hw,z0x0,z0x1]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,un,ut,yn,erz,hz.hw,z0x0,z0x1,z0x2]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,yn,ezr,erz,z0x0,z0x1]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,yn,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,un,ut,yn,kz,kwz,z0x0,z0x1,z0x2]
  ·rcases splitGap53 h.q.hp (by decide) (15) with d0x0|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ez,kwz,z0x0,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitMultiple53 hb0 (by decide) (-3) with d2x0|d2x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,yn,kwz,z0x1,d1x0,d2x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,av,uk,yn,ay,z0x1,d0x0,d1x0,d3x0]
      ·rcases step53 k (-1) with d4x0|d4x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pole.1,ut,ay,z0x1,d0x0,d2x0,d3x1,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,yn,z0x0,z0x1,d0x0,d1x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x1,d1x0,d3x1,d3x2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x1,d1x0,d3x1,d3x2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x1,d1x0,d3x1,d3x2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x1,d1x0,d3x1,d3x2]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,z0x0,z0x1,d1x0,d3x1,d3x2]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,z0x0,z0x1,d1x0,d1x3,d1x5,d2x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,yn,kz,z0x0,z0x1,d1x0,d1x5,d2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,z0x1,d0x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,z0x1,z0x2,d0x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,z0x1,z0x2,d0x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,gr,z0x0,z0x1,z0x2]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,un,ut,uv,yn,cm,ie,ef,gr,hw,z0x0,z0x1]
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
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hs,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.cz,un,ut,yn,ie,hs,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,cm,ie,hk,hL,hX,lmu,g0x0,y,d0x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,un,ut,yn,cm,ie,hs,rv,lmu,xmu,g0x0,y,d0x0]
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
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.so,h.cz,un,ut,yn,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,hg,ie,high.eq,wax0,wax1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,hg,ie,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 k (41) with d1x0|d1x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.so,h.cz,un,ut,ay,hg,ie,la,high.eq,wax0,wax1,wax2,d1x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,un,ut,av,yn,hg,la,high.eq,wax0,wax1,wax2,d0x0,d1x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ay,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,un,ut,ya,hg,ie,high.eq,wax0,wax1,wax2,d1x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,yn,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.bi,h.cz,av,yn,ay,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x0]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
      ·rcases step53 r (42) with d2x0|d2x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d0x1,d2x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,yn,high.eq,high.w2,g0x0,wax0,wax1,d0x2,d1x0,d2x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ay,ie,high.eq,g0x0,wax0,wax1,d0x1,d0x2,d1x0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,yn,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d1x0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 p (1031) with d3x0|d3x0
        ·rcases step53 w (86) with d4x0|d4x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ya,hg,ie,high.eq,wax0,d0x3,d1x0,d3x0,d4x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ay,ie,lm,high.eq,g0x0,wax0,wax1,d2x0,d4x0]
        ·rcases step53 w (86) with d4x0|d4x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ya,hg,high.eq,d0x1,d1x0,d4x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ay,ie,lm,high.eq,g0x0,wax0,wax1,d2x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,d0x1,d2x0,d2x1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d1x0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 p (1031) with d3x0|d3x0
        ·rcases step53 w (86) with d4x0|d4x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,ya,hg,ie,high.eq,wax0,d0x3,d1x0,d3x0,d4x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ay,ie,lm,high.eq,g0x0,wax0,wax1,d2x0,d4x0]
        ·rcases step53 w (86) with d4x0|d4x0
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ya,hg,high.eq,d0x1,d1x0,d4x0]
         ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,ut,ay,ie,lm,high.eq,g0x0,wax0,wax1,d2x0,d4x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ie,high.w2,d0x1,d2x0,d2x1]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,yn,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,ie,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,ie,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,yn,ie,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,ie,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.ha,h.bi,h.so,h.cz,un,ut,av,yn,ie,lm,high.w2,g0x0,g0x1,y,d0x1,d0x2]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,yn,ie,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,un,ut,yn,cm,ie,la,high.eq,high.w2,g0x1,y]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payF067:Rules53 .f 16 ⟨456040149,163111762,-377255591,100000200,119849754,56738113,-45846919,0,39805591,50,0,100000000,-86731436,20,5097229,0,2211419⟩:=by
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
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.cz,un,ut,ezr,erz,kz,l0,y0]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -16:=by omega
   rcases h.neg hz with d0x0|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with d1x0|d1x0
    ·linarith only[h.q.hv.1,ez,kwz,tf,d1x0]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,y0,d0x0,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.so,h.cz,un,ut,y0,d0x0,d1x0,d2x0,d3x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,tf,y0,d0x0,d3x0,d3x3,d3x5]
   ·rcases splitGap53 h.q.hp (by decide) (2) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,ez,tf,y0,d0x0,d0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,uv,y0,d0x0,d0x1,d1x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases more (by omega) with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,ie,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,z0x0,z0x1,d0x0]
   ·rcases hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,ie,z0x1,d0x0,d1x0]
    ·linarith only[h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,av,cm,hg,ie,ef,z0x1,d0x0,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uv,av,cm,ie,her,hw,z0x1,d0x0,d1x0]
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
    ·linarith only[h.q.hc,h.q.he.1,h.b0,h.bi,h.so,h.cz,un,ut,av,hg,ie,hk,hL,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.b0,h.bi,h.so,h.cz,un,ut,av,hg,ie,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.b0,h.bi,h.so,h.cz,un,ut,av,hg,ie,hk,wax0,wax1,wax3,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
     ·rcases step53 w (5) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,un,ut,hg,ie,hk,wax0,wax1,wax3,d0x0,d1x0,d2x0]
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hs,d1x0,d2x0]
     ·rcases step53 w (4) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,un,ut,uv,ie,hk,g0x0,wax1,wax3,d1x0,d2x0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 k (2) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hv.1,h.so,h.cz,un,ut,ie,hk,hs,g0x0,wax1,wax3,d1x0,d4x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,hk,g0x0,wax1,wax3,d1x0,d3x0,d4x0]
       ·have vr:=hv d3x0
        linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ie,hk,g0x0,wax1,wax3,d2x0,d3x0,d3x5]
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.so,h.cz,un,ut,ie,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.ha,h.b0,h.bi,h.so,h.cz,un,ut,av,cm,ie,hs,rv,lmu,g0x0,y,d0x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·linarith only[g0x0,d1x0]
    ·linarith only[h.q.he.1,h.b0,h.bi,h.so,h.cz,un,ut,ie,hk,rv,lmu,g0x0,y,d0x0,d1x1]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.q.he.2,h.bi,h.so,h.cz,un,ut,uv,ie,hk,lmu,y,d0x0,d1x0,d1x1,d2x0]
     ·linarith only[h.q.hi,h.q.hs,h.bi,h.so,h.cz,un,ut,ie,hk,rv,y,d1x0,d1x1,d2x0,d2x1]
    ·linarith only[h.q.he.1,h.b0,h.bi,h.so,h.cz,un,ut,cm,ie,hk,rv,lmu,y,d0x0,d1x1]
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
   ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.so,h.cz,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (14) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.so,h.cz,un,ut,av,hg,ie,la,high.eq,wax0,wax1,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,hg,la,high.eq,wax0,wax1,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,g0x0,wax0,wax1,d1x0,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
      ·linarith only[h.q.he.2,hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hi,ie,hw,high.eq,g0x0,d1x0,d1x1,d2x0]
   ·linarith only[h.q.hc,h.q.he.1,h.b0,h.bi,h.so,h.cz,un,ut,av,hg,ie,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,un,ut,av,hg,ie,la,high.eq,wax0,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (10) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,un,ut,ie,g0x0,wax0,wax2,d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,g0x0,wax0,wax2,d0x0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax2,d0x0,d1x0,d1x1,d1x5]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
      ·rcases step53 r (10) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x2,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1,d2x0]
     ·rcases step53 k (13) with d2x0|d2x0
      ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x0,d1x1,d2x0]
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,wax0,wax1,wax2,d0x0,d1x2,d2x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d1x1,d2x0]
      ·rcases step53 p (71) with d3x0|d3x0
       ·rcases step53 r (11) with d4x0|d4x0
        ·linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d2x0,d4x0]
        ·rcases step53 k (13) with d5x0|d5x0
         ·rcases step53 e (0) with d6x0|d6x0
          ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d5x0,d6x0]
          ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x2,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x3,d3x0,d5x0]
       ·rcases step53 w (22) with d4x0|d4x0
        ·linarith only[h.q.he.1,ya,hg,high.eq,d1x1,d2x0,d4x0]
        ·rcases step53 r (12) with d5x0|d5x0
         ·rcases step53 e (0) with d6x0|d6x0
          ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d4x0,d5x0,d6x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.w5,g0x0,wax0,wax1,wax2,d0x0,d5x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d1x1,d2x0]
      ·rcases step53 p (71) with d3x0|d3x0
       ·rcases step53 r (11) with d4x0|d4x0
        ·linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d2x0,d4x0]
        ·rcases step53 k (13) with d5x0|d5x0
         ·rcases step53 e (0) with d6x0|d6x0
          ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d5x0,d6x0]
          ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x2,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x3,d3x0,d5x0]
       ·rcases step53 w (22) with d4x0|d4x0
        ·linarith only[h.q.he.1,ya,hg,high.eq,d1x1,d2x0,d4x0]
        ·rcases step53 r (12) with d5x0|d5x0
         ·rcases step53 e (0) with d6x0|d6x0
          ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d4x0,d5x0,d6x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.w5,g0x0,wax0,wax1,wax2,d0x0,d5x0]
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[d0x4,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d0x0,d0x1,d2x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d1x2]
     ·linarith only[ie,high.w2,d0x0,d0x1,d1x1]
     ·linarith only[ie,high.w2,d0x0,d0x1,d1x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.ha,h.b0,h.bi,h.so,h.cz,un,ut,av,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.ha,h.b0,h.bi,h.so,h.cz,un,ut,av,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hi,h.bi,h.cz,un,ut,av,cm,ie,lm,la,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option linter.unusedVariables false

theorem passF067 {x:ℕ→ℚ} {z back joint cr xr sr:ℚ}
 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
 (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (fee:Fee53 .f ((x 18-x 19)/2) (x 15-2*x 19) (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) sr)
 (prices:∀ d:Line53,Eligible53 .f 16 d → 0≤d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr)
 (ly:x 15-2*x 19≤11200) (cap:joint≤x 15-2*x 19):Tight71 x z:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have row:=prices ⟨456040149,163111762,-377255591,100000200,119849754,56738113,-45846919,0,39805591,50,0,100000000,-86731436,20,5097229,0,2211419⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payF067⟩
 norm_num[Line53.total,Line53.offset] at row
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with sig|sig
 ·rw[max_eq_left sig] at fee
  constructor
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n1,b.n3,b.p8,b.p10,gate.short41b,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,gate.short63,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n1,b.p8,b.p10,gate.short41b,ri,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,gate.cross3,gate.cross15,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.p10,gate.short41b,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,b.r3,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.hz,b.n3,b.short39,b.r0,b.r3,gate.cross13,ri,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,gate.short63,mn,ly,fee,row,band.cc,band.xx,cap]
  ·by_contra! bad
   obtain ⟨bad0,bad1⟩:=bad
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,b.r3,gate.cross3,mn,bad0,ly,fee,row,band.cc,band.xx,cap]
 ·rw[max_eq_right sig] at fee
  constructor
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n1,b.n3,b.p8,b.p10,gate.short41b,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,gate.short63,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n1,b.p8,b.p10,gate.short41b,ri,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,gate.cross3,gate.cross15,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.p10,gate.short41b,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n3,b.short39,b.r0,ri,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,gate.short63,mn,ly,fee,row,band.cc,band.xx,cap]
  ·by_contra! bad
   obtain ⟨bad0,bad1⟩:=bad
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,gate.cross3,mn,bad0,ly,fee,row,band.cc,band.xx,cap]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end

section
set_option Elab.async false

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem jpayA64x1150:Rules53 .a 64 ⟨11250003000,625003000,-9999997000,2577144292,2422856108,-2034526414,-516466862,0,1557929153,120,0,704763407,-2298221375,747806003,107176648,0,124634332⟩:=by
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
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,ezr,z0x0,z0x1,z0x3,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.so,h.cz,un,ezr,z0x0,z0x1,z0x3,d1x0]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.cz,ut,ez,z0x0,z0x1,z0x3,d0x0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.cz,re,ut,erz,z0x1,z0x3,d0x0,d1x0,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,z0x0,z0x1,z0x3,d0x1,d2x0,d2x1,d2x5,ve,vr]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,z0x3,d0x1,d0x2]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,ezr,z0x0,z0x1,z0x3,z0x4,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.so,un,ezr,z0x0,z0x1,z0x3,z0x4,d1x0]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,ut,ez,z0x0,z0x1,z0x3,z0x4,d0x0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,re,ut,erz,z0x1,z0x3,z0x4,d0x0,d1x0,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,z0x0,z0x1,z0x3,z0x4,d0x1,d2x0,d2x1,d2x5,ve,vr]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,ezr,z0x0,z0x1,z0x3,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,ezr,z0x0,z0x1,z0x3,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,ezr,z0x0,z0x1,z0x3,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,ezr,z0x0,z0x1,z0x3,z0x4,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,ezr,z0x0,z0x1,z0x3,z0x4,d0x1,d0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,un,ut,ezr,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,z0x0,z0x1]
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases splitGap53 h.q.hp (by decide) (7) with d1x0|d1x0
    ·linarith only[h.q.hv.1,ez,kwz,z0x0,d1x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·linarith only[d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,z0x0,z0x2,d0x0,d1x0,d2x0,d4x0]
      ·rcases step53 k (-1) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pole.1,z0x0,z0x2,d1x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x2,d0x0,d1x0,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ez,z0x0,z0x2,d0x0,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ez,z0x0,z0x2,d0x0,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ez,z0x0,z0x2,d0x0,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ez,z0x0,z0x2,d0x0,d2x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.cz,h.pay.pole.1,ez,z0x0,z0x2,d0x0,d2x0,d3x1,d3x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,uk,ez,z0x0,z0x2,d0x0,d1x0,d2x0,d2x1]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,z0x0,z0x2,d0x0,d0x3,d0x5,ve,d1x0]
    ·rcases splitGap53 h.q.hp (by decide) (8) with d2x0|d2x0
     ·linarith only[z0x0,d0x0,ve,d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,z0x0,z0x2,d0x0,d0x5,d1x0,d2x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,ut,uv,uk,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.hK,h.b0,h.bi,h.so,h.cz,ut,uk,cm,hg,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,cm,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.bi,h.so,h.cz,ut,uv,cm,hg,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,cm,hg,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,ut,uv,cm,ie,gr,her,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,ut,uv,cm,gr,her,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hg,hk,hL,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,ut,uv,hg,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hg,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,ut,uv,hg,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,av,hg,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,ut,uv,hg,hk,wax0,wax1,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 w (1) with d2x0|d2x0
      ·rcases step53 k (-1) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.q.hs,re,ie,hk,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,re,hk,g0x0,wax0,wax2,d0x0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,hk,g0x0,wax0,wax2,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,uk,ur,hk,g0x0,wax0,wax2,d0x0,d1x0,d1x1]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ie,hk,g0x0,wax0,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,re,un,ut,av,cm,hk,rv,lmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hk,lmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[g0x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,re,ut,uv,hk,rv,g0x0,y,d1x0,d1x1,d2x1]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases step53 w (1) with d5x0|d5x0
        ·rcases step53 k (-1) with d6x0|d6x0
         ·linarith only[h.q.hv.1,h.q.hs,re,ie,hk,d5x0,d6x0]
         ·linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,re,hk,y,d1x0,d1x1,d2x0,d2x1,d3x0,d4x0,d6x0]
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,hk,y,d1x0,d1x1,d2x0,d2x1,d4x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.cz,uk,ur,hk,y,d1x0,d1x1,d2x0,d2x1,d3x0,d4x0,d4x1]
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·linarith only[h.q.he.2,vr,d4x0]
       ·linarith only[h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ie,hk,y,d1x0,d1x1,d2x0,d2x1,d3x0,d3x5,d4x0]
     ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,re,ut,ue,cm,hk,rv,y,d1x0,d1x1,d2x1]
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
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.cz,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,ut,av,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 r (44) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax2,d1x0,d2x0,d3x0]
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d0x0,d2x2]
     ·linarith only[h.q.he.2,hg,high.eq,wax0,d0x0,d1x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,ut,uv,ie,g0x0,wax0,wax2,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[d1x0,d2x0]
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (20) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d2x0]
      ·rcases step53 r (42) with d3x0|d3x0
       ·linarith only[h.q.ha,hg,high.eq,d1x1,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x2,d3x0]
     ·rcases step53 b (0) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.he.2,h.bi,d0x0,d1x1,d2x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d1x1,d2x0]
      ·rcases step53 k (52) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d3x0]
       ·linarith only[h.q.hc,h.bi,h.cz,ut,ya,hg,lm,high.eq,wax0,wax1,wax2,d0x0,d1x0,d1x1,d2x0,d3x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d1x1,d2x0]
      ·rcases step53 k (52) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d3x0]
       ·linarith only[h.q.hc,h.bi,h.cz,ut,ya,hg,lm,high.eq,wax0,wax1,wax2,d0x0,d1x0,d1x1,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,uv,av,lm,high.eq,high.w2,g0x0,wax0,wax1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,uv,av,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
end

section
set_option linter.all false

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
  linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,gate.short41b,gate.cross13,band.cap,band.cc,fee,hy,row]
 ·rw[max_eq_right sig] at fee
  exfalso
  linarith only[b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,gate.short41b,gate.cross13,band.cap,band.cc,fee,hy,row,sig]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end

section
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem certJoin70E32u553cv:EvenRules53 32 ⟨150000450,11728999,29228822,18326214,10995958,-17592923,-16859933,0,4398293,35185996,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,re,un,ez,d0x0,d1x0]
   ·rcases step53 k (-1) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pole.1,un,ez,d0x0,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·rcases step53 r (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,re,un,d0x0,d2x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ay,ez,erz,d0x0,d1x1,d3x0,d4x0]
     ·rcases step53 e (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,h.oddLimit,un,d0x0,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ez,erz,d0x0,d4x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ez,d0x0,d1x1,d1x2,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,d0x0,d2x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ez,d0x0,d1x1,d1x2,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,d0x0,d2x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ez,d0x0,d1x1,d1x2,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,d0x0,d2x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ez,d0x0,d1x1,d1x2,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,d0x0,d2x0]
   ·rcases step53 k (0) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,ez,d0x0,d1x1,d1x2,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,d0x0,d2x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,erz,d0x0]
  ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hK,h.bi,h.so,un,ut,ez,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.q.hs,h.bi,h.so,re,un,ut,hg,ie,hw]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with d0x0|d0x0
  ·rcases step53 w (38) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (1) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.so,un,ut,cm,hg,ie,la,hw,high.eq,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,un,ut,cm,hg,high.eq,d1x0,d2x0]
   ·rcases splitGap53 h.q.hp (by decide) (12) with d2x0|d2x0
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.so,un,ut,cm,hg,ie,d0x0,d1x0,d2x0]
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.so,un,cm,hg,ie,d0x0,d1x0,d2x0,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.b0,h.so,ie,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.so,un,ut,ie,la,hw,high.eq,d0x0,d4x0,d4x1]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d4x0]
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hw,high.eq,d0x0,d4x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d3x1,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (13) with d5x0|d5x0
       ·rcases step53 w (39) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,cm,hg,ie,high.eq,d3x1,d5x0,d6x0]
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,cm,hg,ie,d0x0,d2x0,d6x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.pole.1,un,cm,hg,ie,d0x0,d5x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.2,h.q.hv.1,h.b0,h.bi,h.so,h.pay.pole.1,un,cm,hg,high.eq,d0x0,d3x2]
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,un,ie,lm,high.eq,high.w5,d0x0,d1x0,d2x0]
    ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,un,ut,ie,lm,high.eq,d0x0,d1x0,d2x0]
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x1,d2x2,d3x1]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x1,d2x2,d3x1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d2x1,d4x0]
      ·rcases step53 k (26) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,d0x0,d1x0,d2x1,d2x2,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d1x0,d2x2,d4x0,d5x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[ay,d2x1,d4x0]
      ·rcases step53 k (26) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,ie,high.eq,d0x0,d1x0,d2x1,d2x2,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,d1x0,d2x2,d4x0,d5x0]
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[d2x0,d3x0]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,high.eq,d0x0,d1x0,d2x1,d3x1,d3x2]
     ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.pay.pole.1,un,lm,high.eq,high.w5,d0x0,d1x0,d3x1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,lm,high.eq,d0x0,d1x0,d2x1,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ay,high.eq,d1x0,d3x1,d4x0,d5x0]
      ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d4x0,d5x0]
       ·rcases step53 k (26) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d5x0,d6x0]
        ·rcases splitGap53 h.q.hp (by decide) (12) with d7x0|d7x0
         ·rcases step53 w (45) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,hg,d5x0,d6x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.w5,d1x0,d6x0,d7x0,d8x0]
         ·rcases step53 k (27) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.w5,d0x0,d1x0,d7x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.w5,d0x0,d1x0,d8x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,lm,high.eq,d0x0,d1x0,d2x1,d5x0]
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,ay,high.eq,d1x0,d3x1,d4x0,d5x0]
      ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
       ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ya,ie,high.eq,high.w5,d0x0,d1x0,d4x0,d5x0]
       ·rcases step53 k (26) with d6x0|d6x0
        ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hv.1,h.q.hv.2,ie,high.w5,d0x0,d1x0,d5x0,d6x0]
        ·rcases splitGap53 h.q.hp (by decide) (12) with d7x0|d7x0
         ·rcases step53 w (45) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.pay.pole.1,un,hg,d5x0,d6x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.w5,d1x0,d6x0,d7x0,d8x0]
         ·rcases step53 k (27) with d8x0|d8x0
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.w5,d0x0,d1x0,d7x0,d8x0]
          ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,un,ie,high.w5,d0x0,d1x0,d8x0]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,un,ut,ie,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,un,ut,ie,lm,high.eq,high.w2,d1x0,d1x1]
   ·linarith («discharger» := by first | (clear * -; grind only; done) | ring1) only[h.q.he.1,h.q.hv.1,h.bi,h.so,un,ut,cm,ie,lm,high.eq,high.w2,d1x1]

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payP267:Rules53 .p 16 ⟨576214657,288103274,-272386279,100000200,123622022,-223621622,-65989593,3424552,6050555,50,0,100000000,-58930621,20,5977962,3025253,4323844⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,yn,ezr,erz,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,yn,ezr,erz,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,re,un,ut,yn,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,re,un,ut,yn,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,re,un,ut,yn,erz,z0x0,z0x1]
  ·rcases splitGap53 h.q.hp (by decide) (1) with d0x0|d0x0
   ·linarith only[h.q.hv.1,ez,kwz,z0x0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,ay,ez,az,z0x0,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,yn,ez,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,ez,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,yn,cm,hg,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,cm,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,yn,cm,hg,z0x1,z0x2,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,cm,hg,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,yn,cm,gr,her,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,yn,cm,gr,her,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,hg,hk,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,yn,hg,hk,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,yn,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases nu with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,hg,hk,wax0,wax1,wax2,wax3,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,hg,hk,wax0,wax1,wax2,wax3,d0x0,d1x0]
    ·have vr:=hv d0x0
     rcases nu with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,yn,hg,hk,wax0,wax1,wax2,wax3,d0x0,d0x1,d0x5,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,yn,hg,hk,wax0,wax1,wax2,wax3,d0x0,d0x5,d1x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.cz,re,un,ut,yn,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases step53 k (0) with d2x0|d2x0
      ·rcases step53 b (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.so,h.cz,un,ut,yn,hs,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,re,un,ut,yn,hk,g0x0,wax0,wax1,wax2,d0x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,yn,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,yn,hk,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,cm,hk,hX,lmu,xmu,g0x0,y,d0x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·linarith only[g0x0,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,re,un,ut,yn,hk,rv,lmu,xmu,g0x0,y,d0x0,d1x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,re,un,ut,yn,hk,rv,lmu,xmu,y,d0x0,d1x0,d1x1]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,re,un,ut,yn,hk,rv,lmu,xmu,y,d0x0,d1x0,d1x1]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,yn,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,yn,hg,la,high.eq,wax0,wax1]
   ·rcases step53 r (13) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,yn,hg,la,high.eq,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,hg,la,high.eq,wax0,wax1,wax2,wax3,d0x0]
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,un,ut,yn,hg,la,high.eq,wax0,wax1,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,ay,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x5]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,ay,lm,high.eq,high.w2,high.w5,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,av,yn,lm,high.eq,g0x0,wax0,wax1,d0x0,d1x0]
      ·rcases step53 k (17) with d2x0|d2x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,yn,lm,high.eq,g0x0,wax0,wax1,d0x0,d1x2,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,yn,high.eq,g0x0,wax1,eq7,d0x0,d2x0]
      ·rcases step53 k (17) with d2x0|d2x0
       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x0,d1x1,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,yn,high.eq,g0x0,wax1,eq7,d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,ay,lm,high.eq,g0x0,wax0,wax1,d0x0,d1x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,ay,lm,high.eq,g0x0,wax0,wax1,d0x0,d1x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d0x1,d0x5]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,ay,lm,high.eq,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,yn,la,high.eq,g0x0,g0x1,y,d1x0]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,yn,la,high.eq,g0x0,g0x1,y,d1x0,d1x1]
    ·rcases step53 r (21) with d2x0|d2x0
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,un,ut,yn,lm,high.w2,g0x0,g0x1,y,d1x0,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
      ·linarith only[h.q.he.2,d2x0,d3x0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,ay,high.eq,high.w5,g0x0,g0x1,y,d0x0,d1x0,d3x0]
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,yn,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,yn,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,yn,la,high.eq,g0x0,g0x1,y,d1x0]
    ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,ay,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x2,d2x0]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,un,ut,yn,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0]
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,yn,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0,d1x1,d1x2]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option linter.unusedVariables false

theorem passP267 {x:ℕ→ℚ} {z back joint cr xr sr:ℚ}
 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
 (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (fee:Fee53 .p ((x 18-x 19)/2) (x 15-2*x 19) (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) sr)
 (prices:∀ d:Line53,Eligible53 .p 16 d → 0≤d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr)
 (hy:31000≤x 15-2*x 19) (cap:joint≤x 15-2*x 19):Tight71 x z:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have row:=prices ⟨576214657,288103274,-272386279,100000200,123622022,-223621622,-65989593,3424552,6050555,50,0,100000000,-58930621,20,5977962,3025253,4323844⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payP267⟩
 norm_num[Line53.total,Line53.offset] at row
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with sig|sig
 ·rw[max_eq_left sig] at fee
  exfalso
  linarith only[b.hz,b.n0,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,gate.short41b,gate.cross13,band.cap,band.cc,band.xx,fee,hy,row]
 ·rw[max_eq_right sig] at fee
  exfalso
  linarith only[gate.short41b,gate.cross13,b.hz,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cap,band.cc,band.xx,fee,hy,row,sig]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end

set_option linter.all false

section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payF167:Rules53 .f 16 ⟨446484530,163111762,-409856911,100000200,119849754,-182572903,-45846919,0,39805591,239311066,0,100000000,-86731436,20,5097229,0,2211419⟩:=by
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
    ·rcases splitGap53 h.q.hp (by decide) (3) with d2x0|d2x0
     ·linarith only[h.q.hv.1,ez,kwz,d1x0,d2x0]
     ·rcases splitMultiple53 hb0 (by decide) (-3) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,ez,kz,kwz,y0,d3x0]
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,y0,d2x0,d3x0,d5x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,y0,d1x0,d4x0,d5x0,d5x3,d5x5,ve]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uv,ez,y0,d1x0,d4x0,d4x1]
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,uk,y0,d0x0,d1x0,d3x0,d4x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,y0,d0x0,d1x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pole.1,ut,ay,ez,tf,y0,d4x1,d5x0,d6x0]
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,y0,d0x0,d1x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,tf,y0,d6x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,d3x0,d4x1,d4x2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,tf,y0,d2x0,d3x0,d3x3,d3x5,ve]
     ·rcases splitGap53 h.q.hp (by decide) (2) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,y0,d0x0,d1x0,d2x0,d2x1,d4x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[tf,d2x1,d3x0,d4x0,ve]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,uv,y0,d1x0,d2x0,d3x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases more (by omega) with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,av,yn,ya,cm,hg,ie,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,z0x0,z0x1,d0x0]
   ·rcases hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,ie,z0x1,d0x0,d1x0]
    ·linarith only[h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,ie,ef,z0x1,d0x0,d1x0,d1x1]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uv,av,cm,ie,her,hw,z0x1,d0x0,d1x0]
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
    ·linarith only[h.q.hc,h.q.he.1,h.b0,h.bi,h.so,h.cz,un,ut,av,hg,ie,hk,hL,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.b0,h.bi,h.so,h.cz,un,ut,av,hg,ie,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.b0,h.bi,h.so,h.cz,un,ut,av,hg,ie,hk,wax0,wax1,wax3,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
     ·rcases step53 w (5) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,un,ut,hg,ie,hk,wax0,wax1,wax3,d0x0,d1x0,d2x0]
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hs,d1x0,d2x0]
     ·rcases step53 w (4) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,un,ut,uv,ie,hk,g0x0,wax1,wax3,d1x0,d2x0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 k (2) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hv.1,h.so,h.cz,un,ut,ie,hk,hs,g0x0,wax1,wax3,d1x0,d4x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,hk,g0x0,wax1,wax3,d1x0,d3x0,d4x0]
       ·have vr:=hv d3x0
        rcases step53 k (4) with d4x0|d4x0
        ·linarith only[d2x0,d3x3,d4x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,hk,g0x0,wax1,wax3,d2x0,d3x0,d3x5,d4x0]
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.so,h.cz,un,ut,ie,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.ha,h.b0,h.bi,h.so,h.cz,un,ut,av,cm,ie,hs,rv,lmu,g0x0,y,d0x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·linarith only[g0x0,d1x0]
    ·linarith only[h.q.he.1,h.b0,h.bi,h.so,h.cz,un,ut,ie,hk,rv,lmu,g0x0,y,d0x0,d1x1]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.q.he.2,h.bi,h.so,h.cz,un,ut,uv,ie,hk,lmu,y,d0x0,d1x0,d1x1,d2x0]
     ·linarith only[h.q.hi,h.q.hs,h.bi,h.so,h.cz,un,ut,ie,hk,rv,y,d1x0,d1x1,d2x0,d2x1]
    ·linarith only[h.q.he.1,h.b0,h.bi,h.so,h.cz,un,ut,cm,ie,hk,rv,lmu,y,d0x0,d1x1]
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
   ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.so,h.cz,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (14) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.so,h.cz,un,ut,av,hg,ie,la,high.eq,wax0,wax1,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,hg,la,high.eq,wax0,wax1,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,g0x0,wax0,wax1,d1x0,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
      ·linarith only[h.q.he.2,hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hi,ie,hw,high.eq,g0x0,d1x0,d1x1,d2x0]
   ·linarith only[h.q.hc,h.q.he.1,h.b0,h.bi,h.so,h.cz,un,ut,av,hg,ie,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,un,ut,av,hg,ie,la,high.eq,wax0,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (10) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,un,ut,ie,g0x0,wax0,wax2,d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,g0x0,wax0,wax2,d0x0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax2,d0x0,d1x0,d1x1,d1x5]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
      ·rcases step53 r (10) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x2,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1,d2x0]
     ·rcases step53 k (13) with d2x0|d2x0
      ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x0,d1x1,d2x0]
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,wax0,wax1,wax2,d0x0,d1x2,d2x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d1x1,d2x0]
      ·rcases step53 p (71) with d3x0|d3x0
       ·rcases step53 r (11) with d4x0|d4x0
        ·linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d2x0,d4x0]
        ·rcases step53 k (13) with d5x0|d5x0
         ·rcases step53 e (0) with d6x0|d6x0
          ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d5x0,d6x0]
          ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x2,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x3,d3x0,d5x0]
       ·rcases step53 w (22) with d4x0|d4x0
        ·linarith only[h.q.he.1,ya,hg,high.eq,d1x1,d2x0,d4x0]
        ·rcases step53 r (12) with d5x0|d5x0
         ·rcases step53 e (0) with d6x0|d6x0
          ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d4x0,d5x0,d6x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.w5,g0x0,wax0,wax1,wax2,d0x0,d5x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d1x1,d2x0]
      ·rcases step53 p (71) with d3x0|d3x0
       ·rcases step53 r (11) with d4x0|d4x0
        ·linarith only[h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d2x0,d4x0]
        ·rcases step53 k (13) with d5x0|d5x0
         ·rcases step53 e (0) with d6x0|d6x0
          ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d5x0,d6x0]
          ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x2,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x3,d3x0,d5x0]
       ·rcases step53 w (22) with d4x0|d4x0
        ·linarith only[h.q.he.1,ya,hg,high.eq,d1x1,d2x0,d4x0]
        ·rcases step53 r (12) with d5x0|d5x0
         ·rcases step53 e (0) with d6x0|d6x0
          ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d4x0,d5x0,d6x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.w5,g0x0,wax0,wax1,wax2,d0x0,d5x0]
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[d0x4,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d0x0,d0x1,d2x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d1x2]
     ·linarith only[ie,high.w2,d0x0,d0x1,d1x1]
     ·linarith only[ie,high.w2,d0x0,d0x1,d1x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.b0,h.bi,h.so,h.cz,un,ut,av,ie,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.b0,h.bi,h.so,h.cz,un,ut,av,ie,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hi,h.bi,h.cz,un,ut,av,cm,ie,lm,la,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option linter.unusedVariables false

theorem passF167 {x:ℕ→ℚ} {z back joint cr xr sr:ℚ}
 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
 (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (fee:Fee53 .f ((x 18-x 19)/2) (x 15-2*x 19) (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) sr)
 (prices:∀ d:Line53,Eligible53 .f 16 d → 0≤d.total 16 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr)
 (hy:11200≤x 15-2*x 19) (ly:x 15-2*x 19≤31000) (cap:320*joint≤2097152+133*(x 15-2*x 19)):Tight71 x z:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have row:=prices ⟨446484530,163111762,-409856911,100000200,119849754,-182572903,-45846919,0,39805591,239311066,0,100000000,-86731436,20,5097229,0,2211419⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payF167⟩
 norm_num[Line53.total,Line53.offset] at row
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with sig|sig
 ·rw[max_eq_left sig] at fee
  constructor
  ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,band.cap,band.cc,fee,cap,mn,row]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n1,b.p8,b.p10,b.tight42,gate.short63,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,gate.short41b,band.cap,band.cc,fee,cap,mn,row]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,gate.cross3,gate.cross15,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.p10,gate.short41b,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,b.r3,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.hz,b.n1,b.n3,b.r0,b.r3,gate.short41b,gate.cross15,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,gate.short41b,mn,ly,fee,row,band.cc,band.xx,cap]
  ·by_contra! bad
   obtain ⟨bad0,bad1⟩:=bad
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,b.r3,gate.cross3,mn,bad0,ly,fee,row,band.cc,band.xx,cap]
 ·rw[max_eq_right sig] at fee
  constructor
  ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cap,band.cc,fee,cap,mn,row,sig]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n1,b.p8,b.p10,b.tight42,gate.short63,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cap,band.cc,fee,cap,mn,row,sig]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,gate.cross3,gate.cross15,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,gate.cross3,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.p10,gate.short41b,mn,hy,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,gate.cross3,mn,ly,fee,row,band.cc,band.xx,cap]
  ·linarith only[b.n1,b.n3,b.p8,b.p10,b.p11,b.p15,b.p17,gate.short41b,band.cc,fee,ly,cap,mn,row,sig]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.p8,b.p10,gate.short41b,mn,ly,fee,row,band.cc,band.xx,cap]
  ·by_contra! bad
   obtain ⟨bad0,bad1⟩:=bad
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.r0,gate.cross3,mn,bad0,ly,fee,row,band.cc,band.xx,cap]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

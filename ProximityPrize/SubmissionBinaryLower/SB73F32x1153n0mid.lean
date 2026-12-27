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
theorem SB73F32x1153n0mid:Rules53 .f 32 ⟨7936,7936,-22912,5516,5940,-11456,-2420,0,818,0,0,1760,-3838,0,358,272,53⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[t0,erz,ezr,h.q.hc,h.pay.pole.1,un,l0,x0,y0]
  ·linarith only[erz,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,h.q.hX,y0,t0]
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·linarith only[d0x0,h.q.hv.1,kwz,ez,tf]
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·linarith only[h.q.he.2,ez,kwz,h.q.hc,h.q.hi,kz,ut,h.q.hL,h.q.hX,y0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·linarith only[d5x0,d3x0,d4x0]
        ·linarith only[h.so,d0x0,d2x0,h.q.hc,h.b0,d5x0,h.q.hL,h.q.hX,y0,h.q.he.2,d1x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (8) with d6x0|d6x0
         ·linarith only[d6x0,d0x0,d2x0,h.q.hc,h.q.hK,ut,h.q.hL,h.q.hX,y0,tf]
         ·linarith only[ay,h.q.he.2,d6x0,d4x1,h.q.hc,d2x0,h.q.hi,ut,h.q.hL,h.q.hX,y0,d5x0,d1x0]
        ·rcases step53 k (0) with d6x0|d6x0
         ·rcases step53 r (8) with d7x0|d7x0
          ·linarith only[d0x0,d7x0,h.q.hc,d2x0,ut,h.q.hL,h.q.hX,y0,kz,tf]
          ·rcases step53 e (0) with d8x0|d8x0
           ·linarith only[d2x0,h.so,d8x0,d7x0,h.q.hc,h.b0,ut,h.q.hL,h.q.hX,y0,d1x0]
           ·linarith only[d8x0,h.so,h.q.hv.1,d7x0,h.b0,d6x0,ez,d1x0]
         ·linarith only[h.q.hi,d0x0,h.q.hc,d6x0,d2x0,ut,h.q.hL,h.q.hX,y0,ez,tf]
       ·linarith only[h.q.he.2,d4x1,h.q.hc,h.b0,d4x2,h.so,ut,h.q.hL,h.q.hX,y0,d2x0,tf]
       ·linarith only[d4x1,h.so,h.q.hc,h.b0,d4x2,h.q.he.2,ut,h.q.hL,h.q.hX,y0,d2x0,tf]
       ·linarith only[h.q.he.2,d4x1,h.q.hc,h.b0,d4x2,h.so,ut,h.q.hL,h.q.hX,y0,d2x0,tf]
       ·linarith only[h.q.he.2,h.so,d4x1,h.q.hc,h.b0,d4x2,ut,h.q.hL,h.q.hX,y0,d2x0,tf]
       ·linarith only[h.q.he.2,h.so,d4x1,h.q.hc,h.b0,d4x2,ut,h.q.hL,h.q.hX,y0,d2x0,tf]
      ·linarith only[d3x1,h.q.he.2,d0x0,h.q.hc,d3x4,d2x0,h.q.hL,h.q.hX,y0,um,tf]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,kz,ve,h.q.hc,d2x0,h.q.hv.2,ut,h.q.hL,h.q.hX,y0,tf]
      ·rcases splitGap53 h.q.hp (by decide) (4) with d4x0|d4x0
       ·linarith only[d2x0,d3x1,d4x0,ve,tf]
       ·linarith only[ut,d4x0,h.q.hi,h.q.hc,d3x0,d2x0,h.q.hL,h.q.hX,y0,d1x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hi,d0x0,h.q.he.2,h.q.hK,h.so,h.q.hc,h.b0,h.q.hv.2,ut,h.q.hL,h.q.hX,z0x1,hg]
   ·linarith only[h.q.he.2,d0x0,h.q.hK,h.so,h.q.hi,h.q.hc,h.b0,h.q.hv.2,av,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d0x0,ut,h.q.hL,h.q.hX,z0x1,hg]
   ·linarith only[her,ef,h.q.he.2,h.q.hv.2,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pole.1,un,h.q.hL,h.q.hX,z0x1,hg]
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
    ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax0,hX,wax1,lmu,hg]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,ut,wax0,hX,wax1,lmu,hg]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,wax0,wax3,xmu,wax1]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,ut,hg,wax0,wax3,xmu,wax1]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,wax0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,d0x0,xmu,lmu,wax3]
    ·rcases splitGap53 h.q.hp (by decide) (7) with d1x0|d1x0
     ·linarith only[h.so,hk,h.q.he.2,lmu,wax0,h.q.hc,h.b0,d1x0,ut,hg,d0x0,xmu,h.q.hv.2,wax3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax2,g0x0,h.b0,h.q.he.2,ut,cm,wax1,d1x0,wax3]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,rv,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,xmu,lmu,wax2]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,g0x0,h.b0,h.q.he.2,ut,wax1,cm,wax0,d1x0,wax2]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (-1) with d3x0|d3x0
       ·linarith only[h.q.hv.2,re,h.q.hv.1,ie,h.b0,h.so,hk,d3x0]
       ·rcases step53 i (0) with d4x0|d4x0
        ·rcases step53 k (0) with d5x0|d5x0
         ·linarith only[re,h.b0,d4x0,h.q.hv.1,g0x0,hk,h.so,d5x0,ut,wax1,cm,wax0,wax2]
         ·linarith only[hk,re,d2x0,h.q.he.2,g0x0,h.q.hi,ut,wax1,cm,wax0,d5x0,wax2]
        ·linarith only[re,d3x0,ie,g0x0,h.q.he.2,hk,ut,wax1,cm,wax0,d4x0,wax2]
      ·have vr:=hv d2x0
       rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·linarith only[vr,h.q.he.2,d3x0]
       ·rcases step53 k (2) with d4x0|d4x0
        ·linarith only[d2x3,d3x0,d4x0,h.q.hi,d2x0,ie,hk]
        ·linarith only[d3x0,h.q.he.2,ut,g0x0,hk,d2x0,h.q.hi,wax1,cm,wax0,d4x0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,h.q.hv.2,h.so,rv,d0x0,av,h.b0,h.q.he.2,cm,h.pay.pole.1,un,y,xmu,lmu,g0x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·linarith only[d1x0,g0x0]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.he.2,h.b0,d1x1,ut,y,d2x0,xmu,lmu,g0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[d2x0,re,d3x0,hk,h.b0,h.so,h.q.he.2,ut,d2x1,d1x1,xmu,y,g0x0]
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·linarith only[vr,h.q.he.2,d4x0]
       ·linarith only[d2x0,d4x0,ie,h.q.hi,h.q.he.2,hk,h.b0,h.so,ut,d2x1,d1x1,xmu,y,g0x0]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.so,d1x1,h.q.hv.2,h.q.hi,d0x0,hk,h.b0,h.q.he.2,ut,y,d2x0,xmu,lmu,d1x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (-1) with d4x0|d4x0
       ·linarith only[h.q.hv.2,re,h.q.hv.1,ie,h.b0,h.so,hk,d4x0]
       ·rcases step53 i (0) with d5x0|d5x0
        ·rcases step53 k (0) with d6x0|d6x0
         ·linarith only[d2x0,re,h.b0,d5x0,h.q.hv.1,xmu,hk,h.so,d6x0,ut,d2x1,d1x1,y,d1x0]
         ·linarith only[hk,d2x0,re,d3x0,h.q.he.2,xmu,h.q.hi,ut,d2x1,d6x0,d1x1,y,d1x0]
        ·linarith only[d2x0,re,d4x0,ie,xmu,h.q.he.2,hk,ut,d2x1,d5x0,d1x1,y,d1x0]
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·linarith only[vr,h.q.he.2,d4x0]
       ·rcases step53 k (2) with d5x0|d5x0
        ·linarith only[d3x3,d4x0,d5x0,h.q.hi,d3x0,ie,hk]
        ·linarith only[d2x0,d4x0,h.q.he.2,ut,xmu,hk,d3x0,h.q.hi,d2x1,d5x0,d1x1,y,d1x0]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x1,d0x0,h.b0,h.q.he.2,ut,y,rv,xmu,lmu,cm]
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
   ·linarith only[h.q.hv.1,hw,h.q.hv.2,h.q.ha,h.so,h.b0,wax0,high.eq,hg]
   ·linarith only[high.eq,h.so,av,h.q.hv.2,h.q.he.2,h.q.hc,h.b0,h.pay.pole.1,hg,la,wax1,h.q.hX,wax2,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (13) with d2x0|d2x0
      ·linarith only[d2x0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,h.b0,h.q.he.2,hg,wax0]
      ·rcases step53 k (17) with d3x0|d3x0
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases step53 i (0) with d5x0|d5x0
         ·linarith only[d3x0,h.q.hv.1,high.eq,d0x0,d5x0,h.b0,hg,la]
         ·rcases h.highCash64 high with ⟨d6x0,d6x1⟩|d6x0|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
          ·linarith only[d4x0,h.q.hv.2,d2x0,d5x0,h.so,g0x0,d6x0,cm,h.q.he.2,h.b0,h.q.hL,h.q.hX,wax1,wax0]
          ·linarith only[d2x0,high.eq,cm,d5x0,g0x0,ie,h.q.he.2,ut,h.q.hL,h.q.hX,wax1,d6x0,wax0]
          ·linarith only[h.q.hv.1,high.eq,h.q.hv.2,d6x1,h.q.he.2,h.b0,h.so,hg,d0x0,wax0]
          ·linarith only[h.b0,h.q.hv.1,h.so,high.eq,d0x0,d6x2,hg,h.q.he.2,wax0]
        ·linarith only[h.b0,high.eq,d0x0,d4x2,h.q.hv.1,wax0,h.q.he.2,hg,h.q.hv.2,h.so]
       ·linarith only[high.eq,d1x0,d3x0,d2x0,h.q.hc,h.b0,h.q.he.2,h.q.hi,la,ut,h.q.hL,h.q.hX,wax1,wax0]
     ·linarith only[high.eq,d1x1,d1x3,d0x0,hg,h.q.he.2,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[d0x0,h.q.he.2,wax0,g0x0,h.b0,d1x0,ut,h.q.hL,h.q.hX,wax1,h.so,cm]
     ·linarith only[d1x0,high.eq,h.q.hi,ie,d0x0,g0x0,wax0,ut,h.q.hL,h.q.hX,wax1,d1x1,cm]
   ·linarith only[av,high.eq,h.b0,h.so,h.q.hv.2,h.q.hc,h.q.he.2,hg,h.pay.pole.1,un,wax1,wax2,wax3,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (11) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·linarith only[h.q.hv.2,h.q.hv.1,d2x0,h.q.ha,high.eq,h.q.he.2,h.b0,hg,h.so,wax0]
      ·linarith only[cm,d1x0,h.q.he.2,h.so,g0x0,h.b0,d2x0,ut,h.q.hL,wax1,wax2,wax0]
     ·linarith only[d0x0,d1x1,high.eq,d1x3,h.q.he.2,hg,wax0]
    ·linarith only[d0x0,h.so,h.q.hi,h.q.hv.2,g0x0,h.b0,h.q.he.2,cm,ut,h.q.hL,wax1,wax2,wax0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·linarith only[h.q.hv.2,lm,d0x0,high.eq,g0x0,av,cm,h.q.he.2,h.pay.pole.1,un,wax1,h.q.hX,wax2,wax0]
    ·linarith only[d0x0,h.q.hi,high.eq,g0x0,h.q.he.2,cm,high.w2,ut,wax1,h.q.hX,wax2,d0x1,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hi,h.q.hv.2,h.q.he.2,g0x0,high.w5,cm,high.w2,ut,h.q.hL,h.q.hX,y7,wax0]
    ·linarith only[ge8,h.q.he.2,h.q.hv.2,h.q.hi,g0x0,high.w5,cm,high.w2,ut,h.q.hL,h.q.hX,wax1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,h.q.hv.2,g0x1,high.w2,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,h.q.hX,y,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,g0x1,h.q.hv.2,high.w2,high.eq,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,h.q.hX,y,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,h.q.hv.2,high.w2,g0x1,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,h.q.hX,y,g0x0]

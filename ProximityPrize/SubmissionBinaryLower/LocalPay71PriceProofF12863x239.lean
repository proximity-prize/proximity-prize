import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false


section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x239:Rules53 .f 1024 ⟨11531089173,30000003000,-29999997000,-1333246917,22480715911,-21147452994,-1333254917,0,2193752587,30000005000,1580890758,2355349723,-12086784487,30000000100,562662618,1612144097,166656924⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -1024 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,un,ut,ue,ezr,t0,l0,x0,y0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.pay.floor,av,ez,ezr,erz,t0,y0,d1x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,um,ez,ezr,erz,az,t0,y0,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,t0,y0,d0x0,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,ut,erz,hz.hw,t0,y0,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,t0,y0,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,ez,az,hz.hw,t0,y0,d1x0,d1x2,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,t0,y0,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,t0,y0,d0x0,d1x0,d1x3]
  ·have tf:4*(k-r+w)≤ -1024:=by omega
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with d2x0|d2x0
     ·linarith only[h.q.hv.1,ez,kwz,tf,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,ut,ez,kwz,y0,d0x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,kwz,y0,d0x0,d2x0,d3x0,d4x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,d1x0,d3x0,d3x3,d3x5,ve]
    ·rcases splitGap53 h.q.hp (by decide) (127) with d2x0|d2x0
     ·linarith only[h.q.he.2,h.q.hv.1,tf,d1x1,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,ut,y0,d0x0,d1x0,d1x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,ut,y0,d0x0,d1x0,d1x1,d2x0,d3x0,d4x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases splitGap53 h.q.hp (by decide) (128) with d4x0|d4x0
       ·linarith only[tf,d1x1,d3x0,ve,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,kz,y0,d1x1,d3x0,d3x5,ve,d4x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with d3x0|d3x0
      ·linarith only[h.q.hv.1,ez,kwz,tf,d3x0]
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·linarith only[d0x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,kwz,y0,d0x1,d2x0,d3x0,d4x0]
     ·rcases splitGap53 h.q.hp (by decide) (127) with d3x0|d3x0
      ·linarith only[h.q.hv.1,ez,kwz,tf,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,uk,tf,y0,d0x1,d1x1,d2x0,d2x2,d3x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hK,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,uk,cm,hg,ie,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.floor,ut,uv,av,cm,hg,ie,gr,her,hw,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hk,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pos,ut,uv,hg,ie,hk,hs,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hk,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pos,ut,uv,hg,ie,hk,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hk,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pos,ut,uv,hg,ie,hk,hs,wax0,wax1,wax2,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,ut,ur,ie,hk,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.hr,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,ie,hk,hs,rv,lmu,xmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pos,ut,uv,cm,ie,hk,hs,lmu,xmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[g0x0,d2x0]
     ·linarith only[h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,ut,ur,ie,hk,hs,rv,xmu,g0x0,y,d1x0,d1x1,d2x1]
     ·linarith only[h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,ut,ur,ie,hk,hs,rv,xmu,y,d1x0,d1x1,d2x0,d2x1]
     ·linarith only[h.q.hi,h.b0,h.cz,h.pay.pos,ut,ur,cm,ie,hk,hs,rv,xmu,y,d0x0,d1x0,d1x1,d2x1]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (921) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,high.eq,wax0,wax1,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,ie,high.eq,wax0,wax1,d1x0,d2x1,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,d1x0,d1x1,d1x5]
   ·linarith only[h.q.hc,h.q.he.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,wax2,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (358) with d0x0|d0x0
    ·rcases step53 r (716) with d1x0|d1x0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.he.2,hg,high.eq,wax0,d0x0,d2x1,d2x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[d0x0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d2x0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.modT (by decide) (343) with d4x0|d4x0
        ·rcases step53 r (682) with d5x0|d5x0
         ·linarith only[h.q.hv.1,h.q.ha,hg,ie,lm,d2x0,d5x0]
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·rcases step53 i (0) with d7x0|d7x0
           ·rcases splitGap53 h.q.hp (by decide) (341) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d3x0,d5x0,d6x0,d7x0,d8x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.b0,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d3x0,d6x0,d7x0,d8x0]
           ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d3x0,d4x0,d5x0,d7x0]
          ·linarith only[d0x0,d6x4]
        ·rcases step53 a (0) with d5x0|d5x0
         ·rcases step53 r (682) with d6x0|d6x0
          ·linarith only[h.q.hv.1,h.q.ha,hg,ie,lm,d2x0,d6x0]
          ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,h.pay.floor,un,av,ie,high.eq,g0x0,wax0,wax1,wax2,d1x1,d4x0,d5x0,d6x0]
         ·rcases splitGap53 h.modT (by decide) (344) with d6x0|d6x0
          ·rcases step53 i (0) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,h.pay.floor,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d3x0,d4x0,d5x0,d7x0]
           ·rcases step53 p (1307) with d8x0|d8x0
            ·rcases step53 a (1) with d9x0|d9x0
             ·linarith only[h.q.hv.1,un,ie,high.eq,g0x0,wax0,d1x1,d2x0,d6x0,d7x0,d8x0,d9x0]
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d10x0|d10x0
              ·linarith only[ay,d9x0,d10x0]
              ·rcases step53 k (852) with d11x0|d11x0
               ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d11x0]
               ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.b0,h.cz,ie,high.eq,g0x0,wax0,wax1,wax2,d1x1,d3x0,d6x0,d7x0,d8x0,d11x0]
            ·rcases step53 k (852) with d9x0|d9x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d9x0]
             ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.b0,h.cz,ie,high.eq,g0x0,wax0,wax1,wax2,d1x1,d3x0,d5x0,d6x0,d7x0,d9x0]
          ·rcases step53 k (852) with d7x0|d7x0
           ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d7x0]
           ·rcases h.vCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4,d8x5⟩
            ·rcases step53 p (1301) with d9x0|d9x0
             ·rcases step53 T (1380) with d10x0|d10x0
              ·rcases step53 a (1) with d11x0|d11x0
               ·linarith only[h.q.hv.1,h.pay.floor,un,ie,high.eq,g0x0,wax0,d1x1,d7x0,d9x0,d10x0,d11x0]
               ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,d1x1,d3x0,d6x0,d7x0,d8x0,d11x0]
              ·rcases splitGap53 h.modT (by decide) (345) with d11x0|d11x0
               ·linarith only[d3x0,d10x0,d11x0]
               ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,hg,ie,high.eq,wax0,wax1,wax2,d3x0,d5x0,d7x0,d11x0]
             ·rcases step53 e (0) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d3x0,d5x0,d6x0,d10x0]
              ·rcases step53 i (0) with d11x0|d11x0
               ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,d3x0,d5x0,d6x0,d8x0,d10x0,d11x0]
               ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,g0x0,wax0,wax1,wax2,d1x1,d2x0,d3x0,d5x0,d7x0,d8x0,d9x0,d10x0,d11x0]
            ·linarith only[un,d6x0,d8x4]
       ·rcases splitGap53 h.q.hp (by decide) (341) with d4x0|d4x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d3x2,d4x0]
        ·rcases splitGap53 h.modT (by decide) (341) with d5x0|d5x0
         ·rcases step53 p (1329) with d6x0|d6x0
          ·rcases step53 k (853) with d7x0|d7x0
           ·linarith only[h.q.hv.1,ie,lm,high.eq,high.w5,g0x0,wax0,d1x1,d3x0,d5x0,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,uv,high.eq,g0x0,wax0,wax1,wax2,d1x1,d3x0,d5x0,d6x0,d7x0]
          ·rcases step53 k (853) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.cz,um,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x1,d4x0,d5x0,d7x0]
           ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,uv,high.eq,g0x0,wax0,wax1,wax2,d1x1,d3x0,d3x2,d5x0,d7x0]
         ·rcases step53 a (3) with d6x0|d6x0
          ·rcases step53 k (853) with d7x0|d7x0
           ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d4x0,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.floor,uv,high.eq,g0x0,wax0,wax1,wax2,d1x1,d3x0,d3x2,d7x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
           ·linarith only[ay,d6x0,d7x0]
           ·rcases step53 r (684) with d8x0|d8x0
            ·linarith only[h.q.hv.1,hg,ie,lm,d4x0,d6x0,d8x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x1,d8x0]
    ·rcases splitGap53 h.q.hp (by decide) (340) with d1x0|d1x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d1x0]
     ·rcases step53 p (3358) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d2x0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 a (0) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d4x0]
        ·rcases step53 i (0) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x2,d0x3,d3x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x0,d2x0,d5x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.b0,h.cz,h.pay.pole.1,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x3,d3x0,d3x1,d3x5]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·linarith only[d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.b0,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x0,d2x1,d2x2,d2x3]
      ·rcases step53 i (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.b0,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x3,d3x0]
       ·linarith only[h.q.he.2,d0x1,d1x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d0x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax0,y7,d0x0,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,un,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,un,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,ie,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x49gen71s0r13 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -H ∨ 0≤4*(k-r+w):=by simpa using splitMultiple53 hb0 (by omega) (-1)
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.so,h.cz,re,un,ut,ezr,kwz,l0,y0]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ue,hmin,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -H:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases splitMultiple53 hwke (by decide) (-1) with d1x0|d1x0
    ·linarith only[h.q.hv.1,ez,kwz,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.cz,ut,uk,hmin,kwz,tf,y0,d0x0,d1x0]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,kz,kwz,tf,y0,d0x0,d0x5,ve]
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
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,hmin,hg,z0x1,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,hmin,hg,z0x0,z0x1,d1x0]
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,z0x0,z0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hmin,hg,z0x0,z0x1,d1x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,ut,uv,cm,hmin,ie,gr,her,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,hk,hL,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hmin,hg,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,hmin,hg,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,hk,lmu,wax0,wax3,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (31) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,hmin,hg,hk,lmu,wax0,wax3,d0x0,d1x0]
     ·rcases splitMultiple53 h.hd (by decide) (8) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,ut,uv,ie,hk,g0x0,wax1,wax3,d1x0,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (35) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,um,ut,hg,ie,hk,lmu,wax0,wax3,d0x0,d2x0,d3x0]
       ·rcases splitMultiple53 h.hd (by decide) (9) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,ut,uv,ie,hk,g0x0,wax1,wax3,d3x0,d4x0]
        ·rcases splitGap53 h.q.hp (by decide) (39) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,um,ut,hg,ie,hk,lmu,wax0,wax3,d0x0,d4x0,d5x0]
         ·rcases splitMultiple53 h.hd (by decide) (10) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,ut,uv,ie,hk,g0x0,wax1,wax3,d5x0,d6x0]
          ·rcases splitGap53 h.q.hp (by decide) (43) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,um,ut,hg,ie,hk,lmu,wax0,wax3,d0x0,d6x0,d7x0]
           ·rcases splitMultiple53 h.hd (by decide) (11) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,ut,uv,ie,hk,g0x0,wax1,wax3,d7x0,d8x0]
            ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,uv,hg,ie,hk,lmu,wax0,wax3,d0x0,d8x0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.cz,ut,ue,hmin,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,re,ut,av,cm,hmin,hk,lmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,hmin,hk,lmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[hmin,g0x0,d2x0]
     ·linarith only[h.q.hi,h.b0,h.so,h.cz,ut,ue,hmin,ie,hk,rv,g0x0,y,d0x0,d1x0,d1x1,d2x1]
     ·linarith only[h.q.hi,h.b0,h.so,h.cz,ut,ue,cm,hmin,ie,hk,rv,y,d0x0,d1x0,d1x1,d2x0]
     ·linarith only[h.q.hi,h.b0,h.so,h.cz,ut,ue,cm,hmin,ie,hk,rv,y,d0x0,d1x0,d1x1,d2x1]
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
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitMultiple53 hgre (by decide) (-44) with d1x0|d1x0
     ·rcases splitMultiple53 h.hd (by decide) (8) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,la,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x0]
      ·rcases splitMultiple53 hgap (by decide) (7) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,uv,hg,ie,high.eq,wax0,wax1,d0x0,d2x0,d3x0]
       ·rcases splitMultiple53 hkpe (by decide) (21) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax1,d0x0,d3x0,d4x0]
        ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
         ·linarith only[h.q.he.2,wax0,d3x0,d4x0,d5x0]
         ·rcases splitMultiple53 hgap (by decide) (8) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,d0x0,d5x0,d6x0]
          ·rcases splitMultiple53 h.hd (by decide) (10) with d7x0|d7x0
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d6x0,d7x0]
           ·rcases splitMultiple53 hgre (by decide) (-61) with d8x0|d8x0
            ·rcases splitMultiple53 h.hd (by decide) (11) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,la,high.eq,g0x0,wax0,wax1,d0x0,d8x0,d9x0]
             ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax1,d0x0,d9x0]
            ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax1,d0x0,d7x0,d8x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,hmin,hg,la,high.eq,wax0,wax1,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hmin,hg,high.eq,wax0,wax1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitMultiple53 hkpe (by decide) (21) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,hmin,hg,la,high.eq,wax0,wax2,d0x0,d1x0]
     ·rcases splitMultiple53 h.hd (by decide) (8) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,uv,high.eq,g0x0,wax0,wax2,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax2,d0x0,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hmin,hg,high.eq,wax0,wax2,d0x1,d0x2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,av,hmin,lm,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·linarith only[d0x0,d3x0]
       ·rcases step53 r (85) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,av,hmin,hg,lm,high.w2,wax0,wax1,wax2,d2x0,d4x0]
        ·rcases splitMultiple53 h.hd (by decide) (8) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d4x0,d5x0]
         ·rcases splitMultiple53 hrp (by decide) (-25) with d6x0|d6x0
          ·rcases splitMultiple53 h.hd (by decide) (9) with d7x0|d7x0
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d6x0,d7x0]
           ·rcases splitMultiple53 hgre (by decide) (1) with d8x0|d8x0
            ·rcases step53 e (0) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d7x0,d9x0]
             ·rcases h.uCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩
              ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d7x0,d8x0,d9x0,d10x0]
              ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,um,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d7x0,d10x2]
            ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x0,d2x0,d5x0,d6x0]
     ·linarith only[d0x0,d1x4]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitMultiple53 hgap (by decide) (21) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ut,hmin,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x0,d2x0]
      ·rcases splitMultiple53 hkpe (by decide) (27) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d2x0,d3x0]
       ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
        ·linarith only[h.q.he.2,wax0,d2x0,d3x0,d4x0]
        ·rcases splitMultiple53 hkpe (by decide) (30) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d4x0,d5x0]
         ·rcases splitMultiple53 h.hd (by decide) (9) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d1x0,d5x0,d6x0]
          ·rcases step53 e (0) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d1x0,d6x0,d7x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x0,d1x1,d1x5]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (85) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.ha,hmin,hg,lm,d0x1,d1x0,d2x0]
      ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0]
       ·rcases splitMultiple53 hrp (by decide) (-25) with d4x0|d4x0
        ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
         ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,g0x0,d0x1,d4x0,d5x0]
         ·rcases splitMultiple53 hgre (by decide) (1) with d6x0|d6x0
          ·rcases step53 p (508) with d7x0|d7x0
           ·rcases step53 k (133) with d8x0|d8x0
            ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d5x0,d8x0]
            ·rcases splitMultiple53 h.hd (by decide) (10) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d7x0,d8x0,d9x0]
             ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0,d7x0,d9x0]
           ·rcases step53 e (0) with d8x0|d8x0
            ·linarith only[h.q.hi,d0x1,d1x0,d8x0]
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d5x0,d6x0,d8x0]
          ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,d0x1,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x0,d3x0,d4x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x2]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,cm,hmin,lm,la,high.eq,high.w2,g0x0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x51gen71s0r0 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -H ∨ 0≤4*(k-r+w):=by simpa using splitMultiple53 hb0 (by omega) (-1)
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.so,h.cz,re,un,ut,ezr,kwz,l0,y0]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ue,hmin,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -H:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases splitMultiple53 hwke (by decide) (-1) with d1x0|d1x0
    ·linarith only[h.q.hv.1,ez,kwz,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.cz,ut,uk,hmin,kwz,tf,y0,d0x0,d1x0]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,kz,kwz,tf,y0,d0x0,d0x5,ve]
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
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,hmin,hg,z0x1,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,hmin,hg,z0x0,z0x1,d1x0]
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,z0x0,z0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hmin,hg,z0x0,z0x1,d1x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,ut,uv,cm,hmin,ie,gr,her,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,hk,hL,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hmin,hg,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,hmin,hg,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,hk,lmu,wax0,wax3,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (31) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,hmin,hg,hk,lmu,wax0,wax3,d0x0,d1x0]
     ·rcases splitMultiple53 h.hd (by decide) (8) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,ut,uv,ie,hk,g0x0,wax1,wax3,d1x0,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (35) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,um,ut,hg,ie,hk,lmu,wax0,wax3,d0x0,d2x0,d3x0]
       ·rcases splitMultiple53 h.hd (by decide) (9) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,ut,uv,ie,hk,g0x0,wax1,wax3,d3x0,d4x0]
        ·rcases splitGap53 h.q.hp (by decide) (39) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,um,ut,hg,ie,hk,lmu,wax0,wax3,d0x0,d4x0,d5x0]
         ·rcases splitMultiple53 h.hd (by decide) (10) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,ut,uv,ie,hk,g0x0,wax1,wax3,d5x0,d6x0]
          ·rcases splitGap53 h.q.hp (by decide) (43) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,um,ut,hg,ie,hk,lmu,wax0,wax3,d0x0,d6x0,d7x0]
           ·rcases splitMultiple53 h.hd (by decide) (11) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,ut,uv,ie,hk,g0x0,wax1,wax3,d7x0,d8x0]
            ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,uv,hg,ie,hk,lmu,wax0,wax3,d0x0,d8x0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.cz,ut,ue,hmin,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,re,ut,av,cm,hmin,hk,lmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,hmin,hk,lmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[hmin,g0x0,d2x0]
     ·linarith only[h.q.hi,h.b0,h.so,h.cz,ut,ue,hmin,ie,hk,rv,g0x0,y,d0x0,d1x0,d1x1,d2x1]
     ·linarith only[h.q.hi,h.b0,h.so,h.cz,ut,ue,cm,hmin,ie,hk,rv,y,d0x0,d1x0,d1x1,d2x0]
     ·linarith only[h.q.hi,h.b0,h.so,h.cz,ut,ue,cm,hmin,ie,hk,rv,y,d0x0,d1x0,d1x1,d2x1]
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
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitMultiple53 hgre (by decide) (-44) with d1x0|d1x0
     ·rcases splitMultiple53 h.hd (by decide) (8) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,la,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x0]
      ·rcases splitMultiple53 hgap (by decide) (7) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,uv,hg,ie,high.eq,wax0,wax1,d0x0,d2x0,d3x0]
       ·rcases splitMultiple53 hkpe (by decide) (21) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax1,d0x0,d3x0,d4x0]
        ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
         ·linarith only[h.q.he.2,wax0,d3x0,d4x0,d5x0]
         ·rcases splitMultiple53 hgap (by decide) (8) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,d0x0,d5x0,d6x0]
          ·rcases splitMultiple53 h.hd (by decide) (10) with d7x0|d7x0
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d6x0,d7x0]
           ·rcases splitMultiple53 hgre (by decide) (-61) with d8x0|d8x0
            ·rcases splitMultiple53 h.hd (by decide) (11) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,la,high.eq,g0x0,wax0,wax1,d0x0,d8x0,d9x0]
             ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax1,d0x0,d9x0]
            ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax1,d0x0,d7x0,d8x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,hmin,hg,la,high.eq,wax0,wax1,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hmin,hg,high.eq,wax0,wax1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitMultiple53 hkpe (by decide) (21) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,hmin,hg,la,high.eq,wax0,wax2,d0x0,d1x0]
     ·rcases splitMultiple53 h.hd (by decide) (8) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,un,uv,high.eq,g0x0,wax0,wax2,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax2,d0x0,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hmin,hg,high.eq,wax0,wax2,d0x1,d0x2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,av,hmin,lm,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·linarith only[d0x0,d3x0]
       ·rcases step53 r (85) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,av,hmin,hg,lm,high.w2,wax0,wax1,wax2,d2x0,d4x0]
        ·rcases splitMultiple53 h.hd (by decide) (8) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d4x0,d5x0]
         ·rcases splitMultiple53 hrp (by decide) (-25) with d6x0|d6x0
          ·rcases splitMultiple53 h.hd (by decide) (9) with d7x0|d7x0
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d6x0,d7x0]
           ·rcases splitMultiple53 hgre (by decide) (1) with d8x0|d8x0
            ·rcases step53 e (0) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d7x0,d9x0]
             ·rcases h.uCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩
              ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d7x0,d8x0,d9x0,d10x0]
              ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,um,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d7x0,d10x2]
            ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x0,d2x0,d5x0,d6x0]
     ·linarith only[d0x0,d1x4]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitMultiple53 hgap (by decide) (21) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ut,hmin,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x0,d2x0]
      ·rcases splitMultiple53 hkpe (by decide) (27) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d2x0,d3x0]
       ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
        ·linarith only[h.q.he.2,wax0,d2x0,d3x0,d4x0]
        ·rcases splitMultiple53 hkpe (by decide) (30) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d4x0,d5x0]
         ·rcases splitMultiple53 h.hd (by decide) (9) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d1x0,d5x0,d6x0]
          ·rcases step53 e (0) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d1x0,d6x0,d7x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x0,d1x1,d1x5]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (85) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.ha,hmin,hg,lm,d0x1,d1x0,d2x0]
      ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0]
       ·rcases splitMultiple53 hrp (by decide) (-25) with d4x0|d4x0
        ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
         ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,g0x0,d0x1,d4x0,d5x0]
         ·rcases splitMultiple53 hgre (by decide) (1) with d6x0|d6x0
          ·rcases step53 p (508) with d7x0|d7x0
           ·rcases step53 k (133) with d8x0|d8x0
            ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d5x0,d8x0]
            ·rcases splitMultiple53 h.hd (by decide) (10) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d7x0,d8x0,d9x0]
             ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0,d7x0,d9x0]
           ·rcases step53 e (0) with d8x0|d8x0
            ·linarith only[h.q.hi,d0x1,d1x0,d8x0]
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d5x0,d6x0,d8x0]
          ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,d0x1,d6x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x0,d3x0,d4x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x2]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,cm,hmin,lm,la,high.eq,high.w2,g0x0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x66y0r11:Rules53 .f 128 ⟨10000003000,9790651988,-9398112841,2111823569,5564380600,-3751021171,-435316256,0,1805253344,120,139567346,10240736040,-4113875264,10,276279973,0,100291852⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,un,ezr,kwz,l0,y0]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,ezr,erz,t0,y0,d0x0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,rb,ez,ezr,t0,y0,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,t0,y0,d0x3]
   ·rcases h.zero67 with d1x0|d1x0|d1x0|⟨d1x0,d1x1⟩|d1x0|d1x0|d1x0
    ·linarith only[d0x0,d1x0]
    ·linarith only[d0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,hz.hw,t0,y0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,d0x3,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,hz.hw,t0,y0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.oddLimit,un,ay,ezr,erz,hz.hw,t0,y0,d1x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,erz,az,hz.hw,t0,y0,d0x3]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,d2x0]
     ·linarith only[d0x0,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d0x0,d3x0]
      ·linarith only[d0x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,t0,y0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,t0,y0,d1x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,t0,y0,d0x3,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,t0,y0,d1x0,d3x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,rb,t0,y0,d0x3,d1x0,d1x1,d1x5,ve,vr]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,d2x0]
     ·linarith only[d0x0,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d0x0,d3x0]
      ·linarith only[d0x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,t0,y0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,re,ut,hz.hw,t0,y0,d1x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pole.1,ut,erz,t0,y0,d0x3,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,erz,t0,y0,d1x0,d3x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,rb,t0,y0,d0x3,d1x0,d1x1,d1x5,ve,vr]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.neg hz with d0x0|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with d1x0|d1x0
    ·linarith only[h.q.hv.1,ez,kwz,tf,d1x0]
    ·rcases splitMultiple53 hb0 (by decide) (-2) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,kz,y0,d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kz,y0,d0x0,d1x0,d2x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,tf,y0,d0x0,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,z0x1,d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,z0x0,z0x1,d1x0]
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,z0x0,z0x1,d1x0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,z0x0,z0x1,d1x0]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,gr,her,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,hs,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,hs,wax0,wax1,wax3,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (31) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,hk,wax0,wax1,wax3,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,hk,g0x0,wax1,wax3,d1x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,ut,uk,g0x0,wax0,wax2,d0x0]
    ·have vr:=hv d0x0
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hk,g0x0,wax0,wax2,d0x0,d0x5,vr]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,un,av,cm,hs,lmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hk,lmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[g0x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,ut,hk,rv,g0x0,y,d1x0,d1x1,d2x1]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,ut,uk,y,d1x0,d1x1,d2x0,d2x1,d3x0]
      ·have vr:=hv d3x0
       linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hk,y,d1x0,d1x1,d2x0,d2x1,d3x0,d3x5,vr]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,ut,cm,hk,rv,y,d1x0,d1x1,d2x1]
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
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (115) with d0x0|d0x0
    ·rcases step53 i (0) with d1x0|d1x0
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0,d1x0]
     ·rcases step53 r (114) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,un,ut,g0x0,wax0,wax1,d1x0,d2x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,g0x0,wax0,wax1,d0x0,d1x0]
     ·rcases step53 r (116) with d2x0|d2x0
      ·linarith only[hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,d1x0,d1x1,d1x5,d2x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (44) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,high.eq,wax0,wax2,d0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,g0x0,wax0,wax2,d0x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 p (373) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x2,d0x3,d2x0]
      ·rcases step53 b (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x2,d0x3,d1x0,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x3,d1x0,d1x1,d1x5]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (85) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.ha,hg,lm,d0x1,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x3,d1x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF3263x59:Rules53 .f 32 ⟨30000003000,14620881994,-29999997000,6074210032,17647859602,23722053634,-2077590225,0,4530664116,5000,778513569,2673062229,-12783931344,100,1130570711,185360254,256852458⟩:=by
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
  ·linarith only[h.q.hc,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ur,ezr,erz,kz,l0,x0,y0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pos,ezr,erz,az,hz.hw,t0,y0,d2x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.limit,h.pay.pos,ut,t0,y0,d0x0,d1x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x2,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pos,ut,erz,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,t0,y0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x2,d1x3]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,t0,y0,d0x0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,hz.hw,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,t0,y0,d1x0,d1x3,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,t0,y0,d0x0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,t0,y0,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pos,ezr,erz,az,hz.hw,t0,y0,d1x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ezr,erz,az,hz.hw,t0,y0,d0x0,d2x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,t0,y0,d0x0,d1x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x2,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pos,ut,erz,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,t0,y0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,t0,y0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x2,d1x3]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,hz.hw,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,t0,y0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,hz.hw,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,t0,y0,d1x0,d1x3,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,hz.hw,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,t0,y0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,t0,y0,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d3x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,t0,y0,d1x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,t0,y0,d1x0,d1x3,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,t0,y0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,t0,y0,d1x0,d3x0]
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with d2x0|d2x0
     ·linarith only[h.q.hv.1,ez,kwz,tf,d2x0]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,kwz,y0,d0x0,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,ut,kwz,y0,d0x0,d1x0,d2x0,d3x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (3) with d3x0|d3x0
      ·linarith only[h.q.hv.1,ez,kwz,tf,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,kwz,y0,d0x0,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,uk,kwz,tf,y0,d0x0,d1x1,d2x0,d2x2]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,d0x0,d0x3,d0x5,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,tf,y0,d0x0,d0x5,d1x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases more (by omega) with d2x0|d2x0
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,z0x1,d0x0,d1x0,d2x0]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,z0x0,z0x1,d1x0,d2x0]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·rcases more (by omega) with d3x0|d3x0
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,av,cm,hg,ie,z0x1,d0x0,d1x0,d1x1,d3x0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,cm,hg,ie,z0x0,z0x1,d1x0,d1x1,d3x0]
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d1x0]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,z0x0,z0x1,d1x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,gr,hw,z0x1,d0x0]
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
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,ie,hk,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,ie,hs,lmu,xmu,g0x0,y,d0x0]
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·linarith only[g0x0,d1x0]
    ·linarith only[h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,ie,hk,lmu,xmu,g0x0,y,d0x0,d1x1]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,ie,hk,lmu,xmu,y,d0x0,d1x0,d1x1,d2x0]
     ·linarith only[h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,ie,hk,xmu,y,d1x0,d1x1,d2x0,d2x1]
    ·linarith only[h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,cm,ie,hk,lmu,xmu,y,d0x0,d1x1]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·rcases step53 r (28) with d1x0|d1x0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,d0x0,d1x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d1x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,la,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0]
       ·linarith only[h.q.he.2,hg,high.eq,wax0,d2x0,d3x1,d3x3]
      ·rcases step53 w (42) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,wax2,d1x0,d3x0]
     ·rcases step53 k (21) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d1x2,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.bi,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,wax2,d1x1,d1x2,d2x0,d3x0]
      ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,um,high.eq,g0x0,wax0,wax1,wax2,d1x2,d2x0,d3x1,d3x2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x1]
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·rcases step53 p (53) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,d0x1,d0x3,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,hg,ie,lm,high.w2,wax0,wax1,wax2,d0x0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

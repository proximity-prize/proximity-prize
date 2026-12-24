import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem mixG64_skip_0_63:MixRules62 .skip 64 ⟨18090258,17667696,-16594514,3775133,9936409,-13710942,-4435557,0,1423834,16717046,249455,1593169,-3758147,0,0,196361,352124⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,z0x0,z0x2,z0x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.pos,um,ut,ez,erz,az,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.pay.floor,ez,ezr,erz,z0x0,z0x1,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,av,ezr,erz,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,uv,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,re,ut,ue,erz,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·rcases step53 p (219) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hX,h.bi,h.limit,ut,ez,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,d3x0,d5x0]
       ·linarith only[h.q.hc,h.q.hX,h.bi,h.limit,h.pay.pole.1,re,un,ue,z0x0,z0x1,d0x0,d1x3,d3x0,d4x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.he.1,h.q.hv.2,z0x0,d0x0,d1x3,d2x0,d3x0,d3x1,vr]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.limit,ut,uv,rb,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,d0x0,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,re,ut,ue,erz,z0x0,z0x1,d0x0,d1x2,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.pay.floor,av,ezr,erz,z0x0,z0x1,d0x2]
  ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,um,rb,ez,ezr,erz,az,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,uk,cm,hg,ie,z0x1,d0x0]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x1,d0x0,d1x0]
    ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,d1x0]
   ·linarith only[h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pos,ut,uv,cm,ie,gr,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hX,h.q.hi,h.b0,h.pay.pos,ut,uv,cm,hg,ie,ef,gr,her,z0x0,z0x2]
  ·linarith only[h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,z0x0,z0x2]
  ·linarith only[h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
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
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax2,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,uk,ur,hs,rv,g0x0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,cm,hs,hX,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,uk,cm,hs,rv,xmu,g0x0,y,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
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
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax2]
   ·rcases step53 r (57) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,ie,high.eq,wax0,wax1,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 k (35) with d3x0|d3x0
       ·rcases step53 e (0) with d4x0|d4x0
        ·linarith only[h.q.hv.1,h.b0,h.so,ie,wax0,d0x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,d0x0,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,d0x0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,um,hg,high.eq,wax0,wax1,d2x1,d2x2]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,d1x0,d1x1,d1x5]
   ·rcases splitGap53 h.q.hp (by decide) (25) with d0x0|d0x0
    ·rcases step53 k (37) with d1x0|d1x0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax2,wax3,d0x0,d1x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 k (38) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,wax3,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,wax3,d0x0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,um,hg,high.eq,wax0,wax2,wax3,d1x1,d1x2]
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 r (44) with d1x0|d1x0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax2,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
       ·rcases step53 r (42) with d3x0|d3x0
        ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d3x0]
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·rcases step53 T (49) with d5x0|d5x0
          ·rcases step53 p (149) with d6x0|d6x0
           ·linarith only[h.q.hv.1,h.q.hv.2,un,ie,lm,high.eq,g0x0,wax0,d0x1,d2x0,d5x0,d6x0]
           ·rcases step53 k (68) with d7x0|d7x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d7x0]
            ·rcases step53 b (0) with d8x0|d8x0
             ·rcases step53 i (0) with d9x0|d9x0
              ·rcases step53 p (204) with d10x0|d10x0
               ·linarith only[un,lm,high.eq,g0x0,wax0,d0x1,d2x0,d3x0,d5x0,d9x0,d10x0]
               ·rcases step53 k (69) with d11x0|d11x0
                ·linarith only[lm,high.eq,g0x0,wax0,d2x0,d3x0,d9x0,d11x0]
                ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,g0x0,eq7,y7,d0x1,d1x0,d2x0,d3x0,d4x0,d5x0,d8x0,d11x0]
              ·linarith only[h.q.hc,h.q.hX,ie,high.eq,g0x0,eq7,y7,d0x1,d1x0,d3x0,d4x0,d5x0,d7x0,d8x0,d9x0]
             ·linarith only[h.q.hc,h.q.hX,h.bi,high.eq,g0x0,eq7,y7,d0x1,d1x0,d2x0,d3x0,d4x0,d5x0,d7x0,d8x0]
          ·rcases splitGap53 h.modT (by decide) (12) with d6x0|d6x0
           ·linarith only[d4x0,d5x0,d6x0]
           ·rcases step53 k (68) with d7x0|d7x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d7x0]
            ·rcases step53 p (155) with d8x0|d8x0
             ·rcases step53 b (0) with d9x0|d9x0
              ·rcases step53 i (0) with d10x0|d10x0
               ·linarith only[h.pay.floor,high.eq,high.w5,g0x0,eq7,d2x0,d7x0,d8x0,d10x0]
               ·linarith only[h.q.hc,h.q.hX,h.pay.floor,ie,high.eq,g0x0,eq7,y7,d1x0,d3x0,d4x0,d6x0,d7x0,d9x0,d10x0]
              ·linarith only[h.q.hc,h.q.hX,h.bi,h.pay.floor,high.eq,g0x0,eq7,y7,d1x0,d2x0,d3x0,d4x0,d6x0,d7x0,d9x0]
             ·rcases step53 b (0) with d9x0|d9x0
              ·rcases step53 i (0) with d10x0|d10x0
               ·rcases step53 k (69) with d11x0|d11x0
                ·linarith only[lm,high.eq,g0x0,wax0,d2x0,d3x0,d10x0,d11x0]
                ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.pay.floor,g0x0,eq7,y7,d1x0,d2x0,d3x0,d4x0,d6x0,d9x0,d11x0]
               ·linarith only[h.q.hc,h.q.hX,ie,g0x0,eq7,y7,d1x0,d3x0,d4x0,d6x0,d7x0,d8x0,d9x0,d10x0]
              ·linarith only[h.q.hc,h.q.hX,h.bi,g0x0,eq7,y7,d1x0,d2x0,d3x0,d4x0,d6x0,d7x0,d8x0,d9x0]
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d2x0,d4x2]
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases step53 p (176) with d4x0|d4x0
         ·rcases step53 k (69) with d5x0|d5x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
           ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d2x0,d5x0,d6x0]
           ·rcases step53 r (44) with d7x0|d7x0
            ·linarith only[h.q.hv.1,ya,hg,ie,lm,d2x0,d6x0,d7x0]
            ·linarith only[h.q.hc,h.q.hX,h.bi,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,y7,d0x1,d1x0,d3x0,d5x0,d7x0]
          ·linarith only[h.q.hc,h.q.hX,h.bi,h.pay.floor,ie,high.eq,g0x0,eq7,y7,d0x1,d1x0,d2x0,d3x0,d4x0,d5x0]
         ·rcases step53 k (69) with d5x0|d5x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
           ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d2x0,d5x0,d6x0]
           ·rcases step53 r (44) with d7x0|d7x0
            ·linarith only[h.q.hv.1,ya,hg,ie,lm,d2x0,d6x0,d7x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,ie,high.eq,high.w5,g0x0,wax0,y7,d0x1,d3x0,d4x0,d5x0,d7x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.floor,high.eq,g0x0,eq7,y7,d0x1,d1x0,d2x0,d3x0,d5x0]
        ·rcases step53 k (69) with d4x0|d4x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
          ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d2x0,d4x0,d5x0]
          ·rcases step53 r (44) with d6x0|d6x0
           ·linarith only[h.q.hv.1,ya,hg,ie,lm,d2x0,d5x0,d6x0]
           ·rcases step53 e (0) with d7x0|d7x0
            ·linarith only[h.q.hv.1,ie,high.w5,g0x0,wax0,d4x0,d6x0,d7x0]
            ·rcases step53 T (49) with d8x0|d8x0
             ·rcases splitGap53 h.modT (by decide) (11) with d9x0|d9x0
              ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,um,high.eq,high.w5,g0x0,wax0,y7,d0x1,d1x0,d6x0,d7x0,d9x0]
              ·linarith only[d3x0,d8x0,d9x0]
             ·rcases step53 p (138) with d9x0|d9x0
              ·linarith only[h.q.hv.1,h.q.hv.2,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,d6x0,d9x0]
              ·rcases step53 k (68) with d10x0|d10x0
               ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,g0x0,wax0,d6x0,d10x0]
               ·rcases step53 b (0) with d11x0|d11x0
                ·rcases step53 i (0) with d12x0|d12x0
                 ·linarith only[high.w5,g0x0,wax0,d4x0,d6x0,d7x0,d12x0]
                 ·linarith only[h.q.hc,h.q.hX,h.pay.floor,um,high.eq,g0x0,eq7,y7,d1x0,d6x0,d7x0,d8x0,d10x0,d11x0,d12x0]
                ·linarith only[h.q.hc,h.q.hX,h.bi,h.pay.floor,um,high.eq,g0x0,eq7,y7,d1x0,d6x0,d7x0,d8x0,d10x0,d11x0]
         ·rcases step53 r (44) with d5x0|d5x0
          ·linarith only[hg,high.eq,eq7,d3x2,d4x0,d5x0]
          ·rcases splitGap53 h.q.hp (by decide) (22) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.pay.floor,um,high.eq,g0x0,eq7,y7,d0x1,d1x0,d4x0,d5x0,d6x0]
           ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.floor,um,high.eq,g0x0,eq7,y7,d0x1,d1x0,d4x0,d6x0]
      ·linarith only[d0x0,d1x4]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
      ·rcases step53 r (42) with d2x0|d2x0
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d0x1,d2x0]
       ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
        ·rcases step53 p (514) with d4x0|d4x0
         ·rcases step53 k (69) with d5x0|d5x0
          ·linarith only[h.q.hc,h.q.hX,h.bi,ut,high.eq,g0x0,wax0,y7,d0x0,d0x2,d0x3,d1x0,d2x0,d3x0,d5x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,ut,g0x0,eq7,y7,d0x0,d0x3,d1x0,d3x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.bi,ut,high.eq,g0x0,wax0,y7,d0x0,d0x2,d1x0,d2x0,d3x0,d4x0]
        ·linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d1x0,d3x0,d3x1]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
        ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,ut,ay,high.eq,g0x0,wax0,y7,d0x0,d0x3,d1x0,d2x0,d3x0]
        ·rcases step53 p (504) with d4x0|d4x0
         ·linarith only[h.q.hc,h.q.hX,h.bi,ut,ie,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x0,d2x0,d4x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,ut,high.eq,g0x0,wax0,y7,d0x0,d0x1,d1x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,ie,high.eq,g0x0,wax0,y7,d0x3,d1x0,d2x0,d2x1,d2x5]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (69) with d2x0|d2x0
       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0]
       ·rcases step53 p (514) with d3x0|d3x0
        ·rcases step53 a (0) with d4x0|d4x0
         ·linarith only[h.q.he.2,high.eq,g0x0,eq7,d0x2,d0x3,d1x0,d2x0,d3x0,d4x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,ut,high.eq,g0x0,eq7,y7,d0x0,d0x3,d1x0,d2x0,d4x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,ut,hg,high.eq,eq7,y7,d0x0,d0x2,d1x0,d2x0,d3x0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,ut,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,wax1,ge8,d0x3]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,av,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ut,av,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x2]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,av,cm,high.eq,high.w2,g0x1,y]
theorem mixG64_skip_1_63:MixRules62 .skip 64 ⟨17947153,17715423,-16639665,3726858,10021839,-13748097,-4268827,0,1024605,50,250130,1592923,-3740979,0,0,193186,351274⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x2,z0x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.pos,um,ut,ez,az,hz.hw,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,ez,ezr,erz,az,hz.hw,z0x0,z0x1,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,un,ez,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,uv,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,ut,ue,ezr,erz,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·rcases step53 p (219) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hX,h.bi,h.limit,ut,ez,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.limit,h.oddLimit,ut,ay,erz,z0x0,z0x1,d1x0,d1x3,d3x0,d5x0]
       ·linarith only[h.q.hc,h.q.hX,h.bi,h.limit,h.pay.pole.1,re,un,ue,z0x0,z0x1,d0x0,d1x3,d3x0,d4x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.he.1,h.q.hv.2,z0x0,d0x0,d1x3,d2x0,d3x0,d3x1,vr]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.limit,h.pay.pole.1,ut,ue,ez,ezr,erz,z0x0,z0x1,d1x3]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.limit,ut,uv,rb,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,d0x0,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,re,ut,ue,erz,z0x0,z0x1,d0x0,d1x2,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ue,ez,ezr,erz,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.limit,h.pay.pole.1,ut,ue,ez,ezr,erz,z0x0,z0x1,d1x3]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.pay.floor,ezr,erz,z0x0,z0x1,d0x2]
  ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.pay.floor,um,rb,ez,ezr,erz,az,hz.hw,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,uv,uk,cm,hg,z0x1,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,z0x0,z0x1,d0x0,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,d1x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,uv,cm,ie,gr,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,cm,gr,her,z0x0,z0x2]
  ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,z0x0,z0x2]
  ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax2,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 k (0) with d1x0|d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,ue,hk,g0x0,wax1,wax2,d1x0,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,re,hk,g0x0,wax1,wax2,d0x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pos,uk,hk,g0x0,wax1,wax2,d0x0,d1x0,d2x0,d2x1,d2x3]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ue,hk,g0x0,wax1,wax2,d0x0,d1x0]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,hs,g0x0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,av,ue,cm,hs,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,ut,ue,cm,hs,rv,xmu,g0x0,y,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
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
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,hg,la,hw,high.eq,wax0,wax2]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (28) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,g0x0,wax0,wax1,d1x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,um,hg,high.eq,wax0,wax1,d0x1,d0x2]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (51) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax2,wax3,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax2,wax3,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,um,hg,high.eq,wax0,wax2,wax3,d0x1,d0x2]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,d0x1,d0x2]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.modT (by decide) (12) with d2x0|d2x0
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases splitGap53 h.q.hp (by decide) (20) with d4x0|d4x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d4x0]
         ·rcases step53 p (167) with d5x0|d5x0
          ·rcases step53 a (1) with d6x0|d6x0
           ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d0x1,d2x0,d3x0,d4x0,d5x0,d6x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
            ·linarith only[ay,d6x0,d7x0]
            ·rcases step53 k (68) with d8x0|d8x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d8x0]
             ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,high.eq,high.w5,g0x0,eq7,y7,d0x1,d1x0,d2x0,d3x0,d5x0,d8x0]
          ·rcases step53 k (68) with d6x0|d6x0
           ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d6x0]
           ·rcases step53 b (0) with d7x0|d7x0
            ·rcases step53 i (0) with d8x0|d8x0
             ·linarith only[h.q.hc,h.q.hX,h.q.he.2,lm,high.eq,g0x0,wax0,y7,d0x1,d1x0,d2x0,d3x0,d4x0,d7x0,d8x0]
             ·linarith only[h.q.hc,h.q.hX,h.q.he.2,high.eq,g0x0,eq7,y7,d0x1,d1x0,d2x0,d3x0,d4x0,d6x0,d7x0,d8x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,high.eq,g0x0,eq7,y7,d0x1,d1x0,d2x0,d3x0,d4x0,d6x0,d7x0]
        ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d3x2,d4x0]
         ·rcases step53 T (49) with d5x0|d5x0
          ·rcases splitGap53 h.modT (by decide) (11) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,um,ie,high.eq,high.w5,g0x0,wax0,y7,d0x1,d1x0,d4x0,d6x0]
           ·linarith only[d3x0,d5x0,d6x0]
          ·rcases step53 p (138) with d6x0|d6x0
           ·linarith only[h.q.hv.1,h.q.hv.2,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,d4x0,d6x0]
           ·rcases step53 k (68) with d7x0|d7x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,g0x0,wax0,d4x0,d7x0]
            ·rcases step53 b (0) with d8x0|d8x0
             ·rcases step53 i (0) with d9x0|d9x0
              ·linarith only[h.q.hc,h.q.hX,h.pay.floor,um,high.eq,high.w5,g0x0,wax0,y7,d0x1,d1x0,d4x0,d5x0,d8x0,d9x0]
              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.pay.floor,um,high.eq,g0x0,eq7,y7,d1x0,d4x0,d5x0,d7x0,d8x0,d9x0]
             ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.pay.floor,um,high.eq,g0x0,eq7,y7,d1x0,d4x0,d5x0,d7x0,d8x0]
       ·rcases splitGap53 h.q.hp (by decide) (20) with d3x0|d3x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d3x0]
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·rcases step53 k (68) with d5x0|d5x0
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d5x0]
          ·rcases step53 p (155) with d6x0|d6x0
           ·rcases step53 b (0) with d7x0|d7x0
            ·rcases step53 i (0) with d8x0|d8x0
             ·linarith only[h.q.he.1,h.pay.floor,high.eq,high.w5,g0x0,wax0,d5x0,d6x0,d8x0]
             ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.pay.floor,high.eq,g0x0,eq7,y7,d1x0,d2x0,d3x0,d4x0,d5x0,d7x0,d8x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.pay.floor,high.eq,g0x0,eq7,y7,d1x0,d2x0,d3x0,d4x0,d5x0,d7x0]
           ·rcases step53 b (0) with d7x0|d7x0
            ·rcases step53 i (0) with d8x0|d8x0
             ·rcases step53 k (69) with d9x0|d9x0
              ·linarith only[h.q.he.1,lm,high.eq,g0x0,wax0,d8x0,d9x0]
              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.pay.floor,hg,high.eq,eq7,y7,d1x0,d2x0,d4x0,d7x0,d9x0]
             ·linarith only[h.q.hc,h.q.hX,h.q.he.2,g0x0,eq7,y7,d1x0,d2x0,d3x0,d4x0,d5x0,d6x0,d7x0,d8x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,g0x0,eq7,y7,d1x0,d2x0,d3x0,d4x0,d5x0,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d4x2,d5x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.pay.floor,um,high.eq,high.w5,g0x0,wax0,y7,d1x0,d2x0,d5x0]
      ·linarith only[d0x0,d1x4]
     ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d1x0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 k (69) with d3x0|d3x0
        ·rcases step53 a (0) with d4x0|d4x0
         ·rcases step53 r (42) with d5x0|d5x0
          ·linarith only[h.q.ha,hg,high.eq,d0x1,d1x0,d5x0]
          ·linarith only[high.eq,g0x0,wax0,d3x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,ut,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x2,d0x3,d2x0,d4x0]
        ·rcases step53 p (514) with d4x0|d4x0
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,ut,high.eq,g0x0,wax0,y7,d0x0,d0x2,d0x3,d2x0,d3x0,d4x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,ut,hg,high.eq,eq7,y7,d0x0,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,y7,d0x3,d2x0,d2x1,d2x5]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (69) with d2x0|d2x0
       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0]
       ·rcases step53 p (514) with d3x0|d3x0
        ·rcases step53 a (0) with d4x0|d4x0
         ·linarith only[h.q.he.2,high.eq,g0x0,eq7,d0x2,d0x3,d1x0,d2x0,d3x0,d4x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,ut,high.eq,g0x0,eq7,y7,d0x0,d0x3,d1x0,d2x0,d4x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,ut,hg,high.eq,eq7,y7,d0x0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x2,d0x3]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,ut,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ut,uv,high.eq,high.w2,high.w5,g0x0,wax1,ge8,d0x3]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x2,d0x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,d1x0]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,d1x0]
    ·linarith only[h.q.hX,h.q.he.2,h.q.ha,h.bi,h.pay.pos,h.pay.floor,ut,av,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,d0x0]
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with d2x0|d2x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases h.mains60 high with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·linarith only[h.q.hi,h.b0,h.so,h.pay.pos,ay,high.eq,g0x0,g0x1,y,d0x0,d0x2,d1x0,d2x0,d3x0,d4x0,d5x0]
        ·rcases step53 r (128) with d6x0|d6x0
         ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.pay.pos,h.pay.pole.1,high.w2,g0x0,g0x1,y,d0x0,d0x2,d1x0,d2x0,d6x0]
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ay,high.eq,g0x0,g0x1,y,d0x0,d0x2,d1x0,d3x0,d4x0,d6x0]
        ·rcases step53 w (256) with d6x0|d6x0
         ·linarith only[h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x2,d1x0,d2x0,d3x0,d5x2,d6x0]
         ·linarith only[h.q.hv.1,h.b0,h.so,ay,high.eq,g0x0,d0x0,d2x0,d4x0,d5x1,d6x0]
        ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d4x0,d5x1]
        ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d4x0,d5x1]
       ·rcases step53 k (128) with d5x0|d5x0
        ·rcases step53 i (0) with d6x0|d6x0
         ·linarith only[h.q.hv.1,h.b0,h.so,ya,high.eq,g0x0,d0x0,d4x0,d5x0,d6x0]
         ·linarith only[h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.pole.1,g0x0,g0x1,y,d0x0,d0x2,d1x0,d2x0,d3x0,d6x0]
        ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ya,high.eq,g0x0,g0x1,y,d0x0,d0x2,d1x0,d3x0,d4x0,d5x0]
      ·rcases splitGap53 h.q.hp (by decide) (64) with d4x0|d4x0
       ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d3x0,d3x1,d4x0]
       ·linarith only[h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,g0x1,y,d0x0,d0x2,d1x0,d3x0,d3x1,d4x0]
    ·rcases splitGap53 h.q.hp (by decide) (64) with d2x0|d2x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,g0x0,d1x2,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,uv,g0x0,g0x1,y,d0x0,d0x2,d1x0,d1x1,d2x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.pay.pos,un,ut,av,cm,lm,la,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false

set_option linter.all false
section ProofsStableF6463
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stableF64_0_63:Rules53 .f 64 ⟨100000360,350,-93793538,35526298,42053771,-25297564,-15340958,0,12954346,50,0,150000500,-28028758,0,1609579,0,719683⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.so,ez,ezr,t0,l0,y0,d0x0]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pole.1,ut,ez,t0,l0,y0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.pay.pole.1,re,ut,t0,l0,y0,d1x0,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,t0,l0,y0,d0x1,d2x0,d2x1,d2x5,ve,vr]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,t0,l0,y0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,t0,l0,y0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,t0,l0,y0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,t0,l0,y0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ez,t0,l0,y0,d0x1,d0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,un,ut,ezr,hz.hw,t0,y0]
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·exfalso;linarith only[h.q.hv.1,ez,kwz,tf,d0x0]
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,un,ut,uk,ez,kz,kwz,y0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,y0,d0x0,d1x0]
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
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,yn,ya,cm,hg,z0x1,d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,cm,hg,z0x0,z0x1,d1x0]
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,un,ut,cm,hg,z0x0,z0x1,d1x0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,cm,hg,z0x0,z0x1,d1x0]
  ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,cm,ie,gr,her,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,un,ut,hg,hk,hL,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,hg,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,un,ut,hg,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,hg,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,un,ut,hg,hk,wax0,wax1,wax3,d0x0]
    ·rcases step53 k (9) with d1x0|d1x0
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hk,wax0,d0x0,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,un,ut,hg,hk,wax0,wax1,wax3,d0x0,d1x0,d2x0]
      ·have vr:=hv d2x0
       linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,hg,hk,wax0,wax1,wax3,d0x0,d2x0,d2x5]
   ·rcases step53 w (1) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (-1) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hs,re,ie,hk,d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.hr,h.bi,re,un,ut,hk,hs,g0x0,wax0,wax2,d1x0,d2x0]
     ·have vr:=hv d1x0
      linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,hk,g0x0,wax0,wax2,d1x0,d1x5,vr]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,un,ut,ie,hk,g0x0,wax0,wax2,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,re,un,ut,cm,ie,hk,lmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,cm,hk,lmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[g0x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hv.1,h.bi,h.so,re,un,ut,ie,hk,g0x0,y,d1x0,d1x1,d2x1]
     ·rcases step53 w (1) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 k (-1) with d5x0|d5x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hs,re,ie,hk,d3x0,d5x0]
        ·linarith only[h.q.hr,h.bi,re,un,ut,hk,hs,y,d1x0,d1x1,d2x0,d2x1,d4x0,d5x0]
       ·have vr:=hv d4x0
        linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,hk,y,d1x0,d1x1,d2x0,d2x1,d4x0,d4x5,vr]
      ·linarith only[h.q.he.2,h.q.hv.1,h.bi,h.so,un,ut,ie,hk,y,d1x0,d1x1,d2x0,d2x1,d3x0]
     ·linarith only[h.q.he.2,h.q.hv.1,h.bi,h.so,re,un,ut,cm,ie,hk,y,d1x0,d1x1,d2x1]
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
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,un,ut,hg,ie,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,un,ut,hg,ie,la,high.eq,wax0,wax1,wax3]
   ·rcases step53 r (44) with d0x0|d0x0
    ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,g0x0,wax0,wax2,d0x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
     ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 r (42) with d3x0|d3x0
       ·exfalso;linarith only[h.q.ha,hg,high.eq,d0x1,d1x0,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x2,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d2x0,d2x1,d2x5]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 b (0) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0]
      ·exfalso;linarith only[h.q.he.2,h.bi,d0x1,d1x0,d2x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d1x0]
     ·rcases step53 k (52) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d2x0]
      ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,hg,ie,lm,high.eq,wax0,wax1,wax2,d0x1,d0x2,d2x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d1x0]
     ·rcases step53 k (52) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d2x0]
      ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,hg,ie,lm,high.eq,wax0,wax1,wax2,d0x1,d0x2,d2x0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,ut,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,ut,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,ut,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,un,ut,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,un,ut,lm,la,high.eq,g0x0,g0x1,y]
theorem stableF64_1_63:Rules53 .f 64 ⟨313513874,156757107,-245700146,54133908,68716764,-122850073,-22681936,0,20827349,81661753,0,150000500,-47191225,0,3119778,0,1157072⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,re,un,ut,ezr,erz,t0,l0,y0]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,un,ut,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·exfalso;linarith only[h.q.hv.1,ez,kwz,tf,d0x0]
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,un,ut,uk,ez,kz,kwz,y0,d1x0]
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,un,ut,ez,y0,d0x0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,un,ut,ez,tf,y0,d0x0,d2x0,d2x1]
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
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,av,cm,hg,z0x1,d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,cm,hg,z0x0,z0x1,d1x0]
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,av,cm,hg,z0x0,z0x1,d1x0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,cm,hg,z0x0,z0x1,d1x0]
  ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,un,ut,uv,cm,ie,gr,her,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,av,hg,hk,hL,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,hg,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,av,hg,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,hg,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,av,hg,hk,wax0,wax1,wax3,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (15) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,un,ut,hg,hk,wax0,wax1,wax3,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,un,ut,uv,ie,hk,g0x0,wax1,wax3,d1x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.bi,un,ut,ue,hk,g0x0,wax0,wax2,d0x0]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exfalso;linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,ie,hk,g0x0,wax0,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,av,cm,hs,rv,lmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,cm,hk,lmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[g0x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,re,un,ut,hk,rv,g0x0,y,d1x0,d1x1,d2x1]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hi,h.q.hr,h.q.hs,h.bi,un,ut,ue,hk,y,d1x0,d1x1,d2x0,d2x1,d3x0]
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[h.q.he.2,vr,d4x0]
       ·linarith only[h.q.hi,h.bi,h.so,h.pay.pole.1,ie,hk,y,d1x0,d1x1,d2x0,d2x1,d3x0,d3x5,d4x0]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,un,ut,ue,cm,hk,rv,y,d1x0,d1x1,d2x1]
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
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.so,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,av,hg,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,av,hg,high.eq,wax0,wax1,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,un,ut,av,hg,la,high.eq,wax0,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,un,ut,g0x0,wax0,wax2,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax2,d0x0,d1x0,d1x1,d1x5]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,av,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases step53 k (53) with d2x0|d2x0
      ·rcases step53 r (42) with d3x0|d3x0
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d1x1,d3x0]
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1,d1x2,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d2x0]
     ·rcases step53 k (53) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x0,d1x1,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1]
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exfalso;linarith only[d0x4,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d0x0,d0x1,d2x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5,d2x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d1x2]
     ·exfalso;linarith only[ie,high.w2,d0x0,d0x1,d1x1]
     ·exfalso;linarith only[ie,high.w2,d0x0,d0x1,d1x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,un,ut,uv,high.w2,high.w5,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,un,ut,uv,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,av,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,av,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,av,high.eq,high.w2,g0x0,g0x1,y]
theorem stableF64_2_63:Rules53 .f 64 ⟨921810308,360905324,-526093084,201980718,233167213,-435147331,-78871641,0,65472412,50,0,150000500,-165066338,0,11187493,2920647,3718483⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ezr,erz,t0,l0,x0,y0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,un,ut,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·exfalso;linarith only[h.q.hv.1,ez,kwz,tf,d0x0]
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,un,ut,uk,ez,kz,kwz,y0,d1x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,uk,ez,kz,y0,d0x0,d1x0,d2x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 r (16) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.bi,h.pay.pole.1,ut,y0,d0x0,d1x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,ut,ay,ez,y0,d1x0,d2x1,d3x0,d4x0,d5x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.pay.pole.1,kz,kwz,y0,d0x0,d4x0,d4x5,ve]
      ·rcases step53 w (0) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,ut,kwz,y0,d0x0,d1x0,d4x0,d5x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exfalso;linarith only[ya,d3x0,d5x1]
       ·rcases step53 k (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ez,tf,y0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ez,tf,y0,d4x0,d5x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ez,tf,y0,d2x1,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ez,tf,y0,d2x1,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ez,tf,y0,d2x1,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ez,tf,y0,d2x1,d2x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,ut,ez,tf,y0,d2x1,d2x2]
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
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,av,cm,hg,z0x1,d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,un,ut,uv,cm,hg,ie,z0x0,z0x1,d1x0]
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,un,ut,cm,hg,z0x0,z0x1,d1x0]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,un,ut,uv,cm,hg,ie,z0x0,z0x1,d1x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,cm,gr,her,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.bi,h.so,un,ut,hg,hk,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,un,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.bi,h.so,un,ut,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,un,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.bi,h.so,un,ut,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (15) with d1x0|d1x0
     ·rcases step53 k (9) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hk,wax0,d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,un,ut,hg,hk,wax0,wax1,wax2,wax3,d0x0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,hk,g0x0,wax1,wax2,wax3,d1x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,re,un,ut,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases step53 b (0) with d2x0|d2x0
      ·rcases step53 k (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.so,un,ut,hs,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,un,ut,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0]
      ·rcases step53 w (1) with d3x0|d3x0
       ·linarith only[h.q.hc,h.bi,re,un,ut,ie,hk,g0x0,wax0,wax1,wax2,d0x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,hk,g0x0,wax0,wax1,wax2,d3x0]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exfalso;linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,hk,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.bi,h.so,un,ut,ue,cm,hs,lmu,xmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.bi,h.so,un,ut,uv,cm,ie,hk,lmu,xmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[g0x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,re,un,ut,hk,rv,xmu,g0x0,y,d1x0,d1x1,d2x1]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·linarith only[h.q.hi,h.q.hr,h.bi,re,un,ut,hk,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0,d4x0]
       ·rcases step53 b (0) with d5x0|d5x0
        ·rcases step53 k (0) with d6x0|d6x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.so,un,ut,hs,xmu,y,d1x0,d1x1,d2x0,d2x1,d4x0,d5x0,d6x0]
         ·linarith only[h.q.he.2,h.q.hi,un,ut,hk,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0,d4x0,d5x0,d6x0]
        ·rcases step53 w (1) with d6x0|d6x0
         ·linarith only[h.bi,re,un,ut,ie,hk,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0,d5x0,d6x0]
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,hk,xmu,y,d1x0,d1x1,d2x0,d2x1,d6x0]
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[h.q.he.2,vr,d4x0]
       ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,hk,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0,d3x5,d4x0]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,re,un,ut,cm,hk,rv,xmu,y,d1x0,d1x1,d2x1]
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
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.so,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (28) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,un,ut,hg,ie,la,high.eq,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.bi,h.so,un,ut,uv,g0x0,wax0,wax1,d0x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.bi,un,ut,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.bi,un,ut,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,av,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (20) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d2x0]
      ·rcases step53 k (53) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hX,h.bi,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x2,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d3x0]
     ·rcases step53 k (53) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x0,d1x1,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,un,ut,av,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,un,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.bi,un,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.b0,h.bi,un,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,un,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsStableF6463

section ProofsStationaryE256Bound64
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stE256range0x64 {P:ℤ} (hp0:256≤P):EvenRules53 P ⟨35057084,2527347,-30538998,8709879,6560220,-2169476,-8699656,1069893,2125578,50,0,5000000000,7012,0,0,0,0⟩:=by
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
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.so,yn,ez,ezr,d0x0,d1x0]
   ·rcases step53 k (-1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.pay.pole.1,ut,yn,ez,d0x0,d2x0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 e (0) with d4x0|d4x0
      ·rcases step53 b (0) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.so,h.pay.pole.1,ut,yn,erz,d2x0,d3x0,d5x0]
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,yn,ay,d0x0,d1x1,d2x0,d3x0,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.pay.pole.1,ut,yn,ay,ez,erz,d0x0,d1x1,d4x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,yn,d0x0,d1x1,d3x0,d3x1,d3x5,ve,vr]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,yn,ay,ez,d0x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,yn,ay,ez,d0x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,yn,ay,ez,d0x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,yn,ay,ez,d0x0,d1x1,d1x2]
   ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,yn,ay,ez,d0x0,d1x1,d1x2]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,un,ut,yn,ay,hmin,erz,az,d0x0]
  ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,yn,hmin,ez,kwz,d0x0]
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
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.so,un,ut,yn,hmin,hg,d2x0,d3x0]
     ·rcases step53 e (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.bi,h.so,un,ut,uk,yn,hmin,hg,ie,d0x0,d2x0,d4x0]
      ·rcases step53 b (0) with d5x0|d5x0
       ·linarith only[h.q.hc,h.q.hi,h.so,re,un,ut,yn,hmin,hg,d0x0,d2x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.bi,re,un,ut,yn,hmin,hg,d1x0,d2x0,d3x0,d4x0,d5x0]
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by omega) (-1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,un,uk,yn,hmin,hg,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,yn,hmin,hg,d2x0,d2x2,d2x5,d3x0,d4x0]
     ·rcases splitMultiple53 hwke (by decide) (0) with d4x0|d4x0
      ·exfalso;linarith only[h.q.he.2,d2x3,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,hmin,hg,ie,d0x0,d2x0,d2x5,d4x0]
   ·rcases splitMultiple53 hwke (by decide) (0) with d2x0|d2x0
    ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,yn,hmin,hg,ie,d0x0,d2x0]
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
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,yn,hmin,hg,ie,la,high.eq,d1x0,d2x0,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·linarith only[h.q.hc,h.q.hv.2,h.bi,yn,ay,hmin,ie,lm,high.eq,d0x0,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hv.2,h.bi,h.so,yn,hmin,ie,lm,la,high.eq,d0x0,d1x0,d2x0,d4x0,d4x1]
      ·linarith only[h.q.hv.2,h.bi,h.so,yn,cm,hmin,ie,lm,la,high.eq,d0x0,d1x0,d2x0,d4x0]
      ·linarith only[h.q.hv.2,h.bi,h.so,yn,cm,hmin,ie,lm,la,high.eq,d0x0,d1x0,d2x0,d4x1]
    ·rcases splitMultiple53 hb0 (by omega) (2) with d3x0|d3x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,um,ay,hmin,hg,high.eq,d1x0,d2x2,d3x0]
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·linarith only[h.q.hc,h.q.hv.2,h.bi,um,ay,hmin,ie,lm,high.eq,d0x0,d1x0,d2x2,d3x0,d4x0]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,um,ay,hmin,lm,high.eq,d0x0,d1x0,d2x2,d4x0,d4x1]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,um,ay,cm,hmin,lm,high.eq,d0x0,d1x0,d2x2,d4x0]
      ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,um,ay,cm,hmin,lm,high.eq,d0x0,d1x0,d2x2,d4x1]
   ·rcases splitMultiple53 hb0 (by omega) (2) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,yn,hmin,hg,ie,la,high.eq,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitMultiple53 hgap (by decide) (43) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,yn,hmin,high.eq,d0x0,d1x1,d1x2,d2x0,d3x0,d4x0]
      ·rcases splitMultiple53 hkpe (by decide) (54) with d5x0|d5x0
       ·exfalso;linarith only[h.q.he.2,h.q.ha,high.eq,d1x1,d2x0,d3x0,d4x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·exfalso;linarith only[h.q.he.2,h.q.ha,high.eq,d1x1,d3x0,d4x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,ut,yn,high.eq,high.w2,d0x0,d1x1,d2x0,d3x0,d6x0]
     ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,hmin,la,high.eq,d0x0,d1x1,d3x0,d3x1]
     ·rcases splitMultiple53 hb0 (by omega) (7) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,yn,cm,hmin,ie,la,high.eq,d3x0,d4x0]
      ·rcases splitMultiple53 hgap (by decide) (128) with d5x0|d5x0
       ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,hmin,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d5x0]
       ·rcases splitMultiple53 hgre (by decide) (1) with d6x0|d6x0
        ·rcases splitMultiple53 h.hd (by decide) (16) with d7x0|d7x0
         ·exfalso;linarith only[high.eq,d3x0,d5x0,d6x0,d7x0]
         ·rcases splitMultiple53 hgap (by decide) (136) with d8x0|d8x0
          ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d7x0,d8x0]
          ·rcases splitMultiple53 h.hd (by decide) (17) with d9x0|d9x0
           ·exfalso;linarith only[high.eq,d3x0,d6x0,d8x0,d9x0]
           ·rcases splitMultiple53 hgap (by decide) (144) with d10x0|d10x0
            ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d9x0,d10x0]
            ·rcases splitMultiple53 h.hd (by decide) (18) with d11x0|d11x0
             ·exfalso;linarith only[high.eq,d3x0,d6x0,d10x0,d11x0]
             ·rcases splitMultiple53 hgap (by decide) (152) with d12x0|d12x0
              ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d11x0,d12x0]
              ·rcases splitMultiple53 h.hd (by decide) (19) with d13x0|d13x0
               ·exfalso;linarith only[high.eq,d3x0,d6x0,d12x0,d13x0]
               ·rcases splitMultiple53 hgap (by decide) (160) with d14x0|d14x0
                ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d13x0,d14x0]
                ·rcases splitMultiple53 h.hd (by decide) (20) with d15x0|d15x0
                 ·exfalso;linarith only[high.eq,d3x0,d6x0,d14x0,d15x0]
                 ·rcases splitMultiple53 hgap (by decide) (168) with d16x0|d16x0
                  ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d15x0,d16x0]
                  ·rcases splitMultiple53 h.hd (by decide) (21) with d17x0|d17x0
                   ·exfalso;linarith only[high.eq,d3x0,d6x0,d16x0,d17x0]
                   ·rcases splitMultiple53 hgap (by decide) (176) with d18x0|d18x0
                    ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d17x0,d18x0]
                    ·rcases splitMultiple53 h.hd (by decide) (22) with d19x0|d19x0
                     ·exfalso;linarith only[high.eq,d3x0,d6x0,d18x0,d19x0]
                     ·rcases splitMultiple53 hgap (by decide) (184) with d20x0|d20x0
                      ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d19x0,d20x0]
                      ·rcases splitMultiple53 h.hd (by decide) (23) with d21x0|d21x0
                       ·exfalso;linarith only[high.eq,d3x0,d6x0,d20x0,d21x0]
                       ·rcases splitMultiple53 hkpe (by decide) (192) with d22x0|d22x0
                        ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.pay.pole.1,ut,yn,cm,ie,la,high.eq,d1x1,d3x0,d21x0,d22x0]
                        ·rcases splitMultiple53 h.hd (by decide) (24) with d23x0|d23x0
                         ·linarith only[h.q.he.2,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x1,d1x2,d3x0,d3x1,d4x0,d22x0,d23x0]
                         ·rcases splitMultiple53 hgap (by decide) (200) with d24x0|d24x0
                          ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d23x0,d24x0]
                          ·rcases splitMultiple53 h.hd (by decide) (25) with d25x0|d25x0
                           ·exfalso;linarith only[high.eq,d3x0,d6x0,d24x0,d25x0]
                           ·rcases splitMultiple53 hgap (by decide) (208) with d26x0|d26x0
                            ·linarith only[h.bi,h.so,h.pay.pole.1,ut,ay,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d25x0,d26x0]
                            ·rcases splitMultiple53 h.hd (by decide) (26) with d27x0|d27x0
                             ·exfalso;linarith only[high.eq,d3x0,d6x0,d26x0,d27x0]
                             ·rcases splitMultiple53 hkpe (by decide) (216) with d28x0|d28x0
                              ·linarith only[h.q.hv.1,h.q.ha,h.bi,h.pay.pole.1,ut,yn,cm,ie,la,high.eq,d1x1,d3x0,d27x0,d28x0]
                              ·rcases splitMultiple53 h.hd (by decide) (27) with d29x0|d29x0
                               ·linarith only[h.q.he.2,h.bi,h.pay.pole.1,ut,ay,high.eq,d0x0,d1x1,d1x2,d3x0,d3x1,d4x0,d28x0,d29x0]
                               ·linarith only[h.q.hv.2,h.bi,h.pay.pole.1,ut,yn,cm,high.eq,d0x0,d1x1,d1x2,d3x0,d4x0,d6x0,d29x0]
        ·rcases splitMultiple53 hb0 (by omega) (8) with d7x0|d7x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.pay.pole.1,ut,yn,cm,la,high.eq,d3x0,d5x0,d6x0,d7x0]
         ·linarith only[h.q.hv.2,h.q.ha,h.bi,h.pay.pole.1,ut,yn,cm,lm,high.eq,d0x0,d1x2,d3x0,d5x0,d7x0]
     ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,yn,cm,hmin,la,high.eq,d0x0,d1x1,d3x1]
   ·rcases splitMultiple53 hb0 (by omega) (2) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,hmin,hg,high.eq,d1x2,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·linarith only[h.q.hc,h.q.he.2,h.bi,h.pay.pole.1,ut,yn,ay,hmin,lm,high.eq,d0x0,d1x1,d2x0,d3x0]
     ·linarith only[h.q.he.2,h.bi,h.so,h.pay.pole.1,ut,yn,hmin,lm,la,high.eq,d0x0,d1x1,d3x0,d3x1]
     ·rcases splitMultiple53 hb0 (by omega) (7) with d4x0|d4x0
      ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pole.1,ut,ay,cm,hmin,high.eq,d1x2,d3x0,d4x0]
      ·rcases step53 b (0) with d5x0|d5x0
       ·linarith only[h.q.hi,h.pay.pole.1,ut,yn,ay,cm,hmin,lm,high.eq,d0x0,d1x1,d3x0,d4x0,d5x0]
       ·exfalso;linarith only[h.q.he.2,h.bi,d0x0,d1x1,d5x0]
     ·linarith only[h.q.he.2,h.bi,h.so,h.pay.pole.1,ut,yn,cm,hmin,lm,la,high.eq,d0x0,d1x1,d3x1]
   ·rcases splitMultiple53 hb0 (by omega) (2) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,ut,ay,hmin,hg,ie,hw,high.eq,d1x1,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitMultiple53 htri (by decide) (0) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d1x1,d4x0]
      ·rcases splitMultiple53 hkpe (by decide) (54) with d5x0|d5x0
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,hmin,ie,lm,high.eq,d0x0,d2x0,d3x0,d4x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d0x0,d2x0,d3x0,d5x0,d6x0]
        ·rcases splitMultiple53 hgap (by decide) (45) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,d0x0,d2x0,d3x0,d6x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ya,ie,lm,high.w5,d0x0,d2x0,d3x0,d6x0,d8x0]
         ·rcases splitMultiple53 hkpe (by decide) (58) with d8x0|d8x0
          ·exfalso;linarith only[h.q.he.1,high.eq,d2x0,d3x0,d4x0,d7x0,d8x0]
          ·rcases splitMultiple53 h.hd (by decide) (17) with d9x0|d9x0
           ·exfalso;linarith only[h.q.he.2,high.eq,d3x0,d4x0,d7x0,d9x0]
           ·rcases step53 k (239) with d10x0|d10x0
            ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d3x0,d9x0,d10x0]
            ·rcases splitMultiple53 h.hd (by decide) (18) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,d0x0,d3x0,d4x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,d0x0,d2x0,d3x0,d4x0,d11x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,hmin,ie,lm,high.eq,d1x1,d3x0,d3x1]
     ·rcases splitMultiple53 hb0 (by omega) (8) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,cm,hmin,ie,high.eq,d1x1,d3x0,d4x0]
      ·linarith only[h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,cm,hmin,ie,lm,high.eq,d0x0,d1x1,d3x0,d4x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,cm,hmin,ie,lm,high.eq,d1x1,d3x1]
   ·rcases splitMultiple53 hb0 (by omega) (2) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.so,h.pay.pole.1,ut,ay,hmin,hg,ie,hw,high.eq,d1x1,d2x0]
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitMultiple53 htri (by decide) (0) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d1x1,d4x0]
      ·rcases splitMultiple53 hkpe (by decide) (54) with d5x0|d5x0
       ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,hmin,ie,lm,high.eq,d0x0,d2x0,d3x0,d4x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,high.eq,high.w5,d0x0,d2x0,d3x0,d5x0,d6x0]
        ·rcases splitMultiple53 hgap (by decide) (45) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,d0x0,d2x0,d3x0,d6x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ya,ie,lm,high.w5,d0x0,d2x0,d3x0,d6x0,d8x0]
         ·rcases splitMultiple53 hkpe (by decide) (58) with d8x0|d8x0
          ·exfalso;linarith only[h.q.he.1,high.eq,d2x0,d3x0,d4x0,d7x0,d8x0]
          ·rcases splitMultiple53 h.hd (by decide) (17) with d9x0|d9x0
           ·exfalso;linarith only[h.q.he.2,high.eq,d3x0,d4x0,d7x0,d9x0]
           ·rcases step53 k (239) with d10x0|d10x0
            ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,d2x0,d3x0,d9x0,d10x0]
            ·rcases splitMultiple53 h.hd (by decide) (18) with d11x0|d11x0
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,d0x0,d3x0,d4x0,d10x0,d11x0]
             ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,ie,lm,high.eq,d0x0,d2x0,d3x0,d4x0,d11x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,hmin,ie,lm,high.eq,d1x1,d3x0,d3x1]
     ·rcases splitMultiple53 hb0 (by omega) (8) with d4x0|d4x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,cm,hmin,ie,high.eq,d1x1,d3x0,d4x0]
      ·linarith only[h.q.hv.2,h.bi,h.pay.pole.1,ut,ay,cm,hmin,ie,lm,high.eq,d0x0,d1x1,d3x0,d4x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pole.1,ut,ay,cm,hmin,ie,lm,high.eq,d1x1,d3x1]
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,hmin,hg,high.eq,d0x0,d0x1,d0x5,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pole.1,ay,hmin,high.eq,high.w2,d0x0,d0x1,d0x5,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,ay,hmin,high.eq,high.w2,d0x0,d0x5,d2x0,d2x1]
    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,ay,cm,hmin,high.eq,high.w2,d0x0,d0x5,d2x0]
    ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.pay.pole.1,yn,cm,hmin,high.eq,high.w2,d0x0,d0x1,d0x5,d2x1]
theorem stE256high0x64 {P:ℤ} (hp0:256≤P):EvenRules53 P ⟨32402856,16200099,-25212982,7168036,5439055,-1815003,-7198772,1178919,1790730,50,0,5000000000,265,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,un,ut,yn,erz,kz]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  rcases splitMultiple53 hb0 (by omega) (0) with d0x0|d0x0
  ·rcases step53 w (-1) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by omega) (-1) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,un,ut,uv,yn,hmin,hg,d2x0]
    ·linarith only[h.q.hc,h.q.hi,h.bi,un,ut,uv,ue,yn,hmin,hg,ie,d1x0,d2x0]
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.so,un,ut,ue,yn,hmin,hg,d0x0,d2x0]
    ·rcases splitMultiple53 hwke (by decide) (0) with d3x0|d3x0
     ·exfalso;linarith only[h.q.he.2,d1x0,d2x3,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,hmin,hg,ie,d0x0,d2x0,d2x5,d3x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,un,ut,uv,yn,hmin,hg,hw,d0x0]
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
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,un,ut,yn,ya,hmin,hg,la,high.eq,d0x0,d1x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,av,yn,ay,hmin,lm,high.eq,d0x0,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,yn,hmin,lm,high.eq,high.w2,d0x0,d1x0,d2x0,d3x1]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pole.1,ut,yn,ay,hmin,lm,high.eq,d0x0,d1x0,d2x0,d3x1]
     ·rcases splitMultiple53 htri (by decide) (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,hmin,ie,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d4x0]
      ·rcases step53 w (342) with d5x0|d5x0
       ·exfalso;linarith only[h.q.he.1,hmin,hg,high.eq,d3x1,d4x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·rcases splitMultiple53 hkpe (by decide) (57) with d7x0|d7x0
         ·exfalso;linarith only[h.q.he.1,high.eq,d1x0,d2x0,d4x0,d6x0,d7x0]
         ·rcases splitMultiple53 h.hd (by decide) (17) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d8x0]
          ·rcases splitMultiple53 hrp (by decide) (-48) with d9x0|d9x0
           ·rcases splitMultiple53 hkpe (by decide) (61) with d10x0|d10x0
            ·exfalso;linarith only[h.q.he.1,high.eq,d1x0,d2x0,d4x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d10x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d8x0,d9x0]
     ·rcases splitMultiple53 htri (by decide) (1) with d4x0|d4x0
      ·linarith only[h.q.hc,h.bi,h.pay.pole.1,ut,ay,hmin,ie,lm,high.eq,d0x0,d1x0,d2x0,d3x1,d4x0]
      ·rcases step53 w (342) with d5x0|d5x0
       ·exfalso;linarith only[h.q.he.1,hmin,hg,high.eq,d3x1,d4x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,lm,high.eq,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·rcases splitMultiple53 hkpe (by decide) (57) with d7x0|d7x0
         ·exfalso;linarith only[h.q.he.1,high.eq,d1x0,d2x0,d4x0,d6x0,d7x0]
         ·rcases splitMultiple53 h.hd (by decide) (17) with d8x0|d8x0
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d7x0,d8x0]
          ·rcases splitMultiple53 hrp (by decide) (-48) with d9x0|d9x0
           ·rcases splitMultiple53 hkpe (by decide) (61) with d10x0|d10x0
            ·exfalso;linarith only[h.q.he.1,high.eq,d1x0,d2x0,d4x0,d9x0,d10x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,lm,high.eq,d0x0,d1x0,d2x0,d4x0,d10x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pole.1,ut,ay,high.eq,high.w5,d0x0,d1x0,d2x0,d8x0,d9x0]
    ·linarith only[h.q.hi,h.bi,h.so,un,ut,yn,hmin,lm,la,high.eq,high.w2,d0x0,d2x0,d2x1]
    ·linarith only[h.q.hi,h.bi,h.so,un,ut,yn,cm,hmin,lm,la,high.eq,high.w2,d0x0,d2x0]
    ·linarith only[h.q.hi,h.bi,h.so,un,ut,yn,ya,cm,hmin,lm,la,high.eq,d0x0,d2x1]
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·rcases splitMultiple53 hgap (by decide) (25) with d2x0|d2x0
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,hmin,hg,ie,high.eq,d0x0,d0x1,d0x5,d2x0]
    ·rcases splitMultiple53 hkpe (by decide) (40) with d3x0|d3x0
     ·exfalso;linarith only[h.q.he.2,hg,high.eq,d0x1,d0x3,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,hg,high.eq,d0x0,d0x1,d0x5,d1x0,d3x0]
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ay,hmin,high.eq,high.w2,d0x0,d0x1,d0x5,d1x0,d2x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,ay,hmin,high.eq,high.w2,d0x0,d0x5,d2x0,d2x1]
    ·rcases splitMultiple53 hb0 (by omega) (7) with d3x0|d3x0
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,cm,hmin,high.eq,d0x0,d0x1,d0x5,d2x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.pay.pole.1,ay,cm,hmin,high.eq,high.w2,d0x0,d0x1,d0x5,d2x0,d3x0]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pole.1,yn,cm,hmin,high.eq,high.w2,d0x0,d0x1,d0x5,d2x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsStationaryE256Bound64

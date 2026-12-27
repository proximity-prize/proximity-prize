import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
set_option Elab.async false
section ProofsPrice73fix73F128r4x0
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem fix73F128r4x0:Rules53 .f 128 ⟨60000003000,39260529316,-59999997000,13823468743,16176531657,-30000000000,-5116928808,0,5294391556,52317880915,0,60000000200,-12058671158,10,808671358,0,294132864⟩:=by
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
  ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,re,un,ut,ezr,erz,t0,l0,y0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,h.oddLimit,un,ut,yn,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases splitGap53 h.q.hp (by decide) (15) with d0x0|d0x0
   ·linarith only[h.q.hv.1,ez,kwz,tf,d0x0]
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uk,ez,kz,kwz,y0,d1x0]
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,uk,y0,d0x0,d1x0,d3x0,d4x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,y0,d0x0,d1x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,ay,ez,y0,d0x0,d4x1,d5x0,d6x0]
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,y0,d0x0,d1x0,d3x0,d6x0]
         ·rcases step53 k (0) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ut,ez,tf,y0,d6x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,tf,y0,d3x0,d6x0,d7x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,d3x0,d4x1,d4x2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,tf,y0,d2x0,d3x0,d3x3,d3x5,ve]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,y0,d0x0,d1x0,d2x0,d2x1,d3x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases splitGap53 h.q.hp (by decide) (16) with d4x0|d4x0
       ·linarith only[tf,d2x1,d3x0,ve,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,y0,d1x0,d2x0,d3x0,d3x5,d4x0]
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
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,ie,z0x1,d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,z0x0,z0x1,d1x0]
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hg,ie,z0x0,z0x1,d1x0]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,z0x0,z0x1,d1x0]
  ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,ie,gr,her,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hg,ie,hk,hL,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hg,ie,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hg,ie,hk,wax0,wax1,wax3,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (31) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.cz,un,ut,hg,ie,hk,wax0,wax1,wax3,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,ie,hk,g0x0,wax1,wax3,d1x0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,h.cz,un,ut,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,ie,hs,rv,lmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,ie,hk,lmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[g0x0,d2x0]
     ·linarith only[h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,h.cz,un,ut,hk,rv,g0x0,y,d1x0,d1x1,d2x1]
     ·linarith only[h.q.he.1,h.q.hi,h.q.hs,h.bi,h.so,h.cz,un,ut,hk,rv,y,d1x0,d1x1,d2x0,d2x1]
     ·linarith only[h.q.hi,h.q.hr,h.bi,h.so,h.cz,un,ut,cm,ie,hk,rv,y,d0x0,d1x0,d2x1]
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
   ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,hg,ie,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (57) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,hg,la,high.eq,wax0,wax1,d0x0]
    ·rcases h.highCash64 high with ⟨d1x0,d1x1⟩|d1x0|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,av,ie,high.eq,g0x0,wax0,wax1,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ie,high.eq,g0x0,wax0,wax1,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,hg,ie,high.eq,wax0,wax1,d1x1]
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,d1x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hg,ie,high.eq,wax0,wax1,wax3]
   ·rcases step53 r (89) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,hg,ie,high.eq,wax0,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 a (0) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,high.eq,g0x0,wax0,wax2,d0x0,d1x0,d2x0]
      ·rcases step53 k (83) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,un,ut,ie,g0x0,wax0,wax2,d0x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,high.eq,g0x0,wax0,wax2,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hg,ie,high.eq,wax0,wax2,d1x0,d1x1,d1x5]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hg,lm,high.w2,wax0,wax1,wax2,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x1,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d2x1,d2x5]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d1x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d2x0]
      ·rcases step53 k (106) with d3x0|d3x0
       ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pole.1,ut,ya,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,wax0,wax1,wax2,d0x1,d1x0,d3x0]
     ·linarith only[ie,high.w2,d0x1,d1x0,d1x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·linarith only[h.q.hv.1,ay,ie,lm,high.eq,d0x1,d2x0]
      ·rcases step53 k (106) with d3x0|d3x0
       ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pole.1,ut,ya,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,wax0,wax1,wax2,d0x1,d1x0,d3x0]
     ·linarith only[ie,high.w2,d0x1,d1x0,d1x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ie,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,ie,lm,high.eq,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,ie,lm,high.eq,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,ie,lm,high.eq,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPrice73fix73F128r4x0

section ProofsBranchF128Cert0x66
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def Bfr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 31351801 (.sub (.v 0) (.v 1))) (.mul 15676026 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 5618007 (.v 3))) (.mul 6667555 (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-2095471) (.sub (.v 7) (.v 5)))) (.mul 2143674 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 332640 (.v 11))) (.mul 119090 (.v 12))) (.k 0)
private noncomputable def Bfr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def Bfr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def Bfr3:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def Bfr4:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def Bfr5:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def Bfr6:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def Bfr7:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def Bfr8:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def Bfr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def Bfr10:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def Bfr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def Bfr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def Bfr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def Bfr14:FQ.R:=.le (.neg (.v 13)) (.v 11)
private noncomputable def Bfr15:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def Bfr16:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def Bfr17:FQ.R:=.le (.k 128) (.v 13)
private noncomputable def Bfr18:FQ.R:=.le (.v 13) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr19:FQ.R:=.le (.mul (-9) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def Bfr20:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def Bfr21:FQ.R:=.le (.add (.add (.v 3) (.v 0)) (.v 1)) (.k 1)
private noncomputable def Bfr22:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 4)) (.v 0))
private noncomputable def Bfr23:FQ.R:=.le (.sub (.add (.v 2) (.v 4)) (.v 3)) (.mul 2 (.neg (.k 1)))
private noncomputable def Bfr24:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def Bfr25:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr26:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def Bfr27:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 13))
private noncomputable def Bfr28:FQ.R:=.le (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def Bfr29:FQ.R:=.le (.mul 2 (.add (.neg (.k 1)) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def Bfr30:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def Bfr31:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def Bfr32:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def Bfr33:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
private noncomputable def Bfr34:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def Bfr35:FQ.R:=.le (.sub (.v 14) (.v 15)) (.mul 2 (.k 0))
private noncomputable def Bfr36:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def Bfr37:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def Bfr38:FQ.R:=.le (.add (.sub (.v 14) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def Bfr39:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 14))
private noncomputable def Bfr40:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def Bfr41:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def Bfr42:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr43:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def Bfr44:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def Bfr45:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def Bfr46:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def Bfr47:FQ.R:=.le (.v 0) (.add (.v 1) (.v 3))
private noncomputable def Bfr48:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def Bfr49:FQ.R:=.eq (.v 2) (.k 0)
private noncomputable def Bfr50:FQ.R:=.le (.sub (.add (.v 1) (.v 3)) (.v 2)) (.mul 2 (.k 0))
private noncomputable def Bfr51:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def Bfr52:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 31351801 (.sub (.v 0) (.v 1))) (.mul 15676026 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 5618007 (.v 3))) (.mul 6667555 (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-2095471) (.sub (.v 7) (.v 5)))) (.mul 2143674 (.v 8))) (.mul 16400447 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-4903215) (.v 15))) (.mul 20 (.v 10))) (.mul 332640 (.v 11))) (.mul 119090 (.v 12))) (.k 0)
private noncomputable def Bfr53:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def Bfr54:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def Bfr55:FQ.R:=.le (.v 13) (.v 15)
private noncomputable def Bfr56:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def Bfr57:FQ.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.v 13))) (.v 12)
private noncomputable def Bfr58:FQ.R:=.le (.sub (.mul 2 (.v 15)) (.v 0)) (.v 4)
private noncomputable def Bfr59:FQ.R:=.le (.add (.v 14) (.mul 2 (.v 15))) (.add (.v 3) (.mul 2 (.v 7)))
private noncomputable def Bfr60:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 31351801 (.sub (.v 0) (.v 1))) (.mul 15676026 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 5618007 (.v 3))) (.mul 6667555 (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-2095471) (.sub (.v 7) (.v 5)))) (.mul 2143674 (.v 8))) (.mul 16400447 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-4903215) (.v 14))) (.mul 20 (.v 10))) (.mul 332640 (.v 11))) (.mul 119090 (.v 12))) (.k 0)
private noncomputable def Bfr61:FQ.R:=.le (.v 13) (.v 14)
private noncomputable def Bfr62:FQ.R:=.le (.sub (.add (.mul 2 (.v 14)) (.v 4)) (.v 0)) (.add (.mul 2 (.v 3)) (.mul 2 (.v 7)))
private noncomputable def Bfr63:FQ.R:=.le (.sub (.v 14) (.v 13)) (.v 8)
private noncomputable def Bfr64:FQ.R:=.le (.v 14) (.v 4)
private noncomputable def Bfr65:FQ.R:=.le (.add (.v 13) (.v 6)) (.v 4)
private noncomputable def Bfr66:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr67:FQ.R:=.le (.mul (-15) (.v 13)) (.v 12)
private noncomputable def Bfr68:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def Bfr69:FQ.R:=.le (.v 16) (.v 13)
private noncomputable def Bfr70:FQ.R:=.le (.mul (-10) (.v 13)) (.v 12)
private noncomputable def Bfr71:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 14) (.mul 2 (.v 15))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def Bfr72:FQ.R:=.le (.v 15) (.v 13)
private noncomputable def Bfr73:FQ.R:=.le (.sub (.mul 4 (.v 14)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def Bfr74:FQ.R:=.le (.v 16) (.mul 2 (.v 13))
private noncomputable def Bfr75:FQ.R:=.le (.mul 2 (.v 13)) (.v 11)
private noncomputable def Bfr76:FQ.R:=.le (.mul (-2) (.v 13)) (.v 12)
private noncomputable def Bfr77:FQ.R:=.le (.v 15) (.mul 2 (.v 13))
private noncomputable def Bfr78:FQ.R:=.le (.sub (.v 16) (.v 13)) (.v 11)
private noncomputable def Bfr79:FQ.R:=.le (.v 16) (.mul 3 (.v 13))
private noncomputable def Bfr80:FQ.R:=.le (.mul 6 (.v 13)) (.v 12)
private noncomputable def Bfr81:FQ.R:=.le (.sub (.v 15) (.v 13)) (.v 11)
private noncomputable def Bfr82:FQ.R:=.le (.v 15) (.mul 3 (.v 13))
private noncomputable def Bfr83:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 31))
private noncomputable def Bfr84:FQ.R:=.eq (.v 14) (.v 13)
private noncomputable def Bfr85:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr86:FQ.R:=.le (.v 13) (.mul 16 (.k 8))
private noncomputable def Bfr87:FQ.R:=.le (.mul 16 (.add (.k 8) (.k 1))) (.v 13)
private noncomputable def Bfr88:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 35))
private noncomputable def Bfr89:FQ.R:=.le (.mul 2 (.add (.k 35) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr90:FQ.R:=.le (.v 13) (.mul 16 (.k 9))
private noncomputable def Bfr91:FQ.R:=.le (.mul 16 (.add (.k 9) (.k 1))) (.v 13)
private noncomputable def Bfr92:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 39))
private noncomputable def Bfr93:FQ.R:=.le (.mul 2 (.add (.k 39) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr94:FQ.R:=.le (.v 13) (.mul 16 (.k 10))
private noncomputable def Bfr95:FQ.R:=.le (.mul 16 (.add (.k 10) (.k 1))) (.v 13)
private noncomputable def Bfr96:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 43))
private noncomputable def Bfr97:FQ.R:=.le (.mul 2 (.add (.k 43) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr98:FQ.R:=.le (.v 13) (.mul 16 (.k 11))
private noncomputable def Bfr99:FQ.R:=.le (.mul 16 (.add (.k 11) (.k 1))) (.v 13)
private noncomputable def Bfr100:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 47))
private noncomputable def Bfr101:FQ.R:=.le (.mul 2 (.add (.k 47) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr102:FQ.R:=.le (.v 13) (.mul 16 (.k 12))
private noncomputable def Bfr103:FQ.R:=.le (.mul 16 (.add (.k 12) (.k 1))) (.v 13)
private noncomputable def Bfr104:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 51))
private noncomputable def Bfr105:FQ.R:=.le (.mul 2 (.add (.k 51) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr106:FQ.R:=.le (.v 13) (.mul 16 (.k 13))
private noncomputable def Bfr107:FQ.R:=.le (.mul 16 (.add (.k 13) (.k 1))) (.v 13)
private noncomputable def Bfr108:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def Bfr109:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def Bfr110:FQ.R:=.le (.mul 4 (.v 13)) (.v 11)
private noncomputable def Bfr111:FQ.R:=.le (.mul 30 (.v 13)) (.v 12)
private noncomputable def Bfr112:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def Bfr113:FQ.R:=.le (.sub (.v 15) (.v 13)) (.v 8)
private noncomputable def Bfr114:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def Bfr115:FQ.R:=.le (.mul 2 (.v 13)) (.v 15)
private noncomputable def Bfr116:FQ.R:=.le (.add (.mul (-6) (.v 13)) (.mul 5 (.v 16))) (.v 12)
private noncomputable def Bfr117:FQ.R:=.le (.mul 2 (.v 13)) (.v 14)
private noncomputable def Bfr118:FQ.R:=.le (.add (.mul (-6) (.v 13)) (.mul 5 (.v 15))) (.v 12)
private noncomputable def Bfr119:FQ.R:=.le (.v 15) (.sub (.mul 4 (.v 14)) (.v 13))
private noncomputable def Bfr120:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def Bfr121:FQ.R:=.le (.mul 2 (.v 0)) (.v 1)
private noncomputable def Bfr122:FQ.R:=.eq (.v 1) (.v 0)
private noncomputable def Bfr123:FQ.R:=.le (.mul 4 (.v 14)) (.v 11)
private noncomputable def Bfr124:FQ.R:=.eq (.v 8) (.v 14)
private noncomputable def Bfr125:FQ.R:=.eq (.v 14) (.mul 3 (.v 13))
private noncomputable def Bfr126:FQ.R:=.le (.mul 4 (.v 13)) (.v 8)
private noncomputable def Bfr127:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def Bfr128:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def Bfr129:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def Bfr130:FQ.R:=.le (.v 6) (.v 8)
private noncomputable def Bfr131:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def Bfr132:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def Bfr133:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.v 6))
private noncomputable def Bfr134:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.v 6))
private noncomputable def Bfr135:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 14)) (.v 0))
private noncomputable def Bfr136:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def Bfr137:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 15)) (.v 14)) (.v 4))
private noncomputable def Bfr138:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 13))
private noncomputable def Bfr139:FQ.R:=.le (.mul 0 (.v 13)) (.v 12)
private noncomputable def Bfr140:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.v 13))
private noncomputable def Bfr141:FQ.R:=.le (.mul (-13) (.v 13)) (.v 12)
private noncomputable def Bfr142:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.v 13))
private noncomputable def Bfr143:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.v 13))
private noncomputable def Bfr144:FQ.R:=.le (.mul (-3) (.v 13)) (.v 12)
private noncomputable def Bfr145:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15)))) (.add (.mul 3 (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def Bfr146:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def Bfr147:FQ.R:=.eq (.v 15) (.v 13)
private noncomputable def Bfr148:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 13))
private noncomputable def Bfr149:FQ.R:=.le (.mul (-12) (.v 13)) (.v 12)
private noncomputable def Bfr150:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 14))
private noncomputable def Bfr151:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr152:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def Bfr153:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def Bfr154:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr155:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def Bfr156:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def Bfr157:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)) (.k 0)
private noncomputable def Bfr158:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def Bfr159:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 15)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr160:FQ.R:=.le (.mul 7 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr161:FQ.R:=.le (.mul (-9) (.v 13)) (.v 12)
private noncomputable def Bfr162:FQ.R:=.le (.mul 8 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr163:FQ.R:=.eq (.v 15) (.mul 2 (.v 13))
private noncomputable def Bfr164:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def Bfr165:FQ.R:=.le (.mul (-6) (.v 13)) (.v 12)
private noncomputable def Bfr166:FQ.R:=.eq (.v 15) (.mul 3 (.v 13))
private noncomputable def Bfr167:FQ.R:=.le (.mul 4 (.v 13)) (.v 15)
private noncomputable def Bfr168:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 67103848 (.sub (.v 0) (.v 1))) (.mul 28548717 (.v 1))) (.mul (-37845610) (.v 2))) (.mul 5713127 (.v 3))) (.mul 24868432 (.sub (.v 4) (.v 5)))) (.mul (-10310571) (.v 6))) (.mul (-11425853) (.sub (.v 7) (.v 5)))) (.mul (-6233022) (.sub (.add (.sub (.v 13) (.v 14)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 1256697 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 791655 (.v 11))) (.mul 69814 (.v 12))) (.k 0)
private noncomputable def Bfr169:FQ.R:=.le (.sub (.v 13) (.v 14)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def Bfr170:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def Bfr171:FQ.R:=.le (.sub (.v 13) (.v 14)) (.v 13)
private noncomputable def Bfr172:FQ.R:=.eq (.v 13) (.k 1)
private noncomputable def Bfr173:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def Bfr174:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 67103848 (.sub (.v 0) (.v 1))) (.mul 28548717 (.v 1))) (.mul (-37845610) (.v 2))) (.mul 5713127 (.v 3))) (.mul 24868432 (.sub (.v 4) (.v 5)))) (.mul (-10310571) (.v 6))) (.mul (-11425853) (.sub (.v 7) (.v 5)))) (.mul (-6233022) (.sub (.add (.sub (.v 14) (.v 15)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 1256697 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 791655 (.v 11))) (.mul 69814 (.v 12))) (.k 0)
private noncomputable def Bfr175:FQ.R:=.le (.sub (.v 14) (.v 15)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def Bfr176:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def Bfr177:FQ.R:=.le (.sub (.v 14) (.v 15)) (.v 14)
private noncomputable def Bfr178:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def Bfr179:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 67103848 (.sub (.v 0) (.v 1))) (.mul 28548717 (.v 1))) (.mul (-37845610) (.v 2))) (.mul 5713127 (.v 3))) (.mul 24868432 (.sub (.v 4) (.v 5)))) (.mul (-10310571) (.v 6))) (.mul (-11425853) (.sub (.v 7) (.v 5)))) (.mul (-6233022) (.sub (.add (.sub (.v 14) (.v 15)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 1256697 (.v 8))) (.mul 50 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-5260980) (.v 16))) (.mul 20 (.v 10))) (.mul 791655 (.v 11))) (.mul 69814 (.v 12))) (.k 0)
private noncomputable def Bfr180:FQ.R:=.le (.sub (.v 16) (.v 13)) (.v 8)
private noncomputable def Bfr181:FQ.R:=.le (.v 16) (.v 4)
private noncomputable def Bfr182:FQ.R:=.le (.v 13) (.v 16)
private noncomputable def Bfr183:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def Bfr184:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def Bfr185:FQ.R:=.le (.sub (.mul 2 (.v 16)) (.v 0)) (.v 4)
private noncomputable def Bfr186:FQ.R:=.le (.add (.mul 2 (.v 16)) (.v 14)) (.add (.v 7) (.v 4))
private noncomputable def Bfr187:FQ.R:=.le (.v 17) (.v 13)
private noncomputable def Bfr188:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 14) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def Bfr189:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def Bfr190:FQ.R:=.le (.v 17) (.mul 2 (.v 13))
private noncomputable def Bfr191:FQ.R:=.le (.sub (.v 17) (.v 13)) (.v 11)
private noncomputable def Bfr192:FQ.R:=.le (.v 17) (.mul 3 (.v 13))
private noncomputable def Bfr193:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def Bfr194:FQ.R:=.le (.v 7) (.k 42)
private noncomputable def Bfr195:FQ.R:=.eq (.v 16) (.v 13)
private noncomputable def Bfr196:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 7)
private noncomputable def Bfr197:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def Bfr198:FQ.R:=.le (.sub (.v 14) (.v 15)) (.mul 2 (.k 1))
private noncomputable def Bfr199:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 14) (.v 15))
private noncomputable def Bfr200:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def Bfr201:FQ.R:=.le (.mul 2 (.v 13)) (.v 16)
private noncomputable def Bfr202:FQ.R:=.le (.add (.mul (-6) (.v 13)) (.mul 5 (.v 17))) (.v 12)
private noncomputable def Bfr203:FQ.R:=.le (.v 17) (.sub (.mul 4 (.v 16)) (.v 13))
private noncomputable def Bfr204:FQ.R:=.le (.mul 4 (.v 16)) (.v 11)
private noncomputable def Bfr205:FQ.R:=.le (.mul 4 (.v 16)) (.v 17)
private noncomputable def Bfr206:FQ.R:=.eq (.v 8) (.v 16)
private noncomputable def Bfr207:FQ.R:=.eq (.v 16) (.mul 3 (.v 13))
private noncomputable def Bfr208:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 16)) (.v 14)) (.v 4))
private noncomputable def Bfr209:FQ.R:=.le (.add (.add (.v 3) (.v 14)) (.mul 2 (.v 6))) (.mul 4 (.k 21))
private noncomputable def Bfr210:FQ.R:=.le (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16))) (.v 6)) (.mul 2 (.k 6))
private noncomputable def Bfr211:FQ.R:=.le (.mul 2 (.add (.k 6) (.k 1))) (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16))) (.v 6))
private noncomputable def Bfr212:FQ.R:=.le (.mul 4 (.add (.k 21) (.k 1))) (.add (.add (.v 3) (.v 14)) (.mul 2 (.v 6)))
private noncomputable def Bfr213:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 14) (.v 15))
private noncomputable def Bfr214:FQ.R:=.le (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16))) (.v 6)) (.mul 2 (.k 7))
private noncomputable def Bfr215:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16))) (.v 6))
private noncomputable def Bfr216:FQ.R:=.le (.add (.add (.v 3) (.v 14)) (.mul 2 (.v 6))) (.mul 4 (.k 25))
private noncomputable def Bfr217:FQ.R:=.le (.v 14) (.k 1)
private noncomputable def Bfr218:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 14)) (.mul 2 (.v 6))) (.mul 4 (.k 22))
private noncomputable def Bfr219:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 1))
private noncomputable def Bfr220:FQ.R:=.eq (.v 6) (.v 4)
private noncomputable def Bfr221:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.v 4))
private noncomputable def Bfr222:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.sub (.mul 3 (.v 1)) (.mul 2 (.v 6))) (.v 2))
private noncomputable def Bfr223:FQ.R:=.le (.add (.add (.v 0) (.v 5)) (.mul 2 (.v 2))) (.mul 4 (.k 25))
private noncomputable def Bfr224:FQ.R:=.le (.mul 4 (.add (.k 22) (.k 1))) (.add (.sub (.sub (.v 3) (.v 1)) (.v 5)) (.mul 2 (.v 2)))
private noncomputable def Bfr225:FQ.R:=.le (.k 2) (.v 14)
private noncomputable def Bfr226:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def Bfr227:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def Bfr228:FQ.R:=.le (.v 7) (.v 9)
private noncomputable def Bfr229:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 9)) (.v 8)) (.v 4))
private noncomputable def Bfr230:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.v 7))
private noncomputable def Bfr231:FQ.R:=.le (.mul 16 (.add (.k 8) (.k 1))) (.v 7)
private noncomputable def Bfr232:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 5))) (.mul 4 (.k 25))
private noncomputable def Bfr233:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.k 1)) (.v 5)) (.v 8)) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr234:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 14)) (.mul 2 (.v 6))) (.mul 4 (.k 21))
private noncomputable def Bfr235:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def Bfr236:FQ.R:=.le (.v 4) (.v 6)
private noncomputable def Bfr237:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def Bfr238:FQ.R:=.le (.mul 4 (.add (.k 21) (.k 1))) (.add (.sub (.sub (.v 3) (.v 1)) (.v 5)) (.mul 2 (.v 2)))
private noncomputable def Bfr239:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def Bfr240:FQ.R:=.eq (.v 3) (.v 2)
private noncomputable def Bfr241:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.sub (.mul 3 (.v 0)) (.mul 2 (.v 3))) (.v 1))
private noncomputable def Bfr242:FQ.R:=.le (.sub (.sub (.v 0) (.v 3)) (.v 1)) (.mul 2 (.neg (.k 24)))
private noncomputable def Bfr243:FQ.R:=.le (.v 2) (.mul 16 (.k 9))
private noncomputable def Bfr244:FQ.R:=.le (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16))) (.v 6)) (.mul 2 (.k 8))
private noncomputable def Bfr245:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 14)) (.mul 2 (.v 6))) (.mul 4 (.k 24))
private noncomputable def Bfr246:FQ.R:=.le (.mul 4 (.add (.k 24) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 14)) (.mul 2 (.v 6)))
private noncomputable def Bfr247:FQ.R:=.le (.mul 2 (.add (.k 8) (.k 1))) (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16))) (.v 6))
private noncomputable def Bfr248:FQ.R:=.le (.sub (.sub (.v 4) (.v 16)) (.v 6)) (.mul 2 (.neg (.k 24)))
private noncomputable def Bfr249:FQ.R:=.le (.sub (.sub (.v 4) (.v 9)) (.v 5)) (.mul 2 (.neg (.k 24)))
private noncomputable def Bfr250:FQ.R:=.le (.sub (.sub (.v 1) (.v 6)) (.v 2)) (.mul 2 (.neg (.k 24)))
private noncomputable def Bfr251:FQ.R:=.le (.v 4) (.mul 16 (.k 10))
private noncomputable def Bfr252:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 14)) (.mul 2 (.v 6))) (.mul 4 (.k 26))
private noncomputable def Bfr253:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 5)) (.v 4)) (.v 0))
private noncomputable def Bfr254:FQ.R:=.eq (.v 5) (.v 3)
private noncomputable def Bfr255:FQ.R:=.le (.mul 2 (.add (.k 8) (.k 1))) (.sub (.sub (.mul 3 (.v 0)) (.mul 2 (.v 5))) (.v 1))
private noncomputable def Bfr256:FQ.R:=.le (.mul 4 (.add (.k 26) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 4)) (.mul 2 (.v 1)))
private noncomputable def Bfr257:FQ.R:=.le (.v 3) (.mul 16 (.k 11))
private noncomputable def Bfr258:FQ.R:=.le (.mul 4 (.add (.k 25) (.k 1))) (.add (.add (.v 3) (.v 14)) (.mul 2 (.v 6)))
private noncomputable def Bfr259:FQ.R:=.le (.mul 2 (.add (.neg (.k 24)) (.k 1))) (.sub (.sub (.v 4) (.v 16)) (.v 6))
private noncomputable def Bfr260:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 16)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr261:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14))
private noncomputable def Bfr262:FQ.R:=.le (.mul 4 (.add (.k 21) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 14)) (.mul 2 (.v 6)))
private noncomputable def Bfr263:FQ.R:=.le (.add (.add (.v 3) (.v 14)) (.mul 2 (.v 6))) (.mul 4 (.k 27))
private noncomputable def Bfr264:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 6 (.v 4))
private noncomputable def Bfr265:FQ.R:=.le (.mul 4 (.add (.k 27) (.k 1))) (.add (.add (.v 0) (.v 5)) (.mul 2 (.v 2)))
private noncomputable def Bfr266:FQ.R:=.le (.v 4) (.mul 16 (.k 8))
private noncomputable def Bfr267:FQ.R:=.le (.add (.add (.v 3) (.v 14)) (.mul 2 (.v 6))) (.mul 4 (.k 30))
private noncomputable def Bfr268:FQ.R:=.le (.mul 4 (.add (.k 30) (.k 1))) (.add (.add (.v 3) (.v 14)) (.mul 2 (.v 6)))
private noncomputable def Bfr269:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def Bfr270:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def Bfr271:FQ.R:=.le (.k 128) (.v 4)
private noncomputable def Bfr272:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def Bfr273:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr274:FQ.R:=.le (.v 2) (.k 85)
private noncomputable def Bfr275:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def Bfr276:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def Bfr277:FQ.R:=.le (.k 128) (.v 5)
private noncomputable def Bfr278:FQ.R:=.le (.v 5) (.v 7)
private noncomputable def Bfr279:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 2))
private noncomputable def Bfr280:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 6)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr281:FQ.R:=.le (.add (.sub (.sub (.v 4) (.v 2)) (.v 6)) (.mul 2 (.v 3))) (.mul 4 (.k 21))
private noncomputable def Bfr282:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16)))) (.add (.mul 3 (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def Bfr283:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 0)
private noncomputable def Bfr284:FQ.R:=.le (.v 3) (.mul 16 (.k 8))
private noncomputable def Bfr285:FQ.R:=.le (.mul 4 (.add (.k 21) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 4)) (.mul 2 (.v 1)))
private noncomputable def Bfr286:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 3))
private noncomputable def Bfr287:FQ.R:=.eq (.v 7) (.v 5)
private noncomputable def Bfr288:FQ.R:=.le (.sub (.sub (.v 2) (.v 7)) (.v 3)) (.mul 2 (.neg (.k 25)))
private noncomputable def Bfr289:FQ.R:=.le (.v 5) (.mul 16 (.k 9))
private noncomputable def Bfr290:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def Bfr291:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 8)))) (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 4))
private noncomputable def Bfr292:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 3))
private noncomputable def Bfr293:FQ.R:=.eq (.v 8) (.v 6)
private noncomputable def Bfr294:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.v 6))
private noncomputable def Bfr295:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr296:FQ.R:=.le (.mul 16 (.add (.k 9) (.k 1))) (.v 6)
private noncomputable def Bfr297:FQ.R:=.le (.v 2) (.k 133)
private noncomputable def Bfr298:FQ.R:=.le (.add (.k 133) (.k 1)) (.v 3)
private noncomputable def Bfr299:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 14)) (.mul 2 (.v 6))) (.mul 4 (.k 29))
private noncomputable def Bfr300:FQ.R:=.le (.add (.sub (.sub (.v 2) (.mul 2 (.v 0))) (.v 4)) (.mul 3 (.v 1))) (.mul 2 (.k 1))
private noncomputable def Bfr301:FQ.R:=.le (.mul 4 (.add (.k 29) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 4)) (.mul 2 (.v 1)))
private noncomputable def Bfr302:FQ.R:=.le (.v 5) (.sub (.add (.mul 2 (.v 3)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def Bfr303:FQ.R:=.le (.add (.sub (.sub (.v 5) (.mul 2 (.v 3))) (.v 7)) (.mul 3 (.v 4))) (.mul 2 (.k 1))
private noncomputable def Bfr304:FQ.R:=.le (.sub (.sub (.v 3) (.v 8)) (.v 4)) (.mul 2 (.neg (.k 33)))
private noncomputable def Bfr305:FQ.R:=.le (.add (.add (.v 2) (.v 7)) (.mul 2 (.v 4))) (.mul 4 (.k 41))
private noncomputable def Bfr306:FQ.R:=.le (.sub (.sub (.v 1) (.v 6)) (.v 2)) (.mul 2 (.neg (.k 33)))
private noncomputable def Bfr307:FQ.R:=.le (.mul 4 (.add (.k 41) (.k 1))) (.add (.add (.v 0) (.v 5)) (.mul 2 (.v 2)))
private noncomputable def Bfr308:FQ.R:=.le (.v 4) (.mul 16 (.k 12))
private noncomputable def Bfr309:FQ.R:=.le (.mul 16 (.add (.k 12) (.k 1))) (.v 6)
private noncomputable def Bfr310:FQ.R:=.le (.v 2) (.k 173)
private noncomputable def Bfr311:FQ.R:=.le (.add (.k 173) (.k 1)) (.v 3)
private noncomputable def Bfr312:FQ.R:=.le (.mul 16 (.add (.k 13) (.k 1))) (.v 6)
private noncomputable def Bfr313:FQ.R:=.le (.add (.add (.v 2) (.v 7)) (.mul 2 (.v 4))) (.mul 4 (.k 47))
private noncomputable def Bfr314:FQ.R:=.le (.mul 4 (.add (.k 47) (.k 1))) (.add (.add (.v 3) (.v 14)) (.mul 2 (.v 6)))
private noncomputable def Bfr315:FQ.R:=.le (.v 13) (.mul 16 (.k 14))
private noncomputable def Bfr316:FQ.R:=.le (.sub (.sub (.v 3) (.v 8)) (.v 4)) (.mul 2 (.neg (.k 41)))
private noncomputable def Bfr317:FQ.R:=.le (.add (.add (.v 2) (.v 7)) (.mul 2 (.v 4))) (.mul 4 (.k 51))
private noncomputable def Bfr318:FQ.R:=.le (.sub (.sub (.v 1) (.v 6)) (.v 2)) (.mul 2 (.neg (.k 41)))
private noncomputable def Bfr319:FQ.R:=.le (.mul 4 (.add (.k 51) (.k 1))) (.add (.add (.v 0) (.v 5)) (.mul 2 (.v 2)))
private noncomputable def Bfr320:FQ.R:=.le (.v 4) (.mul 16 (.k 15))
private noncomputable def Bfr321:FQ.R:=.le (.mul 16 (.add (.k 15) (.k 1))) (.v 13)
private noncomputable def Bfr322:FQ.R:=.le (.v 7) (.k 341)
private noncomputable def Bfr323:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 7)
private noncomputable def Bfr324:FQ.R:=.le (.v 13) (.mul 16 (.k 16))
private noncomputable def Bfr325:FQ.R:=.le (.sub (.sub (.v 0) (.v 5)) (.v 1)) (.mul 2 (.neg (.k 46)))
private noncomputable def Bfr326:FQ.R:=.le (.v 3) (.mul 16 (.k 17))
private noncomputable def Bfr327:FQ.R:=.le (.sub (.sub (.v 3) (.v 8)) (.v 4)) (.mul 2 (.neg (.k 49)))
private noncomputable def Bfr328:FQ.R:=.le (.add (.add (.v 2) (.v 7)) (.mul 2 (.v 4))) (.mul 4 (.k 61))
private noncomputable def Bfr329:FQ.R:=.le (.sub (.sub (.v 1) (.v 6)) (.v 2)) (.mul 2 (.neg (.k 49)))
private noncomputable def Bfr330:FQ.R:=.le (.mul 4 (.add (.k 61) (.k 1))) (.add (.add (.v 0) (.v 5)) (.mul 2 (.v 2)))
private noncomputable def Bfr331:FQ.R:=.le (.v 4) (.mul 16 (.k 18))
private noncomputable def Bfr332:FQ.R:=.le (.mul 16 (.add (.k 18) (.k 1))) (.v 6)
private noncomputable def Bfr333:FQ.R:=.le (.v 2) (.k 253)
private noncomputable def Bfr334:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 14)) (.mul 3 (.v 6))) (.mul 2 (.k 1))
private noncomputable def Bfr335:FQ.R:=.le (.add (.k 253) (.k 1)) (.v 3)
private noncomputable def Bfr336:FQ.R:=.le (.v 13) (.mul 16 (.k 19))
private noncomputable def Bfr337:FQ.R:=.le (.mul 16 (.add (.k 19) (.k 1))) (.v 6)
private noncomputable def Bfr338:FQ.R:=.le (.add (.add (.v 2) (.v 7)) (.mul 2 (.v 4))) (.mul 4 (.k 67))
private noncomputable def Bfr339:FQ.R:=.le (.mul 4 (.add (.k 67) (.k 1))) (.add (.add (.v 3) (.v 14)) (.mul 2 (.v 6)))
private noncomputable def Bfr340:FQ.R:=.le (.v 13) (.mul 16 (.k 20))
private noncomputable def Bfr341:FQ.R:=.le (.mul 16 (.add (.k 20) (.k 1))) (.v 13)
private noncomputable def Bfr342:FQ.R:=.le (.mul 16 (.add (.k 17) (.k 1))) (.v 13)
private noncomputable def Bfr343:FQ.R:=.le (.mul 2 (.add (.neg (.k 49)) (.k 1))) (.sub (.sub (.v 4) (.v 16)) (.v 6))
private noncomputable def Bfr344:FQ.R:=.le (.mul 16 (.add (.k 16) (.k 1))) (.v 13)
private noncomputable def Bfr345:FQ.R:=.le (.mul 2 (.add (.neg (.k 46)) (.k 1))) (.sub (.sub (.v 4) (.v 16)) (.v 6))
private noncomputable def Bfr346:FQ.R:=.le (.mul 16 (.add (.k 14) (.k 1))) (.v 13)
private noncomputable def Bfr347:FQ.R:=.le (.mul 2 (.add (.neg (.k 41)) (.k 1))) (.sub (.sub (.v 4) (.v 16)) (.v 6))
private noncomputable def Bfr348:FQ.R:=.le (.mul 2 (.add (.neg (.k 33)) (.k 1))) (.sub (.sub (.v 4) (.v 16)) (.v 6))
private noncomputable def Bfr349:FQ.R:=.le (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16))) (.v 6)) (.mul 2 (.k 1))
private noncomputable def Bfr350:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16))) (.v 6))
private noncomputable def Bfr351:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def Bfr352:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.add (.sub (.sub (.v 4) (.mul 2 (.v 2))) (.v 5)) (.mul 3 (.v 3)))
private noncomputable def Bfr353:FQ.R:=.le (.mul 2 (.add (.neg (.k 25)) (.k 1))) (.sub (.sub (.v 4) (.v 16)) (.v 6))
private noncomputable def Bfr354:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 14)) (.mul 3 (.v 6))) (.mul 2 (.neg (.k 1)))
private noncomputable def Bfr355:FQ.R:=.le (.mul 2 (.add (.neg (.k 1)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 14)) (.mul 3 (.v 6)))
private noncomputable def Bfr356:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def Bfr357:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def Bfr358:FQ.R:=.eq (.v 16) (.mul 2 (.v 13))
@[reducible] private noncomputable def Bfrc0:List FQ.C:=[⟨[Bfr275,Bfr276],[1,1]⟩]
private theorem Bfrk0:FQ.allOk 1 Bfrc0=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc1:List FQ.C:=[⟨[Bfr120,Bfr121,Bfr122],[1,1,1]⟩]
private theorem Bfrk1:FQ.allOk 2 Bfrc1=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc2:List FQ.C:=[⟨[Bfr47,Bfr48,Bfr49,Bfr50],[1,(-1),1,1]⟩,⟨[Bfr239,Bfr240,Bfr241,Bfr242,Bfr243],[2,1,1,3,1]⟩]
private theorem Bfrk2:FQ.allOk 4 Bfrc2=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc3:List FQ.C:=[⟨[Bfr20,Bfr21,Bfr22,Bfr23],[1,1,1,1]⟩]
private theorem Bfrk3:FQ.allOk 5 Bfrc3=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc4:List FQ.C:=[⟨[Bfr152,Bfr2,Bfr153,Bfr154,Bfr155,Bfr156],[2,1,1,1,(-3),1]⟩,⟨[Bfr239,Bfr253,Bfr254,Bfr255,Bfr256,Bfr257],[4,3,2,2,3,2]⟩,⟨[Bfr235,Bfr264,Bfr238,Bfr265,Bfr266],[16,1,4,4,6]⟩,⟨[Bfr239,Bfr253,Bfr254,Bfr283,Bfr284,Bfr285],[2,1,2,2,2,1]⟩,⟨[Bfr253,Bfr254,Bfr300,Bfr301,Bfr257],[1,2,2,3,2]⟩,⟨[Bfr253,Bfr254,Bfr300,Bfr325,Bfr326],[(-1),1,1,3,1]⟩,⟨[Bfr356,Bfr153,Bfr357,Bfr155,Bfr156],[1,1,1,(-5),1]⟩]
private theorem Bfrk4:FQ.allOk 6 Bfrc4=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc5:List FQ.C:=[⟨[Bfr3,Bfr219,Bfr220,Bfr221,Bfr222,Bfr223,Bfr224],[12,15,10,(-2),10,8,7]⟩,⟨[Bfr235,Bfr236,Bfr219,Bfr221,Bfr223,Bfr156,Bfr237,Bfr238],[2,10,(-5),2,12,(-30),10,13]⟩,⟨[Bfr235,Bfr236,Bfr219,Bfr221,Bfr250,Bfr251,Bfr156,Bfr237],[10,2,(-6),1,10,3,(-6),2]⟩,⟨[Bfr152,Bfr6,Bfr271,Bfr236,Bfr272,Bfr273,Bfr197,Bfr274],[7,6,8,8,2,3,3,12]⟩,⟨[Bfr235,Bfr219,Bfr264,Bfr306,Bfr307,Bfr308],[16,(-4),1,8,4,6]⟩,⟨[Bfr235,Bfr219,Bfr264,Bfr318,Bfr319,Bfr320],[16,(-4),1,8,4,6]⟩,⟨[Bfr235,Bfr219,Bfr264,Bfr329,Bfr330,Bfr331],[16,(-4),1,8,4,6]⟩,⟨[Bfr152,Bfr6,Bfr272,Bfr351,Bfr153,Bfr273,Bfr352],[80,24,7,14,3,12,17]⟩]
private theorem Bfrk5:FQ.allOk 7 Bfrc5=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc6:List FQ.C:=[⟨[Bfr2,Bfr277,Bfr278,Bfr279,Bfr273,Bfr280,Bfr197,Bfr281,Bfr24],[16,6,6,(-3),2,6,8,9,12]⟩,⟨[Bfr152,Bfr15,Bfr286,Bfr279,Bfr153,Bfr287,Bfr273,Bfr288,Bfr289],[80,24,7,(-3),3,17,12,51,17]⟩]
private theorem Bfrk6:FQ.allOk 8 Bfrc6=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc7:List FQ.C:=[⟨[Bfr3,Bfr127,Bfr40,Bfr20,Bfr128,Bfr129,Bfr130,Bfr131,Bfr132,Bfr133],[14,6,1,2,2,2,2,5,(-1),1]⟩,⟨[Bfr3,Bfr127,Bfr40,Bfr20,Bfr128,Bfr129,Bfr130,Bfr131,Bfr132,Bfr134],[14,6,1,2,2,1,2,5,(-1),1]⟩,⟨[Bfr290,Bfr291,Bfr292,Bfr293,Bfr294,Bfr295,Bfr197,Bfr296,Bfr297],[14,4,12,8,(-3),6,6,10,12]⟩,⟨[Bfr40,Bfr291,Bfr292,Bfr302,Bfr293,Bfr294,Bfr295,Bfr303,Bfr304,Bfr305],[24,7,4,3,30,(-5),12,13,50,20]⟩,⟨[Bfr290,Bfr291,Bfr292,Bfr293,Bfr294,Bfr295,Bfr197,Bfr309,Bfr310],[14,4,12,8,(-3),6,6,10,12]⟩,⟨[Bfr2,Bfr40,Bfr291,Bfr292,Bfr293,Bfr294,Bfr295,Bfr197,Bfr312,Bfr313],[20,36,12,36,24,(-9),28,28,30,36]⟩,⟨[Bfr40,Bfr291,Bfr292,Bfr302,Bfr293,Bfr294,Bfr295,Bfr303,Bfr316,Bfr317],[24,7,4,3,30,(-5),12,13,50,20]⟩,⟨[Bfr40,Bfr291,Bfr292,Bfr302,Bfr293,Bfr294,Bfr295,Bfr303,Bfr327,Bfr328],[24,7,4,3,30,(-5),12,13,50,20]⟩,⟨[Bfr290,Bfr291,Bfr292,Bfr293,Bfr294,Bfr295,Bfr197,Bfr332,Bfr333],[14,4,12,8,(-3),6,6,10,12]⟩,⟨[Bfr2,Bfr40,Bfr291,Bfr292,Bfr293,Bfr294,Bfr295,Bfr197,Bfr337,Bfr338],[20,36,12,36,24,(-9),28,28,30,36]⟩]
private theorem Bfrk7:FQ.allOk 9 Bfrc7=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc8:List FQ.C:=[⟨[Bfr226,Bfr3,Bfr20,Bfr227,Bfr228,Bfr229,Bfr230,Bfr231,Bfr232,Bfr233],[40,40,16,16,40,(-20),7,5,4,24]⟩,⟨[Bfr226,Bfr3,Bfr20,Bfr227,Bfr228,Bfr229,Bfr230,Bfr249,Bfr233],[7,5,2,2,5,(-3),1,1,3]⟩]
private theorem Bfrk8:FQ.allOk 10 Bfrc8=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc9:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12,Bfr13],[1,2143674,7962548,1199,15675775,20,10004572084,5000000000,4572084,7712878,600,(-5617407),332640,119090]⟩]
private theorem Bfrk9:FQ.allOk 13 Bfrc9=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc10:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr14,Bfr15,Bfr2,Bfr16,Bfr4,Bfr5,Bfr6,Bfr7,Bfr17,Bfr8,Bfr9,Bfr18,Bfr19],[4,8574696,1330560,2,31850192,2398,62703100,80,40018283540,20000000000,207,18285938,30853912,1330767,476360]⟩,⟨[Bfr0,Bfr1,Bfr14,Bfr24,Bfr2,Bfr4,Bfr25,Bfr5,Bfr26,Bfr17,Bfr27,Bfr28,Bfr29,Bfr30,Bfr31],[12,25724088,3991680,79988960,108116152,175543724,12565576,240,54865008,291105,4282785,1429080,67430584,244576796,60000000000]⟩,⟨[Bfr0,Bfr1,Bfr14,Bfr2,Bfr4,Bfr25,Bfr5,Bfr32,Bfr7,Bfr17,Bfr27,Bfr28,Bfr29,Bfr30,Bfr36],[4,8574696,1330560,62701704,62701900,1200,80,19990855832,9144168,97035,1427595,476360,49139848,98274900,30850312]⟩,⟨[Bfr0,Bfr1,Bfr14,Bfr24,Bfr2,Bfr3,Bfr4,Bfr25,Bfr5,Bfr32,Bfr7,Bfr17,Bfr27,Bfr28,Bfr37],[4,8574696,1330560,49139848,13561856,4796,38131976,24571124,80,19990855832,9144168,97035,1427595,476360,42859460]⟩,⟨[Bfr0,Bfr1,Bfr14,Bfr2,Bfr4,Bfr5,Bfr32,Bfr17,Bfr27,Bfr28,Bfr40,Bfr41,Bfr42,Bfr43,Bfr44],[4,8574696,1330560,62704104,62703100,80,20000000000,97035,1427595,476360,42859460,98279700,24571124,18288336,49139848]⟩,⟨[Bfr0,Bfr1,Bfr14,Bfr2,Bfr4,Bfr5,Bfr6,Bfr7,Bfr17,Bfr27,Bfr45,Bfr28,Bfr29,Bfr46,Bfr30],[4,8574696,1330560,62701704,62703100,80,39981711664,20000000000,97035,1427595,2400,476360,49139848,30853912,98279700]⟩,⟨[Bfr0,Bfr1,Bfr14,Bfr15,Bfr2,Bfr4,Bfr5,Bfr32,Bfr17,Bfr27,Bfr28,Bfr46,Bfr41,Bfr43,Bfr51],[4,8574696,1330560,2400,62704104,62703100,80,20000000000,97035,1427595,476360,30853912,98279700,18288336,49142248]⟩]
private theorem Bfrk10:FQ.allOk 14 Bfrc10=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc11:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr14,Bfr24,Bfr2,Bfr4,Bfr25,Bfr5,Bfr32,Bfr7,Bfr17,Bfr27,Bfr28,Bfr30,Bfr38,Bfr39],[12,25724088,3991680,147419544,126404488,157255388,30853912,240,59972567496,27432504,21720835,25712515,1429080,171423452,171437840,85718920]⟩,⟨[Bfr60,Bfr1,Bfr14,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr53,Bfr17,Bfr61,Bfr56,Bfr27,Bfr57,Bfr62],[12,25724088,3991680,90071388,157255388,30853912,240,120067172624,60000000000,122037632,112883895,112599260,49385820,25712515,1429080,85718920]⟩,⟨[Bfr60,Bfr14,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr53,Bfr63,Bfr17,Bfr56,Bfr64,Bfr65,Bfr66,Bfr67],[12,3991680,228394736,157255388,30853912,240,120014568196,60000000000,69433204,25724088,1452460,101990248,33114492,52604428,1427065,1429080]⟩,⟨[Bfr60,Bfr1,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr53,Bfr56,Bfr68,Bfr84,Bfr75,Bfr80,Bfr85,Bfr86],[3,6431022,65377307,39313847,7713478,60,29995363426,15000000000,9079678,33776185,(-1427065),14709645,997920,357270,21429730,10570185]⟩,⟨[Bfr60,Bfr1,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr53,Bfr56,Bfr68,Bfr84,Bfr75,Bfr80,Bfr89,Bfr90],[3,6431022,65377307,39313847,7713478,60,29995363426,15000000000,9079678,33776185,(-1427065),14709645,997920,357270,21429730,10570185]⟩,⟨[Bfr60,Bfr1,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr53,Bfr56,Bfr68,Bfr84,Bfr75,Bfr80,Bfr93,Bfr94],[3,6431022,65377307,39313847,7713478,60,29995363426,15000000000,9079678,33776185,(-1427065),14709645,997920,357270,21429730,10570185]⟩,⟨[Bfr60,Bfr1,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr53,Bfr56,Bfr68,Bfr84,Bfr75,Bfr80,Bfr97,Bfr98],[3,6431022,65377307,39313847,7713478,60,29995363426,15000000000,9079678,33776185,(-1427065),14709645,997920,357270,21429730,10570185]⟩,⟨[Bfr60,Bfr1,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr53,Bfr56,Bfr68,Bfr84,Bfr75,Bfr80,Bfr101,Bfr102],[3,6431022,65377307,39313847,7713478,60,29995363426,15000000000,9079678,33776185,(-1427065),14709645,997920,357270,21429730,10570185]⟩,⟨[Bfr60,Bfr1,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr53,Bfr56,Bfr68,Bfr84,Bfr75,Bfr80,Bfr105,Bfr106],[3,6431022,65377307,39313847,7713478,60,29995363426,15000000000,9079678,33776185,(-1427065),14709645,997920,357270,21429730,10570185]⟩,⟨[Bfr60,Bfr1,Bfr15,Bfr2,Bfr108,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr17,Bfr68,Bfr109,Bfr84,Bfr110,Bfr111],[30,64310220,123464550,316004026,3597,393145664,77127586,600,299862837480,150000000000,1350,(-14270650),214293703,147096450,9979200,3572700]⟩,⟨[Bfr168,Bfr1,Bfr108,Bfr4,Bfr25,Bfr5,Bfr169,Bfr170,Bfr6,Bfr7,Bfr9,Bfr11,Bfr12,Bfr13,Bfr30],[1,1256697,1138466,37498824,1056307,20,6233022,3171308,9974091377,4987533956,7139263,953351,791655,69814,19341856]⟩,⟨[Bfr168,Bfr1,Bfr2,Bfr4,Bfr5,Bfr32,Bfr171,Bfr10,Bfr12,Bfr13,Bfr41,Bfr172,Bfr43,Bfr44,Bfr173,Bfr36],[1,1256697,22835590,38555131,20,4987533956,6233022,5713127,791655,69814,26419356,6233022,976535,10310571,24868432,11425853]⟩]
private theorem Bfrk11:FQ.allOk 15 Bfrc11=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc12:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr14,Bfr2,Bfr4,Bfr25,Bfr5,Bfr32,Bfr7,Bfr33,Bfr17,Bfr27,Bfr28,Bfr29,Bfr30,Bfr34,Bfr35],[20,42873480,6652800,251807896,282659188,30856312,400,99954279160,45720840,61700624,485175,7137975,2381800,245699240,367973252,61700624,61700624]⟩,⟨[Bfr52,Bfr1,Bfr14,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr53,Bfr54,Bfr17,Bfr55,Bfr56,Bfr57,Bfr58,Bfr59],[1,2143674,332640,10935338,11961486,3714289,20,10007883978,5000000000,2167895,3429389,2691763,4810753,4115485,119090,1427595,3429389]⟩,⟨[Bfr52,Bfr1,Bfr14,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr53,Bfr54,Bfr17,Bfr55,Bfr56,Bfr27,Bfr57,Bfr59],[4,8574696,1330560,47167580,46703868,15999232,80,40033820064,20000000000,677048,17143784,7626343,14674708,16461940,1427595,476360,17143784]⟩,⟨[Bfr60,Bfr1,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr53,Bfr17,Bfr61,Bfr56,Bfr68,Bfr12,Bfr72,Bfr70,Bfr73],[3,6431022,22517847,39313847,7713478,60,30016793156,15000000000,30509408,13862250,28149815,12346455,(-1427065),997920,10714865,357270,10714865]⟩,⟨[Bfr60,Bfr1,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr53,Bfr17,Bfr61,Bfr56,Bfr68,Bfr77,Bfr75,Bfr76,Bfr73],[3,6431022,22517847,39313847,7713478,60,30016793156,15000000000,30509408,8001385,28149815,12346455,(-1427065),10714865,997920,357270,10714865]⟩,⟨[Bfr60,Bfr1,Bfr24,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr17,Bfr61,Bfr56,Bfr68,Bfr81,Bfr82,Bfr80,Bfr73,Bfr83],[6,12862044,167073326,78627694,15426956,120,59972567496,30000000000,53316615,268408650,85711726,(-2854130),1995840,72461145,714540,74456985,106054510]⟩,⟨[Bfr60,Bfr1,Bfr24,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr61,Bfr56,Bfr68,Bfr81,Bfr82,Bfr80,Bfr73,Bfr87,Bfr88],[6,12862044,167073326,78627694,15426956,120,59972567496,30000000000,268408650,85711726,(-2854130),1995840,72461145,714540,74456985,53316615,106054510]⟩,⟨[Bfr60,Bfr1,Bfr24,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr61,Bfr56,Bfr68,Bfr81,Bfr82,Bfr80,Bfr73,Bfr91,Bfr92],[6,12862044,167073326,78627694,15426956,120,59972567496,30000000000,268408650,85711726,(-2854130),1995840,72461145,714540,74456985,53316615,106054510]⟩,⟨[Bfr60,Bfr1,Bfr24,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr61,Bfr56,Bfr68,Bfr81,Bfr82,Bfr80,Bfr73,Bfr95,Bfr96],[6,12862044,167073326,78627694,15426956,120,59972567496,30000000000,268408650,85711726,(-2854130),1995840,72461145,714540,74456985,53316615,106054510]⟩,⟨[Bfr60,Bfr1,Bfr24,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr61,Bfr56,Bfr68,Bfr81,Bfr82,Bfr80,Bfr73,Bfr99,Bfr100],[6,12862044,167073326,78627694,15426956,120,59972567496,30000000000,268408650,85711726,(-2854130),1995840,72461145,714540,74456985,53316615,106054510]⟩,⟨[Bfr60,Bfr1,Bfr24,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr61,Bfr56,Bfr68,Bfr81,Bfr82,Bfr80,Bfr73,Bfr103,Bfr104],[6,12862044,167073326,78627694,15426956,120,59972567496,30000000000,268408650,85711726,(-2854130),1995840,72461145,714540,74456985,53316615,106054510]⟩,⟨[Bfr60,Bfr1,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr53,Bfr61,Bfr56,Bfr68,Bfr81,Bfr82,Bfr80,Bfr73,Bfr107],[3,6431022,22517847,39313847,7713478,60,30016793156,15000000000,30509408,28149815,12346455,(-1427065),997920,9716945,357270,10714865,144680]⟩,⟨[Bfr60,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr53,Bfr63,Bfr17,Bfr56,Bfr68,Bfr81,Bfr117,Bfr118,Bfr73,Bfr119],[3,22517847,39313847,7713478,60,30016793156,15000000000,30509408,6431022,4074947,12346455,(-1427065),997920,2858457,357270,10714865,7930595]⟩,⟨[Bfr60,Bfr15,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr17,Bfr56,Bfr68,Bfr109,Bfr117,Bfr118,Bfr73,Bfr123,Bfr124],[3,5204652,35170225,39313847,7713478,60,29986283748,15000000000,3573294,7141803,(-1427065),17857030,2858457,357270,1786350,997920,(-6431022)]⟩,⟨[Bfr60,Bfr15,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr63,Bfr17,Bfr56,Bfr68,Bfr109,Bfr118,Bfr73,Bfr123,Bfr125],[3,5204652,35170225,39313847,7713478,60,29986283748,15000000000,6431022,729,7141803,(-1427065),17857030,357270,1786350,997920,(-2858457)]⟩,⟨[Bfr60,Bfr15,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr63,Bfr17,Bfr56,Bfr68,Bfr109,Bfr118,Bfr73,Bfr123,Bfr126],[3,5204652,35170225,39313847,7713478,60,29986283748,15000000000,3572565,5717643,7141803,(-1427065),17857030,357270,1786350,997920,2858457]⟩,⟨[Bfr52,Bfr1,Bfr3,Bfr25,Bfr5,Bfr6,Bfr7,Bfr54,Bfr17,Bfr55,Bfr56,Bfr135,Bfr136,Bfr137,Bfr138,Bfr12,Bfr139],[12,25724088,420390372,95628988,240,120101515752,60000000000,52126920,29734470,137895572,95625976,46240156,234678620,(-98367076),54080551,3991680,1429080]⟩,⟨[Bfr52,Bfr1,Bfr14,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr53,Bfr54,Bfr17,Bfr55,Bfr56,Bfr137,Bfr140,Bfr141],[4,8574696,1330560,47167580,46703868,15999232,80,40033820064,20000000000,677048,17143784,6641,14674708,16461940,(-17143784),2381609,476360]⟩,⟨[Bfr52,Bfr1,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr53,Bfr54,Bfr17,Bfr55,Bfr56,Bfr137,Bfr142,Bfr12,Bfr76],[4,8574696,47167580,46703868,15999232,80,40033820064,20000000000,677048,17143784,4195552,14674708,16461940,(-17143784),2381609,1330560,476360]⟩,⟨[Bfr52,Bfr1,Bfr14,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr53,Bfr54,Bfr17,Bfr55,Bfr56,Bfr137,Bfr143,Bfr144],[4,8574696,1330560,47167580,46703868,15999232,80,40033820064,20000000000,677048,17143784,7023,14674708,16461940,(-17143784),2381609,476360]⟩,⟨[Bfr52,Bfr1,Bfr2,Bfr4,Bfr5,Bfr53,Bfr54,Bfr17,Bfr56,Bfr145,Bfr137,Bfr146,Bfr147,Bfr148,Bfr12,Bfr149,Bfr31],[108,231516792,1417517748,1692983700,2160,369473064,41437336,48906,598999900,154527520,422145224,410910400,755727588,(-151686189),35925120,12861720,540000000000]⟩,⟨[Bfr52,Bfr1,Bfr15,Bfr2,Bfr4,Bfr5,Bfr32,Bfr7,Bfr17,Bfr56,Bfr137,Bfr146,Bfr147,Bfr148,Bfr12,Bfr149,Bfr150],[12,25724088,11703480,145798492,188109300,240,59972567496,27432504,5434,25116764,12565576,67430584,83969732,(-16854021),3991680,1429080,12565576]⟩,⟨[Bfr52,Bfr1,Bfr2,Bfr112,Bfr4,Bfr5,Bfr32,Bfr7,Bfr17,Bfr145,Bfr137,Bfr147,Bfr148,Bfr12,Bfr149,Bfr151,Bfr30],[36,77172264,383122016,82297512,564327900,720,179917702488,82297512,16302,119994240,277685208,251909196,(-50562063),11975040,4287240,89383900,973901200]⟩,⟨[Bfr52,Bfr1,Bfr2,Bfr4,Bfr5,Bfr32,Bfr7,Bfr17,Bfr56,Bfr145,Bfr137,Bfr147,Bfr148,Bfr12,Bfr149,Bfr157,Bfr158],[12,25724088,188291394,188109300,240,59972567496,27432504,5434,264049678,67430584,147426744,83969732,(-16854021),3991680,1429080,54865008,30789422]⟩,⟨[Bfr52,Bfr1,Bfr14,Bfr2,Bfr4,Bfr5,Bfr6,Bfr7,Bfr17,Bfr56,Bfr145,Bfr137,Bfr146,Bfr159,Bfr147,Bfr160,Bfr161],[12,25724088,3991680,157501972,188109300,240,119945134992,60000000000,17155015,61951396,5851740,17555220,58221926,3356918,83969732,16854021,1429080]⟩,⟨[Bfr52,Bfr1,Bfr14,Bfr2,Bfr4,Bfr5,Bfr6,Bfr7,Bfr17,Bfr56,Bfr145,Bfr137,Bfr146,Bfr159,Bfr147,Bfr67,Bfr162],[12,25724088,3991680,157501972,188109300,240,119945134992,60000000000,25434556,61951396,5851740,17555220,58221926,3356918,83969732,1429080,16854021]⟩,⟨[Bfr52,Bfr14,Bfr15,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr54,Bfr17,Bfr56,Bfr137,Bfr146,Bfr163,Bfr164,Bfr165],[6,1995840,8510864,64622115,77200629,16854021,120,60021135216,30000000000,16189240,25359388,16182046,(-16189240),11908045,(-15821234),(-12862044),714540]⟩,⟨[Bfr52,Bfr14,Bfr15,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr54,Bfr113,Bfr17,Bfr56,Bfr137,Bfr146,Bfr166,Bfr165],[6,1995840,8510864,64622115,77200629,16854021,120,60021135216,30000000000,16189240,12862044,28318578,16182046,(-16189240),11908045,(-15821234),714540]⟩,⟨[Bfr52,Bfr14,Bfr15,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr54,Bfr17,Bfr56,Bfr137,Bfr146,Bfr167,Bfr126,Bfr165],[6,1995840,8510864,64622115,77200629,16854021,120,60021135216,30000000000,16189240,57001856,16182046,(-16189240),11908045,2959190,12862044,714540]⟩,⟨[Bfr174,Bfr1,Bfr14,Bfr15,Bfr16,Bfr4,Bfr5,Bfr175,Bfr6,Bfr7,Bfr17,Bfr176,Bfr9,Bfr18,Bfr19,Bfr30],[4,5026788,3166620,31538864,3906140,154220524,80,24932088,39896365508,19950135824,33203,4225228,68555920,3199823,279256,10045372]⟩,⟨[Bfr174,Bfr1,Bfr14,Bfr2,Bfr4,Bfr5,Bfr32,Bfr177,Bfr17,Bfr18,Bfr19,Bfr41,Bfr178,Bfr43,Bfr44,Bfr173,Bfr36],[4,5026788,3166620,114194868,154220524,80,19950135824,24932088,33203,3199823,279256,151382440,24932088,3906140,41242284,122326236,68555920]⟩,⟨[Bfr174,Bfr1,Bfr14,Bfr2,Bfr4,Bfr25,Bfr5,Bfr175,Bfr6,Bfr7,Bfr17,Bfr176,Bfr10,Bfr45,Bfr27,Bfr28],[2,2513394,1583310,16555458,70367341,6742921,40,12466044,19948182754,9975067912,3081976,20621142,14049197,8695991,4665286,139628]⟩]
private theorem Bfrk12:FQ.allOk 16 Bfrc12=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc13:List FQ.C:=[⟨[Bfr52,Bfr1,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr53,Bfr54,Bfr17,Bfr55,Bfr56,Bfr68,Bfr12,Bfr69,Bfr70,Bfr71],[2,4287348,23583790,23351934,7999616,40,20016910032,10000000000,338524,8571892,2812581,7337354,8230970,4763218,665280,2142973,238180,2142973]⟩,⟨[Bfr52,Bfr1,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr53,Bfr54,Bfr17,Bfr55,Bfr56,Bfr68,Bfr74,Bfr75,Bfr76,Bfr71],[2,4287348,23583790,23351934,7999616,40,20016910032,10000000000,338524,8571892,3905608,7337354,8230970,4763218,2142973,665280,238180,2142973]⟩,⟨[Bfr52,Bfr1,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr53,Bfr54,Bfr17,Bfr55,Bfr56,Bfr68,Bfr78,Bfr79,Bfr80,Bfr71],[2,4287348,23583790,23351934,7999616,40,20016910032,10000000000,338524,8571892,3668075,7337354,8230970,4763218,665280,1477693,238180,2142973]⟩,⟨[Bfr52,Bfr2,Bfr112,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr54,Bfr113,Bfr17,Bfr56,Bfr114,Bfr109,Bfr78,Bfr115,Bfr116,Bfr71],[6,67048059,2425944,77200629,16854021,120,60032112144,30000000000,19848216,12862044,36837024,24692910,5997655,5735860,1995840,27991074,714540,5568540]⟩,⟨[Bfr179,Bfr14,Bfr24,Bfr2,Bfr4,Bfr25,Bfr5,Bfr175,Bfr6,Bfr7,Bfr53,Bfr180,Bfr17,Bfr181,Bfr65,Bfr27,Bfr57],[12,9499860,91503308,55880236,394105652,68555920,240,74796264,119869020164,59850407472,179923640,15080364,2999331,48051396,32222944,7923131,837768]⟩,⟨[Bfr179,Bfr1,Bfr14,Bfr24,Bfr2,Bfr4,Bfr5,Bfr175,Bfr6,Bfr7,Bfr53,Bfr17,Bfr182,Bfr183,Bfr184,Bfr67,Bfr185],[2,2513394,1583310,14907915,7359768,71397135,40,12466044,20001021466,9975067912,52838712,1132704,4810434,5713127,11425452,139628,7666197]⟩,⟨[Bfr179,Bfr1,Bfr14,Bfr24,Bfr2,Bfr4,Bfr5,Bfr6,Bfr7,Bfr53,Bfr177,Bfr17,Bfr182,Bfr183,Bfr65,Bfr184,Bfr67,Bfr186],[2,2513394,1583310,7241718,39958053,71397135,40,20001021466,9975067912,52838712,12466044,18398595,14410128,5713127,7666197,23891496,139628,12466044]⟩,⟨[Bfr179,Bfr1,Bfr24,Bfr4,Bfr25,Bfr5,Bfr193,Bfr175,Bfr6,Bfr7,Bfr177,Bfr68,Bfr195,Bfr75,Bfr80,Bfr30,Bfr196,Bfr86],[2,2513394,20621042,58994747,18115515,40,4065684,8400360,19948182754,9975067912,4065684,24804776,10521960,1583310,139628,3229160,20068585,6517572]⟩,⟨[Bfr179,Bfr1,Bfr2,Bfr16,Bfr4,Bfr5,Bfr175,Bfr170,Bfr6,Bfr7,Bfr17,Bfr68,Bfr195,Bfr110,Bfr111,Bfr30,Bfr36],[1,1256697,16082673,7804994,38555131,20,6233022,10310521,9974091377,4987533956,60,(-5713127),5260980,791655,69814,37845610,17138980]⟩,⟨[Bfr179,Bfr1,Bfr24,Bfr2,Bfr3,Bfr25,Bfr5,Bfr6,Bfr7,Bfr17,Bfr68,Bfr195,Bfr110,Bfr111,Bfr37,Bfr197,Bfr198],[2,2513394,20621042,42463019,46635016,30581559,40,19948182754,9975067912,120,49736864,10521960,1583310,139628,57466717,46528703,12466044]⟩,⟨[Bfr179,Bfr1,Bfr24,Bfr2,Bfr25,Bfr5,Bfr175,Bfr6,Bfr7,Bfr17,Bfr114,Bfr195,Bfr110,Bfr111,Bfr30,Bfr197,Bfr199],[6,7540182,61863126,184855774,17139381,120,57466717,59844548262,29925203736,360,17138579,31565880,4749930,418884,89961820,214191405,20068585]⟩,⟨[Bfr179,Bfr1,Bfr24,Bfr4,Bfr25,Bfr5,Bfr175,Bfr170,Bfr6,Bfr7,Bfr17,Bfr68,Bfr195,Bfr110,Bfr111,Bfr30,Bfr200],[3,3770091,10862978,112496472,17138980,60,18699066,20068585,29922274131,14962601868,180,17138579,15782940,2374965,209442,44980910,13970059]⟩,⟨[Bfr179,Bfr1,Bfr24,Bfr2,Bfr4,Bfr25,Bfr5,Bfr32,Bfr177,Bfr17,Bfr68,Bfr195,Bfr110,Bfr111,Bfr41,Bfr178,Bfr43,Bfr173],[3,3770091,30931563,51368191,98526413,17138980,60,14962601868,18699066,180,17138579,15782940,2374965,209442,44980910,18699066,2929605,57466717]⟩,⟨[Bfr179,Bfr1,Bfr3,Bfr127,Bfr25,Bfr5,Bfr6,Bfr7,Bfr177,Bfr17,Bfr182,Bfr56,Bfr135,Bfr136,Bfr208,Bfr138,Bfr12,Bfr139],[4,5026788,343492508,77361600,48802748,80,39896365508,19950135824,24932088,44152650,134238032,11466804,52708888,158338012,(-77640976),45042691,3166620,279256]⟩,⟨[Bfr179,Bfr1,Bfr14,Bfr24,Bfr2,Bfr3,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr177,Bfr17,Bfr182,Bfr135,Bfr208,Bfr140,Bfr141],[20,25133940,15833100,101003992,189210028,6616424,475014036,85675728,400,199481827540,99750679120,124660440,119903067,354514136,105206428,(-229866868),66875443,1396280]⟩,⟨[Bfr179,Bfr1,Bfr24,Bfr2,Bfr3,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr177,Bfr17,Bfr182,Bfr135,Bfr208,Bfr142,Bfr12,Bfr76],[20,25133940,101003992,189210028,6616424,475014036,85675728,400,199481827540,99750679120,124660440,84219804,354514136,105206428,(-229866868),66875443,15833100,1396280]⟩,⟨[Bfr179,Bfr1,Bfr14,Bfr3,Bfr112,Bfr4,Bfr5,Bfr6,Bfr7,Bfr177,Bfr17,Bfr182,Bfr135,Bfr208,Bfr143,Bfr144,Bfr209,Bfr210],[32,40214304,25332960,616058368,165654880,320205248,640,319170924064,159601086592,199456704,52851369,939511368,456779472,(-774852092),170924979,2234048,47038964,220920728]⟩,⟨[Bfr179,Bfr1,Bfr14,Bfr15,Bfr20,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr177,Bfr17,Bfr182,Bfr56,Bfr143,Bfr144,Bfr209,Bfr211],[36,45241092,28499580,91811920,707411628,1814932320,280464024,720,359067289572,179551222416,224388792,120579785,320202632,240585864,32716671,2513304,224388792,254798956]⟩,⟨[Bfr179,Bfr1,Bfr14,Bfr24,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr53,Bfr208,Bfr195,Bfr143,Bfr144,Bfr212,Bfr86,Bfr35],[24,30160728,18999720,707186240,410945528,788211304,137111840,480,239738040328,119700814944,359847280,(-229866868),(-333470216),91743875,1675536,229866868,149275487,149592528]⟩,⟨[Bfr179,Bfr1,Bfr14,Bfr24,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr177,Bfr208,Bfr195,Bfr143,Bfr144,Bfr212,Bfr86,Bfr213],[16,20107152,12666480,171584760,154014592,465499656,151382440,320,159585462032,79800543296,179923640,(-183231852),(-282288024),53665765,1117024,3308212,2058353,80195288]⟩,⟨[Bfr179,Bfr1,Bfr14,Bfr24,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr177,Bfr182,Bfr135,Bfr208,Bfr143,Bfr144,Bfr87,Bfr214],[4,5026788,3166620,8777368,20706860,35593576,60732516,80,39896365508,19950135824,24932088,93749688,46744004,(-71676092),17658875,279256,1450925,14279288]⟩,⟨[Bfr179,Bfr1,Bfr14,Bfr24,Bfr2,Bfr4,Bfr25,Bfr5,Bfr54,Bfr177,Bfr182,Bfr208,Bfr143,Bfr144,Bfr215,Bfr216,Bfr30,Bfr31],[63,79171911,49874265,399543253,803273597,1931325466,497647787,1260,20507235,392680386,821044876,(-384199660),151595153,4398282,192043648,28987961,373175047,314214639228]⟩,⟨[Bfr179,Bfr1,Bfr14,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr177,Bfr182,Bfr208,Bfr143,Bfr144,Bfr215,Bfr30,Bfr217,Bfr218],[16,20107152,12666480,316520328,546752524,70129572,320,159585462032,79800543296,99728352,77078942,43328903,12212278,1117024,123956214,325011472,163563316,20506061]⟩,⟨[Bfr179,Bfr1,Bfr14,Bfr24,Bfr2,Bfr3,Bfr4,Bfr25,Bfr5,Bfr32,Bfr7,Bfr177,Bfr182,Bfr208,Bfr143,Bfr144,Bfr87,Bfr225],[20,25133940,15833100,206210420,189210028,6616424,580220464,190882156,400,99740913770,9765350,124660440,354514136,(-229866868),66875443,1396280,114981,105206428]⟩,⟨[Bfr179,Bfr1,Bfr14,Bfr2,Bfr4,Bfr5,Bfr32,Bfr177,Bfr182,Bfr56,Bfr208,Bfr143,Bfr144,Bfr87,Bfr41,Bfr178,Bfr43,Bfr234],[4,5026788,3166620,263834940,154220524,80,19950135824,24932088,32726396,149640072,(-26885158),(-5713127),279256,57287643,1742368,93488008,3906140,95441078]⟩,⟨[Bfr179,Bfr1,Bfr14,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr54,Bfr177,Bfr182,Bfr208,Bfr143,Bfr144,Bfr91,Bfr244,Bfr245],[28,35187516,22166340,309623180,834673220,244870448,560,279515144420,139650950768,80195288,174524616,562391088,(-443285132),82443335,1954792,122143697,88435868,188565228]⟩,⟨[Bfr179,Bfr1,Bfr14,Bfr24,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr177,Bfr182,Bfr135,Bfr208,Bfr143,Bfr144,Bfr244,Bfr246],[8,10053576,6333240,23358436,41413720,71187152,121465032,160,79792731016,39900271648,49864176,184597526,93488008,(-138999409),35317750,558512,25656726,4352775]⟩,⟨[Bfr179,Bfr1,Bfr14,Bfr24,Bfr2,Bfr4,Bfr25,Bfr5,Bfr54,Bfr177,Bfr208,Bfr195,Bfr143,Bfr144,Bfr247,Bfr94,Bfr30,Bfr31],[108,135723276,85498740,817447684,1377040452,3310843656,853110492,2160,35155260,673166376,(-708321636),(-1440634600),272300817,7539912,296088584,28987961,639728652,538653667248]⟩,⟨[Bfr179,Bfr1,Bfr14,Bfr2,Bfr4,Bfr5,Bfr6,Bfr7,Bfr177,Bfr208,Bfr195,Bfr143,Bfr144,Bfr248,Bfr247,Bfr94,Bfr30,Bfr217],[4,5026788,3166620,114194868,154220524,80,39896365508,19950135824,24932088,68555920,42093640,(-5713127),279256,33577952,74820036,17532393,151382440,93488008]⟩,⟨[Bfr179,Bfr1,Bfr14,Bfr24,Bfr3,Bfr4,Bfr25,Bfr5,Bfr32,Bfr7,Bfr177,Bfr208,Bfr195,Bfr143,Bfr144,Bfr248,Bfr94,Bfr225],[2,2513394,1583310,67923549,38503648,48561545,28548717,40,9974091377,976535,12466044,(-51368191),(-44911915),11417795,139628,47302507,14179254,38902147]⟩,⟨[Bfr179,Bfr1,Bfr14,Bfr24,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr177,Bfr182,Bfr208,Bfr143,Bfr144,Bfr95,Bfr252,Bfr30],[12,15080364,9499860,18519824,155608588,369173564,93488008,240,119689096524,59850407472,74796264,191667196,(-127399478),29604623,837768,31630917,52603214,80195288]⟩,⟨[Bfr179,Bfr1,Bfr14,Bfr2,Bfr4,Bfr5,Bfr32,Bfr177,Bfr182,Bfr56,Bfr208,Bfr143,Bfr144,Bfr95,Bfr252,Bfr41,Bfr178,Bfr43],[4,5026788,3166620,263834940,154220524,80,19950135824,24932088,32726396,149640072,(-26885158),(-5713127),279256,57287643,95441078,1742368,93488008,3906140]⟩]
private theorem Bfrk13:FQ.allOk 17 Bfrc13=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc14:List FQ.C:=[⟨[Bfr179,Bfr1,Bfr14,Bfr24,Bfr2,Bfr3,Bfr112,Bfr4,Bfr5,Bfr6,Bfr7,Bfr182,Bfr135,Bfr208,Bfr143,Bfr144,Bfr99,Bfr35],[20,25133940,15833100,15328264,189210028,6616424,38984712,389338308,400,199481827540,99750679120,354514136,190882156,(-229866868),66875443,1396280,114981,124660440]⟩,⟨[Bfr179,Bfr1,Bfr14,Bfr24,Bfr2,Bfr3,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr177,Bfr182,Bfr208,Bfr143,Bfr144,Bfr99,Bfr213],[20,25133940,15833100,206210420,189210028,6616424,580220464,190882156,400,199481827540,99750679120,229866868,354514136,(-229866868),66875443,1396280,114981,105206428]⟩,⟨[Bfr179,Bfr1,Bfr14,Bfr24,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr177,Bfr182,Bfr208,Bfr143,Bfr144,Bfr258,Bfr259,Bfr30],[15,18850455,11874825,149673448,194510735,461466955,116860010,300,149611370655,74813009340,93495330,239583995,(-125126247),44913508,1047210,31630917,68246201,100244110]⟩,⟨[Bfr179,Bfr1,Bfr14,Bfr24,Bfr2,Bfr4,Bfr5,Bfr32,Bfr177,Bfr208,Bfr195,Bfr143,Bfr144,Bfr258,Bfr41,Bfr178,Bfr43,Bfr90],[8,10053576,6333240,464248480,228389736,308441048,160,39900271648,49864176,(-53770316),(-65452792),36294285,558512,190882156,302764880,186976016,7812280,124027409]⟩,⟨[Bfr179,Bfr1,Bfr14,Bfr2,Bfr4,Bfr5,Bfr32,Bfr177,Bfr182,Bfr56,Bfr208,Bfr143,Bfr144,Bfr259,Bfr41,Bfr178,Bfr43,Bfr91],[4,5026788,3166620,263834940,154220524,80,19950135824,24932088,32726396,149640072,68555920,(-5713127),279256,190882156,1742368,93488008,3906140,57287643]⟩,⟨[Bfr179,Bfr1,Bfr24,Bfr2,Bfr127,Bfr4,Bfr5,Bfr53,Bfr177,Bfr17,Bfr208,Bfr146,Bfr260,Bfr195,Bfr148,Bfr12,Bfr149,Bfr31],[12,15080364,34144384,278512064,216391484,462661572,240,11718420,74796264,80102,(-74796264),56509354,44790934,92702968,(-17139381),9499860,837768,59850407472]⟩,⟨[Bfr179,Bfr1,Bfr2,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr17,Bfr208,Bfr195,Bfr148,Bfr12,Bfr149,Bfr150,Bfr261,Bfr30,Bfr234],[12,15080364,267912716,462661572,240,59844548262,5859210,74796264,50730246,(-10539468),42052824,(-17139381),9499860,837768,102896068,37335944,416811376,75975216]⟩,⟨[Bfr179,Bfr1,Bfr3,Bfr112,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr208,Bfr146,Bfr195,Bfr148,Bfr12,Bfr149,Bfr261,Bfr262,Bfr263],[2,2513394,65444846,10353430,77110262,40,9974091377,976535,12466044,8873733,32167814,28269426,(-4990827),1583310,139628,12464810,10691343,8537054]⟩,⟨[Bfr179,Bfr1,Bfr15,Bfr2,Bfr3,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr208,Bfr146,Bfr195,Bfr148,Bfr12,Bfr149,Bfr87,Bfr267],[8,10053576,96679568,41413720,445139184,308441048,160,39896365508,3906140,49864176,39717692,186976016,121523224,(-33821721),6333240,558512,74704958,89581868]⟩,⟨[Bfr179,Bfr1,Bfr2,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr208,Bfr195,Bfr148,Bfr12,Bfr149,Bfr150,Bfr261,Bfr30,Bfr268,Bfr90],[12,15080364,65312140,462661572,240,59844548262,5859210,74796264,(-10539468),42052824,1854423,9499860,837768,1595780,138636232,315511088,75975216,63232578]⟩,⟨[Bfr179,Bfr1,Bfr2,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr208,Bfr146,Bfr195,Bfr148,Bfr12,Bfr149,Bfr150,Bfr30,Bfr91,Bfr269],[12,15080364,241284316,462661572,240,59844548262,5859210,74796264,14785604,101300288,92702968,(-17139381),9499860,837768,89581868,48946168,80102,213308120]⟩,⟨[Bfr179,Bfr1,Bfr112,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr208,Bfr146,Bfr195,Bfr148,Bfr12,Bfr149,Bfr261,Bfr30,Bfr91,Bfr270],[12,15080364,62120580,462661572,240,59844548262,5859210,74796264,14785604,39179708,92702968,(-17139381),9499860,837768,151702448,145726040,80102,179678644]⟩,⟨[Bfr179,Bfr1,Bfr24,Bfr2,Bfr4,Bfr5,Bfr32,Bfr177,Bfr17,Bfr208,Bfr146,Bfr195,Bfr148,Bfr12,Bfr149,Bfr41,Bfr178,Bfr43],[12,15080364,123726252,151702448,462661572,240,59850407472,74796264,80102,14785604,190882156,92702968,(-17139381),9499860,837768,(-309381304),89581868,11718420]⟩,⟨[Bfr179,Bfr1,Bfr2,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr17,Bfr208,Bfr195,Bfr148,Bfr12,Bfr149,Bfr151,Bfr30,Bfr225,Bfr261],[36,45241092,398536996,1387984716,720,179533644786,17577630,224388792,240306,44356812,278108904,(-51418143),28499580,2513304,258038060,1047833552,303900864,572646468]⟩,⟨[Bfr179,Bfr1,Bfr2,Bfr4,Bfr5,Bfr32,Bfr7,Bfr17,Bfr282,Bfr208,Bfr195,Bfr148,Bfr12,Bfr149,Bfr151,Bfr30,Bfr234,Bfr198],[36,45241092,623031764,1387984716,720,179533644786,17577630,161551254,205667760,375036858,116797956,(-51418143),28499580,2513304,106140616,1468582576,241966422,224388792]⟩,⟨[Bfr179,Bfr1,Bfr2,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr17,Bfr208,Bfr260,Bfr195,Bfr148,Bfr12,Bfr149,Bfr151,Bfr30,Bfr199],[108,135723276,241200208,4163954148,2160,538600934358,52732890,1012222500,720918,(-1012222500),572646468,834326712,(-154254429),85498740,7539912,10585556,4097911436,339056124]⟩,⟨[Bfr179,Bfr1,Bfr24,Bfr2,Bfr112,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr208,Bfr195,Bfr148,Bfr12,Bfr149,Bfr30,Bfr298,Bfr94],[8,10053576,82484168,228389736,3906140,308441048,160,39896365508,3906140,49864176,(-53770316),(-65452792),36294285,6333240,558512,302764880,190882156,159015062]⟩,⟨[Bfr179,Bfr1,Bfr2,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr282,Bfr208,Bfr260,Bfr195,Bfr148,Bfr12,Bfr149,Bfr30,Bfr95,Bfr299],[4,5026788,20706860,154220524,80,19948182754,1953070,24932088,23446076,41138092,4629956,28055624,(-5713127),3166620,279256,151382440,2872066,4268048]⟩,⟨[Bfr179,Bfr1,Bfr24,Bfr2,Bfr112,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr208,Bfr195,Bfr148,Bfr12,Bfr149,Bfr30,Bfr311,Bfr106],[8,10053576,82484168,228389736,3906140,308441048,160,39896365508,3906140,49864176,(-53770316),(-65452792),36294285,6333240,558512,302764880,190882156,159015062]⟩,⟨[Bfr179,Bfr1,Bfr24,Bfr2,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr282,Bfr260,Bfr195,Bfr148,Bfr12,Bfr149,Bfr30,Bfr314,Bfr315],[66,82942002,363967352,341663190,2544638646,1320,329145015441,32225655,411379452,181169794,199808550,421779704,(-61234113),52249230,4607724,2497810260,132129930,109667714]⟩,⟨[Bfr179,Bfr1,Bfr24,Bfr2,Bfr112,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr182,Bfr208,Bfr148,Bfr12,Bfr149,Bfr30,Bfr321,Bfr322],[4,5026788,41242084,114194868,97394148,154220524,80,19948182754,1953070,24932088,223608552,(-122326236),(-5713127),3166620,279256,151382440,254536242,190882156]⟩,⟨[Bfr179,Bfr1,Bfr24,Bfr2,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr282,Bfr208,Bfr195,Bfr148,Bfr12,Bfr149,Bfr30,Bfr323,Bfr324],[4,5026788,8777368,16800720,154220524,80,19948182754,1953070,24932088,32464716,72462060,36109176,(-5713127),3166620,279256,151382440,3906140,5181486]⟩,⟨[Bfr179,Bfr1,Bfr24,Bfr2,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr208,Bfr195,Bfr148,Bfr12,Bfr149,Bfr30,Bfr334,Bfr335,Bfr336],[12,15080364,112007832,342584604,462661572,240,59844548262,5859210,74796264,(-78702404),(-94273048),52976625,9499860,837768,454147320,3906140,280464024,233639918]⟩,⟨[Bfr179,Bfr1,Bfr24,Bfr2,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr282,Bfr260,Bfr195,Bfr148,Bfr12,Bfr149,Bfr30,Bfr339,Bfr340],[66,82942002,363967352,341663190,2544638646,1320,329145015441,32225655,411379452,181169794,199808550,421779704,(-61234113),52249230,4607724,2497810260,132129930,109667714]⟩,⟨[Bfr179,Bfr1,Bfr24,Bfr2,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr282,Bfr208,Bfr195,Bfr148,Bfr12,Bfr149,Bfr30,Bfr334,Bfr341],[12,15080364,18519824,62120580,462661572,240,59844548262,5859210,74796264,93488008,201761620,92702968,(-17139381),9499860,837768,454147320,3906140,80102]⟩,⟨[Bfr179,Bfr1,Bfr24,Bfr2,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr282,Bfr208,Bfr195,Bfr148,Bfr12,Bfr149,Bfr30,Bfr342,Bfr343],[12,15080364,18519824,62120580,462661572,240,59844548262,5859210,74796264,93488008,205667760,88796828,(-17139381),9499860,837768,454147320,3986242,11718420]⟩,⟨[Bfr179,Bfr1,Bfr2,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr282,Bfr208,Bfr260,Bfr195,Bfr148,Bfr12,Bfr149,Bfr30,Bfr344,Bfr345],[4,5026788,20706860,154220524,80,19948182754,1953070,24932088,23446076,45406140,4629956,28055624,(-5713127),3166620,279256,151382440,2872066,8536096]⟩,⟨[Bfr179,Bfr1,Bfr24,Bfr2,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr282,Bfr208,Bfr195,Bfr148,Bfr12,Bfr149,Bfr30,Bfr346,Bfr347],[12,15080364,18519824,62120580,462661572,240,59844548262,5859210,74796264,93488008,205667760,88796828,(-17139381),9499860,837768,454147320,3986242,11718420]⟩,⟨[Bfr179,Bfr1,Bfr2,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr182,Bfr208,Bfr148,Bfr12,Bfr149,Bfr151,Bfr30,Bfr99,Bfr348,Bfr217],[4,5026788,213954916,154220524,80,19948182754,1953070,24932088,32726396,68555920,(-5713127),3166620,279256,49880024,201262464,63654086,190882156,93488008]⟩,⟨[Bfr179,Bfr1,Bfr2,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr208,Bfr195,Bfr148,Bfr12,Bfr149,Bfr151,Bfr30,Bfr99,Bfr225,Bfr261],[36,45241092,398536996,1387984716,720,179533644786,17577630,224388792,44356812,278108904,(-51418143),28499580,2513304,258038060,1047833552,240306,303900864,572646468]⟩,⟨[Bfr179,Bfr1,Bfr24,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr282,Bfr208,Bfr195,Bfr148,Bfr12,Bfr149,Bfr30,Bfr99,Bfr225,Bfr349],[12,15080364,47038964,462661572,240,59844548262,5859210,74796264,114194868,205667760,92702968,(-17139381),9499860,837768,454147320,80102,62120580,37507580]⟩,⟨[Bfr179,Bfr1,Bfr2,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr282,Bfr208,Bfr260,Bfr195,Bfr148,Bfr12,Bfr149,Bfr30,Bfr99,Bfr350],[12,15080364,62120580,462661572,240,59844548262,5859210,74796264,27657748,8176980,39498156,92702968,(-17139381),9499860,837768,454147320,80102,17072192]⟩]
private theorem Bfrk14:FQ.allOk 17 Bfrc14=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc15:List FQ.C:=[⟨[Bfr179,Bfr1,Bfr2,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr182,Bfr208,Bfr148,Bfr12,Bfr149,Bfr151,Bfr30,Bfr87,Bfr353,Bfr217],[4,5026788,213954916,154220524,80,19948182754,1953070,24932088,32726396,68555920,(-5713127),3166620,279256,49880024,201262464,63654086,190882156,93488008]⟩,⟨[Bfr179,Bfr1,Bfr2,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr208,Bfr195,Bfr148,Bfr12,Bfr149,Bfr151,Bfr30,Bfr87,Bfr225,Bfr261],[36,45241092,398536996,1387984716,720,179533644786,17577630,224388792,44356812,278108904,(-51418143),28499580,2513304,258038060,1047833552,240306,303900864,572646468]⟩,⟨[Bfr179,Bfr1,Bfr2,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr282,Bfr208,Bfr260,Bfr195,Bfr148,Bfr12,Bfr149,Bfr30,Bfr87,Bfr354],[12,15080364,62120580,462661572,240,59844548262,5859210,74796264,70338228,127682324,13889868,92702968,(-17139381),9499860,837768,454147320,80102,8536096]⟩,⟨[Bfr179,Bfr1,Bfr24,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr282,Bfr208,Bfr195,Bfr148,Bfr12,Bfr149,Bfr30,Bfr87,Bfr225,Bfr355],[12,15080364,122054124,462661572,240,59844548262,5859210,74796264,114194868,243175340,92702968,(-17139381),9499860,837768,454147320,80102,62120580,37507580]⟩,⟨[Bfr179,Bfr1,Bfr2,Bfr4,Bfr5,Bfr32,Bfr7,Bfr177,Bfr17,Bfr282,Bfr208,Bfr195,Bfr148,Bfr12,Bfr149,Bfr157,Bfr158,Bfr30],[36,45241092,94636132,1387984716,720,179533644786,17577630,224388792,240306,303900864,652158540,278108904,(-51418143),28499580,2513304,35155260,10707544,1351734416]⟩,⟨[Bfr179,Bfr1,Bfr14,Bfr24,Bfr2,Bfr4,Bfr5,Bfr6,Bfr7,Bfr53,Bfr177,Bfr17,Bfr208,Bfr146,Bfr260,Bfr195,Bfr160,Bfr161],[12,15080364,9499860,34144384,62120580,462661572,240,119917206428,59850407472,228109904,74796264,10232927,(-74796264),56509354,44790934,92702968,17139381,837768]⟩,⟨[Bfr179,Bfr1,Bfr14,Bfr24,Bfr2,Bfr4,Bfr5,Bfr6,Bfr7,Bfr53,Bfr177,Bfr17,Bfr208,Bfr146,Bfr260,Bfr195,Bfr67,Bfr162],[12,15080364,9499860,34144384,62120580,462661572,240,119917206428,59850407472,228109904,74796264,22345700,(-74796264),56509354,44790934,92702968,837768,17139381]⟩,⟨[Bfr179,Bfr14,Bfr24,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr53,Bfr177,Bfr17,Bfr208,Bfr146,Bfr260,Bfr358,Bfr206,Bfr165],[6,4749930,39924700,48199671,214191405,17139381,120,59867193182,29925203736,22644920,37398132,6524194,(-37398132),33967804,10969213,(-6893714),(-7540182),418884]⟩,⟨[Bfr179,Bfr14,Bfr24,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr53,Bfr177,Bfr180,Bfr17,Bfr208,Bfr146,Bfr260,Bfr207,Bfr165],[6,4749930,39924700,48199671,214191405,17139381,120,59867193182,29925203736,22644920,37398132,7540182,5877726,(-37398132),33967804,10969213,(-6893714),418884]⟩,⟨[Bfr179,Bfr14,Bfr24,Bfr2,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr53,Bfr177,Bfr180,Bfr17,Bfr208,Bfr146,Bfr260,Bfr126,Bfr165],[6,4749930,39924700,48199671,214191405,17139381,120,59867193182,29925203736,22644920,37398132,646468,19665154,(-37398132),33967804,10969213,6893714,418884]⟩]
private theorem Bfrk15:FQ.allOk 17 Bfrc15=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc16:List FQ.C:=[⟨[Bfr179,Bfr1,Bfr24,Bfr2,Bfr3,Bfr112,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr177,Bfr17,Bfr182,Bfr114,Bfr12,Bfr187,Bfr70,Bfr188],[20,25133940,206210420,55459142,6616424,105206428,713971350,57131270,400,199481827540,99750679120,124660440,283084619,354514136,133750886,15833100,57466717,1396280,57466717]⟩,⟨[Bfr179,Bfr1,Bfr24,Bfr127,Bfr4,Bfr25,Bfr5,Bfr175,Bfr6,Bfr7,Bfr53,Bfr17,Bfr182,Bfr68,Bfr12,Bfr187,Bfr70,Bfr189],[6,7540182,61863126,12197052,197052826,34277960,120,37398132,59922313030,29925203736,77764768,24451035,48708460,34277158,4749930,20068585,418884,20068585]⟩,⟨[Bfr179,Bfr1,Bfr24,Bfr2,Bfr3,Bfr112,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr177,Bfr17,Bfr182,Bfr114,Bfr190,Bfr75,Bfr76,Bfr188],[20,25133940,206210420,55459142,6616424,105206428,713971350,57131270,400,199481827540,99750679120,124660440,268454342,354514136,133750886,57466717,15833100,1396280,57466717]⟩,⟨[Bfr179,Bfr1,Bfr24,Bfr127,Bfr4,Bfr25,Bfr5,Bfr175,Bfr6,Bfr7,Bfr53,Bfr17,Bfr182,Bfr68,Bfr190,Bfr75,Bfr76,Bfr189],[6,7540182,61863126,12197052,197052826,34277960,120,37398132,59922313030,29925203736,77764768,17233382,48708460,34277158,20068585,4749930,418884,20068585]⟩,⟨[Bfr179,Bfr1,Bfr24,Bfr2,Bfr3,Bfr112,Bfr4,Bfr25,Bfr5,Bfr6,Bfr7,Bfr177,Bfr17,Bfr182,Bfr114,Bfr191,Bfr192,Bfr80,Bfr188],[20,25133940,206210420,55459142,6616424,105206428,713971350,57131270,400,199481827540,99750679120,124660440,222157865,354514136,133750886,15833100,41633617,1396280,57466717]⟩,⟨[Bfr179,Bfr1,Bfr24,Bfr4,Bfr5,Bfr193,Bfr175,Bfr6,Bfr7,Bfr177,Bfr17,Bfr182,Bfr68,Bfr191,Bfr192,Bfr80,Bfr189,Bfr30,Bfr194],[2,2513394,20621042,77110262,40,4065684,8400360,19948182754,9975067912,4065684,11597943,61940100,(-11426254),1583310,16532205,139628,18115515,75691220,34277960]⟩,⟨[Bfr179,Bfr1,Bfr24,Bfr127,Bfr4,Bfr25,Bfr5,Bfr175,Bfr6,Bfr7,Bfr182,Bfr68,Bfr191,Bfr192,Bfr80,Bfr189,Bfr30,Bfr87],[6,7540182,61863126,12197052,197052826,34277960,120,37398132,59844548262,29925203736,48708460,34277158,4749930,15318655,418884,20068585,77764768,515869]⟩,⟨[Bfr179,Bfr1,Bfr24,Bfr127,Bfr4,Bfr25,Bfr5,Bfr32,Bfr177,Bfr17,Bfr182,Bfr68,Bfr192,Bfr75,Bfr80,Bfr189,Bfr41,Bfr178,Bfr43],[6,7540182,61863126,12197052,197052826,34277960,120,29925203736,37398132,37914001,198300988,34277158,57466717,4749930,418884,57466717,77764768,37398132,5859210]⟩,⟨[Bfr179,Bfr24,Bfr2,Bfr4,Bfr25,Bfr5,Bfr175,Bfr170,Bfr6,Bfr7,Bfr177,Bfr180,Bfr17,Bfr114,Bfr109,Bfr191,Bfr201,Bfr202,Bfr188],[2,13109822,12726313,71397135,5713127,40,3340244,7511220,19948182754,9975067912,9125800,2513394,15551596,8754793,8909770,1583310,10243034,139628,2281450]⟩,⟨[Bfr179,Bfr24,Bfr4,Bfr25,Bfr5,Bfr175,Bfr6,Bfr7,Bfr53,Bfr180,Bfr17,Bfr56,Bfr68,Bfr191,Bfr201,Bfr202,Bfr189,Bfr203],[6,74060178,197052826,34277960,120,37398132,59922313030,29925203736,77764768,7540182,5124223,12197052,34277158,4749930,3351702,418884,20068585,13224235]⟩,⟨[Bfr179,Bfr24,Bfr2,Bfr4,Bfr25,Bfr5,Bfr175,Bfr6,Bfr7,Bfr53,Bfr17,Bfr114,Bfr109,Bfr201,Bfr202,Bfr204,Bfr205,Bfr206],[6,61863126,10801539,214191405,17139381,120,37398132,59854235742,29925203736,9687480,4190100,17138579,40137170,3351702,418884,4749930,2094420,(-7540182)]⟩,⟨[Bfr179,Bfr2,Bfr16,Bfr4,Bfr5,Bfr175,Bfr170,Bfr6,Bfr7,Bfr180,Bfr17,Bfr68,Bfr202,Bfr189,Bfr204,Bfr207,Bfr30,Bfr36],[1,15384533,7106854,38555131,20,6233022,10310521,9974091377,4987533956,1256697,270,(-5713127),69814,349070,791655,(-558617),37845610,17138980]⟩,⟨[Bfr179,Bfr24,Bfr2,Bfr3,Bfr25,Bfr5,Bfr6,Bfr7,Bfr180,Bfr17,Bfr114,Bfr202,Bfr204,Bfr205,Bfr207,Bfr37,Bfr197,Bfr198],[2,20621042,42463019,46635016,5713127,40,19948182754,9975067912,2513394,540,24868432,139628,1583310,698140,(-1117234),57466717,71397135,12466044]⟩,⟨[Bfr179,Bfr24,Bfr2,Bfr25,Bfr5,Bfr175,Bfr6,Bfr7,Bfr180,Bfr17,Bfr114,Bfr202,Bfr204,Bfr205,Bfr207,Bfr30,Bfr197,Bfr199],[6,61863126,184855774,17139381,120,57466717,59844548262,29925203736,7540182,1620,17138579,418884,4749930,2094420,(-3351702),89961820,214191405,20068585]⟩,⟨[Bfr179,Bfr24,Bfr4,Bfr25,Bfr5,Bfr175,Bfr170,Bfr6,Bfr7,Bfr180,Bfr17,Bfr68,Bfr202,Bfr204,Bfr205,Bfr207,Bfr30,Bfr200],[3,10862978,112496472,17138980,60,18699066,20068585,29922274131,14962601868,3770091,810,17138579,209442,2374965,1047210,(-1675851),44980910,13970059]⟩,⟨[Bfr179,Bfr24,Bfr2,Bfr4,Bfr25,Bfr5,Bfr32,Bfr177,Bfr180,Bfr17,Bfr68,Bfr202,Bfr204,Bfr205,Bfr207,Bfr41,Bfr178,Bfr43,Bfr173],[3,30931563,51368191,98526413,17138980,60,14962601868,18699066,3770091,810,17138579,209442,2374965,1047210,(-1675851),44980910,18699066,2929605,57466717]⟩,⟨[Bfr179,Bfr24,Bfr2,Bfr4,Bfr25,Bfr5,Bfr175,Bfr6,Bfr7,Bfr53,Bfr180,Bfr17,Bfr114,Bfr109,Bfr202,Bfr204,Bfr205,Bfr126],[6,61863126,10801539,214191405,17139381,120,37398132,59854235742,29925203736,9687480,4188480,6705024,17138579,40137170,418884,4749930,2094420,3351702]⟩]
private theorem Bfrk16:FQ.allOk 18 Bfrc16=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem upperF1280x66 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨31351801,15676026,-24569925,5618007,6667555,-12284962,-2095471,0,2143674,16400447,0,5000000000,-4903215,20,332640,0,119090⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.cz un ut ezr erz kz t0 l0 y0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut hmin ezr erz t0 y0
  ·have tf:4*(k-r+w)≤ -H:=by omega
   rcases splitMultiple53 hwke (by decide) (-1) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk3 0 h.q.hv.1 ez kwz d0x0
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz uk hmin tf y0 d0x0 d2x0 d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 0 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ay hmin tf y0 d0x0 d2x0 d3x1 d4x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz h.pay.pole.1 ut hmin tf y0 d0x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut hmin tf y0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut hmin tf y0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut hmin tf y0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut hmin tf y0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut hmin tf y0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut hmin tf y0 d2x0 d3x1 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 hmin tf y0 d1x0 d2x0 d2x3 d2x5 ve
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 5 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz un ut hmin tf kwz y0 d0x0 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases splitMultiple53 hwke (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk2 0 d1x1 d2x0 ve d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 hmin tf y0 d1x0 d2x0 d2x5 d3x0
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 1 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut uv av hmin hg ie z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 1 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut uv hmin hg ie z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut uv av hmin hg ie z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 1 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut uv hmin hg ie z0x0 z0x1 d1x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 2 ζ h.q.hL h.q.hi h.bi h.so h.cz un ut uv cm hmin ie gr her z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 0 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv av hmin hg ie hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 3 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hmin hg ie hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 1 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv av hmin hg ie hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 4 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hmin hg ie hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 2 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv av hmin hg ie hk lmu wax0 wax3 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (31) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 5 ζ h.q.hc h.q.he.2 h.bi h.so h.cz un ut hmin hg ie hk lmu wax0 wax3 d0x0 d1x0
     ·rcases splitMultiple53 h.hd (by decide) (8) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 3 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv ie hk g0x0 wax1 wax3 d1x0 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (35) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 6 ζ h.q.hc h.q.he.2 h.bi h.so h.cz un ut hg ie hk lmu wax0 wax3 d0x0 d2x0 d3x0
       ·rcases splitMultiple53 h.hd (by decide) (9) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 4 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv ie hk g0x0 wax1 wax3 d3x0 d4x0
        ·rcases splitGap53 h.q.hp (by decide) (39) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 7 ζ h.q.hc h.q.he.2 h.bi h.so h.cz un ut hg ie hk lmu wax0 wax3 d0x0 d4x0 d5x0
         ·rcases splitMultiple53 h.hd (by decide) (10) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 5 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv ie hk g0x0 wax1 wax3 d5x0 d6x0
          ·rcases splitGap53 h.q.hp (by decide) (43) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 8 ζ h.q.hc h.q.he.2 h.bi h.so h.cz un ut hg ie hk lmu wax0 wax3 d0x0 d6x0 d7x0
           ·rcases splitMultiple53 h.hd (by decide) (11) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 6 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv ie hk g0x0 wax1 wax3 d7x0 d8x0
            ·rcases splitGap53 h.q.hp (by decide) (47) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 9 ζ h.q.hc h.q.he.2 h.bi h.so h.cz un ut hg ie hk lmu wax0 wax3 d0x0 d8x0 d9x0
             ·rcases splitMultiple53 h.hd (by decide) (12) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 7 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv ie hk g0x0 wax1 wax3 d9x0 d10x0
              ·rcases splitGap53 h.q.hp (by decide) (51) with d11x0|d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 10 ζ h.q.hc h.q.he.2 h.bi h.so h.cz un ut hg ie hk lmu wax0 wax3 d0x0 d10x0 d11x0
               ·rcases splitMultiple53 h.hd (by decide) (13) with d12x0|d12x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 8 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv ie hk g0x0 wax1 wax3 d11x0 d12x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 11 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hg ie hk lmu wax0 wax3 d0x0 d12x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 9 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.so h.cz un ut hmin hk rv g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 3 ζ h.q.hi h.q.ha h.bi h.so h.cz un ut av cm hmin ie hs rv lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 12 ζ h.q.hi h.bi h.so h.cz un ut uv cm hmin ie hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 hmin g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 13 ζ h.q.he.1 h.q.hi h.bi h.so h.cz un ut hmin ie hk rv g0x0 y d0x0 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 14 ζ h.q.he.1 h.q.hi h.bi h.so h.cz un ut cm hmin ie hk rv y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 15 ζ h.q.he.1 h.q.hi h.bi h.so h.cz un ut cm hmin ie hk rv y d0x0 d1x0 d2x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 16 ζ h.q.hc h.q.hv.1 h.so h.cz un ut av hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 17 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut uv av hmin hg ie high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 18 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv av hmin hg ie high.eq wax0 wax1 wax3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 19 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut uv av hmin hg ie high.eq wax0 wax2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 20 ζ h.q.hc h.q.hi h.bi h.cz uv av hmin ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 21 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin ie high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 22 ζ h.q.hc h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 0 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 23 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 23 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 24 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz un ut hmin ie lm high.eq high.w2 high.w5 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 25 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz un ut hmin ie lm high.eq high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 26 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin ie high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 27 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut av cm hmin ie high.eq high.w2 g0x0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 28 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin ie high.eq high.w2 g0x0 g0x1 y
theorem planF128gapx66 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨67103848,28548717,-37845610,5713127,24868432,-10310571,-11425853,-6233022,1256697,50,0,5000000000,-5260980,20,791655,0,69814⟩:=by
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
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 10 ζ h.q.hc h.q.hs h.bi h.so h.cz h.oddLimit re un ut erz t0 l0 y0 d0x0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 11 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ya kz l0 y0 d0x0 d0x1 d0x5 ve vr vw
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 29 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.oddLimit un ut hmin ez erz t0 y0 d0x0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 30 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ya hmin t0 y0 d0x0 d0x1 d0x5 ve vr vw
  ·have tf:4*(k-r+w)≤ -H:=by omega
   exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 31 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz h.oddLimit un ut hmin ez kz kwz tf y0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 4 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.oddLimit un ut uv cm hmin gr her z0x0 z0x1
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.oddLimit un ut uv hmin hg ef hw z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv ya hmin hg ef her hw z0x1 d0x0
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk16 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut ya hmin hg hs hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk16 1 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.oddLimit un ut uv hmin hg hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk16 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut ya hmin hg hs wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk16 3 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.oddLimit un ut uv hmin hg hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk16 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut ya hmin hg hs lmu wax0 wax3 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 w (42) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk16 5 ζ h.q.hc h.q.he.2 h.bi h.cz h.limit h.oddLimit un ut ya hmin hg hk lmu wax0 wax3 d0x0 d1x0 d2x0
      ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 7 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.limit h.oddLimit un ut ya hk g0x0 wax1 wax3 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk16 6 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.oddLimit un ut hg hk lmu wax0 wax3 d0x0 d1x0 d3x0
     ·have vr:=hv d1x0
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk16 7 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ya hmin hg hk wax0 wax1 wax3 d0x0 d1x0 d1x1 d1x5
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 8 ζ h.q.hc h.q.hi h.q.hr h.bi h.cz h.oddLimit re un ut hmin hk g0x0 wax0 wax2 d0x0 d1x0
     ·rcases step53 b (0) with d2x0|d2x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 9 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.so h.cz un ut hmin hk g0x0 wax0 wax2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 10 ζ h.q.hc h.q.he.2 h.q.hi h.so h.cz h.oddLimit un ut hmin hs g0x0 wax0 wax2 d0x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 11 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.oddLimit re un ut hmin hk g0x0 wax0 wax2 d0x0 d2x0
    ·have vr:=hv d0x0
     exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 12 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ya hmin hk g0x0 wax0 wax2 d0x0 d0x1 d0x5 vr
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk16 8 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.oddLimit re un ut ya cm hmin hs rv lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk16 9 ζ h.q.he.2 h.bi h.so h.cz h.oddLimit un ut uv cm hmin ie hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 hmin g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk16 10 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.oddLimit un ut uv hmin hs rv g0x0 y d1x0 d1x1 d2x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk16 11 ζ h.q.hi h.q.hr h.bi h.cz h.oddLimit re un ut cm hmin hk y d0x0 d1x0 d2x0 d3x0 d4x0
       ·rcases step53 b (0) with d5x0|d5x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk16 12 ζ h.q.he.2 h.q.hi h.q.hv.1 h.so h.cz un ut cm hmin hs y d1x0 d1x1 d2x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk16 13 ζ h.q.he.2 h.q.hi h.so h.cz h.oddLimit un ut cm hmin hs y d1x0 d1x1 d2x0 d3x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk16 14 ζ h.q.he.2 h.bi h.so h.cz h.oddLimit re un ut cm hmin hk y d1x0 d1x1 d2x0 d3x0 d5x0
      ·have vr:=hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk16 15 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ya cm hmin hk y d1x0 d1x1 d2x0 d3x0 d3x1 d3x5 vr
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk16 16 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.oddLimit un ut uv cm hmin hs rv y d1x0 d1x1 d2x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 13 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so h.cz un ut ya hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ya hmin hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ya hmin hg la high.eq wax0 wax1 wax3
   ·rcases splitMultiple53 hkpe (by decide) (21) with d0x0|d0x0
    ·rcases splitMultiple53 htri (by decide) (6) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 16 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.bi h.cz un ut ya hmin hg la high.eq wax0 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 17 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.bi h.so h.cz un ut ya hmin hg ie wax0 wax2 d0x0 d1x0
    ·rcases splitMultiple53 h.hd (by decide) (8) with d1x0|d1x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv high.eq g0x0 wax0 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut ya high.eq g0x0 wax0 wax2 d0x0 d1x0 d2x0
     ·rcases splitMultiple53 htri (by decide) (7) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz un ut ya hg la high.eq wax0 wax2 d1x0 d2x0
      ·rcases splitMultiple53 hkpe (by decide) (25) with d3x0|d3x0
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz av ya hg high.eq wax0 wax2 d2x0 d3x0 d4x0 d5x0
         ·rcases splitMultiple53 hgap (by decide) (22) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 22 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut ya hg high.eq wax0 wax2 d2x0 d4x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 0 h.q.he.1 high.eq g0x0 wax0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ya hg high.eq wax0 wax2 d1x0 d5x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk8 0 h.q.he.2 h.q.hv.1 h.b0 h.so hg high.eq wax0 d1x0 d3x0 d5x2
        ·rcases splitMultiple53 hgap (by decide) (21) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 24 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ya hg ie high.eq wax0 wax2 d1x0 d4x0 d4x1 d4x5 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 1 h.q.he.2 hg high.eq wax0 d3x0 d4x1 d4x3 d5x0
       ·rcases splitMultiple53 hrp (by decide) (-24) with d4x0|d4x0
        ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk2 1 h.q.he.2 g0x0 d2x0 d4x0 d5x0
         ·rcases splitMultiple53 htri (by decide) (8) with d6x0|d6x0
          ·rcases splitMultiple53 hgap (by decide) (24) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 25 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut av ya hg high.eq wax0 wax2 d5x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz un ut ya hg la high.eq wax0 wax2 d6x0 d7x0
          ·rcases splitMultiple53 h.hd (by decide) (10) with d7x0|d7x0
           ·rcases h.vCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4,d8x5⟩
            ·rcases h.highCash64 high with ⟨d9x0,d9x1⟩|d9x0|⟨d9x0,d9x1,d9x2,d9x3⟩|⟨d9x0,d9x1,d9x2,d9x3⟩
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 27 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz av ya high.eq g0x0 wax0 wax2 d6x0 d7x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 28 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz un ut ya high.eq g0x0 wax0 wax2 d4x0 d6x0 d7x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ya high.eq g0x0 wax0 wax2 d4x0 d7x0 d9x1
             ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk8 1 h.q.he.2 h.q.hv.1 h.b0 h.so hg high.eq wax0 d4x0 d9x2
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 2 h.q.he.2 hg high.eq wax0 d4x0 d7x0 d8x1 d8x3
           ·rcases splitMultiple53 hgap (by decide) (26) with d8x0|d8x0
            ·rcases h.vCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4,d9x5⟩
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 30 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut ya hg high.eq wax0 wax2 d7x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 31 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ya hg ie high.eq wax0 wax2 d7x0 d8x0 d9x0 d9x1 d9x5
            ·rcases splitMultiple53 h.hd (by decide) (11) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 1 h.q.he.2 high.eq g0x0 d6x0 d8x0 d9x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz un ut hg la high.eq wax0 wax2 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ya hg high.eq wax0 wax2 d9x0 d10x0
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut ya hg high.eq wax0 wax2 d3x0 d4x0 d5x0
         ·rcases splitMultiple53 h.hd (by decide) (9) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ya high.eq g0x0 wax0 wax2 d3x0 d5x0 d5x1 d5x5 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ya hg ie high.eq wax0 wax2 d4x0 d5x0 d5x1 d5x5 d6x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz uv ya hmin high.eq high.w2 high.w5 g0x0 wax0 wax1 wax2 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitMultiple53 hgap (by decide) (21) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 6 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya hmin high.eq g0x0 wax0 wax1 wax2 d0x1 d0x2 d1x0 d2x0
      ·rcases splitMultiple53 hkpe (by decide) (27) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 7 ζ h.q.hc h.q.hv.1 h.q.ha h.bi h.cz h.pay.pole.1 ut ya high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d2x0 d3x0
       ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 2 h.q.he.2 wax0 d2x0 d3x0 d4x0
        ·rcases splitMultiple53 hkpe (by decide) (30) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 8 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ya high.eq high.w2 g0x0 wax0 wax1 wax2 d4x0 d5x0
         ·rcases splitMultiple53 h.hd (by decide) (9) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 9 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq g0x0 wax0 wax1 wax2 d0x1 d0x2 d1x0 d5x0 d6x0
          ·rcases step53 e (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 10 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1 d1x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 11 ζ h.q.hc h.q.ha h.bi h.cz h.pay.pole.1 ut ya high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x0 d6x0 d7x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 12 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ya hmin high.eq high.w2 g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (85) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 3 h.q.he.2 h.q.ha hmin hg lm d0x1 d1x0 d2x0
      ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
       ·rcases splitMultiple53 hgap (by decide) (21) with d4x0|d4x0
        ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d0x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 0 h.q.hi hmin hg high.eq d0x1 d0x2 d1x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 13 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya hmin high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d5x1 d5x2
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 14 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d4x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 15 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya hmin high.eq high.w5 g0x0 wax0 wax1 wax2 d0x1 d1x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 3 h.q.he.2 high.eq g0x0 d2x0 d3x0 d4x0
       ·rcases splitMultiple53 hrp (by decide) (-25) with d4x0|d4x0
        ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 1 h.q.he.2 h.q.ha lm high.eq high.w2 g0x0 d0x1 d4x0 d5x0
         ·rcases splitMultiple53 hgre (by decide) (1) with d6x0|d6x0
          ·rcases step53 k (133) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk7 2 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d5x0 d7x0
           ·rcases splitMultiple53 h.hd (by decide) (10) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 16 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut ya high.eq g0x0 wax0 wax1 wax2 d1x0 d7x0 d8x0
            ·rcases splitMultiple53 hgap (by decide) (29) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 17 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya lm high.eq high.w5 g0x0 wax0 wax1 wax2 d1x0 d8x0 d9x0
             ·rcases splitMultiple53 h.hd (by decide) (11) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 4 high.eq g0x0 d6x0 d9x0 d10x0
              ·rcases splitMultiple53 hrp (by decide) (-33) with d11x0|d11x0
               ·rcases splitMultiple53 hkpe (by decide) (41) with d12x0|d12x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk7 3 h.q.ha lm high.eq high.w2 g0x0 wax0 d0x1 d6x0 d11x0 d12x0
                ·rcases splitMultiple53 h.hd (by decide) (12) with d13x0|d13x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 4 h.q.he.2 high.eq wax0 d11x0 d12x0 d13x0
                 ·rcases step53 k (173) with d14x0|d14x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk7 4 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d13x0 d14x0
                  ·rcases splitMultiple53 h.hd (by decide) (13) with d15x0|d15x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 18 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut ya high.eq g0x0 wax0 wax1 wax2 d1x0 d14x0 d15x0
                   ·rcases splitMultiple53 hkpe (by decide) (47) with d16x0|d16x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk7 5 h.q.hi h.q.ha lm high.eq g0x0 wax0 d0x1 d1x0 d15x0 d16x0
                    ·rcases splitMultiple53 h.hd (by decide) (14) with d17x0|d17x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 19 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut ya lm high.w5 g0x0 wax0 wax1 wax2 d1x0 d16x0 d17x0
                     ·rcases splitMultiple53 hrp (by decide) (-41) with d18x0|d18x0
                      ·rcases splitMultiple53 hkpe (by decide) (51) with d19x0|d19x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk7 6 h.q.ha lm high.eq high.w2 g0x0 wax0 d0x1 d6x0 d18x0 d19x0
                       ·rcases splitMultiple53 h.hd (by decide) (15) with d20x0|d20x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 5 h.q.he.2 high.eq wax0 d18x0 d19x0 d20x0
                        ·rcases step53 w (341) with d21x0|d21x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 20 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut ya hg high.eq wax0 wax1 wax2 d1x0 d20x0 d21x0
                         ·rcases splitMultiple53 h.hd (by decide) (16) with d22x0|d22x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 21 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut ya lm high.eq g0x0 wax0 wax1 wax2 d1x0 d21x0 d22x0
                          ·rcases splitMultiple53 hrp (by decide) (-46) with d23x0|d23x0
                           ·rcases splitMultiple53 h.hd (by decide) (17) with d24x0|d24x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 5 high.eq g0x0 d6x0 d23x0 d24x0
                            ·rcases splitMultiple53 hrp (by decide) (-49) with d25x0|d25x0
                             ·rcases splitMultiple53 hkpe (by decide) (61) with d26x0|d26x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk7 7 h.q.ha lm high.eq high.w2 g0x0 wax0 d0x1 d6x0 d25x0 d26x0
                              ·rcases splitMultiple53 h.hd (by decide) (18) with d27x0|d27x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 6 h.q.he.2 high.eq wax0 d25x0 d26x0 d27x0
                               ·rcases step53 k (253) with d28x0|d28x0
                                ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk7 8 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d27x0 d28x0
                                ·rcases splitMultiple53 h.hd (by decide) (19) with d29x0|d29x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 22 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq g0x0 wax0 wax1 wax2 d1x0 d6x0 d28x0 d29x0
                                 ·rcases splitMultiple53 hkpe (by decide) (67) with d30x0|d30x0
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk7 9 h.q.hi h.q.ha lm high.eq g0x0 wax0 d0x1 d1x0 d29x0 d30x0
                                  ·rcases splitMultiple53 h.hd (by decide) (20) with d31x0|d31x0
                                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 23 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut ya lm high.w5 g0x0 wax0 wax1 wax2 d1x0 d30x0 d31x0
                                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 24 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut ya lm high.eq g0x0 wax0 wax1 wax2 d1x0 d6x0 d31x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 25 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut ya lm high.eq g0x0 wax0 wax1 wax2 d1x0 d24x0 d25x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 26 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya lm high.eq high.w5 g0x0 wax0 wax1 wax2 d1x0 d22x0 d23x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 27 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut ya lm high.eq g0x0 wax0 wax1 wax2 d1x0 d17x0 d18x0
               ·rcases h.highCash64 high with ⟨d12x0,d12x1⟩|d12x0|⟨d12x0,d12x1,d12x2,d12x3⟩|⟨d12x0,d12x1,d12x2,d12x3⟩
                ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d0x0 d12x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 28 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya hg high.eq wax0 wax1 wax2 d0x1 d1x0 d10x0 d11x0 d12x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 29 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d10x0 d12x1 d12x2
                ·rcases splitMultiple53 htri (by decide) (1) with d13x0|d13x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 30 ζ h.q.hc h.q.he.2 h.bi h.cz h.pay.pole.1 ut ya lm high.eq g0x0 wax0 wax1 wax2 d1x0 d10x0 d12x1 d13x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 31 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya lm high.eq high.w5 g0x0 wax0 wax1 wax2 d1x0 d10x0 d13x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 7 h.q.he.2 h.q.ha lm high.eq high.w2 d0x1 d6x0
        ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d0x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 0 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya hg high.eq wax0 wax1 wax2 d0x1 d1x0 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 1 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d3x0 d5x1 d5x2
         ·rcases splitMultiple53 hgre (by decide) (-1) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 2 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya lm high.eq high.w5 g0x0 wax0 wax1 wax2 d1x0 d3x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 3 ζ h.q.hc h.q.he.2 h.bi h.cz h.pay.pole.1 ut ya lm high.eq g0x0 wax0 wax1 wax2 d1x0 d3x0 d5x1 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 0 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 4 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya hmin lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x2 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 6 ie high.w2 d0x1 d1x0 d1x1
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 4 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya hmin lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x2 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 6 ie high.w2 d0x1 d1x0 d1x1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv ya hmin high.eq high.w2 high.w5 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv ya hmin high.eq high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 7 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv ya hmin high.eq high.w2 high.w5 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 8 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv ya cm hmin high.eq high.w2 high.w5 g0x0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 9 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv ya cm hmin high.eq high.w2 high.w5 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsBranchF128Cert0x66

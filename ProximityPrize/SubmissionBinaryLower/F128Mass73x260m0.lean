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
theorem F128Mass73x260m0:RulesB72 .f 128 ⟨149225245565713710332311450999124480,134291854209268632033403341552176128,-113266563130163878798534637042675200,5990325568567741247250669875025972,81506943996724788463031359472240588,-87497269565292529710282029347266560,5990325568567741247250669875025972,0,25556778437677209943610363065834178,0,3410769644248665991429809339842560,0,-59789072638918007657083867080053954,0,4054792307499121810619537813568902,254418959859001002240463665057752,1426888217644817246929477494353503⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,re,un,ezr,boost0,t0,l0,x0,y0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pos,ut,ez,az,hz.hw,boost0,boost1,t0,y0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.limit,h.pay.pos,re,ezr,erz,az,boost0,boost1,t0,y0,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.limit,h.pay.pos,re,ezr,erz,az,boost0,boost1,t0,y0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.limit,h.pay.pos,ue,rb,ez,ezr,boost0,boost1,t0,y0,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,ur,erz,boost0,t0,y0,d1x0,d1x3]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.limit,h.pay.pos,ue,rb,ez,ezr,boost0,boost1,t0,y0,d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.limit,ut,ur,ezr,erz,boost0,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.limit,ur,ezr,erz,boost0,t0,y0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,ut,av,ur,erz,boost0,t0,y0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.limit,ur,ezr,erz,boost0,t0,y0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.limit,h.oddLimit,ut,yn,ezr,erz,boost0,t0,y0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,re,ut,av,erz,az,boost0,t0,y0,d1x0,d1x2,d1x3]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hr,h.bi,h.limit,ez,ezr,boost0,t0,y0,d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.limit,ur,ezr,erz,boost0,t0,y0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.oddLimit,ut,av,yn,erz,boost0,t0,y0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.limit,ur,ezr,erz,boost0,t0,y0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.limit,ur,ezr,erz,boost0,t0,y0,d1x3,d2x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hr,h.bi,h.limit,ez,ezr,boost0,t0,y0,d0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.limit,ut,ezr,erz,boost0,t0,y0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.limit,ezr,erz,boost0,t0,y0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,ut,av,ur,erz,boost0,t0,y0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.limit,ur,ezr,erz,boost0,t0,y0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.limit,h.oddLimit,ur,yn,ezr,erz,boost0,t0,y0,d1x3,d2x0]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.pay.pos,ut,ez,kwz,boost0,tf,y0,d0x0,d2x0]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.b0,h.so,h.pay.pos,h.pay.floor,ut,av,kwz,boost0,boost1,y0,d1x0,d3x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pos,ut,boost0,y0,d0x0,d2x0,d3x0,d4x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.so,h.pay.pos,h.pay.floor,av,boost0,tf,y0,d1x0,d4x1,d4x3,ve]
    ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.pay.pos,ut,ez,kwz,boost0,tf,y0,d0x0,d2x0]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.so,h.pay.pos,h.pay.floor,uv,ez,kwz,boost0,y0,d3x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pos,ut,boost0,y0,d0x0,d2x0,d3x0,d4x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        rcases splitGap53 h.q.hp (by decide) (16) with d5x0|d5x0
        ·linarith only[tf,d1x1,d4x0,ve,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.2,h.bi,h.so,h.pay.floor,av,boost0,y0,d3x0,d4x1,d5x0]
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
     ·linarith only[h.q.hv.1,ez,kwz,tf,d2x0]
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·linarith only[d0x0,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.b0,h.so,h.pay.pos,un,ez,kwz,boost1,y0,d0x2,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.bi,h.pay.pos,ez,kwz,boost0,boost1,y0,d0x1,d0x2,d1x0,d2x0,d3x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.pay.pos,uv,uk,ez,kwz,boost0,boost1,tf,y0,d0x2,d1x0,d1x2]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,boost0,z0x1,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.floor,uv,av,hg,lf,boost0,boost1,z0x1,d0x0,d1x0]
   ·rcases more (by omega) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,boost0,z0x0,z0x1,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,boost0,z0x0,z0x1,d0x0,d1x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.floor,uv,av,cm,gr,her,boost0,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hs,h.bi,h.so,h.pay.pos,h.pay.floor,av,hg,hs,boost0,lmu,xmu,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.floor,uv,av,rb,hg,hk,hX,boost0,boost1,lmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hs,h.bi,h.so,h.pay.pos,h.pay.floor,av,hg,hs,boost0,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.floor,uv,av,rb,hg,hk,boost0,boost1,xmu,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hs,h.bi,h.so,h.pay.pos,h.pay.floor,av,hg,hs,boost0,lmu,xmu,wax0,wax3,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (31) with d1x0|d1x0
     ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.pay.pos,ut,hg,hk,boost0,lmu,xmu,wax0,wax3,d0x0,d1x0,d2x0]
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·linarith only[d2x0,d3x0]
       ·rcases step53 k (20) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.pay.pos,ut,hg,hk,boost0,boost1,lmu,xmu,wax0,wax3,d0x0,d4x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,um,av,hg,hk,boost0,boost1,lmu,xmu,wax0,wax3,d0x0,d1x0,d3x1,d4x0]
     ·linarith only[h.q.hi,h.q.hv.2,h.bi,h.pay.pos,uv,cm,hk,boost0,g0x0,wax1,wax2,wax3,d1x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.hK,h.so,h.limit,h.pay.floor,av,cm,hs,rv,boost0,lmu,xmu,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[h.q.hi,h.bi,h.pay.pos,ue,cm,hk,boost0,g0x0,wax0,wax1,wax2,d1x0]
     ·have vr:=hv d1x0
      rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.floor,av,cm,hk,rv,boost0,g0x0,wax0,wax1,wax2,d0x0,d1x1,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·linarith only[h.q.he.2,rv,d1x0,d3x0]
       ·linarith only[h.q.hi,h.q.hv.2,h.bi,h.pay.pos,av,cm,hk,boost0,g0x0,wax1,wax2,d1x1,d2x0,d3x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.q.hr,h.q.ha,h.q.hs,h.bi,h.pay.pos,av,cm,hs,boost0,lmu,xmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.bi,h.so,h.pay.pos,h.pay.floor,uv,av,cm,rb,hk,boost0,boost1,lmu,xmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[g0x0,d2x0]
     ·linarith only[h.q.he.2,h.bi,h.so,h.pay.floor,re,ut,av,rb,hk,rv,boost0,boost1,xmu,g0x0,y,d1x0,d1x1,d2x1]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hi,h.bi,h.pay.pos,ue,hk,boost0,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0]
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·linarith only[h.q.he.2,rv,d3x0,d4x0]
       ·linarith only[h.q.hi,h.q.hv.2,h.bi,h.pay.pos,av,hk,boost0,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x1,d4x0]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.pay.floor,re,ut,av,cm,hk,rv,boost0,boost1,xmu,y,d1x0,d1x1,d2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.so,h.pay.pos,h.pay.floor,av,hg,high.eq,boost0,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hs,h.b0,h.pay.pos,h.pay.floor,av,hg,la,lb,high.eq,boost0,boost1,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hs,h.b0,h.pay.pos,h.pay.floor,av,hg,la,lb,high.eq,boost0,boost1,wax0,wax1,wax2]
   ·rcases step53 r (116) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (115) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.pay.pos,av,hg,la,high.eq,boost0,wax0,wax1,d2x0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,cm,boost0,g0x0,wax0,wax1,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.pay.pos,av,hg,high.eq,boost0,wax0,wax1,d0x0,d3x2]
     ·linarith only[hg,high.eq,wax0,d0x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.pay.pos,uv,cm,boost0,g0x0,wax0,wax1,d0x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.q.hs,h.b0,h.pay.pos,h.pay.floor,av,hg,la,high.eq,boost0,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.pay.pos,un,av,hg,la,high.eq,boost0,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.pay.pos,av,lm,high.w2,high.w5,boost0,boost1,g0x0,wax0,wax1,wax2,d0x1]
    ·rcases step53 p (373) with d1x0|d1x0
     ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,ut,cm,high.eq,boost0,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 b (0) with d3x0|d3x0
       ·linarith only[h.q.hX,h.q.he.2,h.q.ha,av,cm,high.eq,high.w2,boost0,g0x0,wax0,wax1,wax2,d0x2,d0x3,d1x0,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,av,cm,lm,boost0,wax0,wax1,wax2,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hX,h.q.he.2,h.bi,av,cm,high.eq,high.w2,boost0,g0x0,wax0,wax1,wax2,d0x2,d0x3,d1x0,d2x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (85) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,av,hg,lm,high.w2,boost0,wax0,wax1,wax2,d0x1,d0x3,d2x0]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,ut,cm,lm,high.eq,boost0,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d2x0]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,av,cm,high.eq,high.w2,boost0,g0x0,wax0,wax1,wax2,d0x3,d1x0,d1x1]
    ·linarith only[h.q.hX,h.q.hv.2,h.q.ha,h.bi,av,cm,lm,high.w2,high.w5,boost0,g0x0,wax0,wax1,wax2,d0x3,d0x4]
    ·linarith only[h.q.hX,h.q.hv.2,h.bi,ut,av,cm,lm,high.w2,high.w5,boost0,boost1,g0x0,wax0,wax1,wax2,d0x3,d0x4]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.pay.floor,av,cm,lm,high.w2,high.w5,boost0,g0x0,wax0,y7]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.pay.floor,av,cm,lm,high.w2,high.w5,boost0,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hs,h.pay.pos,h.pay.floor,av,la,lb,high.eq,high.w2,high.w5,boost0,boost1,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hs,h.pay.pos,h.pay.floor,av,la,lb,high.eq,high.w2,high.w5,boost0,boost1,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hs,h.limit,h.pay.pos,h.pay.floor,av,la,lb,high.eq,high.w2,high.w5,boost0,boost1,g0x1,y]

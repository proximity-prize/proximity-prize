import ProximityPrize.SubmissionBinaryLower.Narrow73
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
theorem JoinG73p1024x338:Rules53 .g 1024 ⟨1871996560201537536,0,-5251474460037371904,1157787829683142320,1467949400335543632,-2625737230018685952,-714208730518395216,0,47620012528588093,1223886272522319872,0,376870334908574208,-775581318963117776,0,73755347806292022,0,53465871993417936⟩:=by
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
   ·linarith only[h.q.hK,d0x0,h.q.he.2,h.so,h.q.ha,h.q.hc,h.bi,h.q.hv.2,h.q.hv.1,ut,h.q.hL,z0x1,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.bi,h.q.he.2,d0x0,ut,h.q.hL,z0x1,hg]
   ·rcases splitGap53 h.q.hp (by decide) (562) with d1x0|d1x0
    ·exfalso;linarith only[h.q.hv.1,z0x0,h.q.he.2,h.so,h.q.ha,h.q.hv.2,h.b0,d0x0,d1x0,hg]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·linarith only[cm,z0x0,ie,ut,d1x0,d3x0,h.bi,h.so,d2x0,h.q.hL,z0x1,h.q.he.2]
      ·linarith only[h.q.hv.1,z0x0,d3x1,h.q.ha,d0x0,h.q.he.2,h.bi,h.so,h.q.hv.2,ut,h.q.hL,z0x1,d3x0]
      ·linarith only[d3x1,h.q.hv.2,h.so,h.q.ha,d0x0,z0x0,h.bi,h.q.he.2,h.q.hv.1,ut,h.q.hL,z0x1,d3x0]
      ·linarith only[z0x0,h.q.hv.2,h.so,h.q.ha,d3x1,d0x0,h.bi,h.q.he.2,h.q.hv.1,ut,h.q.hL,z0x1,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (563) with d3x0|d3x0
      ·exfalso;linarith only[hg,z0x0,d3x0,d2x3,h.q.he.2,d0x0,d2x1]
      ·linarith only[cm,z0x0,h.q.hv.2,d2x1,h.q.hi,h.so,h.bi,h.q.he.2,d0x0,ut,h.q.hL,z0x1,d3x0]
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
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (460) with d1x0|d1x0
     ·linarith only[d1x0,high.eq,h.q.he.2,h.q.hv.2,h.q.hv.1,h.q.hc,hg,la,ut,h.q.hL,wax1,wax0]
     ·linarith only[h.so,high.eq,la,h.q.he.2,h.q.hv.2,h.q.hc,h.bi,wax0,d1x0,hg,ut,h.q.hL,wax1]
    ·linarith only[h.q.he.2,high.eq,h.so,d0x2,h.q.hv.2,h.q.hc,hg,uv,d0x1,h.q.hv.1,h.q.hL,wax1,h.bi,wax0]
   ·linarith only[h.bi,high.eq,h.so,h.q.hv.2,la,h.q.hc,h.q.he.2,hg,h.q.hv.1,ut,wax1,wax3,wax0]
   ·linarith only[h.so,la,h.q.hv.2,high.eq,h.q.hc,h.bi,hg,h.q.he.2,h.q.hv.1,ut,h.q.hL,wax2,wax0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·exfalso;linarith only[d0x0,d2x0]
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·linarith only[h.q.hv.2,cm,d0x0,high.eq,g0x0,h.bi,h.q.he.2,av,uv,d3x0,wax1,wax2,lm,wax0]
       ·linarith only[cm,h.q.he.2,d3x0,high.eq,h.q.hv.2,g0x0,h.bi,d1x0,high.w2,lm,wax1,wax2,wax0]
     ·exfalso;linarith only[d0x0,d1x4]
    ·rcases splitGap53 h.q.hp (by decide) (340) with d1x0|d1x0
     ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,lm,hg,h.q.he.2,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.he.2,d2x0,d1x0,high.eq,g0x0,h.bi,d0x1,cm,ut,wax1,wax2,wax0]
      ·linarith only[h.q.he.2,high.w2,d2x0,high.eq,g0x0,h.bi,h.q.hv.2,cm,ut,wax1,wax2,d2x1,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 b (0) with d2x0|d2x0
      ·linarith only[cm,h.q.ha,lm,g0x0,d2x0,h.q.he.2,d0x1,d1x0,ut,wax1,wax2,high.eq,wax0]
      ·exfalso;linarith only[h.bi,d1x0,h.q.he.2,d0x1,d2x0]
     ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·exfalso;linarith only[h.q.hv.1,high.eq,lm,ie,d0x1,ay,d1x0]
     ·rcases step53 k (852) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,high.eq,d2x0,lm,g0x0,h.q.hv.2,ie,wax0]
      ·linarith only[d0x2,cm,d0x1,ie,h.q.hc,h.bi,high.eq,d2x0,ut,wax1,wax2,lm,wax0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·exfalso;linarith only[d0x1,ay,high.eq,h.q.hv.1,lm,ie,d1x0]
     ·rcases step53 k (852) with d2x0|d2x0
      ·exfalso;linarith only[lm,h.q.hv.2,d2x0,high.eq,g0x0,h.q.hv.1,ie,wax0]
      ·linarith only[high.eq,ie,lm,wax0,h.q.hc,h.bi,d0x1,d0x2,ut,wax1,wax2,d2x0,cm]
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
    ·linarith only[g0x1,h.q.hv.2,high.w2,lm,av,h.bi,h.q.he.2,g0x0,high.eq,d1x0,h.q.hL,y,uv,d0x0]
    ·linarith only[d1x2,g0x1,h.q.hv.1,high.eq,h.q.he.2,h.bi,g0x0,ie,ut,h.q.hL,y,high.w2,d0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[g0x1,g0x0,h.q.ha,lm,h.bi,h.q.he.2,d1x1,d2x0,ut,h.q.hL,y,high.eq,d0x0]
     ·exfalso;linarith only[d1x2,h.q.hi,high.w2,h.q.he.2,d2x0,d2x1]
    ·linarith only[h.q.he.2,d1x2,high.eq,lm,d1x1,h.bi,g0x1,g0x0,ut,h.q.hL,y,ie,d0x0]
    ·linarith only[g0x1,g0x0,d1x1,high.eq,d1x2,h.bi,h.q.he.2,lm,ut,h.q.hL,y,ie,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hv.1,g0x1,h.q.hv.2,d0x0,h.bi,high.eq,la,h.q.he.2,h.so,ut,h.q.hL,y,g0x0]
   ·linarith only[g0x1,la,h.q.hv.2,high.eq,h.q.hv.1,h.bi,h.q.he.2,g0x0,h.so,ut,d0x1,y,d0x0]
   ·linarith only[d0x0,g0x0,lm,h.q.he.2,high.eq,h.bi,high.w5,cm,high.w2,h.q.hv.2,ut,h.q.hL,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.eq,h.q.hv.2,high.w2,g0x1,lm,la,h.q.he.2,h.so,h.bi,ut,h.q.hL,y,g0x0]
theorem JoinG73p1024x366B:Rules53 .g 1024 ⟨2094931868703832064,2094931868703832064,-5898343508365637632,1294326688974542644,1654845065208276172,-2949171754182818816,-800605179729289420,0,54420533233798232,1353196581775112192,0,0,-874603765263881276,0,83740001551829165,0,59960417672951624⟩:=by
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
   ·linarith only[h.q.hi,d0x0,h.q.he.2,h.q.hK,h.so,h.q.hc,h.b0,h.q.hv.2,uv,h.q.hL,z0x1,hg]
   ·linarith only[z0x0,d0x0,h.q.he.2,h.so,h.q.hc,h.b0,h.q.hv.2,av,un,h.q.hL,z0x1,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,d0x0,uv,h.q.hL,z0x1,hg]
   ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.2,h.q.hc,h.b0,av,d0x0,un,h.q.hL,z0x1,hg]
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
    ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,un,wax0,wax1,lmu,hg]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,uv,wax0,wax1,lmu,hg]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,un,wax3,wax0,hg,wax1]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,uv,wax3,wax0,hg,wax1]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,wax0,h.q.hc,h.b0,h.q.he.2,av,un,hg,d0x0,lmu,wax3]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax0,h.q.hc,h.b0,h.q.he.2,uv,hg,d0x0,lmu,wax3]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,rv,d0x0,g0x0,h.b0,h.q.he.2,av,un,cm,lmu,wax2]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
       ·linarith only[h.so,hk,h.q.he.2,d1x0,d0x0,g0x0,h.b0,h.q.hv.2,d2x0,cm,wax0,d3x0,wax2]
       ·rcases step53 k (-1) with d4x0|d4x0
        ·exfalso;linarith only[h.q.hv.2,re,h.q.hv.1,ie,h.b0,h.so,hk,d4x0]
        ·rcases step53 i (0) with d5x0|d5x0
         ·rcases step53 k (0) with d6x0|d6x0
          ·linarith only[re,d1x0,d5x0,hk,g0x0,h.b0,h.so,d2x0,d6x0,cm,wax0,wax2]
          ·linarith only[hk,d1x0,h.q.he.2,g0x0,h.q.hi,ue,cm,wax0,d6x0,wax2]
         ·linarith only[re,d4x0,d2x0,ie,g0x0,h.q.he.2,hk,cm,wax0,d5x0,wax2]
      ·linarith only[uk,hk,h.q.he.2,g0x0,uv,h.q.hv.2,cm,wax0,ur,d2x0,wax2]
     ·have vr:=hv d1x0
      rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[h.so,hk,h.q.hv.2,d0x0,g0x0,h.b0,h.q.hi,h.q.he.2,uv,cm,wax0,d2x0,wax2]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·exfalso;linarith only[vr,h.q.he.2,d3x0]
       ·rcases step53 k (2) with d4x0|d4x0
        ·exfalso;linarith only[d1x3,d3x0,d4x0,h.q.hi,d1x0,ie,hk]
        ·linarith only[d3x0,h.q.he.2,g0x0,hk,d1x0,uv,h.q.hi,cm,wax0,d4x0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,h.q.hv.2,h.so,d0x0,av,h.b0,h.q.he.2,cm,un,y,hL,lmu,g0x0]
   ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.he.2,h.b0,cm,uv,y,rv,lmu,re,g0x0]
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
   ·linarith only[av,h.so,la,h.q.he.2,h.q.hc,h.b0,h.q.hv.2,hg,high.eq,wax1,wax2,wax0]
   ·linarith only[h.q.he.2,high.eq,av,h.so,h.q.hv.2,h.q.hc,h.b0,hg,un,h.q.hL,wax1,wax0]
   ·linarith only[h.b0,high.eq,h.so,h.q.hv.2,h.q.hc,h.q.he.2,hg,av,un,wax1,wax3,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (358) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (357) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,h.q.he.2,h.q.ha,high.eq,h.b0,hg,d2x0,wax0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 k (665) with d4x0|d4x0
        ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
         ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
          ·exfalso;linarith only[d6x0,d3x0,d5x0]
          ·rcases step53 k (664) with d7x0|d7x0
           ·exfalso;linarith only[h.so,d2x0,h.b0,d7x0,h.q.hv.2,ie,h.q.hv.1,wax0]
           ·rcases step53 i (0) with d8x0|d8x0
            ·exfalso;linarith only[h.q.hv.1,d8x0,h.b0,d0x0,high.eq,hg,la,d4x0]
            ·linarith only[d2x0,d8x0,cm,ie,g0x0,d7x0,d3x0,h.q.he.2,h.q.hL,wax2,wax0]
         ·rcases step53 i (0) with d6x0|d6x0
          ·exfalso;linarith only[high.eq,h.q.hv.1,d6x0,d4x0,h.b0,hg,d0x0,la]
          ·linarith only[h.q.he.2,d2x0,ie,g0x0,high.eq,cm,d6x0,d3x0,h.q.hL,wax2,d5x0,wax0]
         ·exfalso;linarith only[h.so,high.eq,h.q.hv.2,h.b0,hg,d0x0,h.q.he.2,d5x1,h.q.hv.1,wax0]
         ·exfalso;linarith only[h.q.he.2,high.eq,h.so,d0x0,h.b0,d5x2,hg,h.q.hv.1,wax0]
        ·linarith only[la,high.eq,h.q.hi,h.q.he.2,d2x0,h.q.hc,h.b0,d4x0,av,d1x0,h.q.hL,wax2,wax0]
       ·exfalso;linarith only[high.eq,h.so,hg,d3x2,h.q.hv.1,d0x0,h.q.hv.2,h.q.he.2,h.b0,wax0]
     ·exfalso;linarith only[d1x3,d1x1,high.eq,h.q.he.2,hg,d0x0,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[um,g0x0,d0x0,h.b0,h.q.he.2,cm,d1x0,h.q.hL,wax2,h.so,wax0]
     ·linarith only[high.eq,ie,g0x0,d0x0,d1x0,uv,h.q.hi,cm,h.q.hL,wax2,d1x1,wax0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·rcases splitGap53 h.q.hp (by decide) (341) with d4x0|d4x0
        ·exfalso;linarith only[hg,h.q.hv.2,d0x0,d4x0,h.q.hv.1,lm,av,d3x0,h.q.he.2]
        ·linarith only[cm,d0x0,high.eq,g0x0,d4x0,high.w5,uv,d3x0,wax1,wax2,lm,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (340) with d4x0|d4x0
        ·exfalso;linarith only[hg,h.q.ha,h.q.hv.2,h.q.hv.1,d4x0,lm,h.q.he.2]
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 k (853) with d6x0|d6x0
          ·rcases step53 i (0) with d7x0|d7x0
           ·exfalso;linarith only[d6x0,d7x0,high.eq,g0x0,h.q.he.1,lm,wax0]
           ·rcases step53 k (852) with d8x0|d8x0
            ·exfalso;linarith only[lm,d8x0,high.eq,g0x0,h.q.hv.1,ie,h.q.hv.2,wax0]
            ·linarith only[d8x0,d7x0,g0x0,d4x0,wax0,h.q.he.2,d5x0,wax1,wax2,d2x0,cm]
          ·linarith only[d6x0,wax0,h.q.ha,high.eq,h.q.hc,d2x0,h.q.he.2,d5x0,wax1,wax2,h.q.hi,cm]
         ·rcases splitGap53 h.q.hp (by decide) (341) with d6x0|d6x0
          ·exfalso;linarith only[hg,d5x2,d6x0,h.q.hv.2,lm,h.q.he.2,h.q.hv.1]
          ·linarith only[cm,d2x0,high.eq,g0x0,d6x0,lm,um,high.w5,wax1,wax2,wax0]
      ·exfalso;linarith only[d0x0,d2x4]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,lm,hg,h.q.he.2,d2x0]
      ·rcases step53 a (0) with d3x0|d3x0
       ·rcases step53 k (853) with d4x0|d4x0
        ·rcases step53 r (682) with d5x0|d5x0
         ·exfalso;linarith only[h.q.ha,d5x0,high.eq,d0x1,hg,d2x0]
         ·exfalso;linarith only[d5x0,d3x0,high.eq,g0x0,d4x0,wax0]
        ·linarith only[high.eq,h.q.hi,av,d3x0,cm,h.q.hc,h.q.he.2,d4x0,un,wax1,wax2,wax0]
       ·linarith only[d3x0,d1x0,d0x2,h.q.he.2,high.eq,g0x0,d0x1,cm,d0x0,ut,wax1,wax2,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (341) with d2x0|d2x0
      ·exfalso;linarith only[d1x0,h.q.hv.2,d1x1,high.eq,hg,high.w2,d2x0,h.q.he.2]
      ·linarith only[ie,h.q.he.2,high.eq,g0x0,h.q.hi,cm,d2x0,uv,wax1,wax2,d1x1,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 i (0) with d2x0|d2x0
      ·rcases step53 k (853) with d3x0|d3x0
       ·exfalso;linarith only[d2x0,d3x0,g0x0,d1x0,d0x1,high.eq,lm,wax0]
       ·linarith only[h.q.hi,h.q.ha,wax0,h.q.hc,d1x0,h.q.he.2,high.eq,d0x0,ut,wax1,wax2,d3x0,cm]
      ·exfalso;linarith only[d2x0,h.q.he.2,d0x1,d1x0]
     ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,high.eq,lm,ie,d0x1,ay,d2x0]
      ·rcases step53 k (852) with d3x0|d3x0
       ·exfalso;linarith only[h.q.hv.1,high.eq,d3x0,lm,g0x0,h.q.hv.2,ie,wax0]
       ·linarith only[d0x2,cm,d0x1,lm,g0x0,high.eq,d3x0,d0x0,ut,wax1,wax2,d1x0,wax0]
     ·exfalso;linarith only[d1x0,d0x1,high.w2,ie,d1x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exfalso;linarith only[d0x1,ay,high.eq,h.q.hv.1,lm,ie,d2x0]
      ·rcases step53 k (852) with d3x0|d3x0
       ·exfalso;linarith only[lm,h.q.hv.2,d3x0,high.eq,g0x0,h.q.hv.1,ie,wax0]
       ·linarith only[high.eq,d0x2,lm,wax0,g0x0,d0x1,d1x0,d0x0,ut,wax1,wax2,d3x0,cm]
     ·exfalso;linarith only[d0x1,d1x0,high.w2,ie,d1x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
        ·rcases splitGap53 h.q.hp (by decide) (341) with d4x0|d4x0
         ·exfalso;linarith only[hg,h.q.hv.2,d0x0,d4x0,h.q.hv.1,lm,av,d3x0,h.q.he.2]
         ·linarith only[cm,d0x0,high.eq,g0x0,d4x0,high.w5,uv,d3x0,h.q.hL,y7,lm,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (340) with d4x0|d4x0
         ·exfalso;linarith only[hg,h.q.ha,h.q.hv.2,h.q.hv.1,d4x0,lm,h.q.he.2]
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·rcases step53 k (1109) with d6x0|d6x0
           ·rcases step53 i (0) with d7x0|d7x0
            ·exfalso;linarith only[d6x0,d7x0,high.eq,g0x0,h.q.he.1,lm,wax0]
            ·rcases step53 k (1108) with d8x0|d8x0
             ·exfalso;linarith only[lm,d8x0,high.eq,g0x0,h.q.hv.1,ie,h.q.hv.2,wax0]
             ·linarith only[d8x0,d7x0,g0x0,d4x0,eq7,h.q.he.2,d5x0,h.q.hL,y7,d2x0,cm]
           ·linarith only[d6x0,eq7,h.q.ha,high.eq,h.q.hc,d2x0,h.q.he.2,d5x0,h.q.hL,y7,h.q.hi,cm]
          ·rcases splitGap53 h.q.hp (by decide) (341) with d6x0|d6x0
           ·exfalso;linarith only[hg,d5x2,d6x0,h.q.hv.2,lm,h.q.he.2,h.q.hv.1]
           ·linarith only[cm,d2x0,high.eq,g0x0,d6x0,lm,um,high.w5,h.q.hL,y7,wax0]
       ·exfalso;linarith only[d0x0,d2x4]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
       ·exfalso;linarith only[lm,h.q.hv.2,h.q.ha,h.q.hv.1,hg,h.q.he.2,d2x0]
       ·rcases step53 a (0) with d3x0|d3x0
        ·rcases step53 k (1109) with d4x0|d4x0
         ·rcases step53 r (682) with d5x0|d5x0
          ·exfalso;linarith only[d0x1,h.q.ha,hg,d5x0,high.eq,d2x0]
          ·exfalso;linarith only[d4x0,d5x0,d3x0,g0x0,high.eq,wax0]
         ·linarith only[h.q.he.2,h.q.hi,cm,d3x0,av,h.q.hc,d4x0,high.eq,un,h.q.hL,y7,eq7]
        ·linarith only[d0x1,d1x0,cm,h.q.he.2,d0x2,g0x0,d3x0,high.eq,d0x0,ut,h.q.hL,y7,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (341) with d2x0|d2x0
       ·exfalso;linarith only[high.eq,h.q.hv.2,d1x1,d1x0,hg,high.w2,d2x0,h.q.he.2]
       ·linarith only[h.q.hi,cm,h.q.he.2,g0x0,ie,high.eq,d2x0,uv,h.q.hL,y7,d1x1,wax0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 i (0) with d2x0|d2x0
       ·rcases step53 k (1109) with d3x0|d3x0
        ·exfalso;linarith only[d2x0,d3x0,g0x0,d1x0,d0x1,high.eq,lm,wax0]
        ·linarith only[h.q.hi,h.q.ha,eq7,h.q.hc,d1x0,h.q.he.2,high.eq,d0x0,ut,h.q.hL,y7,d3x0,cm]
       ·exfalso;linarith only[d2x0,h.q.he.2,d0x1,d1x0]
      ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exfalso;linarith only[h.q.hv.1,high.eq,ay,lm,d0x1,ie,d2x0]
       ·rcases step53 k (1108) with d3x0|d3x0
        ·exfalso;linarith only[h.q.hv.1,high.eq,d3x0,lm,g0x0,h.q.hv.2,ie,wax0]
        ·linarith only[d0x2,cm,d0x1,lm,g0x0,high.eq,d3x0,d0x0,ut,h.q.hL,y7,d1x0,eq7]
      ·exfalso;linarith only[d1x0,d0x1,high.w2,ie,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exfalso;linarith only[h.q.hv.1,d0x1,ay,high.eq,lm,ie,d2x0]
       ·rcases step53 k (1108) with d3x0|d3x0
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,d3x0,lm,g0x0,high.eq,ie,wax0]
        ·linarith only[high.eq,d0x1,d0x2,lm,g0x0,eq7,d1x0,d0x0,ut,h.q.hL,y7,d3x0,cm]
      ·exfalso;linarith only[d1x0,d0x1,high.w2,ie,d1x1]
    ·linarith only[ge8,h.q.hv.2,h.q.hi,g0x0,h.q.he.2,cm,high.w2,high.w5,h.q.hL,wax1,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,h.q.hv.2,g0x1,d0x0,h.b0,h.q.he.2,h.so,un,h.q.hL,y,g0x0]
   ·linarith only[h.so,av,g0x1,high.eq,h.q.hv.2,h.b0,g0x0,h.q.he.2,un,d0x1,y,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hv.2,g0x1,av,d3x0,high.eq,g0x0,h.q.he.2,lm,un,h.q.hL,y,d0x0]
      ·exfalso;linarith only[d1x0,d3x4]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hv.2,d2x0,g0x1,lm,high.eq,h.q.ha,g0x0,h.q.he.2,d1x0,ut,h.q.hL,y,d0x0]
     ·linarith only[d2x0,high.w2,g0x1,high.eq,h.q.hi,g0x0,h.q.he.2,uv,h.q.hL,y,d2x1,d0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[g0x1,g0x0,h.q.ha,lm,h.q.he.2,d1x1,d2x0,d1x0,ut,h.q.hL,y,high.eq,d0x0]
     ·exfalso;linarith only[d1x2,h.q.hi,high.w2,h.q.he.2,d2x0,d2x1]
    ·linarith only[h.q.hi,d1x2,high.eq,lm,d1x1,g0x1,g0x0,d1x0,ut,h.q.hL,y,ie,d0x0]
    ·linarith only[g0x1,g0x0,d1x1,high.eq,d1x2,h.q.hi,lm,d1x0,ut,h.q.hL,y,ie,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,h.q.hv.2,d0x0,high.eq,h.b0,h.q.he.2,h.so,un,h.q.hL,y,g0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (1023) with d2x0|d2x0
     ·exfalso;linarith only[h.q.he.2,h.q.hv.2,d2x0,h.q.ha,lm,g0x0,h.q.hv.1]
     ·linarith only[g0x0,h.so,d1x0,h.q.hv.2,high.eq,d2x0,h.b0,cm,av,d0x1,y,h.q.he.2,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (1024) with d2x0|d2x0
     ·exfalso;linarith only[d2x0,h.q.hv.2,d1x1,high.eq,d1x0,h.q.he.2,g0x0,high.w2]
     ·linarith only[d2x0,g0x1,h.q.hv.2,high.eq,g0x0,ie,h.q.hi,uv,d0x1,y,d1x1,d0x0]
   ·linarith only[d0x0,g0x0,h.q.hi,h.q.hv.2,h.q.he.2,high.w5,cm,high.w2,h.q.hL,y,uv]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[av,high.eq,h.q.hv.2,high.w2,g0x1,h.b0,h.q.he.2,h.so,un,h.q.hL,y,g0x0]
theorem JoinG73p128x412skip:MixRules62 .skip 128 ⟨118392192,18188928,-291022848,65975904,79535520,-145511424,-52416288,0,8885753,97389952,0,13559616,-29729969,0,0,3732075,2061747⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[erz,h.so,h.q.hc,h.bi,h.q.hv.1,ezr,d1x0,z0x0,z0x2,z0x3,ez,d0x0]
    ·rcases step53 k (-1) with d2x0|d2x0
     ·linarith only[h.q.hs,h.q.hv.2,re,h.q.hc,h.so,h.q.hv.1,z0x0,d2x0,z0x2,z0x3,d1x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[d2x0,z0x0,d3x0,erz,h.q.hc,h.bi,ez,re,z0x2,z0x3,d1x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exfalso;linarith only[d3x4,d0x0]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hs,h.q.hv.2,re,h.q.hc,h.so,h.q.hv.1,z0x0,ut,z0x2,z0x3,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·linarith only[z0x0,d2x0,erz,ezr,h.q.hc,h.bi,d3x0,d1x0,h.pay.pole.1,re,z0x2,z0x3]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·linarith only[d0x1,z0x0,d4x0,d2x0,h.q.hc,h.bi,ay,ez,ut,z0x2,z0x3,erz,d3x0]
       ·rcases step53 e (0) with d5x0|d5x0
        ·linarith only[d1x0,d5x0,h.so,z0x0,h.q.hc,h.bi,d2x0,d3x0,ut,z0x2,z0x3]
        ·linarith only[z0x0,erz,d5x0,h.q.hc,h.bi,ez,h.q.hv.1,ut,z0x2,z0x3,h.oddLimit,d4x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[z0x0,d0x1,ez,vr,h.q.hv.2,h.q.hc,h.bi,h.q.hi,ut,z0x2,z0x3,d2x1]
   ·linarith only[h.so,d0x1,ez,z0x0,h.q.hc,h.bi,erz,d0x2,h.pay.pole.1,ut,z0x2,z0x3,ezr]
   ·linarith only[d0x2,ez,z0x0,ut,h.q.hc,h.bi,erz,h.q.hi,h.so,z0x2,z0x3,d0x1]
   ·linarith only[d0x2,ez,z0x0,ut,h.q.hc,h.bi,erz,h.q.hi,h.so,z0x2,z0x3,d0x1]
   ·linarith only[d0x2,ez,z0x0,h.q.hc,h.bi,erz,h.q.he.1,ut,z0x2,z0x3,h.so,d0x1]
   ·linarith only[d0x2,ez,z0x0,h.q.hc,h.q.he.1,h.so,h.bi,erz,ut,z0x2,z0x3,d0x1]
  ·linarith only[ez,h.q.hv.1,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,ut,h.q.hX,z0x1,z0x0]
  ·linarith only[ez,h.q.hv.1,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,ut,h.q.hX,z0x1,z0x0]
  ·linarith only[ez,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,ut,h.q.hX,z0x1,h.q.hv.1,z0x0]
  ·linarith only[h.q.he.2,ez,kwz,h.q.hc,h.bi,h.q.hv.1,kz,ut,h.q.hX,z0x1,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hK,d0x0,h.q.he.2,h.q.hi,h.so,h.q.hc,h.bi,h.q.hv.2,ut,h.q.hX,z0x1,hg]
   ·linarith only[z0x0,d0x0,h.q.he.2,h.so,h.q.ha,h.q.hc,h.bi,h.q.hv.2,h.q.hv.1,ut,h.q.hX,z0x1,hg]
  ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,her,gr,h.bi,h.q.he.2,ut,h.q.hX,z0x1,cm]
  ·linarith only[h.so,ie,h.q.he.2,her,gr,h.bi,cm,h.q.hi,ut,h.q.hX,z0x2,z0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,h.bi,ut,cm,h.q.hi,h.q.hX,z0x2,z0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,h.bi,cm,h.q.hi,ut,h.q.hX,z0x1,z0x0]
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
    ·linarith only[hk,h.q.hv.2,h.so,h.q.ha,d0x0,h.q.hc,h.bi,h.q.he.2,h.q.hv.1,ut,wax0,hX,wax1,hg]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.bi,h.q.he.2,ut,wax0,hX,wax1,hg]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,h.q.ha,d0x0,h.q.hc,h.bi,h.q.he.2,h.q.hv.1,ut,wax3,wax0,hg,xmu]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.bi,h.q.he.2,ut,wax3,wax0,hg,xmu]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,h.q.ha,wax0,h.q.hc,h.bi,h.q.he.2,h.q.hv.1,ut,hg,d0x0,xmu,wax3]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax0,h.q.hc,h.bi,h.q.he.2,ut,hg,d0x0,xmu,wax3]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,rv,d0x0,h.q.hc,h.bi,h.q.he.2,av,h.pay.pole.1,un,re,hg,xmu,wax2]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
       ·linarith only[h.so,hk,h.q.he.2,d1x0,d0x0,g0x0,h.bi,h.q.hv.2,ut,wax1,cm,d3x0,wax2]
       ·rcases step53 k (-1) with d4x0|d4x0
        ·exfalso;linarith only[h.q.hv.2,re,h.q.hv.1,ie,h.b0,h.so,hk,d4x0]
        ·rcases step53 b (0) with d5x0|d5x0
         ·linarith only[re,d1x0,d5x0,hk,g0x0,h.bi,h.so,d4x0,ut,wax1,cm,wax2]
         ·linarith only[re,d4x0,ie,g0x0,h.bi,h.q.he.2,hk,ut,wax1,cm,d5x0,wax2]
      ·linarith only[uk,hk,h.q.he.2,d2x1,g0x0,h.bi,uv,h.q.hv.2,wax1,cm,ur,d2x0,wax2]
     ·have vr:=hv d1x0
      rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[h.so,hk,h.q.hv.2,d0x0,g0x0,h.bi,h.q.hi,h.q.he.2,ut,wax1,cm,d2x0,wax2]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
       ·exfalso;linarith only[vr,h.q.he.2,d3x0]
       ·linarith only[d3x0,ie,h.q.hi,h.q.he.2,g0x0,h.bi,h.so,ut,wax1,cm,hk,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,h.q.hv.2,h.so,h.q.ha,d0x0,h.q.hv.1,h.bi,h.q.he.2,cm,ut,y,re,xmu,g0x0]
   ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.he.2,h.bi,cm,re,ut,y,rv,xmu,g0x0]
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
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·linarith only[hw,h.so,h.q.hv.1,la,h.q.he.2,h.q.hc,ut,h.q.hv.2,hg,high.eq,h.q.hX,wax2,wax0]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (115) with d1x0|d1x0
     ·rcases step53 k (69) with d2x0|d2x0
      ·exfalso;linarith only[d2x0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,wax0]
      ·linarith only[h.q.he.2,high.eq,av,d2x0,h.q.hc,la,d1x0,hg,ie,h.pay.pole.1,h.q.hv.1,h.q.hX,wax1,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[d1x0,h.q.hv.2,h.q.he.2,g0x0,h.bi,d2x0,wax0,ut,h.q.hX,wax1,h.so,cm]
      ·rcases step53 r (116) with d3x0|d3x0
       ·exfalso;linarith only[d2x3,d3x0,wax0,d2x1,hg,high.eq]
       ·linarith only[cm,d3x0,h.q.hi,h.q.he.2,g0x0,h.bi,wax0,high.eq,ut,h.q.hX,wax1,d2x1,ie]
    ·linarith only[h.q.he.2,high.eq,h.so,d0x2,h.q.hv.2,h.q.hc,hg,uv,d0x1,h.q.hv.1,h.q.hX,wax1,h.bi,wax0]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (102) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (50) with d2x0|d2x0
      ·exfalso;linarith only[h.b0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,d2x0,hg,h.q.he.2,wax0]
      ·exfalso;linarith only[d1x0,d2x0,high.eq,h.b0,h.q.ha,h.q.hv.1,h.so,hg,ie,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.he.2,d1x0,h.so,g0x0,h.bi,d2x0,cm,ut,wax2,wax3,h.q.hv.2,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (51) with d3x0|d3x0
       ·exfalso;linarith only[h.q.he.2,d2x1,d3x0,d2x3,hg,high.eq,wax0]
       ·linarith only[high.eq,d3x0,h.q.hv.2,g0x0,h.bi,h.q.hi,ie,cm,ut,wax2,wax3,d2x1,wax0]
    ·linarith only[h.q.he.2,high.eq,uv,h.so,d0x2,h.q.hc,hg,h.q.hv.2,d0x1,h.q.hv.1,wax2,wax3,h.bi,wax0]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (44) with d1x0|d1x0
     ·linarith only[la,h.q.hv.2,h.q.he.2,h.q.hv.1,high.eq,h.q.hc,h.b0,hg,d1x0,ut,wax1,wax2,wax0]
     ·linarith only[hg,high.eq,h.so,h.q.he.2,d1x0,h.q.hv.2,h.q.hc,la,h.bi,ut,wax1,wax2,wax0]
    ·linarith only[uv,h.so,h.q.hv.2,d0x2,high.eq,h.q.hc,hg,h.q.he.2,d0x1,h.q.hv.1,wax1,wax2,h.bi,wax0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[av,h.q.hv.2,high.w2,h.q.he.2,g0x0,h.bi,lm,cm,high.eq,d0x0,d1x0,h.q.hX,y7,wax0]
      ·exfalso;linarith only[d0x0,d1x4]
     ·linarith only[high.eq,h.q.he.2,h.q.hv.1,d0x2,g0x0,h.bi,cm,ie,ut,h.q.hX,y7,high.w2,wax0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[cm,h.q.ha,lm,g0x0,h.bi,h.q.he.2,d0x1,d1x0,ut,h.q.hX,y7,high.eq,wax0]
      ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
     ·linarith only[h.q.he.2,d0x2,high.eq,lm,g0x0,h.bi,d0x1,cm,ut,h.q.hX,y7,ie,wax0]
     ·linarith only[h.q.he.2,cm,d0x1,d0x2,g0x0,h.bi,high.eq,lm,ut,h.q.hX,y7,ie,wax0]
    ·linarith only[ge8,h.q.he.2,h.q.hi,g0x0,h.bi,high.w5,cm,high.w2,h.q.hv.2,ut,h.q.hX,wax1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hv.1,high.eq,h.q.hv.2,g0x1,h.bi,d0x0,la,h.q.he.2,h.so,ut,h.q.hX,y,g0x0]
   ·linarith only[h.so,la,g0x1,high.eq,h.q.hv.2,h.bi,g0x0,h.q.he.2,h.q.hv.1,ut,h.q.hX,y,d0x0]
   ·linarith only[d0x0,h.q.hi,g0x1,h.q.he.2,h.bi,high.w5,g0x0,high.w2,h.q.hv.2,ut,h.q.hX,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hv.1,g0x1,h.q.hv.2,d0x0,h.bi,high.eq,la,h.q.he.2,h.so,ut,h.q.hX,y,g0x0]
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·exfalso;linarith only[d2x0,d1x0,d3x0]
      ·rcases splitGap53 h.q.hp (by decide) (127) with d4x0|d4x0
       ·exfalso;linarith only[h.q.hv.1,h.q.ha,lm,h.q.he.2,g0x0,d4x0,h.q.hv.2]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·linarith only[d3x0,cm,d4x0,g0x0,h.bi,ie,d5x0,h.q.he.2,d0x2,y,h.so,d0x0]
        ·exfalso;linarith only[d5x4,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (127) with d4x0|d4x0
       ·exfalso;linarith only[h.q.hv.2,d4x0,h.q.ha,h.q.hv.1,g0x0,h.q.he.2,lm]
       ·rcases step53 r (256) with d5x0|d5x0
        ·linarith only[ie,cm,av,h.q.ha,d4x0,high.eq,h.bi,h.so,d5x0,h.pay.pole.1,d3x0,d0x2,y,d0x0]
        ·linarith only[ie,g0x0,h.q.hv.2,ut,high.eq,h.bi,cm,d5x0,d3x0,d0x2,y,d2x2,d0x0]
      ·rcases splitGap53 h.q.hp (by decide) (128) with d4x0|d4x0
       ·exfalso;linarith only[d3x0,h.q.hv.2,d3x1,d4x0,high.eq,g0x0,h.q.he.2,high.w2]
       ·linarith only[g0x1,h.q.hv.2,h.q.hi,g0x0,d4x0,high.eq,h.bi,ie,ut,d0x2,y,d3x1,d0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (512) with d4x0|d4x0
       ·rcases splitGap53 h.q.hp (by decide) (127) with d5x0|d5x0
        ·exfalso;linarith only[d2x1,d5x0,high.eq,lm,h.q.ha,g0x0,high.w2,h.q.he.2]
        ·linarith only[g0x1,g0x0,d4x0,d5x0,high.eq,d2x2,h.bi,h.q.hi,d0x0,ut,d0x2,y,d3x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exfalso;linarith only[d2x1,d4x0,ay,h.q.he.2,high.eq,lm,d3x0,d5x0,g0x0]
        ·rcases step53 b (0) with d6x0|d6x0
         ·linarith only[d6x0,g0x0,lm,high.eq,d0x0,d2x1,h.q.he.2,ya,cm,ut,d0x2,y,d3x0,d5x0]
         ·exfalso;linarith only[h.q.he.2,d3x0,h.bi,d2x1,d6x0]
      ·exfalso;linarith only[d3x0,h.q.he.2,h.q.hi,high.w2,d2x2,d3x1]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exfalso;linarith only[ie,lm,high.eq,d3x0,d2x1,ay,h.q.hv.1]
      ·rcases step53 k (255) with d4x0|d4x0
       ·exfalso;linarith only[lm,high.eq,h.q.hv.1,ie,h.q.hv.2,g0x0,d4x0,d0x0]
       ·linarith only[h.q.he.2,ie,h.q.hv.1,d4x0,g0x1,h.so,d2x1,high.eq,g0x0,ut,d0x2,y,d0x0]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exfalso;linarith only[ie,d2x1,high.eq,ay,lm,d3x0,h.q.hv.1]
      ·rcases step53 k (255) with d4x0|d4x0
       ·exfalso;linarith only[high.eq,g0x0,ie,lm,h.q.hv.1,h.q.hv.2,d4x0,d0x0]
       ·linarith only[h.q.he.2,h.so,g0x0,high.eq,d2x1,g0x1,d4x0,h.q.hv.1,ie,ut,d0x2,y,d0x0]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases step53 r (257) with d3x0|d3x0
      ·exfalso;linarith only[lm,d3x0,h.q.hv.2,d1x2,h.q.hv.1,g0x0,ie]
      ·linarith only[g0x0,cm,d1x1,d3x0,h.q.hv.2,uv,h.q.he.2,h.bi,h.so,d0x2,y,d1x0,d0x0]
   ·linarith only[d0x0,g0x0,h.q.hi,h.q.he.2,h.bi,high.w5,cm,high.w2,h.q.hv.2,ut,h.q.hX,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.eq,h.q.hv.2,high.w2,g0x1,lm,la,h.q.he.2,h.so,h.bi,ut,h.q.hX,y,cm]
private theorem geFarJoinG73p128x338jskipz {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem JoinG73p128x338jskipz:JRules72 .z .skip 128 ⟨264894705536,34793383680,-916998956544,224381111684,234118366588,-458499478272,-5720210172,0,98658987057,295438339840,0,96802386368,-262367291019,0,37222950146,0,4336621127⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,zSpec72] at jetCost
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith only[ez,z0x0,re,erz,ezr,h.q.hc,h.bi,h.so,un,z0x1,z0x3,d0x0]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hv.1,re,h.q.hc,h.so,h.q.hv.2,z0x0,uk,ut,z0x1,z0x3,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·linarith only[z0x0,erz,ezr,h.q.hc,h.bi,d3x0,d1x0,h.pay.pole.1,un,z0x1,z0x3]
      ·linarith only[z0x0,ezr,d2x0,h.q.hc,h.bi,ez,ue,ut,z0x1,z0x3,erz,d3x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[z0x0,d0x1,ez,vr,h.q.hv.2,h.q.hc,h.bi,h.q.hi,uv,ut,z0x1,z0x3,d2x1]
   ·linarith only[h.so,d0x1,ez,z0x0,h.q.hc,h.bi,erz,d0x2,h.pay.pole.1,un,z0x1,z0x3,ezr]
   ·linarith only[d0x2,ez,z0x0,ut,h.q.hc,h.bi,av,h.q.hi,h.pay.pole.1,h.so,z0x1,z0x3,d0x1]
   ·linarith only[d0x2,ez,z0x0,ut,h.q.hc,h.bi,av,h.q.hi,h.pay.pole.1,h.so,z0x1,z0x3,d0x1]
   ·linarith only[d0x2,ez,z0x0,h.q.hc,h.bi,h.q.hv.2,h.q.hi,d0x0,ut,z0x1,z0x3,h.so,d0x1]
   ·linarith only[d0x2,ez,z0x0,h.q.hc,h.bi,h.q.hi,h.q.he.1,erz,d0x0,ut,z0x1,z0x3,d0x1]
  ·linarith only[ez,h.pay.pole.1,ezr,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,un,h.q.hL,z0x1,z0x0]
  ·linarith only[ez,h.pay.pole.1,ezr,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,un,h.q.hL,z0x1,z0x0]
  ·linarith only[ez,h.q.hr,h.pay.pole.1,ezr,h.q.hc,h.bi,erz,h.q.hv.2,un,h.q.hL,z0x1,z0x0]
  ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,kz,uk,ut,h.q.hL,z0x1,uv,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,zSpec72] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases geFarJoinG73p128x338jskipz more with d0x0|d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d0x0,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hc,h.bi,d1x0,uv,ut,h.q.hL,z0x1,hg]
    ·linarith only[h.so,d0x0,h.q.he.2,h.q.hv.2,h.q.hv.1,h.q.hc,h.bi,av,d1x0,h.pay.pole.1,un,h.q.hL,z0x1,hg]
   ·linarith only[z0x0,d0x0,h.q.he.2,h.so,h.q.hv.1,h.q.hc,h.bi,h.q.hv.2,av,h.pay.pole.1,un,h.q.hL,z0x1,hg]
   ·linarith only[h.so,d0x0,h.q.hv.2,h.q.hi,h.q.hc,h.bi,h.q.he.2,z0x0,uv,ut,h.q.hL,z0x1,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.bi,h.q.he.2,d0x0,uv,ut,h.q.hL,z0x1,hg]
   ·rcases step53 r (140) with d1x0|d1x0
    ·exfalso;linarith only[h.q.hv.1,z0x0,h.so,h.q.ha,h.q.hv.2,h.b0,d0x0,d1x0,hg]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·linarith only[cm,z0x0,d2x0,h.q.hv.2,h.q.he.2,d1x0,d3x0,h.bi,h.so,d4x0,ut,h.q.hL,z0x1]
       ·linarith only[hg,z0x0,h.q.he.2,d4x2,d4x1,h.so,h.q.hc,h.bi,d2x0,d0x0,h.q.hv.2,h.q.hL,z0x1,um]
      ·linarith only[av,z0x0,d3x1,h.q.hv.1,d0x0,h.q.he.2,h.bi,h.so,h.q.hv.2,h.pay.pole.1,un,h.q.hL,z0x1,d3x0]
      ·linarith only[d3x1,h.q.hv.2,h.so,h.q.hv.1,d0x0,z0x0,h.bi,h.q.he.2,av,h.pay.pole.1,un,h.q.hL,z0x1,d3x0]
      ·linarith only[z0x0,h.q.hv.2,h.so,h.q.hv.1,d3x1,d0x0,h.bi,h.q.he.2,av,h.pay.pole.1,un,h.q.hL,z0x1,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (70) with d3x0|d3x0
      ·exfalso;linarith only[hg,z0x0,h.q.he.2,d3x0,d2x3,d2x1,d0x0]
      ·linarith only[h.q.hi,z0x0,h.q.hv.2,d2x1,cm,h.so,h.bi,ie,d0x0,uv,ut,h.q.hL,z0x1,d3x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[h.so,ie,h.q.he.2,her,gr,h.bi,cm,h.q.hi,uv,ut,d0x1,z0x2,z0x0]
   ·linarith only[hw,ie,h.q.he.2,her,gr,h.bi,cm,h.q.hi,uv,ut,h.q.hL,z0x2,d0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,h.bi,ut,cm,uv,h.q.hi,h.q.hL,z0x2,z0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,h.bi,uv,cm,h.q.hi,ut,h.q.hL,z0x1,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn3 g0x0
   simp only[JSpec72,zSpec72] at eqn3
   have jlz : L<0 ∨ (2*128≤L ∧ L<4*128) ∨ 6*128≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,h.q.hv.1,d0x0,h.q.hc,h.bi,h.q.he.2,av,h.pay.pole.1,un,wax0,wax1,lmu3,d1x0,hg]
     ·linarith only[hk,h.q.hv.2,d1x0,h.q.hc,h.bi,h.q.hi,h.q.he.2,uv,ut,wax0,wax1,lmu,h.so,hg]
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d0x0,d2x0,h.q.hc,h.bi,h.q.hi,h.q.he.2,h.pay.pole.1,un,wax1,wax0,av,lmu3,hg]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.bi,h.q.he.2,uv,ut,wax0,wax1,lmu3,d2x0,hg]
     ·rcases nu with d2x0|d2x0
      ·linarith only[d1x0,h.q.hv.2,h.so,h.q.hv.1,d2x0,h.q.hc,h.bi,av,h.pay.pole.1,un,h.q.he.2,wax1,wax0,hk,hg]
      ·linarith only[h.so,d1x0,h.q.hv.2,h.q.hi,hk,h.q.hc,h.bi,uv,ut,h.q.he.2,wax1,wax0,d2x0,hg]
   ·rcases nu3 with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,rv,d0x0,h.q.hc,h.bi,h.q.he.2,av,h.pay.pole.1,un,wax3,lmu3,hg,re]
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hv.1,d2x0,h.q.hc,h.bi,h.q.he.2,h.pay.pole.1,un,wax3,wax0,hg,av,wax1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,h.q.he.2,uv,ut,wax3,wax0,hg,d2x0,wax1]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.q.hv.2,d1x0,h.q.hv.1,d2x0,h.q.hc,h.bi,av,h.pay.pole.1,un,wax3,h.q.he.2,hg,wax0,hk,h.so]
      ·linarith only[h.so,h.q.hv.2,h.q.hi,hk,h.q.hc,h.bi,h.q.he.2,uv,ut,wax3,wax0,hg,d1x0,d2x0]
   ·rcases nu3 with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,rv,re,h.q.hc,h.bi,h.q.he.2,av,h.pay.pole.1,un,hg,d0x0,lmu3,wax3]
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hv.1,wax0,h.q.hc,h.bi,h.q.he.2,h.pay.pole.1,un,hg,d2x0,lmu,av,wax3]
      ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
       ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
        ·rcases step53 k (20) with d5x0|d5x0
         ·linarith only[hk,d5x0,h.q.he.2,g0x0,lmu3,h.q.hv.1,d1x0,d4x0,ut,cm,d0x0,h.so,h.q.hv.2,wax3]
         ·linarith only[d5x0,hk,h.q.he.2,lmu3,wax0,h.q.hc,h.bi,d3x0,d4x0,ut,hg,d0x0,h.q.hv.2,d2x0,wax3]
        ·rcases step53 k (20) with d5x0|d5x0
         ·linarith only[hk,h.q.he.2,d1x0,g0x0,lmu3,h.q.hv.1,h.so,h.q.hv.2,d5x0,cm,d0x0,um,ut,wax3]
         ·linarith only[hk,h.q.he.2,d3x0,h.q.hv.2,g0x0,lmu3,h.bi,d5x0,d1x0,d4x0,cm,d0x0,um,wax3]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,g0x0,h.bi,ie,uv,ut,cm,wax1,d3x0,wax3]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.q.hv.2,d1x0,h.q.hv.1,av,h.q.hc,h.bi,h.q.he.2,h.pay.pole.1,un,hg,d2x0,h.so,wax0,hk,wax3]
      ·linarith only[h.so,h.q.hv.2,h.q.hi,wax0,h.q.hc,h.bi,h.q.he.2,uv,ut,hg,hk,d1x0,d2x0,wax3]
   ·rcases nu3 with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,rv,d0x0,h.q.hc,h.bi,h.q.he.2,av,h.pay.pole.1,un,re,hg,lmu3,wax2]
    ·rcases nu with d1x0|d1x0
     ·linarith only[h.so,hk,h.q.hv.2,rv,d1x0,h.q.hc,h.bi,h.q.he.2,h.pay.pole.1,un,re,hg,lmu,av,wax2]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases jlz with d3x0|⟨d3x0,d3x1⟩|d3x0
       ·exfalso;linarith only[d3x0,wax0]
       ·exfalso;linarith only[d3x1,wax0]
       ·linarith only[uk,hk,h.q.he.1,d2x0,g0x0,h.bi,h.so,ie,ut,cm,d3x0,re,wax2]
      ·have vr:=hv d2x0
       rcases nearDiv53 nuq3 with d3x0|⟨d3x0,d3x1⟩
       ·linarith only[h.so,hk,h.q.hv.2,d0x0,g0x0,h.bi,h.q.hi,h.q.he.2,uv,ut,cm,wax0,d3x0,wax2]
       ·rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
        ·linarith only[h.so,h.q.hv.2,hk,g0x0,h.bi,h.q.hi,h.q.he.2,uv,ut,cm,wax0,d4x0,d1x0,wax2]
        ·rcases jlz with d5x0|⟨d5x0,d5x1⟩|d5x0
         ·exfalso;linarith only[d5x0,wax0]
         ·exfalso;linarith only[d5x1,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
          ·exfalso;linarith only[vr,h.q.he.2,d6x0]
          ·linarith only[d6x0,ie,h.q.hi,g0x0,h.bi,h.so,uv,ut,cm,d5x0,hk,h.q.he.2,wax2]
  ·have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.hv.2,h.so,h.q.hv.1,d0x0,av,h.bi,h.q.he.2,cm,h.pay.pole.1,un,y,hL,lmu3,d1x0,g0x0]
    ·linarith only[cm,hk,h.q.hv.2,d1x0,rv,d0x0,h.so,h.bi,h.q.he.2,h.pay.pole.1,un,y,re,av,lmu3,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,h.q.hv.2,d0x0,h.q.hv.1,d1x0,h.so,h.bi,h.q.he.2,h.pay.pole.1,un,lmu,y,av,lmu3,g0x0]
    ·rcases nearDiv53 nuq3 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.he.2,h.bi,cm,uv,ut,y,d2x0,lmu3,d1x0,g0x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d3x0,g0x0]
      ·linarith only[h.so,d2x0,h.q.hv.2,hk,h.bi,h.q.he.2,re,ut,d3x1,rv,y,uv,d1x0,g0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases nearDiv53 nuq with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[h.so,d2x0,h.q.he.2,d4x0,d3x1,h.bi,h.q.hv.2,d5x0,ut,hk,d6x0,y,d1x0,d3x0]
         ·linarith only[d2x0,re,h.q.he.1,d4x0,d6x1,h.bi,h.so,hk,uk,ut,d3x1,y,ie,d3x0]
        ·linarith only[uk,d2x0,h.q.he.2,d5x1,d3x1,h.bi,uv,h.q.hv.2,hk,ur,y,d5x0,d1x0,d3x0]
       ·have vr:=hv d4x0
        rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[h.so,d2x0,h.q.hv.2,d3x1,h.bi,h.q.hi,h.q.he.2,uv,ut,hk,d5x0,y,d1x0,d3x0]
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exfalso;linarith only[vr,h.q.he.2,d6x0]
         ·linarith only[d2x0,d6x0,ie,h.q.hi,d5x1,h.bi,h.so,uv,ut,hk,d3x1,y,h.q.he.2,d3x0]
      ·linarith only[h.so,d2x0,h.q.hv.2,d3x1,h.bi,h.q.he.2,re,ut,hk,rv,y,uv,d1x0,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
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
  ·have jlz : L<0 ∨ (2*128≤L ∧ L<4*128) ∨ 6*128≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,zSpec72] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·linarith only[hw,av,h.so,h.pay.pole.1,la,h.q.he.2,h.q.hc,h.b0,h.q.hv.2,hg,high.eq,wax1,wax2,wax0]
   ·rcases step53 r (116) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (114) with d2x0|d2x0
      ·exfalso;linarith only[d2x0,high.eq,h.b0,h.q.hv.1,h.q.ha,h.q.hv.2,h.so,hg,wax0]
      ·linarith only[la,av,h.q.hv.2,wax0,h.q.hc,d2x0,d1x0,h.so,cm,high.eq,ut,h.q.hL,wax1,h.q.he.2]
     ·exfalso;linarith only[high.eq,d1x1,d1x3,d0x0,hg,wax0]
    ·linarith only[d0x0,uv,h.q.hv.2,g0x0,h.bi,wax0,h.q.hi,cm,ut,h.q.hL,wax1,h.so,h.q.he.2]
   ·linarith only[h.bi,high.eq,h.so,h.q.hv.2,la,h.q.hc,h.q.he.2,hg,av,h.pay.pole.1,un,wax1,wax3,wax0]
   ·linarith only[h.so,la,av,h.q.hv.2,high.eq,h.q.hc,h.bi,hg,h.q.he.2,h.pay.pole.1,un,h.q.hL,wax2,wax0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hv.1,lm,h.q.hv.2,high.eq,g0x0,h.bi,h.q.he.2,cm,high.w2,av,ut,h.q.hL,y7,wax0]
    ·linarith only[ge8,h.q.he.2,lm,h.q.hv.1,high.eq,g0x0,h.bi,av,cm,high.w2,h.q.hv.2,ut,h.q.hL,wax1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   linarith only[av,high.eq,h.q.hv.2,g0x1,high.w2,h.q.hi,la,h.q.he.2,h.pay.pole.1,h.bi,ut,h.q.hL,y,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   linarith only[av,g0x1,h.q.hv.2,high.w2,h.q.hi,high.eq,la,h.q.he.2,h.pay.pole.1,h.bi,ut,h.q.hL,y,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   linarith only[av,high.eq,h.q.hv.2,high.w2,g0x1,h.q.hi,la,h.q.he.2,h.pay.pole.1,h.bi,ut,h.q.hL,y,g0x0]
private theorem geFarJoinG73p128x338jpsiz {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem JoinG73p128x338jpsiz:JRules72 .z .psi 128 ⟨230101321856,34793383680,-916998956544,224381111684,234118366588,-458499478272,-5720210172,0,98658987057,295438339840,0,114199078208,-262367291019,0,37222950146,0,4336621127⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,zSpec72] at jetCost
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith only[ez,z0x0,re,erz,ezr,h.q.hc,h.bi,h.so,un,z0x1,z0x3,d0x0]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hs,h.q.hv.1,re,h.q.hc,h.so,h.q.hv.2,z0x0,ut,z0x1,z0x3,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·linarith only[z0x0,erz,ezr,h.q.hc,h.bi,d3x0,d1x0,h.pay.pole.1,un,z0x1,z0x3]
      ·linarith only[z0x0,h.q.he.2,d2x0,h.q.hc,h.bi,ez,ut,z0x1,z0x3,erz,d3x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[z0x0,d0x1,ez,vr,h.q.hv.2,h.q.hc,h.bi,h.q.hi,ut,z0x1,z0x3,d2x1]
   ·linarith only[h.so,d0x1,ez,z0x0,h.q.hc,h.bi,erz,d0x2,h.pay.pole.1,un,z0x1,z0x3,ezr]
   ·linarith only[d0x2,ez,z0x0,ut,h.q.hc,h.bi,av,h.q.hi,h.pay.pole.1,h.so,z0x1,z0x3,d0x1]
   ·linarith only[d0x2,ez,z0x0,ut,h.q.hc,h.bi,av,h.q.hi,h.pay.pole.1,h.so,z0x1,z0x3,d0x1]
   ·linarith only[d0x2,ez,z0x0,h.q.hc,h.bi,h.q.hv.2,h.q.hi,ut,z0x1,z0x3,h.so,d0x1]
   ·linarith only[d0x2,ez,z0x0,h.q.hc,h.bi,h.q.hi,h.q.he.1,erz,ut,z0x1,z0x3,d0x1]
  ·linarith only[ez,h.pay.pole.1,ezr,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,un,h.q.hL,z0x1,z0x0]
  ·linarith only[ez,h.pay.pole.1,ezr,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,un,h.q.hL,z0x1,z0x0]
  ·linarith only[ez,h.q.hr,h.pay.pole.1,ezr,h.q.hc,h.bi,erz,h.q.hv.2,un,h.q.hL,z0x1,z0x0]
  ·linarith only[h.q.he.2,ez,kwz,h.q.hc,h.bi,h.q.hi,kz,ut,h.q.hL,z0x1,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,zSpec72] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases geFarJoinG73p128x338jpsiz more with d0x0|d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d0x0,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hc,h.bi,d1x0,ut,h.q.hL,z0x1,hg]
    ·linarith only[h.so,d0x0,h.q.he.2,h.q.hv.2,h.q.hv.1,h.q.hc,h.bi,av,d1x0,h.pay.pole.1,un,h.q.hL,z0x1,hg]
   ·linarith only[z0x0,d0x0,h.q.he.2,h.so,h.q.ha,h.q.hc,h.bi,h.q.hv.2,av,h.pay.pole.1,un,h.q.hL,z0x1,hg]
   ·linarith only[h.so,d0x0,h.q.hv.2,h.q.hi,h.q.hc,h.bi,h.q.he.2,z0x0,ut,h.q.hL,z0x1,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.bi,h.q.he.2,d0x0,ut,h.q.hL,z0x1,hg]
   ·rcases step53 r (140) with d1x0|d1x0
    ·exfalso;linarith only[h.q.hv.1,z0x0,h.so,h.q.ha,h.q.hv.2,h.b0,d0x0,d1x0,hg]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·linarith only[cm,z0x0,d2x0,h.q.hv.2,h.q.he.2,d1x0,d3x0,h.bi,h.so,ut,h.q.hL,z0x1]
      ·linarith only[av,z0x0,d3x1,h.q.ha,d0x0,h.q.he.2,h.bi,h.so,h.q.hv.2,h.pay.pole.1,un,h.q.hL,z0x1,d3x0]
      ·linarith only[d3x1,h.q.hv.2,h.so,h.q.ha,d0x0,z0x0,h.bi,h.q.he.2,av,h.pay.pole.1,un,h.q.hL,z0x1,d3x0]
      ·linarith only[z0x0,h.q.hv.2,h.so,h.q.ha,d3x1,d0x0,h.bi,h.q.he.2,av,h.pay.pole.1,un,h.q.hL,z0x1,d3x0]
     ·rcases splitGap53 h.q.hp (by decide) (70) with d3x0|d3x0
      ·exfalso;linarith only[hg,z0x0,h.q.he.2,d3x0,d2x3,d2x1,d0x0]
      ·linarith only[h.q.hi,z0x0,h.q.hv.2,d2x1,cm,h.so,h.bi,ie,d0x0,ut,h.q.hL,z0x1,d3x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[h.so,ie,h.q.he.2,her,gr,h.bi,cm,h.q.hi,ut,d0x1,z0x2,z0x0]
   ·linarith only[hw,ie,h.q.he.2,her,gr,h.bi,cm,h.q.hi,ut,h.q.hL,z0x2,d0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,h.bi,ut,cm,h.q.hi,h.q.hL,z0x2,z0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,h.bi,cm,h.q.hi,ut,h.q.hL,z0x1,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn3 g0x0
   simp only[JSpec72,zSpec72] at eqn3
   have jlz : L<0 ∨ (2*128≤L ∧ L<4*128) ∨ 6*128≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.ha,d0x0,h.q.hc,h.bi,h.q.he.2,av,h.pay.pole.1,un,wax0,wax1,lmu3,d2x0,hg]
      ·linarith only[hk,h.q.hv.2,d2x0,h.q.hc,h.bi,h.q.hi,h.q.he.2,ut,wax0,wax1,lmu,h.so,hg]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.bi,h.q.hi,h.q.he.2,h.pay.pole.1,un,wax1,wax0,lmu2,av,d2x0,hg]
      ·linarith only[hk,h.q.hv.2,d1x0,h.q.hc,h.bi,h.q.hi,h.q.he.2,ut,wax0,wax1,lmu2,d2x0,h.so,hg]
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu2 with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hv.1,d2x0,h.q.hc,h.bi,h.q.he.2,h.pay.pole.1,un,lmu2,wax1,d1x0,av,hg]
      ·rcases nu with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d0x0,d3x0,h.q.hc,h.bi,h.q.hi,h.q.he.2,h.pay.pole.1,un,wax1,wax0,lmu3,av,hg]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.bi,h.q.he.2,ut,wax0,wax1,lmu3,d3x0,hg]
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·linarith only[d1x0,h.q.hv.2,h.so,h.q.ha,h.q.hc,h.bi,av,h.pay.pole.1,un,h.q.he.2,wax1,wax0,d3x0,hk,hg]
       ·linarith only[d1x0,h.q.hv.2,d3x0,h.q.hc,h.bi,h.q.he.2,ut,h.q.hi,wax1,wax0,h.so,hk,hg]
      ·rcases nu with d3x0|d3x0
       ·linarith only[h.so,d1x0,h.q.hv.2,h.q.hv.1,d3x0,h.q.hc,h.bi,h.q.he.2,h.pay.pole.1,un,wax1,wax0,av,hk,hg]
       ·linarith only[h.so,d1x0,h.q.hv.2,h.q.hi,hk,h.q.hc,h.bi,ut,h.q.he.2,wax1,wax0,d3x0,hg]
   ·rcases nu3 with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,rv,d0x0,h.q.hc,h.bi,h.q.he.2,av,h.pay.pole.1,un,wax3,lmu3,hg,re]
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu2 with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hv.1,d2x0,h.q.hc,h.bi,h.q.he.2,h.pay.pole.1,un,wax3,hg,lmu2,av,d1x0]
      ·rcases nu with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hv.1,d3x0,h.q.hc,h.bi,h.q.he.2,h.pay.pole.1,un,wax3,wax0,hg,av,wax1]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,h.q.he.2,ut,wax3,wax0,hg,d3x0,wax1]
     ·rcases nu2 with d2x0|d2x0
      ·linarith only[h.q.hv.2,re,rv,d2x0,h.q.hc,h.bi,lmu2,av,h.pay.pole.1,un,wax3,h.q.he.2,hg,hk,h.so]
      ·rcases nu with d3x0|d3x0
       ·linarith only[h.so,h.q.hv.2,h.q.hv.1,d3x0,h.q.hc,h.bi,d1x0,h.pay.pole.1,un,wax3,hg,wax0,av,hk,h.q.he.2]
       ·linarith only[h.so,h.q.hv.2,h.q.hi,hk,h.q.hc,h.bi,h.q.he.2,ut,wax3,wax0,hg,d1x0,d3x0]
   ·rcases nu3 with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,rv,re,h.q.hc,h.bi,h.q.he.2,av,h.pay.pole.1,un,hg,d0x0,lmu3,wax3]
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu2 with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hv.1,d1x0,h.q.hc,h.bi,h.q.he.2,h.pay.pole.1,un,hg,d2x0,lmu2,av,wax3]
      ·rcases nu with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hv.1,wax0,h.q.hc,h.bi,h.q.he.2,h.pay.pole.1,un,hg,d3x0,lmu,av,wax3]
       ·rcases splitGap53 h.q.hp (by decide) (31) with d4x0|d4x0
        ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
         ·rcases step53 k (20) with d6x0|d6x0
          ·linarith only[hk,d6x0,h.q.he.2,g0x0,lmu3,h.q.hv.1,d1x0,ut,cm,d0x0,h.so,h.q.hv.2,wax3]
          ·linarith only[d6x0,hk,h.q.he.2,lmu3,wax0,h.q.hc,h.bi,d4x0,ut,hg,d0x0,h.q.hv.2,d3x0,wax3]
         ·rcases step53 k (20) with d6x0|d6x0
          ·linarith only[hk,h.q.he.2,d1x0,g0x0,lmu3,h.q.hv.1,h.so,h.q.hv.2,d6x0,cm,d0x0,ut,wax3]
          ·linarith only[hk,h.q.he.2,d4x0,h.q.hv.2,g0x0,lmu3,h.bi,d6x0,d1x0,d5x0,cm,d0x0,um,wax3]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,g0x0,h.bi,ie,ut,cm,wax1,d4x0,wax3]
     ·rcases nu2 with d2x0|d2x0
      ·linarith only[h.q.hv.2,re,rv,av,h.q.hc,h.bi,h.q.he.2,lmu2,h.pay.pole.1,un,hg,d2x0,h.so,hk,wax3]
      ·rcases nu with d3x0|d3x0
       ·linarith only[h.q.hv.2,h.q.hv.1,h.so,h.q.hc,h.bi,d1x0,h.pay.pole.1,un,hg,d3x0,h.q.he.2,wax0,av,hk,wax3]
       ·linarith only[h.so,h.q.hv.2,h.q.hi,wax0,h.q.hc,h.bi,h.q.he.2,ut,hg,hk,d1x0,d3x0,wax3]
   ·rcases nu3 with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,rv,d0x0,h.q.hc,h.bi,h.q.he.2,av,h.pay.pole.1,un,re,hg,lmu3,wax2]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[h.so,hk,h.q.hv.2,rv,d1x0,h.q.hc,h.bi,h.q.he.2,h.pay.pole.1,un,re,hg,lmu2,av,wax2]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,rv,d2x0,h.q.hc,h.bi,h.q.he.2,h.pay.pole.1,un,re,hg,lmu,av,wax2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,h.q.he.2,ut,hg,wax0,d3x0,d1x0,wax2]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,h.q.he.2,ut,hg,wax0,d3x0,d1x0,wax2]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.bi,h.q.he.2,ut,hg,wax0,d3x0,d1x0,wax2]
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases jlz with d5x0|⟨d5x0,d5x1⟩|d5x0
         ·exfalso;linarith only[d5x0,wax0]
         ·exfalso;linarith only[d5x1,wax0]
         ·linarith only[hk,h.q.he.1,d4x0,g0x0,h.bi,h.so,ie,ut,cm,d5x0,re,wax2]
        ·have vr:=hv d4x0
         rcases nearDiv53 nuq3 with d5x0|⟨d5x0,d5x1⟩
         ·linarith only[h.so,hk,h.q.hv.2,d0x0,g0x0,h.bi,h.q.hi,h.q.he.2,ut,cm,wax0,d5x0,wax2]
         ·rcases nearDiv53 nuq2 with d6x0|⟨d6x0,d6x1⟩
          ·linarith only[h.so,h.q.hv.2,hk,g0x0,h.bi,h.q.hi,h.q.he.2,ut,cm,wax0,d6x0,d1x0,wax2]
          ·rcases nearDiv53 nuq with d7x0|⟨d7x0,d7x1⟩
           ·linarith only[h.so,h.q.hv.2,g0x0,h.bi,h.q.hi,h.q.he.2,ut,cm,wax0,d7x0,d2x0,hk,wax2]
           ·rcases jlz with d8x0|⟨d8x0,d8x1⟩|d8x0
            ·exfalso;linarith only[d8x0,wax0]
            ·exfalso;linarith only[d8x1,wax0]
            ·rcases splitGap53 h.q.hp (by decide) (0) with d9x0|d9x0
             ·exfalso;linarith only[vr,h.q.he.2,d9x0]
             ·linarith only[d9x0,ie,h.q.hi,g0x0,h.bi,h.so,ut,cm,d8x0,hk,h.q.he.2,wax2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.hv.2,h.so,h.q.ha,d0x0,av,h.bi,h.q.he.2,cm,h.pay.pole.1,un,y,hL,lmu3,d1x0,g0x0]
    ·linarith only[cm,hk,h.q.hv.2,d1x0,rv,d0x0,h.so,h.bi,h.q.he.2,h.pay.pole.1,un,y,re,av,lmu3,g0x0]
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,h.q.hv.2,d0x0,h.q.hv.1,d1x0,h.so,h.bi,h.q.he.2,h.pay.pole.1,un,lmu2,y,d2x0,av,lmu3,g0x0]
     ·linarith only[cm,hk,h.q.hv.2,rv,d1x0,h.so,h.bi,h.q.he.2,h.pay.pole.1,un,y,re,lmu2,av,d2x0,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,h.q.hv.2,d0x0,h.q.hv.1,d2x0,h.so,h.bi,h.q.he.2,h.pay.pole.1,un,lmu,y,lmu3,av,g0x0]
     ·rcases nearDiv53 nuq3 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.he.2,h.bi,cm,ut,d3x0,y,lmu3,d2x0,g0x0]
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·exfalso;linarith only[d4x0,g0x0]
       ·linarith only[h.so,d3x0,h.q.hv.2,hk,h.bi,h.q.he.2,re,ut,d4x1,rv,y,d2x0,g0x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
         ·rcases nearDiv53 nuq2 with d7x0|⟨d7x0,d7x1⟩
          ·linarith only[h.so,d3x0,h.q.he.2,d5x0,d4x1,h.bi,h.q.hv.2,ut,hk,d7x0,y,d2x0,d1x0,d4x0]
          ·rcases nearDiv53 nuq with d8x0|⟨d8x0,d8x1⟩
           ·linarith only[h.so,d3x0,h.q.he.2,d5x0,h.bi,h.q.hv.2,ut,hk,d8x0,d4x1,y,d2x0,d4x0]
           ·linarith only[d3x0,re,d5x0,ie,h.bi,h.so,hk,ut,d4x1,y,h.q.hK,d8x1,d4x0]
         ·linarith only[uk,d3x0,h.q.he.2,d6x1,d4x1,h.bi,uv,h.q.hv.2,hk,ur,y,d2x0,d6x0,d4x0]
        ·have vr:=hv d5x0
         rcases nearDiv53 nuq2 with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[h.so,d3x0,h.q.hv.2,d4x1,h.bi,h.q.hi,h.q.he.2,ut,hk,d6x0,y,d2x0,d1x0,d4x0]
         ·rcases nearDiv53 nuq with d7x0|⟨d7x0,d7x1⟩
          ·linarith only[h.so,d3x0,h.q.hv.2,h.bi,h.q.hi,h.q.he.2,ut,hk,d7x0,d4x1,y,d2x0,d4x0]
          ·rcases splitGap53 h.q.hp (by decide) (0) with d8x0|d8x0
           ·exfalso;linarith only[vr,h.q.he.2,d8x0]
           ·linarith only[d3x0,d8x0,ie,h.q.hi,h.bi,h.so,ut,hk,d4x1,y,h.q.he.2,d7x1,d4x0]
       ·linarith only[h.so,d3x0,h.q.hv.2,d4x1,h.bi,h.q.he.2,re,ut,hk,rv,y,d2x0,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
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
  ·have jlz : L<0 ∨ (2*128≤L ∧ L<4*128) ∨ 6*128≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,zSpec72] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·linarith only[av,h.so,h.pay.pole.1,la,h.q.he.2,h.q.hc,h.b0,h.q.hv.2,hg,high.eq,wax1,wax2,wax0]
   ·rcases step53 r (116) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (114) with d2x0|d2x0
      ·exfalso;linarith only[d2x0,high.eq,h.b0,h.q.hv.1,h.q.ha,h.q.hv.2,h.so,hg,wax0]
      ·linarith only[la,h.q.hv.2,wax0,h.q.hc,d2x0,d1x0,h.so,cm,high.eq,ut,h.q.hL,wax1,h.q.he.2]
     ·exfalso;linarith only[high.eq,d1x1,d1x3,d0x0,hg,wax0]
    ·linarith only[d0x0,h.q.hv.2,g0x0,h.bi,wax0,h.q.hi,cm,ut,h.q.hL,wax1,h.so,h.q.he.2]
   ·linarith only[high.eq,h.so,h.q.hv.2,la,h.q.hc,h.q.he.2,hg,av,h.pay.pole.1,un,wax1,wax3,wax0]
   ·linarith only[h.so,la,av,h.q.hv.2,high.eq,h.q.hc,hg,h.q.he.2,h.pay.pole.1,un,h.q.hL,wax2,wax0]
   ·linarith only[h.q.hv.1,lm,h.q.hv.2,high.eq,g0x0,h.bi,h.q.he.2,cm,high.w2,ut,wax1,wax2,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hv.1,lm,h.q.hv.2,high.eq,g0x0,h.bi,h.q.he.2,cm,high.w2,ut,h.q.hL,y7,wax0]
    ·linarith only[ge8,h.q.he.2,lm,h.q.hv.1,high.eq,g0x0,h.bi,cm,high.w2,h.q.hv.2,ut,h.q.hL,wax1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.hv.2,g0x1,high.w2,la,h.q.he.2,h.so,h.pay.pole.1,ut,h.q.hL,y,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,g0x1,h.q.hv.2,high.w2,high.eq,la,h.q.he.2,h.so,h.pay.pole.1,ut,h.q.hL,y,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.hv.2,high.w2,g0x1,la,h.q.he.2,h.so,h.pay.pole.1,ut,h.q.hL,y,g0x0]
theorem JoinG73p128x351jskipd:JRules72 .d .skip 128 ⟨30080,30080,-73216,17248,19360,-36608,-12832,0,2537,43136,0,0,-8055,0,0,958,557⟩ 0 84:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,dSpec] at jetCost
  have cashZ : 0<z ∨ 4*(k-r+w)≤ -3*128 ∨ (4*(k-r+w)= -2*128 ∧ 4*128≤yJ) ∨ (4*(k-r+w)= -128 ∧ 2*128≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     clear * - hh hb0
     omega
    have:=h.cz
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases (Narrow73.zero0 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·linarith only[z0x0,erz,ezr,h.q.hc,un,z0x2,z0x3,d0x3]
   ·linarith only[z0x0,erz,ezr,h.q.hc,un,z0x2,z0x3,d0x4]
  ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·linarith only[un,h.q.hc,erz,ezr,h.q.hX,z0x1,d0x1,z0x0]
   ·linarith only[un,h.q.hc,erz,ezr,h.q.hX,z0x1,d0x2,z0x0]
  ·rcases (Narrow73.zero2 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·linarith only[un,h.q.hc,erz,ezr,h.q.hX,z0x1,d0x1,z0x0]
  ·rcases (Narrow73.zero3 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·linarith only[un,h.q.hc,erz,ezr,h.q.hX,z0x1,d0x1,z0x0]
  ·rcases (Narrow73.zero4 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.he.2,ez,kwz,h.q.hc,h.q.hi,kz,uk,d0x1,z0x1,d0x2,z0x0]
   ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,uk,h.q.he.2,h.q.hX,z0x1,d0x2,z0x0]
   ·linarith only[h.q.he.2,ez,kwz,h.q.hc,h.q.hi,kz,uk,h.q.hX,z0x1,d0x1,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,dSpec] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hi,d0x0,ie,h.q.hK,h.so,h.q.hc,h.b0,h.q.hv.2,uv,h.q.hX,z0x1,jetCost,hg]
   ·linarith only[z0x0,d0x0,ie,h.so,h.q.hc,h.b0,h.q.hv.2,av,un,h.q.hX,z0x1,jetCost,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,d0x0,uv,h.q.hX,z0x1,jetCost,hg]
   ·linarith only[h.so,z0x0,ie,h.q.hv.2,h.q.hc,h.b0,av,d0x0,un,h.q.hX,z0x1,jetCost,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,d0x0,ie,h.q.hi,h.q.hc,h.b0,hg,h.q.hv.2,uv,h.q.hX,z0x2,jetCost,z0x0]
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[d1x0,z0x0]
    ·rcases step53 r (129) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[d0x0,d3x0,ie,ef,h.q.hc,h.b0,h.q.ha,hg,h.so,av,h.q.hX,z0x2,jetCost,d1x0]
      ·exfalso;linarith only[d0x0,d3x3,d3x1,hg,d2x0,d1x0]
     ·linarith only[cm,d0x0,ie,d2x0,h.so,h.b0,av,h.q.he.2,h.q.hi,un,h.q.hX,z0x2,jetCost,z0x0]
    ·linarith only[d0x0,av,ie,h.q.hi,hw,her,cm,h.q.he.2,un,h.q.hX,z0x2,jetCost,d1x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,cm,uv,h.q.hi,h.q.hX,z0x2,jetCost,z0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,uv,cm,h.q.hi,h.q.hX,z0x1,jetCost,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn3 g0x0
   simp only[JSpec72,dSpec] at eqn3
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,ie,av,un,d0x0,hX,wax1,hg,d0x1]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,ie,uv,d0x0,hX,wax1,hg,d0x1]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,ie,av,un,d0x3,d0x0,wax1,hg,xmu3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,ie,uv,d0x3,d0x0,wax1,hg,xmu3]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,ie,av,un,d0x3,d1x0,wax1,hg,xmu3]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d0x2,h.q.hc,h.b0,ie,un,d0x3,d2x0,wax1,wax0,av,hg]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x2,h.q.hc,h.b0,ie,uv,d0x3,wax1,wax0,hg,d2x0]
    ·rcases nu3 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,ie,av,un,d0x1,d0x2,wax1,wax0,hg,d2x0]
      ·linarith only[hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.hi,ie,uv,d0x1,d0x2,wax1,wax0,h.so,hg]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,ie,un,d0x1,d0x2,wax1,wax0,av,hg]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,uv,d0x1,d0x2,wax1,wax0,hg,d2x0]
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,ie,av,un,wax3,wax2,d0x1,hg,d0x0]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,ie,uv,wax3,wax2,d0x1,hg,d0x0]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,ie,av,un,wax3,d0x0,d0x3,hg,xmu3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,ie,uv,wax3,d0x0,d0x3,hg,xmu3]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,ie,av,un,wax3,d1x0,d0x3,hg,xmu3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,ie,uv,wax3,d1x0,d0x3,hg,xmu3]
    ·rcases nu3 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,ie,av,un,d0x1,wax3,d0x2,wax0,hg,d2x0]
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.hi,ie,uv,d0x1,wax3,d0x2,hg,wax0]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,ie,un,d0x1,wax3,d0x2,wax0,av,hg]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,uv,d0x1,wax3,d0x2,wax0,hg,d2x0]
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,wax2,h.q.hc,h.b0,ie,av,un,d0x1,d1x0,hg,d0x0,wax3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax2,h.q.hc,h.b0,ie,uv,d0x1,d1x0,hg,d0x0,wax3]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,wax2,h.q.hc,h.b0,ie,av,un,d0x3,d1x0,hg,d0x0,wax3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax2,h.q.hc,h.b0,ie,uv,d0x3,d1x0,hg,d0x0,wax3]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,ie,av,un,d0x3,d1x0,xmu3,hg,wax3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,ie,uv,d0x3,d1x0,xmu3,hg,wax3]
    ·linarith only[ur,hk,h.b0,rv,ie,g0x0,h.q.hi,h.so,d0x1,d0x2,cm,wax3]
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·linarith only[ur,hk,h.b0,rv,ie,g0x0,h.q.hi,h.so,wax1,d0x1,cm,wax2]
    ·linarith only[ur,hk,h.b0,rv,ie,g0x0,h.q.hi,h.so,wax1,d0x3,cm,wax2]
    ·linarith only[ur,hk,h.b0,rv,ie,g0x0,h.q.hi,h.so,wax1,d0x3,cm,wax2]
    ·linarith only[ur,hk,h.b0,rv,ie,g0x0,h.q.hi,h.so,wax1,d0x2,cm,wax2]
  ·have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.hv.2,h.so,d0x0,av,h.b0,ie,cm,un,y,hX,xmu3,y3,d1x0,g0x0]
    ·linarith only[cm,hk,h.q.hv.2,d1x0,d0x0,h.so,h.b0,h.q.hi,ie,un,y,rv,xmu3,av,y3,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,h.q.hv.2,d0x0,d1x0,h.so,h.b0,h.q.hi,ie,un,xmu3,y,av,y3,xmu,g0x0]
    ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.b0,cm,uv,y,rv,xmu3,ur,y3,d1x0,g0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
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
  ·have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,dSpec] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (127) with d2x0|d2x0
      ·exfalso;linarith only[h.so,h.q.hv.1,h.q.hv.2,h.b0,h.q.ha,hg,d2x0,high.eq,wax0]
      ·linarith only[h.b0,h.so,cm,d2x0,g0x0,ie,h.q.hv.2,av,hw,h.q.hX,wax2,high.eq,d0x2,wax0]
     ·exfalso;linarith only[d1x3,d1x1,hg,high.eq,hw,wax0]
   ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨d0x0,d0x1⟩
    ·rcases step53 r (116) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 r (114) with d3x0|d3x0
       ·exfalso;linarith only[d3x0,high.eq,h.b0,h.q.hv.1,h.q.ha,h.q.hv.2,h.so,hg,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (57) with d4x0|d4x0
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 k (69) with d6x0|d6x0
          ·exfalso;linarith only[h.b0,h.so,d6x0,d3x0,h.q.hv.1,h.q.hv.2,wax0]
          ·rcases step53 i (0) with d7x0|d7x0
           ·exfalso;linarith only[hg,la,d4x0,h.q.hv.1,wax0,h.b0,h.q.ha,h.q.he.2,high.eq,d7x0]
           ·linarith only[d7x0,av,wax0,g0x0,d3x0,d2x0,d6x0,cm,high.eq,h.q.hX,wax1,ie,d0x1]
         ·exfalso;linarith only[d4x0,h.q.hv.1,h.so,h.q.hv.2,wax0,h.b0,d5x2,hg,high.eq,h.q.he.2]
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases h.highCash64 high with ⟨d6x0,d6x1⟩|d6x0|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
          ·rcases splitGap53 h.modT (by decide) (0) with d7x0|d7x0
           ·exfalso;linarith only[d6x0,d5x0,d7x0]
           ·rcases step53 k (70) with d8x0|d8x0
            ·exfalso;linarith only[d1x0,ie,d4x0,h.so,h.q.hv.1,h.b0,d8x0,wax0]
            ·linarith only[h.q.he.1,d4x0,g0x0,d5x0,d8x0,cm,d2x0,h.q.hX,wax1,h.q.hi,wax0,d0x1]
          ·linarith only[h.q.he.1,wax0,d5x0,h.q.hi,d4x0,g0x0,d2x0,high.eq,h.q.hX,wax1,d6x0,cm,d0x1]
          ·exfalso;linarith only[wax0,d1x0,h.so,ie,h.b0,high.eq,hg,d4x0,h.q.hv.1,d6x1]
          ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.so,high.eq,h.b0,d6x2,hg,d1x0,wax0]
         ·exfalso;linarith only[ie,h.so,wax0,h.q.hv.1,hg,h.b0,d5x2,high.eq,d1x0,d4x0]
      ·exfalso;linarith only[high.eq,d2x1,d2x3,d1x0,hg,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[cm,h.q.hi,d1x0,g0x0,h.b0,av,d2x0,wax0,high.eq,h.q.hX,wax1,h.so,ie,d0x1]
      ·linarith only[cm,d1x0,h.q.hi,uv,h.q.he.2,g0x0,wax0,high.eq,h.q.hX,wax1,d2x1,ie,d0x1]
   ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·rcases splitGap53 h.q.hp (by decide) (51) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (50) with d3x0|d3x0
       ·exfalso;linarith only[h.b0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,d3x0,h.q.he.2,hg,wax0]
       ·rcases step53 k (76) with d4x0|d4x0
        ·linarith only[d3x0,h.q.hv.1,high.eq,h.b0,h.so,g0x0,cm,d0x3,d4x0,ie,wax2,wax3,av,wax0]
        ·linarith only[d1x0,high.eq,h.b0,h.q.ha,hg,h.q.hc,d2x0,la,d0x3,d4x0,wax2,wax3,av,wax0]
      ·exfalso;linarith only[d2x3,high.eq,d2x1,h.q.he.2,d1x0,hg,wax0]
     ·linarith only[d1x0,h.so,h.q.hv.2,g0x0,h.b0,cm,d0x3,h.q.hi,ie,wax2,wax3,uv,wax0]
   ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·linarith only[h.so,av,h.q.hv.2,high.eq,h.q.hc,h.b0,hg,ie,un,wax1,wax2,d0x2,wax0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extraJ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
       ·exfalso;linarith only[d1x0,d2x0]
       ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
         ·rcases splitGap53 h.q.hp (by decide) (43) with d5x0|d5x0
          ·rcases step53 r (86) with d6x0|d6x0
           ·exfalso;linarith only[hg,h.q.hv.2,ie,d1x0,av,d6x0,lm,h.q.hv.1,d4x0]
           ·linarith only[cm,d5x0,high.w5,d6x0,g0x0,um,h.q.hX,y7,d3x0,d0x1,wax0]
          ·linarith only[cm,uv,high.w5,g0x0,h.q.he.1,d5x0,d1x0,d4x0,h.q.hX,y7,d0x1,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (42) with d5x0|d5x0
          ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.q.hv.1,high.w2,d5x0,lm,h.q.he.2,av,h.q.hX,y7,d0x1,wax0]
          ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
           ·rcases step53 k (138) with d7x0|d7x0
            ·linarith only[d7x0,cm,high.eq,ie,d5x0,g0x0,lm,h.q.he.2,d6x0,h.q.hX,y7,d0x1,wax0]
            ·linarith only[d7x0,h.q.he.1,eq7,cm,g0x0,d3x0,d5x0,d6x0,h.q.hX,y7,h.q.hi,d0x1]
           ·rcases splitGap53 h.q.hp (by decide) (43) with d7x0|d7x0
            ·rcases step53 r (86) with d8x0|d8x0
             ·exfalso;linarith only[hg,d6x2,d5x0,h.q.hv.1,ie,lm,d8x0]
             ·linarith only[d3x0,cm,d8x0,d7x0,g0x0,high.eq,lm,um,h.q.hX,y7,d0x1,wax0]
            ·linarith only[d7x0,cm,high.w5,h.q.hi,g0x0,ie,d3x0,um,h.q.hX,y7,d0x1,wax0]
        ·exfalso;linarith only[d3x4,d1x0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
        ·linarith only[lm,h.q.hv.2,d1x1,av,h.q.hc,hg,h.q.he.2,un,h.q.hX,y7,d3x0,d0x1,wax0]
        ·linarith only[d1x1,d2x0,cm,h.q.he.1,g0x0,h.q.hi,high.eq,d1x0,ut,h.q.hX,y7,d3x0,d0x1,wax0]
       ·linarith only[high.eq,high.w2,h.q.hi,d2x0,g0x0,cm,ie,uv,h.q.hX,y7,d2x1,d0x1,wax0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
        ·exfalso;linarith only[hg,lm,d2x0,h.q.he.2,d1x1,h.q.ha,d3x0]
        ·linarith only[high.eq,d3x0,cm,g0x0,h.q.hi,d1x1,d2x0,d1x0,ut,h.q.hX,y7,lm,d0x1,wax0]
       ·exfalso;linarith only[h.q.hi,d1x2,high.w2,h.q.he.2,d2x0,d2x1]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
        ·exfalso;linarith only[h.q.hv.1,high.eq,lm,ie,d1x1,ay,d3x0]
        ·rcases step53 k (138) with d4x0|d4x0
         ·linarith only[h.q.he.2,ya,high.eq,lm,g0x0,d4x0,cm,d3x0,d1x0,ut,h.q.hX,y7,ie,d0x1,wax0]
         ·linarith only[h.q.he.1,hg,d1x1,h.q.hi,h.q.hc,high.eq,d4x0,d1x0,ut,h.q.hX,y7,d2x0,d0x1,eq7]
       ·exfalso;linarith only[d2x0,d1x1,high.w2,ie,d2x1]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
        ·exfalso;linarith only[h.q.hv.1,d1x1,ay,high.eq,lm,ie,d3x0]
        ·rcases step53 k (138) with d4x0|d4x0
         ·linarith only[h.q.he.2,cm,d4x0,lm,g0x0,high.eq,ya,d3x0,d1x0,ut,h.q.hX,y7,ie,d0x1,wax0]
         ·linarith only[high.eq,ie,d1x1,d4x0,h.q.hc,eq7,d2x0,d1x0,ut,h.q.hX,y7,h.q.hi,d0x1,hg]
       ·exfalso;linarith only[d2x0,d1x1,high.w2,ie,d2x1]
    ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d0x0,d0x1⟩
     ·linarith only[ge8,h.q.he.2,h.q.hi,ie,g0x0,cm,high.w2,uv,h.q.hX,wax1,high.w5,d0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,h.q.hv.2,g0x1,d0x0,h.b0,ie,h.so,un,h.q.hX,y,y3,g0x0]
   ·linarith only[h.so,av,g0x1,high.eq,h.q.hv.2,h.b0,g0x0,ie,un,h.q.hX,y,y3,d0x0]
   ·linarith only[d0x0,h.q.hi,h.q.he.2,g0x1,ie,g0x0,high.w2,uv,h.q.hX,y,high.w5,y3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,h.q.hv.2,d0x0,high.eq,h.b0,ie,h.so,un,h.q.hX,y,y3,g0x0]
   ·linarith only[h.q.ha,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,ie,cm,h.so,d0x2,y,y3,g0x0]
   ·linarith only[d0x0,g0x0,h.q.hi,h.q.he.2,ie,cm,high.w2,uv,h.q.hX,y,high.w5,y3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   linarith only[av,high.eq,h.q.he.1,high.w2,g0x1,h.b0,ie,h.so,un,h.q.hX,y,y3,cm]
theorem JoinG73p128x352jskipd:JRules72 .d .skip 128 ⟨177263177,177263177,-432076910,102297408,113741047,-216038455,-74965769,0,13854308,158082542,0,0,-47745035,0,0,5566088,3320919⟩ 0 579250:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,dSpec] at jetCost
  have cashZ : 0<z ∨ 4*(k-r+w)≤ -3*128 ∨ (4*(k-r+w)= -2*128 ∧ 4*128≤yJ) ∨ (4*(k-r+w)= -128 ∧ 2*128≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     clear * - hh hb0
     omega
    have:=h.cz
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases (Narrow73.zero0 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·linarith only[z0x0,erz,ezr,h.q.hc,un,z0x2,z0x3,d0x3]
   ·linarith only[z0x0,erz,ezr,h.q.hc,un,z0x2,z0x3,d0x4]
  ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·linarith only[un,h.q.hc,erz,ezr,h.q.hX,z0x1,d0x1,z0x0]
   ·linarith only[un,h.q.hc,erz,ezr,h.q.hX,z0x1,d0x2,z0x0]
  ·rcases (Narrow73.zero2 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·linarith only[un,h.q.hc,erz,ezr,h.q.hX,z0x1,d0x1,z0x0]
  ·rcases (Narrow73.zero3 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·linarith only[un,h.q.hc,erz,ezr,h.q.hX,z0x1,d0x1,z0x0]
  ·rcases (Narrow73.zero4 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.he.2,ez,kwz,h.q.hc,h.q.hi,kz,uk,d0x1,z0x1,d0x2,z0x0]
   ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,uk,h.q.he.2,h.q.hX,z0x1,d0x2,z0x0]
   ·linarith only[h.q.he.2,ez,kwz,h.q.hc,h.q.hi,kz,uk,h.q.hX,z0x1,d0x1,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,dSpec] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hi,d0x0,h.q.he.2,h.q.hK,h.so,h.q.hc,h.b0,h.q.hv.2,uv,h.q.hX,z0x1,jetCost,hg]
   ·linarith only[z0x0,d0x0,h.q.he.2,h.so,h.q.hc,h.b0,h.q.hv.2,av,un,h.q.hX,z0x1,jetCost,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,d0x0,uv,h.q.hX,z0x1,jetCost,hg]
   ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.2,h.q.hc,h.b0,av,d0x0,un,h.q.hX,z0x1,jetCost,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,d0x0,h.q.he.2,h.q.hi,h.q.hc,h.b0,hg,h.q.hv.2,uv,h.q.hX,z0x2,jetCost,z0x0]
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[d1x0,z0x0]
    ·rcases step53 r (129) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[d0x0,d3x0,ie,z0x0,ef,h.b0,cm,her,h.so,av,h.q.hX,z0x2,jetCost,h.q.ha]
      ·exfalso;linarith only[d0x0,d3x3,d3x1,hg,d2x0,d1x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[cm,h.q.he.2,d4x0,d3x0,h.b0,ef,d2x0,h.q.hX,z0x2,um,jetCost,z0x0]
       ·rcases splitGap53 h.q.hp (by decide) (64) with d5x0|d5x0
        ·exfalso;linarith only[d5x0,h.q.he.2,d2x0]
        ·linarith only[h.q.he.2,cm,ie,h.so,d3x0,h.b0,d5x0,h.q.hi,uv,h.q.hX,z0x2,jetCost,z0x0]
      ·linarith only[d3x0,h.so,av,d3x1,h.q.hv.2,h.b0,h.q.he.2,d0x0,un,h.q.hX,z0x2,jetCost,d1x0]
      ·linarith only[d0x0,d3x1,h.q.hv.2,d1x0,h.so,h.b0,av,h.q.he.2,un,h.q.hX,z0x2,jetCost,d3x0]
      ·linarith only[av,d1x0,h.q.he.2,d3x1,d0x0,h.b0,h.so,h.q.hv.2,un,h.q.hX,z0x2,jetCost,d3x0]
    ·linarith only[d0x0,av,ie,h.q.hi,hw,her,cm,h.q.he.2,un,h.q.hX,z0x2,jetCost,d1x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,cm,uv,h.q.hi,h.q.hX,z0x2,jetCost,z0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,uv,cm,h.q.hi,h.q.hX,z0x1,jetCost,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn3 g0x0
   simp only[JSpec72,dSpec] at eqn3
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,un,d0x0,hX,wax1,hg,d0x1]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,uv,d0x0,hX,wax1,hg,d0x1]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,un,d0x3,d0x0,wax1,hg,xmu3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,uv,d0x3,d0x0,wax1,hg,xmu3]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,un,d0x3,d1x0,wax1,hg,xmu3]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d0x2,h.q.hc,h.b0,h.q.he.2,un,d0x3,d2x0,wax1,wax0,av,hg]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x2,h.q.hc,h.b0,h.q.he.2,uv,d0x3,wax1,wax0,hg,d2x0]
    ·rcases nu3 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,un,d0x1,d0x2,wax1,wax0,hg,d2x0]
      ·linarith only[hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.hi,h.q.he.2,uv,d0x1,d0x2,wax1,wax0,h.so,hg]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.he.2,un,d0x1,d0x2,wax1,wax0,av,hg]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,uv,d0x1,d0x2,wax1,wax0,hg,d2x0]
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,un,wax3,wax2,d0x1,hg,d0x0]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,uv,wax3,wax2,d0x1,hg,d0x0]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,un,wax3,d0x0,d0x3,hg,xmu3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,uv,wax3,d0x0,d0x3,hg,xmu3]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,un,wax3,d1x0,d0x3,hg,xmu3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,uv,wax3,d1x0,d0x3,hg,xmu3]
    ·rcases nu3 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,un,d0x1,wax3,d0x2,wax0,hg,d2x0]
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.hi,h.q.he.2,uv,d0x1,wax3,d0x2,hg,wax0]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.he.2,un,d0x1,wax3,d0x2,wax0,av,hg]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,uv,d0x1,wax3,d0x2,wax0,hg,d2x0]
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,wax2,h.q.hc,h.b0,h.q.he.2,av,un,d0x1,d1x0,hg,d0x0,wax3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax2,h.q.hc,h.b0,h.q.he.2,uv,d0x1,d1x0,hg,d0x0,wax3]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,wax2,h.q.hc,h.b0,h.q.he.2,av,un,d0x3,d1x0,hg,d0x0,wax3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax2,h.q.hc,h.b0,h.q.he.2,uv,d0x3,d1x0,hg,d0x0,wax3]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,un,d0x3,d1x0,xmu3,hg,wax3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,uv,d0x3,d1x0,xmu3,hg,wax3]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,rv,d1x0,h.q.hc,h.b0,h.q.he.2,av,un,d0x2,xmu3,cm,wax3]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.he.2,un,d0x1,d0x2,wax0,av,hg,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,uv,d0x1,d0x2,wax0,hg,d2x0,wax3]
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,un,wax1,d0x1,hg,d0x0,wax2]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,uv,wax1,d0x1,hg,d0x0,wax2]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,un,wax1,d0x3,hg,d0x0,wax2]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,uv,wax1,d0x3,hg,d0x0,wax2]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,un,wax1,d0x3,hg,d0x0,wax2]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,uv,wax1,d0x3,hg,d0x0,wax2]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,rv,d1x0,h.q.hc,h.b0,h.q.he.2,av,un,d0x2,xmu3,cm,wax2]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.he.2,un,rv,d0x2,xmu,av,cm,wax2]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith only[h.q.hK,hk,h.q.hs,d3x0,g0x0,uk,wax1,d0x2,re,cm,wax2]
       ·have vr:=hv d3x0
        rcases nearDiv53 nuq3 with d4x0|⟨d4x0,d4x1⟩
        ·linarith only[h.so,hk,h.q.hv.2,d1x0,g0x0,h.b0,h.q.hi,h.q.he.2,uv,wax1,d0x2,d4x0,cm,wax2]
        ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
         ·linarith only[h.so,h.q.hv.2,hk,g0x0,h.b0,h.q.hi,h.q.he.2,uv,wax1,d0x2,d5x0,cm,d2x0,wax2]
         ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
          ·exfalso;linarith only[vr,h.q.he.2,d6x0]
          ·linarith only[d6x0,ie,h.q.hi,g0x0,h.b0,h.so,uv,wax1,d0x2,hk,cm,h.q.he.2,wax2]
  ·have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.hv.2,h.so,d0x0,av,h.b0,h.q.he.2,cm,un,y,hX,xmu3,y3,d1x0,g0x0]
    ·linarith only[cm,hk,h.q.hv.2,d1x0,d0x0,h.so,h.b0,h.q.hi,h.q.he.2,un,y,rv,xmu3,av,y3,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,h.q.hv.2,d0x0,d1x0,h.so,h.b0,h.q.hi,h.q.he.2,un,xmu3,y,av,y3,xmu,g0x0]
    ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.he.2,h.b0,cm,uv,y,rv,xmu3,re,y3,d1x0,g0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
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
  ·have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,dSpec] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (127) with d2x0|d2x0
      ·exfalso;linarith only[h.so,h.q.hv.1,h.q.hv.2,h.b0,h.q.ha,hg,d2x0,high.eq,wax0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
        ·exfalso;linarith only[d4x0,h.q.he.2,d2x0]
        ·exfalso;linarith only[h.q.hv.1,h.so,ie,h.b0,d4x0,hw,h.q.hv.2,wax0]
       ·exfalso;linarith only[h.so,h.b0,h.q.hv.2,d3x2,high.eq,hg,h.q.hv.1,hw,wax0]
     ·exfalso;linarith only[d1x3,d1x1,hg,high.eq,hw,wax0]
   ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨d0x0,d0x1⟩
    ·rcases step53 r (116) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 r (114) with d3x0|d3x0
       ·exfalso;linarith only[d3x0,high.eq,h.b0,h.q.hv.1,h.q.ha,h.q.hv.2,h.so,hg,wax0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases step53 k (69) with d5x0|d5x0
         ·exfalso;linarith only[h.b0,h.so,d5x0,d3x0,h.q.hv.1,h.q.hv.2,wax0]
         ·rcases step53 a (0) with d6x0|d6x0
          ·rcases step53 i (0) with d7x0|d7x0
           ·rcases splitGap53 h.q.hp (by decide) (57) with d8x0|d8x0
            ·exfalso;linarith only[hg,la,d8x0,h.q.hv.1,wax0,h.b0,h.q.ha,h.q.he.2,high.eq,d7x0]
            ·linarith only[h.q.he.1,wax0,av,h.q.hi,d8x0,g0x0,d2x0,d6x0,high.eq,h.q.hX,wax1,cm,d0x1]
           ·linarith only[d7x0,av,d2x0,wax0,g0x0,d3x0,d5x0,cm,high.eq,h.q.hX,wax1,h.q.he.2,d0x1]
          ·rcases step53 r (115) with d7x0|d7x0
           ·exfalso;linarith only[d7x0,wax0,d6x0,hg,high.eq,d5x0]
           ·rcases splitGap53 h.q.hp (by decide) (57) with d8x0|d8x0
            ·exfalso;linarith only[d8x0,d7x0,h.q.he.2]
            ·linarith only[d8x0,d4x0,d7x0,wax0,g0x0,h.b0,d2x0,cm,h.q.hX,wax1,h.so,d0x1]
        ·exfalso;linarith only[h.q.hv.2,h.so,d1x0,h.q.hv.1,wax0,h.b0,d4x2,hg,high.eq]
      ·exfalso;linarith only[high.eq,d2x1,d2x3,d1x0,hg,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[cm,um,d1x0,g0x0,h.b0,d2x0,wax0,h.q.hX,wax1,h.so,h.q.he.2,d0x1]
      ·linarith only[cm,d1x0,h.q.hi,uv,h.q.he.2,g0x0,wax0,high.eq,h.q.hX,wax1,d2x1,ie,d0x1]
   ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·rcases splitGap53 h.q.hp (by decide) (51) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (50) with d3x0|d3x0
       ·exfalso;linarith only[h.b0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,d3x0,h.q.he.2,hg,wax0]
       ·linarith only[d3x0,high.eq,h.b0,h.q.ha,cm,g0x0,d2x0,ie,d0x3,h.so,wax2,wax3,av,wax0]
      ·exfalso;linarith only[d2x3,high.eq,d2x1,h.q.he.2,d1x0,hg,wax0]
     ·linarith only[d1x0,h.so,h.q.hv.2,g0x0,h.b0,cm,d0x3,h.q.hi,ie,wax2,wax3,uv,wax0]
   ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·linarith only[h.so,av,h.q.hv.2,high.eq,h.q.hc,h.b0,hg,h.q.he.2,un,wax1,wax2,d0x2,wax0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extraJ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
       ·exfalso;linarith only[d1x0,d2x0]
       ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
        ·linarith only[ie,cm,high.eq,d3x0,g0x0,lm,high.w2,av,h.q.he.2,h.q.hX,y7,d0x1,wax0]
        ·exfalso;linarith only[d3x4,d1x0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·linarith only[high.eq,d2x0,d1x1,lm,h.q.hv.2,g0x0,cm,h.q.ha,av,h.q.hX,y7,d0x1,wax0]
       ·linarith only[high.eq,high.w2,h.q.hi,d2x0,g0x0,cm,h.q.he.2,uv,h.q.hX,y7,d2x1,d0x1,wax0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·linarith only[cm,h.q.ha,lm,g0x0,h.q.he.2,d1x1,d2x0,d1x0,ut,h.q.hX,y7,high.eq,d0x1,wax0]
       ·exfalso;linarith only[h.q.hi,d1x2,high.w2,h.q.he.2,d2x0,d2x1]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·linarith only[h.q.he.2,d2x0,high.eq,lm,g0x0,d1x1,cm,d1x0,ut,h.q.hX,y7,ie,d0x1,wax0]
       ·exfalso;linarith only[d2x0,d1x1,high.w2,ie,d2x1]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·linarith only[h.q.he.2,cm,d1x1,d2x0,g0x0,high.eq,lm,d1x0,ut,h.q.hX,y7,ie,d0x1,wax0]
       ·exfalso;linarith only[d2x0,d1x1,high.w2,ie,d2x1]
    ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d0x0,d0x1⟩
     ·linarith only[ge8,h.q.he.2,h.q.hv.2,h.q.hi,g0x0,high.w5,cm,high.w2,h.q.hX,wax1,uv,d0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,h.q.hv.2,g0x1,d0x0,h.b0,h.q.he.2,h.so,un,h.q.hX,y,y3,g0x0]
   ·linarith only[h.so,av,g0x1,high.eq,h.q.hv.2,h.b0,g0x0,h.q.he.2,un,h.q.hX,y,y3,d0x0]
   ·linarith only[d0x0,h.q.hi,h.q.hv.2,g0x1,h.q.he.2,high.w5,g0x0,high.w2,h.q.hX,y,uv,y3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,h.q.hv.2,d0x0,high.eq,h.b0,h.q.he.2,h.so,un,h.q.hX,y,y3,g0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with d2x0|d2x0
     ·exfalso;linarith only[h.q.he.2,h.q.hv.2,d2x0,h.q.ha,lm,g0x0,h.q.hv.1]
     ·linarith only[g0x0,h.so,d1x0,ie,high.eq,d2x0,h.b0,cm,h.q.he.1,av,d0x2,y,y3,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (128) with d2x0|d2x0
     ·exfalso;linarith only[d2x0,h.q.hv.2,d1x1,high.eq,d1x0,h.q.he.2,g0x0,high.w2]
     ·linarith only[d2x0,g0x1,h.q.hv.2,high.eq,g0x0,ie,h.q.hi,uv,d0x2,y,d1x1,y3,d0x0]
   ·linarith only[d0x0,g0x0,h.q.hi,h.q.hv.2,h.q.he.2,high.w5,cm,high.w2,h.q.hX,y,uv,y3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   linarith only[av,high.eq,h.q.hv.2,high.w2,g0x1,h.b0,h.q.he.2,h.so,un,h.q.hX,y,y3,cm]
theorem JoinG73p128x353jskipd:JRules72 .d .skip 128 ⟨463296,463296,-1131904,270176,295776,-565952,-193120,0,31497,0,0,51328,-125975,0,0,14206,8845⟩ 0 1876:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,dSpec] at jetCost
  have cashZ : 0<z ∨ 4*(k-r+w)≤ -3*128 ∨ (4*(k-r+w)= -2*128 ∧ 4*128≤yJ) ∨ (4*(k-r+w)= -128 ∧ 2*128≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     clear * - hh hb0
     omega
    have:=h.cz
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases (Narrow73.zero0 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,z0x2,z0x3,d0x3]
   ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,z0x2,z0x3,d0x4]
  ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·linarith only[h.pay.pole.1,ezr,h.q.hc,erz,un,h.q.hX,z0x1,d0x1,z0x0]
   ·linarith only[h.pay.pole.1,ezr,h.q.hc,erz,un,h.q.hX,z0x1,d0x2,z0x0]
  ·rcases (Narrow73.zero2 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·linarith only[h.pay.pole.1,ezr,h.q.hc,erz,un,h.q.hX,z0x1,d0x1,z0x0]
  ·rcases (Narrow73.zero3 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·linarith only[h.pay.pole.1,ezr,h.q.hc,erz,un,h.q.hX,z0x1,d0x1,z0x0]
  ·rcases (Narrow73.zero4 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.he.2,ez,kwz,h.q.hc,h.q.hi,kz,ut,d0x1,z0x1,d0x2,z0x0]
   ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,ut,h.q.he.2,h.q.hX,z0x1,d0x2,z0x0]
   ·linarith only[h.q.he.2,ez,kwz,h.q.hc,h.q.hi,kz,ut,h.q.hX,z0x1,d0x1,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,dSpec] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hi,d0x0,h.q.he.2,h.q.hK,h.so,h.q.hc,h.b0,h.q.hv.2,ut,h.q.hX,z0x1,jetCost,hg]
   ·linarith only[z0x0,d0x0,h.q.he.2,h.so,h.q.hc,h.b0,h.q.hv.2,av,h.pay.pole.1,un,h.q.hX,z0x1,jetCost,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,d0x0,ut,h.q.hX,z0x1,jetCost,hg]
   ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.2,h.q.hc,h.b0,av,d0x0,h.pay.pole.1,un,h.q.hX,z0x1,jetCost,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,d0x0,h.q.he.2,h.q.hi,h.q.hc,h.b0,hg,h.q.hv.2,ut,h.q.hX,z0x2,jetCost,z0x0]
   ·rcases id hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[d1x0,z0x0]
    ·rcases step53 r (129) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases step53 k (64) with d5x0|d5x0
        ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
          ·rcases step53 i (0) with d8x0|d8x0
           ·linarith only[her,h.b0,ef,d8x0,d4x0,cm,d3x0,d5x0,ut,h.q.hX,z0x2,jetCost,z0x0]
           ·linarith only[h.q.he.2,d3x0,hw,her,d8x0,d4x0,cm,ut,h.q.hX,z0x2,jetCost,z0x0]
          ·rcases step53 i (0) with d8x0|d8x0
           ·exfalso;linarith only[d7x0,h.q.hv.1,d0x0,d8x0,d5x0,h.b0,hg,h.so,ya,z0x0]
           ·linarith only[cm,d3x0,her,d8x0,d4x0,hw,ut,h.q.hX,z0x2,h.q.he.2,jetCost,z0x0]
         ·exfalso;linarith only[d0x0,d6x2,hw,hg,d2x0]
        ·linarith only[d3x0,her,h.q.hi,d4x0,h.q.he.2,cm,d5x0,ut,h.q.hX,z0x2,jetCost,d1x0]
       ·exfalso;linarith only[d4x0,gr,d2x0]
       ·exfalso;linarith only[gr,d2x0,d4x0]
       ·exfalso;linarith only[gr,d2x0,d4x0]
      ·exfalso;linarith only[d0x0,d3x3,d3x1,hg,d2x0,d1x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.fix with d5x0|⟨d5x0,d5x1,d5x2⟩
        ·rcases splitGap53 h.q.hp (by decide) (64) with d6x0|d6x0
         ·exfalso;linarith only[d6x0,h.q.he.2,d2x0]
         ·linarith only[cm,d6x0,d4x0,h.so,d3x0,h.b0,ut,h.q.hX,z0x2,h.q.he.2,jetCost,z0x0]
        ·rcases splitGap53 h.q.hp (by decide) (64) with d6x0|d6x0
         ·exfalso;linarith only[h.q.he.2,d2x0,d6x0]
         ·linarith only[cm,d4x0,h.q.he.2,d6x0,d5x0,d3x0,h.b0,h.so,h.q.hX,z0x2,um,jetCost,z0x0]
       ·rcases splitGap53 h.q.hp (by decide) (64) with d5x0|d5x0
        ·exfalso;linarith only[d5x0,h.q.he.2,d2x0]
        ·rcases step53 k (66) with d6x0|d6x0
         ·exfalso;linarith only[ie,h.q.hi,d6x0,d4x3,d5x0,d4x0,z0x0]
         ·linarith only[h.q.he.2,cm,ie,d6x0,d3x0,d5x0,h.q.hi,ut,h.q.hX,z0x2,jetCost,d1x0]
      ·linarith only[d3x0,h.so,av,d3x1,h.q.hv.2,h.b0,h.q.he.2,d0x0,h.pay.pole.1,un,h.q.hX,z0x2,jetCost,d1x0]
      ·linarith only[d0x0,d3x1,h.q.hv.2,d1x0,h.so,h.b0,av,h.q.he.2,h.pay.pole.1,un,h.q.hX,z0x2,jetCost,d3x0]
      ·linarith only[av,d1x0,h.q.he.2,d3x1,d0x0,h.b0,h.so,h.q.hv.2,h.pay.pole.1,un,h.q.hX,z0x2,jetCost,d3x0]
    ·linarith only[d0x0,av,ie,h.q.hi,hw,her,cm,h.q.he.2,h.pay.pole.1,un,h.q.hX,z0x2,jetCost,d1x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,ut,cm,h.q.hi,h.q.hX,z0x2,jetCost,z0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,cm,h.q.hi,ut,h.q.hX,z0x1,jetCost,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn3 g0x0
   simp only[JSpec72,dSpec] at eqn3
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d0x0,hX,wax1,hg,d0x1]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,ut,d0x0,hX,wax1,hg,d0x1]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d0x3,d0x0,wax1,hg,xmu3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,ut,d0x3,d0x0,wax1,hg,xmu3]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d0x3,d1x0,wax1,hg,xmu3]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d0x2,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,un,d0x3,d2x0,wax1,wax0,av,hg]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x2,h.q.hc,h.b0,h.q.he.2,ut,d0x3,wax1,wax0,hg,d2x0]
    ·rcases nu3 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d0x1,d0x2,wax1,wax0,hg,d2x0]
      ·linarith only[hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.hi,h.q.he.2,ut,d0x1,d0x2,wax1,wax0,h.so,hg]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,un,d0x1,d0x2,wax1,wax0,av,hg]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,ut,d0x1,d0x2,wax1,wax0,hg,d2x0]
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,wax2,d0x1,hg,d0x0]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,ut,wax3,wax2,d0x1,hg,d0x0]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d0x0,d0x3,hg,xmu3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,ut,wax3,d0x0,d0x3,hg,xmu3]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d1x0,d0x3,hg,xmu3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,ut,wax3,d1x0,d0x3,hg,xmu3]
    ·rcases nu3 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d0x1,wax3,d0x2,wax0,hg,d2x0]
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.hi,h.q.he.2,ut,d0x1,wax3,d0x2,hg,wax0]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,un,d0x1,wax3,d0x2,wax0,av,hg]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,ut,d0x1,wax3,d0x2,wax0,hg,d2x0]
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,wax2,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d0x1,d1x0,hg,d0x0,wax3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax2,h.q.hc,h.b0,h.q.he.2,ut,d0x1,d1x0,hg,d0x0,wax3]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,wax2,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d0x3,d1x0,hg,d0x0,wax3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax2,h.q.hc,h.b0,h.q.he.2,ut,d0x3,d1x0,hg,d0x0,wax3]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d0x3,d1x0,xmu3,hg,wax3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,ut,d0x3,d1x0,xmu3,hg,wax3]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,rv,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d0x2,xmu3,cm,wax3]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,un,d0x1,d0x2,wax0,av,hg,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,ut,d0x1,d0x2,wax0,hg,d2x0,wax3]
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax1,d0x1,hg,d0x0,wax2]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,ut,wax1,d0x1,hg,d0x0,wax2]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax1,d0x3,hg,d0x0,wax2]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,ut,wax1,d0x3,hg,d0x0,wax2]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax1,d0x3,hg,d0x0,wax2]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,ut,wax1,d0x3,hg,d0x0,wax2]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,rv,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d0x2,xmu3,cm,wax2]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,un,rv,d0x2,xmu,av,cm,wax2]
      ·rcases nearDiv53 nuq3 with d3x0|⟨d3x0,d3x1⟩
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,g0x0,h.b0,h.q.he.2,ut,wax1,d0x2,d3x0,cm,wax2]
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
         ·linarith only[h.so,h.q.he.2,d4x0,hk,g0x0,h.b0,h.q.hv.2,ut,wax1,d0x2,d5x0,cm,d2x0,wax2]
         ·rcases step53 k (0) with d6x0|d6x0
          ·rcases step53 i (0) with d7x0|d7x0
           ·linarith only[re,h.q.hv.1,d7x0,hk,g0x0,h.b0,h.so,ut,wax1,d0x2,cm,d6x0,wax2]
           ·rcases step53 k (-1) with d8x0|d8x0
            ·exfalso;linarith only[hk,re,h.q.hv.2,ie,h.b0,d8x0,h.so,h.q.hv.1]
            ·linarith only[d8x0,re,ie,g0x0,hk,ut,wax1,d0x2,d7x0,cm,h.q.he.2,wax2]
          ·linarith only[hk,re,d4x0,g0x0,h.q.hi,ut,wax1,d0x2,d6x0,cm,h.q.he.2,wax2]
        ·have vr:=hv d4x0
         rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
         ·linarith only[h.so,h.q.hv.2,hk,g0x0,h.b0,h.q.hi,h.q.he.2,ut,wax1,d0x2,d5x0,cm,d2x0,wax2]
         ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
          ·exfalso;linarith only[vr,h.q.he.2,d6x0]
          ·rcases step53 k (2) with d7x0|d7x0
           ·exfalso;linarith only[d4x3,d6x0,d7x0,h.q.hi,ie,hk,d4x0]
           ·linarith only[d6x0,h.q.he.2,g0x0,hk,d4x0,h.q.hi,wax1,d0x2,d7x0,cm,ut,wax2]
  ·have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.hv.2,h.so,d0x0,av,h.b0,h.q.he.2,cm,h.pay.pole.1,un,y,hX,xmu3,y3,d1x0,g0x0]
    ·linarith only[cm,hk,h.q.hv.2,d1x0,d0x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,y,rv,xmu3,av,y3,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,h.q.hv.2,d0x0,d1x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,xmu3,y,av,y3,xmu,g0x0]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.he.2,h.b0,cm,ut,y,rv,xmu3,y3,d1x0,g0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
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
  ·have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,dSpec] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (127) with d2x0|d2x0
      ·exfalso;linarith only[h.so,h.q.hv.1,h.q.hv.2,h.b0,h.q.ha,hg,d2x0,high.eq,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
       ·exfalso;linarith only[d3x0,h.q.he.2,d2x0]
       ·exfalso;linarith only[h.q.hv.1,h.so,ie,h.b0,d3x0,hw,h.q.hv.2,wax0]
     ·exfalso;linarith only[d1x3,d1x1,hg,high.eq,hw,wax0]
   ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨d0x0,d0x1⟩
    ·rcases step53 r (116) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 r (114) with d3x0|d3x0
       ·exfalso;linarith only[d3x0,high.eq,h.b0,h.q.hv.1,h.q.ha,h.q.hv.2,h.so,hg,wax0]
       ·rcases step53 k (69) with d4x0|d4x0
        ·exfalso;linarith only[h.b0,h.so,d4x0,d3x0,h.q.hv.1,h.q.hv.2,wax0]
        ·rcases step53 a (0) with d5x0|d5x0
         ·rcases step53 i (0) with d6x0|d6x0
          ·rcases step53 r (115) with d7x0|d7x0
           ·exfalso;linarith only[d7x0,d6x0,wax0,h.b0,h.q.hv.1,h.q.ha,hg,high.eq,h.so]
           ·linarith only[h.q.hi,d7x0,h.q.he.2,g0x0,d2x0,d5x0,wax0,high.eq,ut,h.q.hX,wax1,cm,d0x1]
          ·linarith only[d6x0,d2x0,wax0,g0x0,d3x0,d4x0,cm,ut,h.q.hX,wax1,h.q.he.2,d0x1]
         ·rcases step53 r (115) with d6x0|d6x0
          ·exfalso;linarith only[d6x0,wax0,d5x0,hg,high.eq,d4x0]
          ·rcases h.highCash64 high with ⟨d7x0,d7x1⟩|d7x0|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩
           ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
            ·linarith only[d8x0,d6x0,h.b0,d2x0,g0x0,d7x0,h.q.he.2,cm,h.q.hX,wax1,h.so,wax0,d0x1]
            ·exfalso;linarith only[d8x2,d4x0,d1x0,hg,high.eq,wax0]
           ·linarith only[h.q.hi,d6x0,wax0,g0x0,d2x0,cm,high.eq,ut,h.q.hX,wax1,d7x0,h.q.he.2,d0x1]
           ·rcases splitGap53 h.q.hp (by decide) (57) with d8x0|d8x0
            ·exfalso;linarith only[h.q.he.2,d8x0,d6x0]
            ·exfalso;linarith only[wax0,ie,h.so,d1x0,h.b0,high.eq,hg,d8x0,h.q.hv.1,d7x1]
           ·exfalso;linarith only[h.so,high.eq,h.q.he.2,h.b0,d7x2,hg,h.q.hv.1,d1x0,wax0]
      ·exfalso;linarith only[high.eq,d2x1,d2x3,d1x0,hg,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[cm,d1x0,g0x0,h.b0,d2x0,wax0,ut,h.q.hX,wax1,h.so,h.q.he.2,d0x1]
      ·linarith only[cm,d1x0,h.q.hi,h.q.he.2,g0x0,wax0,high.eq,ut,h.q.hX,wax1,d2x1,ie,d0x1]
   ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·rcases splitGap53 h.q.hp (by decide) (51) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (50) with d3x0|d3x0
       ·exfalso;linarith only[h.b0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,d3x0,h.q.he.2,hg,wax0]
       ·linarith only[d3x0,h.b0,h.q.he.2,cm,g0x0,d2x0,d0x3,h.so,ut,wax2,wax3,wax0]
      ·exfalso;linarith only[d2x3,high.eq,d2x1,h.q.he.2,d1x0,hg,wax0]
     ·linarith only[d1x0,h.so,h.q.hv.2,g0x0,h.b0,cm,d0x3,h.q.hi,h.q.he.2,ut,wax2,wax3,wax0]
   ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·linarith only[h.so,av,h.q.hv.2,high.eq,h.q.hc,h.b0,hg,h.q.he.2,h.pay.pole.1,un,wax1,wax2,d0x2,wax0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extraJ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·exfalso;linarith only[d0x0,wax0]
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·linarith only[av,h.q.hv.2,high.w2,h.q.he.2,g0x0,lm,cm,high.eq,d1x0,d2x0,h.q.hX,y7,d0x1,wax0]
       ·exfalso;linarith only[d1x0,d2x4]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·linarith only[high.eq,d2x0,h.q.ha,lm,h.q.hv.2,g0x0,cm,h.q.he.2,ut,h.q.hX,y7,d0x1,wax0]
       ·linarith only[high.eq,high.w2,h.q.hi,d2x0,g0x0,cm,h.q.he.2,ut,h.q.hX,y7,d2x1,d0x1,wax0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·linarith only[cm,h.q.ha,lm,g0x0,h.q.he.2,d1x1,d2x0,ut,h.q.hX,y7,high.eq,d0x1,wax0]
       ·exfalso;linarith only[h.q.hi,d1x2,high.w2,h.q.he.2,d2x0,d2x1]
      ·linarith only[h.q.he.2,d1x2,high.eq,lm,g0x0,d1x1,cm,ut,h.q.hX,y7,ie,d0x1,wax0]
      ·linarith only[h.q.he.2,cm,d1x1,d1x2,g0x0,high.eq,lm,ut,h.q.hX,y7,ie,d0x1,wax0]
    ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d0x0,d0x1⟩
     ·linarith only[ge8,h.q.he.2,h.q.hv.2,h.q.hi,g0x0,high.w5,cm,high.w2,ut,h.q.hX,wax1,d0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,h.q.hv.2,g0x1,d0x0,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hX,y,y3,g0x0]
   ·linarith only[h.so,av,g0x1,high.eq,h.q.hv.2,h.b0,g0x0,h.q.he.2,h.pay.pole.1,un,h.q.hX,y,y3,d0x0]
   ·linarith only[d0x0,h.q.hi,h.q.hv.2,g0x1,h.q.he.2,high.w5,g0x0,high.w2,ut,h.q.hX,y,y3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,h.q.hv.2,d0x0,high.eq,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hX,y,y3,g0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with d2x0|d2x0
     ·exfalso;linarith only[h.q.he.2,h.q.hv.2,d2x0,h.q.ha,lm,g0x0,h.q.hv.1]
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exfalso;linarith only[d3x0,d5x0,d4x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·linarith only[ay,d5x0,d6x0,high.eq,d2x0,g0x0,h.b0,h.q.hi,d1x0,h.so,d0x2,y,cm,y3,d0x0]
         ·rcases step53 i (0) with d7x0|d7x0
          ·rcases step53 k (256) with d8x0|d8x0
           ·exfalso;linarith only[d7x0,ya,h.so,d8x0,h.q.hv.1,h.b0,high.eq,g0x0,d6x0,d0x0]
           ·linarith only[d8x0,d5x0,h.q.he.2,high.eq,h.q.hi,g0x1,d1x0,cm,d6x0,ya,d0x2,y,y3,d0x0]
          ·rcases step53 k (255) with d8x0|d8x0
           ·exfalso;linarith only[h.q.hv.1,high.eq,h.q.hv.2,d8x0,g0x0,lm,ie,d0x0]
           ·linarith only[d2x0,d5x0,h.q.he.2,g0x0,h.q.hv.2,cm,d8x0,d0x2,y,d7x0,y3,d0x0]
       ·rcases step53 k (255) with d5x0|d5x0
        ·exfalso;linarith only[ie,d4x2,h.q.hv.2,lm,h.so,h.b0,high.eq,h.q.hv.1,d5x0,d0x0]
        ·rcases step53 r (257) with d6x0|d6x0
         ·exfalso;linarith only[d5x0,d4x2,high.eq,d6x0,g0x0,d0x0]
         ·rcases splitGap53 h.q.hp (by decide) (128) with d7x0|d7x0
          ·exfalso;linarith only[h.q.he.2,d6x0,d7x0]
          ·linarith only[g0x0,d7x0,h.b0,d3x0,uv,h.q.he.2,cm,h.so,d0x2,y,d4x0,y3,d0x0]
      ·rcases h.mains60 high with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exfalso;linarith only[d4x0,d6x0,d5x0]
         ·linarith only[d6x0,high.eq,d1x0,d2x0,g0x0,h.b0,h.q.hi,cm,h.so,d0x2,y,d3x0,y3,d0x0]
        ·exfalso;linarith only[d5x2,d3x0]
       ·rcases step53 r (256) with d5x0|d5x0
        ·linarith only[ie,cm,av,h.q.ha,d2x0,high.eq,h.b0,h.so,d5x0,h.pay.pole.1,d1x0,d0x2,y,y3,d0x0]
        ·linarith only[d2x0,g0x0,h.q.hi,ut,high.eq,cm,d5x0,d1x0,d0x2,y,d3x0,y3,d0x0]
       ·rcases step53 k (256) with d5x0|d5x0
        ·exfalso;linarith only[h.so,high.eq,d5x0,d2x0,d4x1,lm,g0x0,h.b0,d3x0,d0x0]
        ·linarith only[g0x0,h.q.he.2,d5x0,d0x0,d1x0,cm,h.q.hi,ut,d0x2,y,y3,d2x0]
       ·exfalso;linarith only[h.q.hv.1,lm,ie,high.eq,d4x1,d3x0]
       ·exfalso;linarith only[h.q.hv.1,high.eq,ie,d4x1,lm,d3x0]
      ·linarith only[d3x2,g0x0,d3x1,h.q.hv.2,high.eq,cm,d1x0,ut,d0x2,y,ie,y3,d0x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[d4x0,d3x1,ay]
       ·rcases step53 i (0) with d5x0|d5x0
        ·rcases step53 k (256) with d6x0|d6x0
         ·exfalso;linarith only[h.so,d5x0,h.q.hv.1,d3x1,h.b0,d0x0,g0x0,high.eq,d6x0]
         ·linarith only[h.q.he.2,high.eq,d6x0,g0x1,d3x1,d1x0,cm,ut,d0x2,y,h.q.hi,y3,d0x0]
        ·rcases step53 k (255) with d6x0|d6x0
         ·exfalso;linarith only[lm,high.eq,ie,h.q.hv.2,d0x0,h.q.hv.1,g0x0,d6x0]
         ·linarith only[d1x0,d2x0,g0x0,h.q.he.2,d6x0,cm,ut,d0x2,y,d5x0,y3,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (128) with d2x0|d2x0
     ·exfalso;linarith only[d2x0,h.q.hv.2,d1x1,high.eq,d1x0,h.q.he.2,g0x0,high.w2]
     ·linarith only[d2x0,g0x1,h.q.hv.2,high.eq,g0x0,ie,h.q.hi,ut,d0x2,y,d1x1,y3,d0x0]
   ·linarith only[d0x0,g0x0,h.q.hi,h.q.hv.2,h.q.he.2,high.w5,cm,high.w2,ut,h.q.hX,y,y3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   linarith only[av,high.eq,h.q.hv.2,high.w2,g0x1,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hX,y,y3,cm]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

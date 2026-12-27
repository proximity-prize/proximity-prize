import ProximityPrize.SubmissionBinaryLower.Narrow73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false

set_option linter.all false
section ProofsTrialPrice73
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payTrial32x73:TrialRules73 .skip 32 ⟨10471424,10471424,-26581760,6355916,6934964,-13290880,-4115508,0,2941961,10465536,0,27219722240,-3681406,1069804,519175,0,0⟩ 0 534902:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,trialSpec73] at jetCost
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases (Narrow73.zero0 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,h.cz,z0x1,d0x3]
   ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,z0x1,d0x4,d0x3]
  ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·linarith only[erz,h.q.hc,ezr,h.pay.pole.1,un,h.cz,h.q.hL,d0x1,z0x0]
   ·linarith only[d0x1,erz,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,d0x2,z0x0]
  ·rcases (Narrow73.zero2 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·linarith only[ezr,h.q.hc,erz,h.pay.pole.1,un,h.cz,h.q.hL,d0x1,z0x0]
  ·rcases (Narrow73.zero3 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·linarith only[ezr,h.q.hc,erz,h.pay.pole.1,un,h.cz,h.q.hL,d0x1,z0x0]
  ·rcases (Narrow73.zero4 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
    ·linarith only[d1x0,h.q.hv.1,kwz,ez,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[h.q.he.2,d1x0,d2x0,h.q.hc,h.b0,d3x0,h.so,uk,h.cz,h.q.hL,d0x2,z0x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·linarith only[h.so,ay,d1x0,d2x0,h.q.hc,h.b0,d3x1,h.q.hi,h.pay.pole.1,ut,h.cz,h.q.hL,d4x0,d0x2,d0x0]
       ·rcases step53 k (0) with d5x0|d5x0
        ·rcases step53 r (8) with d6x0|d6x0
         ·linarith only[d1x0,d6x0,h.q.hc,d2x0,h.pay.pole.1,ut,h.cz,h.q.hL,kz,d0x2,z0x0]
         ·linarith only[h.q.hv.1,h.so,ez,d6x0,h.q.hc,h.b0,d5x0,h.pay.pole.1,ut,h.cz,h.q.hL,d0x2,d0x0]
        ·linarith only[h.q.hi,d1x0,h.q.hc,d5x0,d2x0,h.pay.pole.1,ut,h.cz,h.q.hL,ez,d0x2,z0x0]
      ·linarith only[h.q.he.2,d3x1,h.q.hc,h.b0,d3x2,h.so,h.pay.pole.1,ut,h.cz,h.q.hL,d2x0,d0x2,z0x0]
      ·linarith only[d3x1,h.q.he.2,h.so,h.q.hc,h.b0,d3x2,h.pay.pole.1,ut,h.cz,h.q.hL,d2x0,d0x2,z0x0]
      ·linarith only[h.q.he.2,d3x1,h.q.hc,h.b0,d3x2,h.so,h.pay.pole.1,ut,h.cz,h.q.hL,d2x0,d0x2,z0x0]
      ·linarith only[h.q.he.2,h.so,ez,d3x1,h.q.hc,h.b0,d3x2,h.pay.pole.1,ut,h.cz,h.q.hL,h.q.hi,d0x2,z0x0]
      ·linarith only[h.q.he.2,h.so,ez,d3x1,h.q.hc,h.b0,d3x2,h.pay.pole.1,ut,h.cz,h.q.hL,h.q.hi,d0x2,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,kz,ve,h.q.hc,d2x0,h.q.hv.2,h.pay.pole.1,ut,h.cz,h.q.hL,d0x2,z0x0]
      ·linarith only[h.q.hv.2,d3x1,kz,h.q.hi,h.q.hc,ve,h.pay.pole.1,ut,h.cz,h.q.hL,d0x2,z0x0]
   ·linarith only[d0x1,h.so,h.q.he.2,kwz,ez,h.q.hc,h.b0,h.q.hi,h.pay.pole.1,ut,h.q.hL,d0x2,z0x0]
   ·linarith only[ez,kwz,h.q.he.2,h.q.hc,h.q.hi,kz,h.pay.pole.1,ut,h.cz,h.q.hL,d0x1,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[trialSpec73] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.he.2,h.b0,z0x0,ie,her,gr,h.q.hi,h.so,h.pay.pole.1,ut,h.cz,h.q.hL,jetCost,cm]
  ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,her,gr,h.b0,ie,h.pay.pole.1,ut,h.cz,h.q.hL,jetCost,cm]
  ·linarith only[h.so,ie,h.q.he.2,her,gr,h.b0,cm,h.q.hi,h.pay.pole.1,ut,h.cz,h.q.hL,jetCost,ef]
  ·linarith only[hw,ie,h.q.he.2,her,gr,ut,cm,h.pay.pole.1,h.q.hi,h.cz,h.q.hL,jetCost,z0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,h.pay.pole.1,cm,h.q.hi,ut,h.cz,h.q.hL,jetCost,z0x0]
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
   simp only[trialSpec73] at eqn3
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,d0x0,d0x1,lmu3,hg]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,d0x0,d0x1,lmu3,hg]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,d0x0,d0x3,d0x1]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,hg,d0x0,d0x3,d0x1]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,d1x0,d0x3,lmu3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,hg,d1x0,d0x3,lmu3]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,rv,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,d0x2,hg,lmu3]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,h.cz,d0x2,wax0,hg,d0x0]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,d0x2,wax0,hg,d2x0,d0x0]
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,d0x1,d0x0,wax1]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,hg,d0x1,d0x0,wax1]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,d0x0,hg,d0x3,wax1]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,d0x0,hg,d0x3,wax1]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,d1x0,hg,d0x3,lmu3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,d1x0,hg,d0x3,lmu3]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,rv,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,d0x2,hg,lmu3]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,h.cz,d0x2,hg,wax0,d0x0]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,d0x2,hg,wax0,d2x0,d0x0]
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,d1x0,wax1,d0x1,d0x0]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,hg,d1x0,wax1,d0x1,d0x0]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,d1x0,wax1,d0x3,d0x0]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,hg,d1x0,wax1,d0x3,d0x0]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,d1x0,d0x3,lmu3]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,hg,d1x0,d0x3,lmu3]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,rv,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,d0x2,hg,lmu3]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,h.cz,d0x2,d0x0,wax0,hg]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,d0x2,d0x0,wax0,hg,d2x0]
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,wax0,d0x1,d0x0]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,hg,wax0,d0x1,d0x0]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,wax0,d0x3,d0x0]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,hg,wax0,d0x3,d0x0]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,hg,wax0,d0x3,d0x0]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,hg,wax0,d0x3,d0x0]
    ·rcases nu3 with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,rv,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.cz,d0x2,hg,lmu3]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,h.cz,rv,d0x2,lmu,hg]
      ·rcases nearDiv53 nuq3 with d3x0|⟨d3x0,d3x1⟩
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,g0x0,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,d0x2,wax0,d3x0,cm]
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·linarith only[re,d4x0,hk,g0x0,h.q.hK,h.q.hs,h.pay.pole.1,ut,h.cz,d0x2,wax0,cm]
        ·have vr:=hv d4x0
         rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
         ·linarith only[h.so,h.q.hv.2,hk,g0x0,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,ut,h.cz,d0x2,wax0,d5x0,cm,d2x0]
         ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
          ·linarith only[vr,h.q.he.2,d6x0]
          ·linarith only[d6x0,ie,h.q.hi,g0x0,h.b0,h.so,h.pay.pole.1,ut,h.cz,d0x2,wax0,hk,cm,h.q.he.2]
  ·have y3:=rest3 (by omega)
   simp only[trialSpec73] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·linarith only[hk,h.q.hv.2,h.so,rv,d0x0,av,h.b0,h.q.he.2,cm,h.pay.pole.1,un,h.cz,y3,lmu3,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,h.q.hv.2,rv,d1x0,h.so,h.b0,h.q.he.2,h.pay.pole.1,un,h.cz,lmu,av,y3,g0x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[d2x0,g0x0]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.he.2,h.b0,d2x1,h.pay.pole.1,ut,h.cz,rv,lmu3,y3,g0x0]
     ·rcases nearDiv53 nuq3 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.so,d2x1,h.q.hv.2,h.q.hi,d0x0,hk,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,d3x0,lmu3,y3,d2x0]
      ·rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.so,d3x0,h.q.hv.2,h.q.hi,d2x1,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,hk,d4x0,y3,d1x0,d2x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·linarith only[d3x0,re,d5x0,h.q.hK,h.q.hs,h.pay.pole.1,ut,h.cz,d2x1,y3,hk,d2x0]
        ·have vr:=hv d5x0
         rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·linarith only[vr,h.q.he.2,d6x0]
         ·linarith only[d3x0,d6x0,ie,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,h.cz,hk,d2x1,y3,h.q.he.2,d2x0]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x1,d0x0,h.b0,h.q.he.2,h.pay.pole.1,ut,h.cz,rv,lmu3,y3,cm]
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
   simp only[Main,trialSpec73] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·linarith only[h.q.hv.1,hw,h.q.hv.2,h.q.ha,h.so,h.b0,wax0,high.eq,hg]
   ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·linarith only[high.eq,h.so,av,h.q.hv.2,un,h.q.hc,h.b0,h.pay.pole.1,hg,la,h.cz,wax1,d0x2,wax0]
   ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨d0x0,d0x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (14) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (13) with d3x0|d3x0
       ·linarith only[d3x0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,h.b0,h.q.he.2,hg,wax0]
       ·rcases step53 r (28) with d4x0|d4x0
        ·linarith only[h.q.hv.1,high.eq,d3x0,h.q.ha,ie,h.so,hg,d4x0,h.b0,wax0]
        ·rcases step53 k (17) with d5x0|d5x0
         ·rcases step53 i (0) with d6x0|d6x0
          ·linarith only[d6x0,h.q.hv.1,h.so,d5x0,d4x0,h.b0,wax0]
          ·rcases h.highCash64 high with ⟨d7x0,d7x1⟩|d7x0|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩
           ·linarith only[h.q.hv.2,h.so,d6x0,av,d3x0,h.q.hc,d7x0,cm,ie,h.b0,h.cz,h.q.hL,high.eq,d0x1,wax0]
           ·linarith only[h.q.hv.2,d6x0,h.pay.pole.1,cm,d4x0,g0x0,d3x0,high.eq,ut,h.cz,h.q.hL,d7x0,d0x1,wax0]
           ·linarith only[h.q.hv.1,high.eq,h.q.he.2,d7x1,h.q.hv.2,h.b0,h.so,hg,d1x0,wax0]
           ·linarith only[h.q.hv.1,high.eq,h.so,h.q.he.2,h.b0,d7x2,hg,d1x0,wax0]
         ·linarith only[h.q.hi,d3x0,h.pay.pole.1,la,h.q.hc,h.b0,d2x0,d5x0,wax0,high.eq,ut,h.cz,h.q.hL,d0x1,h.q.he.2]
      ·linarith only[high.eq,d2x1,d2x3,d1x0,hg,h.q.he.2,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[d1x0,h.q.he.1,wax0,g0x0,h.b0,d2x0,h.pay.pole.1,ut,h.cz,h.q.hL,h.so,d0x1,cm]
      ·linarith only[d2x0,ie,high.eq,h.q.hi,d1x0,g0x0,wax0,h.pay.pole.1,ut,h.cz,h.q.hL,d2x1,d0x1,cm]
   ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·linarith only[av,high.eq,h.b0,h.so,h.q.hv.2,h.q.hc,h.q.he.2,hg,h.pay.pole.1,un,h.cz,wax1,d0x3,wax0]
   ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (11) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
       ·linarith only[h.q.hv.2,h.q.hv.1,d3x0,h.q.ha,h.q.he.2,h.b0,hg,h.so,high.eq,wax0]
       ·rcases step53 k (20) with d4x0|d4x0
        ·linarith only[ie,h.q.he.2,d4x0,d0x2,g0x0,h.so,cm,d3x0,h.pay.pole.1,ut,h.cz,h.q.hL,h.b0,wax0]
        ·linarith only[h.q.hi,high.eq,d2x0,h.q.he.2,d0x2,h.q.hc,h.b0,la,d3x0,h.pay.pole.1,ut,h.cz,h.q.hL,d4x0,wax0]
      ·linarith only[d1x0,d2x1,d2x3,h.q.he.2,hg,high.eq,wax0]
     ·linarith only[d1x0,h.so,h.q.hi,d0x2,g0x0,h.b0,ie,cm,h.pay.pole.1,ut,h.cz,h.q.hL,h.q.hv.2,wax0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extraJ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·linarith only[d0x0,wax0]
     ·linarith only[d0x0,wax0]
     ·linarith only[d0x0,wax0]
     ·linarith only[d0x0,wax0]
     ·linarith only[d0x0,wax0]
     ·linarith only[d0x0,wax0]
     ·linarith only[d0x0,wax0]
     ·linarith only[h.q.hi,h.q.hv.2,h.q.he.2,g0x0,cm,high.w2,h.pay.pole.1,ut,h.cz,h.q.hL,high.w5,d0x1,wax0]
    ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d0x0,d0x1⟩
     ·linarith only[ge8,h.q.he.2,h.q.hv.2,h.q.hi,g0x0,cm,high.w2,h.pay.pole.1,ut,h.cz,h.q.hL,high.w5,d0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[trialSpec73] at y3
   linarith only[av,high.eq,h.q.hv.2,g0x1,high.w2,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.cz,h.q.hL,y3,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[trialSpec73] at y3
   linarith only[av,g0x1,h.q.hv.2,high.w2,high.eq,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.cz,h.q.hL,y3,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[trialSpec73] at y3
   linarith only[av,high.eq,h.q.hv.2,high.w2,g0x1,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.cz,h.q.hL,y3,cm]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsTrialPrice73

section ProofsStationaryP128Bound64
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stP128high0x64 {P:ℤ} (hp0:128≤P):Rules53 .p P ⟨31351801,15676026,-24569925,6014660,6270902,-3106489,-3958896,0,544855,50,0,5000000000,-2990960,746944,110522,237265,306188⟩:=by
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
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,ezr,erz,kz,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,un,ut,hmin,ezr,erz,kz,z0x1,z0x2,z0x3,z0x4]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,un,ut,hmin,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,un,ut,hmin,ezr,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,hmin,ezr,erz,hz.hw,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uv,hmin,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,un,ut,uv,hmin,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,un,ut,uv,hmin,ez,kz,kwz,z0x0,z0x1]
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
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,z0x1,z0x2,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,z0x1,z0x2,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,z0x0,z0x1,z0x2,d0x0]
   ·rcases step53 r (129) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,hmin,her,z0x0,z0x1,z0x2,d0x0,d2x0]
     ·exfalso;linarith only[hmin,hg,z0x0,d0x0,d1x0,d2x1,d2x3]
    ·rcases splitMultiple53 h.hd (by decide) (8) with d2x0|d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases splitMultiple53 hwke (by decide) (96) with d4x0|d4x0
       ·exfalso;linarith only[h.q.he.2,hmin,z0x0,d1x0,d4x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,ie,z0x0,z0x1,z0x2,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,z0x0,z0x1,z0x2,d0x0,d3x0,d3x1]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,z0x0,z0x1,z0x2,d0x0,d3x0,d3x1]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,z0x0,z0x1,z0x2,d0x0,d3x0,d3x1]
     ·rcases step53 r (145) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,her,z0x0,z0x1,z0x2,d0x0,d2x0,d4x0]
       ·exfalso;linarith only[hg,z0x0,d0x0,d2x0,d3x0,d4x1,d4x3]
      ·rcases splitMultiple53 h.hd (by decide) (9) with d4x0|d4x0
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·rcases splitMultiple53 hwke (by decide) (108) with d6x0|d6x0
         ·exfalso;linarith only[h.q.he.2,z0x0,d2x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,ie,z0x0,z0x1,z0x2,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,z0x0,z0x1,z0x2,d0x0,d2x0,d5x0,d5x1]
        ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,z0x0,z0x1,z0x2,d0x0,d2x0,d5x0,d5x1]
        ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,z0x0,z0x1,z0x2,d0x0,d2x0,d5x0,d5x1]
       ·rcases step53 r (161) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,her,z0x0,z0x1,z0x2,d0x0,d4x0,d6x0]
         ·exfalso;linarith only[hg,z0x0,d0x0,d4x0,d5x0,d6x1,d6x3]
        ·rcases splitMultiple53 h.hd (by decide) (10) with d6x0|d6x0
         ·rcases h.bucket hg with d7x0|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩
          ·rcases splitMultiple53 hwke (by decide) (120) with d8x0|d8x0
           ·exfalso;linarith only[h.q.he.2,z0x0,d4x0,d5x0,d8x0]
           ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,ie,z0x0,z0x1,z0x2,d6x0,d7x0,d8x0]
          ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,z0x0,z0x1,z0x2,d0x0,d4x0,d7x0,d7x1]
          ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,z0x0,z0x1,z0x2,d0x0,d4x0,d7x0,d7x1]
          ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,z0x0,z0x1,z0x2,d0x0,d4x0,d7x0,d7x1]
         ·rcases step53 r (177) with d7x0|d7x0
          ·rcases h.vCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4,d8x5⟩
           ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,her,z0x0,z0x1,z0x2,d0x0,d6x0,d8x0]
           ·exfalso;linarith only[hg,z0x0,d0x0,d6x0,d7x0,d8x1,d8x3]
          ·rcases splitMultiple53 h.hd (by decide) (11) with d8x0|d8x0
           ·rcases h.bucket hg with d9x0|⟨d9x0,d9x1⟩|⟨d9x0,d9x1⟩|⟨d9x0,d9x1⟩
            ·rcases splitMultiple53 hwke (by decide) (132) with d10x0|d10x0
             ·exfalso;linarith only[h.q.he.2,z0x0,d6x0,d7x0,d10x0]
             ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,ie,z0x0,z0x1,z0x2,d8x0,d9x0,d10x0]
            ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,z0x0,z0x1,z0x2,d0x0,d6x0,d9x0,d9x1]
            ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,z0x0,z0x1,z0x2,d0x0,d6x0,d9x0,d9x1]
            ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,z0x0,z0x1,z0x2,d0x0,d6x0,d9x0,d9x1]
           ·rcases step53 r (193) with d9x0|d9x0
            ·rcases h.vCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4,d10x5⟩
             ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,her,z0x0,z0x1,z0x2,d0x0,d8x0,d10x0]
             ·exfalso;linarith only[hg,z0x0,d0x0,d8x0,d9x0,d10x1,d10x3]
            ·rcases splitMultiple53 h.hd (by decide) (12) with d10x0|d10x0
             ·rcases h.bucket hg with d11x0|⟨d11x0,d11x1⟩|⟨d11x0,d11x1⟩|⟨d11x0,d11x1⟩
              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,z0x0,z0x1,z0x2,d9x0,d10x0,d11x0]
              ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,z0x0,z0x1,z0x2,d0x0,d8x0,d11x0,d11x1]
              ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,z0x0,z0x1,z0x2,d0x0,d8x0,d11x0,d11x1]
              ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,z0x0,z0x1,z0x2,d0x0,d8x0,d11x0,d11x1]
             ·rcases step53 r (209) with d11x0|d11x0
              ·rcases h.vCases with d12x0|⟨d12x0,d12x1,d12x2,d12x3,d12x4,d12x5⟩
               ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,her,z0x0,z0x1,z0x2,d0x0,d10x0,d12x0]
               ·exfalso;linarith only[hg,z0x0,d0x0,d10x0,d11x0,d12x1,d12x3]
              ·rcases splitMultiple53 h.hd (by decide) (13) with d12x0|d12x0
               ·rcases h.bucket hg with d13x0|⟨d13x0,d13x1⟩|⟨d13x0,d13x1⟩|⟨d13x0,d13x1⟩
                ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,z0x0,z0x1,z0x2,d11x0,d12x0,d13x0]
                ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,z0x0,z0x1,z0x2,d0x0,d10x0,d13x0,d13x1]
                ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,z0x0,z0x1,z0x2,d0x0,d10x0,d13x0,d13x1]
                ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,z0x0,z0x1,z0x2,d0x0,d10x0,d13x0,d13x1]
               ·rcases step53 r (225) with d13x0|d13x0
                ·rcases h.vCases with d14x0|⟨d14x0,d14x1,d14x2,d14x3,d14x4,d14x5⟩
                 ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,her,z0x0,z0x1,z0x2,d0x0,d12x0,d14x0]
                 ·exfalso;linarith only[hg,z0x0,d0x0,d12x0,d13x0,d14x1,d14x3]
                ·rcases splitMultiple53 h.hd (by decide) (14) with d14x0|d14x0
                 ·rcases h.bucket hg with d15x0|⟨d15x0,d15x1⟩|⟨d15x0,d15x1⟩|⟨d15x0,d15x1⟩
                  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,z0x0,z0x1,z0x2,d13x0,d14x0,d15x0]
                  ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,z0x0,z0x1,z0x2,d0x0,d12x0,d15x0,d15x1]
                  ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,z0x0,z0x1,z0x2,d0x0,d12x0,d15x0,d15x1]
                  ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,z0x0,z0x1,z0x2,d0x0,d12x0,d15x0,d15x1]
                 ·rcases step53 r (241) with d15x0|d15x0
                  ·rcases h.vCases with d16x0|⟨d16x0,d16x1,d16x2,d16x3,d16x4,d16x5⟩
                   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,her,z0x0,z0x1,z0x2,d0x0,d14x0,d16x0]
                   ·exfalso;linarith only[hg,z0x0,d0x0,d14x0,d15x0,d16x1,d16x3]
                  ·rcases splitMultiple53 h.hd (by decide) (15) with d16x0|d16x0
                   ·rcases h.bucket hg with d17x0|⟨d17x0,d17x1⟩|⟨d17x0,d17x1⟩|⟨d17x0,d17x1⟩
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,z0x0,z0x1,z0x2,d15x0,d16x0,d17x0]
                    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,z0x0,z0x1,z0x2,d0x0,d14x0,d17x0,d17x1]
                    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,z0x0,z0x1,z0x2,d0x0,d14x0,d17x0,d17x1]
                    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,z0x0,z0x1,z0x2,d0x0,d14x0,d17x0,d17x1]
                   ·rcases step53 r (257) with d17x0|d17x0
                    ·rcases h.vCases with d18x0|⟨d18x0,d18x1,d18x2,d18x3,d18x4,d18x5⟩
                     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,her,z0x0,z0x1,z0x2,d0x0,d16x0,d18x0]
                     ·exfalso;linarith only[hg,z0x0,d0x0,d16x0,d17x0,d18x1,d18x3]
                    ·rcases splitMultiple53 h.hd (by decide) (16) with d18x0|d18x0
                     ·rcases h.bucket hg with d19x0|⟨d19x0,d19x1⟩|⟨d19x0,d19x1⟩|⟨d19x0,d19x1⟩
                      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,z0x0,z0x1,z0x2,d17x0,d18x0,d19x0]
                      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,z0x0,z0x1,z0x2,d0x0,d16x0,d19x0,d19x1]
                      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,z0x0,z0x1,z0x2,d0x0,d16x0,d19x0,d19x1]
                      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,z0x0,z0x1,z0x2,d0x0,d16x0,d19x0,d19x1]
                     ·rcases step53 r (273) with d19x0|d19x0
                      ·rcases h.vCases with d20x0|⟨d20x0,d20x1,d20x2,d20x3,d20x4,d20x5⟩
                       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,her,z0x0,z0x1,z0x2,d0x0,d18x0,d20x0]
                       ·exfalso;linarith only[hg,z0x0,d0x0,d18x0,d19x0,d20x1,d20x3]
                      ·rcases splitMultiple53 h.hd (by decide) (17) with d20x0|d20x0
                       ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,z0x0,z0x1,z0x2,d0x0,d19x0,d20x0]
                       ·rcases step53 r (289) with d21x0|d21x0
                        ·rcases h.vCases with d22x0|⟨d22x0,d22x1,d22x2,d22x3,d22x4,d22x5⟩
                         ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,her,z0x0,z0x1,z0x2,d0x0,d20x0,d22x0]
                         ·exfalso;linarith only[hg,z0x0,d0x0,d20x0,d21x0,d22x1,d22x3]
                        ·rcases splitMultiple53 h.hd (by decide) (18) with d22x0|d22x0
                         ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,z0x0,z0x1,z0x2,d0x0,d21x0,d22x0]
                         ·rcases step53 r (305) with d23x0|d23x0
                          ·rcases h.vCases with d24x0|⟨d24x0,d24x1,d24x2,d24x3,d24x4,d24x5⟩
                           ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,her,z0x0,z0x1,z0x2,d0x0,d22x0,d24x0]
                           ·exfalso;linarith only[hg,z0x0,d0x0,d22x0,d23x0,d24x1,d24x3]
                          ·rcases splitMultiple53 h.hd (by decide) (19) with d24x0|d24x0
                           ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,z0x0,z0x1,z0x2,d0x0,d23x0,d24x0]
                           ·rcases step53 r (321) with d25x0|d25x0
                            ·rcases h.vCases with d26x0|⟨d26x0,d26x1,d26x2,d26x3,d26x4,d26x5⟩
                             ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,her,z0x0,z0x1,z0x2,d0x0,d24x0,d26x0]
                             ·exfalso;linarith only[hg,z0x0,d0x0,d24x0,d25x0,d26x1,d26x3]
                            ·rcases splitMultiple53 h.hd (by decide) (20) with d26x0|d26x0
                             ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,z0x0,z0x1,z0x2,d0x0,d25x0,d26x0]
                             ·rcases step53 r (337) with d27x0|d27x0
                              ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hg,her,z0x0,z0x1,z0x2,d0x0,d26x0,d27x0]
                              ·rcases splitMultiple53 h.hd (by decide) (21) with d28x0|d28x0
                               ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,z0x0,z0x1,z0x2,d0x0,d27x0,d28x0]
                               ·rcases step53 r (353) with d29x0|d29x0
                                ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hg,her,z0x0,z0x1,z0x2,d0x0,d28x0,d29x0]
                                ·rcases splitMultiple53 h.hd (by decide) (22) with d30x0|d30x0
                                 ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,z0x0,z0x1,z0x2,d0x0,d29x0,d30x0]
                                 ·rcases step53 r (369) with d31x0|d31x0
                                  ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hg,her,z0x0,z0x1,z0x2,d0x0,d30x0,d31x0]
                                  ·rcases splitMultiple53 h.hd (by decide) (23) with d32x0|d32x0
                                   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,z0x0,z0x1,z0x2,d0x0,d31x0,d32x0]
                                   ·rcases step53 r (385) with d33x0|d33x0
                                    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.so,h.cz,un,ut,av,hg,her,z0x0,z0x1,z0x2,d0x0,d32x0,d33x0]
                                    ·rcases splitMultiple53 h.hd (by decide) (24) with d34x0|d34x0
                                     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,z0x0,z0x1,z0x2,d0x0,d33x0,d34x0]
                                     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hg,z0x0,z0x1,z0x2,d0x0,d34x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,ef,gr,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,hk,hL,xmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,hs,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,hs,lmu,xmu,wax0,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,hk,lmu,xmu,wax0,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,un,ut,ue,hmin,hs,g0x0,wax0,wax1,wax2,d0x0]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exfalso;linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,hmin,ie,hk,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,hmin,hs,hX,lmu,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,cm,hmin,hs,rv,lmu,xmu,g0x0,y,d0x0]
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
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,hmin,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,high.eq,wax0,wax1]
   ·rcases splitMultiple53 hgap (by decide) (12) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,ie,high.eq,wax0,wax1,wax2,wax3,d0x0]
    ·rcases splitMultiple53 h.hd (by decide) (8) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,la,high.eq,g0x0,wax0,wax1,wax2,wax3,d0x0,d1x0]
     ·rcases splitMultiple53 hgre (by decide) (-30) with d2x0|d2x0
      ·rcases splitMultiple53 hrp (by decide) (-15) with d3x0|d3x0
       ·rcases splitMultiple53 h.hd (by decide) (9) with d4x0|d4x0
        ·exfalso;linarith only[high.eq,g0x0,d2x0,d3x0,d4x0]
        ·rcases splitMultiple53 hgre (by decide) (-33) with d5x0|d5x0
         ·rcases splitMultiple53 hkpe (by decide) (25) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,un,ut,ie,high.eq,g0x0,wax0,wax1,wax2,wax3,d4x0,d5x0,d6x0]
          ·rcases splitMultiple53 h.hd (by decide) (10) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,high.eq,g0x0,wax0,wax1,wax2,wax3,d6x0,d7x0]
           ·rcases splitMultiple53 hgap (by decide) (17) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,ie,high.eq,wax0,wax1,wax2,wax3,d7x0,d8x0]
            ·rcases splitMultiple53 hkpe (by decide) (28) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,un,ut,av,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,d8x0,d9x0]
             ·rcases splitMultiple53 h.hd (by decide) (11) with d10x0|d10x0
              ·exfalso;linarith only[h.q.he.2,wax0,d8x0,d9x0,d10x0]
              ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,d10x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,hg,ie,wax0,wax1,wax2,wax3,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3,d1x0,d2x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,hg,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,hmin,high.w2,high.w5,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,uv,hmin,high.w2,high.w5,g0x0,wax0,wax1,d0x0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hmin,lm,high.eq,high.w2,g0x0,wax0,wax1,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,high.eq,high.w2,g0x0,wax0,wax1,d1x0,d1x1,d1x5]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hmin,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0]
      ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hmin,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0]
      ·exfalso;linarith only[ie,high.w2,d0x1,d1x0,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,hmin,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0]
      ·exfalso;linarith only[ie,high.w2,d0x1,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,hmin,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,hmin,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,hmin,high.w2,high.w5,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,hmin,high.eq,g0x0,y,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·linarith only[h.q.hi,h.bi,h.so,h.cz,un,ut,cm,hmin,lm,la,high.eq,high.w2,g0x0,y,d0x1,d0x2,d1x0]
    ·rcases splitMultiple53 hgap (by decide) (63) with d2x0|d2x0
     ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pole.1,cm,hmin,ie,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x0,d1x1,d1x5,d2x0]
     ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d1x0,d1x1,d2x0,d3x0]
      ·rcases splitMultiple53 hgap (by decide) (71) with d4x0|d4x0
       ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pole.1,cm,ie,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x0,d1x1,d1x5,d3x0,d4x0]
       ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d1x0,d1x1,d4x0,d5x0]
        ·rcases splitMultiple53 hgap (by decide) (79) with d6x0|d6x0
         ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pole.1,cm,ie,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x0,d1x1,d1x5,d5x0,d6x0]
         ·rcases splitMultiple53 h.hd (by decide) (10) with d7x0|d7x0
          ·exfalso;linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d1x0,d1x1,d6x0,d7x0]
          ·rcases splitMultiple53 hgap (by decide) (87) with d8x0|d8x0
           ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pole.1,cm,ie,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x0,d1x1,d1x5,d7x0,d8x0]
           ·rcases splitMultiple53 h.hd (by decide) (11) with d9x0|d9x0
            ·exfalso;linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d1x0,d1x1,d8x0,d9x0]
            ·rcases splitMultiple53 hgap (by decide) (95) with d10x0|d10x0
             ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pole.1,cm,ie,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x0,d1x1,d1x5,d9x0,d10x0]
             ·rcases splitMultiple53 h.hd (by decide) (12) with d11x0|d11x0
              ·exfalso;linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d1x0,d1x1,d10x0,d11x0]
              ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,cm,high.eq,high.w2,g0x0,y,d0x0,d0x1,d0x2,d1x0,d1x1,d1x5,d11x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,high.w2,high.w5,g0x0,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,av,cm,hmin,high.eq,high.w2,g0x1,y]
theorem stP128range0x64 {P:ℤ} (hp0:128≤P):Rules53 .p P ⟨33638215,1819232,-29684566,7372929,7469954,-3691073,-4841122,0,652177,50,0,5000000000,-3535871,876866,131375,250773,376351⟩:=by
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
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith only[h.q.hc,h.q.hv.2,h.q.hr,h.bi,h.so,h.cz,re,un,ezr,z0x0,z0x1,z0x2,z0x3,d0x0]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,z0x2,z0x3,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hr,h.bi,h.cz,h.pay.pole.1,re,ut,erz,z0x0,z0x1,z0x2,z0x3,d1x0,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,z0x3,d0x1,d2x0,d2x1,d2x5,ve,vr]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,erz,z0x0,z0x1,z0x2,z0x3,d0x1,d0x2]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,un,ut,hmin,ezr,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,un,ut,hmin,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,un,ut,hmin,ezr,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,un,ut,hmin,ezr,erz,hz.hw,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hmin,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,un,ut,hmin,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·rcases splitGap53 h.q.hp (by decide) (31) with d0x0|d0x0
   ·exfalso;linarith only[h.q.hv.1,hmin,ez,kwz,z0x0,d0x0]
   ·rcases splitMultiple53 h.hd (by decide) (8) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,kz,z0x0,z0x1,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hK,h.bi,h.cz,un,ut,ez,kz,kwz,z0x0,z0x1,d1x0]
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
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,hmin,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,z0x1,z0x2,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,hmin,hg,z0x1,z0x2,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,z0x0,z0x1,z0x2,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,un,ut,hmin,ie,ef,her,hw,z0x0,z0x1,z0x2,d1x0,d2x0]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,hmin,z0x0,z0x1,z0x2,d0x0,d2x0,d2x1]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hmin,z0x0,z0x1,z0x2,d0x0,d2x0]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,hmin,z0x0,z0x1,z0x2,d0x0,d2x0,d2x1]
    ·rcases step53 r (129) with d2x0|d2x0
     ·exfalso;linarith only[hmin,hg,z0x0,d0x0,d1x1,d1x3,d2x0]
     ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases splitMultiple53 hwke (by decide) (96) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.2,hmin,z0x0,d2x0,d5x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ie,z0x0,z0x1,z0x2,d1x0,d1x5,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,hmin,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d4x0,d4x1]
       ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,hmin,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d4x0,d4x1]
       ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,hmin,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d4x0,d4x1]
      ·rcases step53 r (145) with d4x0|d4x0
       ·exfalso;linarith only[hg,z0x0,d0x0,d1x1,d1x3,d3x0,d4x0]
       ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
        ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
         ·rcases splitMultiple53 hwke (by decide) (108) with d7x0|d7x0
          ·exfalso;linarith only[h.q.he.2,z0x0,d3x0,d4x0,d7x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ie,z0x0,z0x1,z0x2,d1x0,d1x5,d5x0,d6x0,d7x0]
         ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d3x0,d6x0,d6x1]
         ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d3x0,d6x0,d6x1]
         ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d3x0,d6x0,d6x1]
        ·rcases step53 r (161) with d6x0|d6x0
         ·exfalso;linarith only[hg,z0x0,d0x0,d1x1,d1x3,d5x0,d6x0]
         ·rcases splitMultiple53 h.hd (by decide) (10) with d7x0|d7x0
          ·rcases h.bucket hg with d8x0|⟨d8x0,d8x1⟩|⟨d8x0,d8x1⟩|⟨d8x0,d8x1⟩
           ·rcases splitMultiple53 hwke (by decide) (120) with d9x0|d9x0
            ·exfalso;linarith only[h.q.he.2,z0x0,d5x0,d6x0,d9x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ie,z0x0,z0x1,z0x2,d1x0,d1x5,d7x0,d8x0,d9x0]
           ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d5x0,d8x0,d8x1]
           ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d5x0,d8x0,d8x1]
           ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d5x0,d8x0,d8x1]
          ·rcases step53 r (177) with d8x0|d8x0
           ·exfalso;linarith only[hg,z0x0,d0x0,d1x1,d1x3,d7x0,d8x0]
           ·rcases splitMultiple53 h.hd (by decide) (11) with d9x0|d9x0
            ·rcases h.bucket hg with d10x0|⟨d10x0,d10x1⟩|⟨d10x0,d10x1⟩|⟨d10x0,d10x1⟩
             ·rcases splitMultiple53 hwke (by decide) (132) with d11x0|d11x0
              ·exfalso;linarith only[h.q.he.2,z0x0,d7x0,d8x0,d11x0]
              ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ie,z0x0,z0x1,z0x2,d1x0,d1x5,d9x0,d10x0,d11x0]
             ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d7x0,d10x0,d10x1]
             ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d7x0,d10x0,d10x1]
             ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d7x0,d10x0,d10x1]
            ·rcases step53 r (193) with d10x0|d10x0
             ·exfalso;linarith only[hg,z0x0,d0x0,d1x1,d1x3,d9x0,d10x0]
             ·rcases splitMultiple53 h.hd (by decide) (12) with d11x0|d11x0
              ·rcases h.bucket hg with d12x0|⟨d12x0,d12x1⟩|⟨d12x0,d12x1⟩|⟨d12x0,d12x1⟩
               ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d1x0,d1x5,d10x0,d11x0,d12x0]
               ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d9x0,d12x0,d12x1]
               ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d9x0,d12x0,d12x1]
               ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d9x0,d12x0,d12x1]
              ·rcases step53 r (209) with d12x0|d12x0
               ·exfalso;linarith only[hg,z0x0,d0x0,d1x1,d1x3,d11x0,d12x0]
               ·rcases splitMultiple53 h.hd (by decide) (13) with d13x0|d13x0
                ·rcases h.bucket hg with d14x0|⟨d14x0,d14x1⟩|⟨d14x0,d14x1⟩|⟨d14x0,d14x1⟩
                 ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d1x0,d1x5,d12x0,d13x0,d14x0]
                 ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d11x0,d14x0,d14x1]
                 ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d11x0,d14x0,d14x1]
                 ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d11x0,d14x0,d14x1]
                ·rcases step53 r (225) with d14x0|d14x0
                 ·exfalso;linarith only[hg,z0x0,d0x0,d1x1,d1x3,d13x0,d14x0]
                 ·rcases splitMultiple53 h.hd (by decide) (14) with d15x0|d15x0
                  ·rcases h.bucket hg with d16x0|⟨d16x0,d16x1⟩|⟨d16x0,d16x1⟩|⟨d16x0,d16x1⟩
                   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d1x0,d1x5,d14x0,d15x0,d16x0]
                   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d13x0,d16x0,d16x1]
                   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d13x0,d16x0,d16x1]
                   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d13x0,d16x0,d16x1]
                  ·rcases step53 r (241) with d16x0|d16x0
                   ·exfalso;linarith only[hg,z0x0,d0x0,d1x1,d1x3,d15x0,d16x0]
                   ·rcases splitMultiple53 h.hd (by decide) (15) with d17x0|d17x0
                    ·rcases h.bucket hg with d18x0|⟨d18x0,d18x1⟩|⟨d18x0,d18x1⟩|⟨d18x0,d18x1⟩
                     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d1x0,d1x5,d16x0,d17x0,d18x0]
                     ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d15x0,d18x0,d18x1]
                     ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d15x0,d18x0,d18x1]
                     ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d15x0,d18x0,d18x1]
                    ·rcases step53 r (257) with d18x0|d18x0
                     ·exfalso;linarith only[hg,z0x0,d0x0,d1x1,d1x3,d17x0,d18x0]
                     ·rcases splitMultiple53 h.hd (by decide) (16) with d19x0|d19x0
                      ·rcases h.bucket hg with d20x0|⟨d20x0,d20x1⟩|⟨d20x0,d20x1⟩|⟨d20x0,d20x1⟩
                       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d1x0,d1x5,d18x0,d19x0,d20x0]
                       ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d17x0,d20x0,d20x1]
                       ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d17x0,d20x0,d20x1]
                       ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d17x0,d20x0,d20x1]
                      ·rcases step53 r (273) with d20x0|d20x0
                       ·exfalso;linarith only[hg,z0x0,d0x0,d1x1,d1x3,d19x0,d20x0]
                       ·rcases splitMultiple53 h.hd (by decide) (17) with d21x0|d21x0
                        ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,cm,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d20x0,d21x0]
                        ·rcases step53 r (289) with d22x0|d22x0
                         ·exfalso;linarith only[hg,z0x0,d0x0,d1x1,d1x3,d21x0,d22x0]
                         ·rcases splitMultiple53 h.hd (by decide) (18) with d23x0|d23x0
                          ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,cm,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d22x0,d23x0]
                          ·rcases step53 r (305) with d24x0|d24x0
                           ·exfalso;linarith only[hg,z0x0,d0x0,d1x1,d1x3,d23x0,d24x0]
                           ·rcases splitMultiple53 h.hd (by decide) (19) with d25x0|d25x0
                            ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,cm,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d24x0,d25x0]
                            ·rcases step53 r (321) with d26x0|d26x0
                             ·exfalso;linarith only[hg,z0x0,d0x0,d1x1,d1x3,d25x0,d26x0]
                             ·rcases splitMultiple53 h.hd (by decide) (20) with d27x0|d27x0
                              ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,cm,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d26x0,d27x0]
                              ·rcases step53 r (337) with d28x0|d28x0
                               ·exfalso;linarith only[hg,z0x0,d0x0,d1x1,d1x3,d27x0,d28x0]
                               ·rcases splitMultiple53 h.hd (by decide) (21) with d29x0|d29x0
                                ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,cm,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d28x0,d29x0]
                                ·rcases step53 r (353) with d30x0|d30x0
                                 ·exfalso;linarith only[hg,z0x0,d0x0,d1x1,d1x3,d29x0,d30x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (22) with d31x0|d31x0
                                  ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,cm,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d30x0,d31x0]
                                  ·rcases step53 r (369) with d32x0|d32x0
                                   ·exfalso;linarith only[hg,z0x0,d0x0,d1x1,d1x3,d31x0,d32x0]
                                   ·rcases splitMultiple53 h.hd (by decide) (23) with d33x0|d33x0
                                    ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,cm,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d32x0,d33x0]
                                    ·rcases step53 r (385) with d34x0|d34x0
                                     ·exfalso;linarith only[hg,z0x0,d0x0,d1x1,d1x3,d33x0,d34x0]
                                     ·rcases splitMultiple53 h.hd (by decide) (24) with d35x0|d35x0
                                      ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,cm,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d34x0,d35x0]
                                      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,hg,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d35x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,ef,gr,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,hmin,hg,hk,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hmin,hg,hk,hs,hL,xmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,hmin,hg,hk,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hmin,hg,hk,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,hmin,hg,hk,lmu,xmu,wax0,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hmin,hg,hk,hs,lmu,xmu,wax0,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (1) with d1x0|d1x0
     ·rcases step53 e (0) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hr,h.bi,h.cz,un,ut,uk,hmin,ie,hs,g0x0,wax0,wax1,wax2,d0x0,d2x0]
      ·rcases step53 b (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hi,h.so,h.cz,re,un,ut,hmin,hs,g0x0,wax0,wax1,wax2,d0x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.bi,h.cz,re,un,ut,hmin,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hmin,hk,g0x0,wax0,wax1,wax2,d1x0]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exfalso;linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,hmin,ie,hk,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,un,ut,cm,hmin,hk,hX,lmu,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,re,un,ut,cm,hmin,hk,rv,lmu,xmu,g0x0,y,d0x0]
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
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.so,h.cz,un,ut,hmin,hg,ie,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hmin,hg,ie,la,high.eq,wax0,wax1]
   ·rcases splitMultiple53 hgre (by decide) (-25) with d0x0|d0x0
    ·rcases splitMultiple53 hgap (by decide) (13) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hmin,hg,ie,high.eq,wax0,wax1,wax2,wax3,d1x0,d2x0]
      ·rcases splitMultiple53 hgap (by decide) (12) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,ie,high.eq,g0x0,wax0,wax1,wax2,wax3,d2x0,d2x1,d2x5,d3x0]
       ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
        ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d2x1,d2x3,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,wax3,d1x0,d2x0,d2x1,d2x5,d4x0]
     ·rcases splitMultiple53 h.hd (by decide) (8) with d2x0|d2x0
      ·exfalso;linarith only[high.eq,g0x0,d0x0,d1x0,d2x0]
      ·rcases splitMultiple53 hgre (by decide) (-28) with d3x0|d3x0
       ·rcases splitMultiple53 hkpe (by decide) (22) with d4x0|d4x0
        ·linarith only[h.q.hc,h.bi,h.so,h.cz,un,ut,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,d2x0,d3x0,d4x0]
        ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,high.eq,g0x0,wax0,wax1,wax2,wax3,d4x0,d5x0]
         ·rcases splitMultiple53 hgap (by decide) (16) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,d5x0,d6x0]
          ·rcases splitMultiple53 hkpe (by decide) (25) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,d6x0,d7x0]
           ·rcases splitMultiple53 h.hd (by decide) (10) with d8x0|d8x0
            ·exfalso;linarith only[h.q.he.2,wax0,d6x0,d7x0,d8x0]
            ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,d8x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ut,hg,la,high.eq,wax0,wax1,wax2,wax3,d2x0,d3x0]
    ·rcases splitMultiple53 hrp (by decide) (-14) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,un,ut,hg,la,high.eq,wax0,wax1,wax2,wax3,d0x0,d1x0]
     ·exfalso;linarith only[hmin,hg,high.eq,d0x0,d1x0]
   ·rcases splitMultiple53 hrp (by decide) (-20) with d0x0|d0x0
    ·rcases splitMultiple53 h.hd (by decide) (8) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,un,ut,yn,ya,la,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hg,ie,la,high.eq,wax0,wax1,wax2,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hmin,hg,ie,wax0,wax1,wax2,d0x0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,uv,hmin,high.w2,high.w5,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,uv,hmin,lm,high.eq,high.w2,high.w5,g0x0,wax0,wax1,d0x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,hmin,high.eq,high.w2,g0x0,wax0,wax1,d0x1,d0x2]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,ut,yn,ya,hmin,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0]
      ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,d0x1,d0x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,d0x1,d0x2]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,uv,hmin,high.w2,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hmin,ie,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,hmin,ie,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,uv,hmin,high.w2,high.w5,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,un,ut,cm,hmin,ie,la,high.eq,g0x0,y,d0x0]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,av,cm,hmin,la,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitMultiple53 hgap (by decide) (64) with d3x0|d3x0
      ·linarith only[h.bi,h.so,h.cz,h.pay.pole.1,ut,cm,hmin,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x1,d1x2,d2x0,d3x0]
      ·rcases splitMultiple53 htri (by decide) (-1) with d4x0|d4x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pole.1,ut,cm,la,high.eq,g0x0,y,d0x0,d0x1,d0x2,d3x0,d4x0]
       ·rcases splitMultiple53 h.hd (by decide) (8) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,d3x0,d4x0,d5x0]
        ·rcases splitMultiple53 hgap (by decide) (72) with d6x0|d6x0
         ·linarith only[h.bi,h.so,h.cz,h.pay.pole.1,ut,cm,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x1,d1x2,d2x0,d5x0,d6x0]
         ·rcases splitMultiple53 h.hd (by decide) (9) with d7x0|d7x0
          ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,d4x0,d6x0,d7x0]
          ·rcases splitMultiple53 hgap (by decide) (80) with d8x0|d8x0
           ·linarith only[h.bi,h.so,h.cz,h.pay.pole.1,ut,cm,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x1,d1x2,d2x0,d7x0,d8x0]
           ·rcases splitMultiple53 h.hd (by decide) (10) with d9x0|d9x0
            ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,d4x0,d8x0,d9x0]
            ·rcases splitMultiple53 hgap (by decide) (88) with d10x0|d10x0
             ·linarith only[h.bi,h.so,h.cz,h.pay.pole.1,ut,cm,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x1,d1x2,d2x0,d9x0,d10x0]
             ·rcases splitMultiple53 h.hd (by decide) (11) with d11x0|d11x0
              ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,d4x0,d10x0,d11x0]
              ·rcases splitMultiple53 hgap (by decide) (96) with d12x0|d12x0
               ·linarith only[h.bi,h.so,h.cz,h.pay.pole.1,ut,cm,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x1,d1x2,d2x0,d11x0,d12x0]
               ·rcases splitMultiple53 h.hd (by decide) (12) with d13x0|d13x0
                ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,d4x0,d12x0,d13x0]
                ·rcases splitMultiple53 hgap (by decide) (104) with d14x0|d14x0
                 ·linarith only[h.bi,h.so,h.cz,h.pay.pole.1,ut,cm,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x1,d1x2,d2x0,d13x0,d14x0]
                 ·rcases splitMultiple53 h.hd (by decide) (13) with d15x0|d15x0
                  ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,d4x0,d14x0,d15x0]
                  ·rcases splitMultiple53 hgap (by decide) (112) with d16x0|d16x0
                   ·linarith only[h.bi,h.so,h.cz,h.pay.pole.1,ut,cm,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x1,d1x2,d2x0,d15x0,d16x0]
                   ·rcases splitMultiple53 h.hd (by decide) (14) with d17x0|d17x0
                    ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,d4x0,d16x0,d17x0]
                    ·rcases splitMultiple53 hgap (by decide) (120) with d18x0|d18x0
                     ·linarith only[h.bi,h.so,h.cz,h.pay.pole.1,ut,cm,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x1,d1x2,d2x0,d17x0,d18x0]
                     ·rcases splitMultiple53 h.hd (by decide) (15) with d19x0|d19x0
                      ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,d4x0,d18x0,d19x0]
                      ·rcases splitMultiple53 hgap (by decide) (128) with d20x0|d20x0
                       ·linarith only[h.bi,h.so,h.cz,h.pay.pole.1,ut,cm,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x1,d1x2,d2x0,d19x0,d20x0]
                       ·rcases splitMultiple53 h.hd (by decide) (16) with d21x0|d21x0
                        ·exfalso;linarith only[h.q.he.2,high.eq,g0x0,d4x0,d20x0,d21x0]
                        ·rcases splitMultiple53 hrp (by decide) (-137) with d22x0|d22x0
                         ·rcases splitMultiple53 h.hd (by decide) (17) with d23x0|d23x0
                          ·exfalso;linarith only[h.q.he.2,g0x0,d4x0,d22x0,d23x0]
                          ·rcases splitMultiple53 hrp (by decide) (-145) with d24x0|d24x0
                           ·rcases splitMultiple53 h.hd (by decide) (18) with d25x0|d25x0
                            ·exfalso;linarith only[h.q.he.2,g0x0,d4x0,d24x0,d25x0]
                            ·rcases splitMultiple53 hrp (by decide) (-153) with d26x0|d26x0
                             ·rcases splitMultiple53 h.hd (by decide) (19) with d27x0|d27x0
                              ·exfalso;linarith only[h.q.he.2,g0x0,d4x0,d26x0,d27x0]
                              ·rcases splitMultiple53 hrp (by decide) (-161) with d28x0|d28x0
                               ·rcases splitMultiple53 h.hd (by decide) (20) with d29x0|d29x0
                                ·exfalso;linarith only[h.q.he.2,g0x0,d4x0,d28x0,d29x0]
                                ·rcases splitMultiple53 hrp (by decide) (-169) with d30x0|d30x0
                                 ·rcases splitMultiple53 h.hd (by decide) (21) with d31x0|d31x0
                                  ·exfalso;linarith only[h.q.he.2,g0x0,d4x0,d30x0,d31x0]
                                  ·linarith only[h.q.he.2,h.bi,h.cz,h.pay.pole.1,ut,cm,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x1,d1x2,d2x0,d4x0,d31x0]
                                 ·linarith only[h.bi,h.so,h.cz,h.pay.pole.1,ut,cm,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x1,d1x2,d2x0,d29x0,d30x0]
                               ·linarith only[h.bi,h.so,h.cz,h.pay.pole.1,ut,cm,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x1,d1x2,d2x0,d27x0,d28x0]
                             ·linarith only[h.bi,h.so,h.cz,h.pay.pole.1,ut,cm,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x1,d1x2,d2x0,d25x0,d26x0]
                           ·linarith only[h.bi,h.so,h.cz,h.pay.pole.1,ut,cm,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x1,d1x2,d2x0,d23x0,d24x0]
                         ·linarith only[h.bi,h.so,h.cz,h.pay.pole.1,ut,cm,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x1,d1x2,d2x0,d21x0,d22x0]
     ·linarith only[h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,cm,hmin,high.eq,high.w2,g0x0,y,d0x0,d0x1,d0x2,d2x0,d2x1,d2x5]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·linarith only[h.q.hi,h.cz,h.pay.pole.1,ut,cm,hmin,lm,la,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x1,d2x0,d3x0]
      ·exfalso;linarith only[h.q.he.2,h.bi,d1x1,d2x0,d3x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d1x2,d2x0,d2x1]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,cm,hmin,ie,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x1]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pole.1,ut,cm,hmin,ie,high.eq,g0x0,y,d0x0,d0x1,d0x2,d1x1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,un,ut,uv,cm,hmin,high.w2,high.w5,g0x0,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,un,ut,cm,hmin,lm,la,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsStationaryP128Bound64

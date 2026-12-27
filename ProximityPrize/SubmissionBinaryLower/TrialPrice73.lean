import ProximityPrize.SubmissionBinaryLower.Narrow73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
set_option Elab.async false
section ProofsTrialPrice73
set_option linter.all false
set_option Elab.async false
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
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def Bfr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 31351801 (.sub (.v 0) (.v 1))) (.mul 15676026 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 6014660 (.v 3))) (.mul 6270902 (.sub (.v 4) (.v 5)))) (.mul (-3106489) (.v 6))) (.mul (-3958896) (.sub (.v 7) (.v 5)))) (.mul 544855 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 746944 (.v 10))) (.mul 110522 (.v 11))) (.mul 237265 (.v 12))) (.mul 306188 (.v 13))) (.k 0)
private noncomputable def Bfr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def Bfr2:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def Bfr3:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def Bfr4:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def Bfr5:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def Bfr6:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def Bfr7:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def Bfr8:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def Bfr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def Bfr10:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def Bfr11:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def Bfr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def Bfr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def Bfr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def Bfr15:FQ.R:=.le (.k 128) (.v 14)
private noncomputable def Bfr16:FQ.R:=.le (.v 14) (.v 10)
private noncomputable def Bfr17:FQ.R:=.le (.mul 0 (.v 14)) (.v 13)
private noncomputable def Bfr18:FQ.R:=.le (.neg (.v 14)) (.v 11)
private noncomputable def Bfr19:FQ.R:=.le (.mul (-2) (.v 14)) (.v 12)
private noncomputable def Bfr20:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 14)
private noncomputable def Bfr21:FQ.R:=.le (.mul (-3) (.v 14)) (.v 13)
private noncomputable def Bfr22:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def Bfr23:FQ.R:=.le (.mul 2 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr24:FQ.R:=.le (.mul (-6) (.v 14)) (.v 13)
private noncomputable def Bfr25:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def Bfr26:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def Bfr27:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def Bfr28:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 14))
private noncomputable def Bfr29:FQ.R:=.le (.neg (.v 14)) (.v 12)
private noncomputable def Bfr30:FQ.R:=.le (.mul (-2) (.v 14)) (.v 13)
private noncomputable def Bfr31:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.v 14))
private noncomputable def Bfr32:FQ.R:=.le (.add (.mul (-6) (.v 14)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def Bfr33:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 31351801 (.sub (.v 0) (.v 1))) (.mul 15676026 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 6014660 (.v 3))) (.mul 6270902 (.sub (.v 4) (.v 5)))) (.mul (-3106489) (.v 6))) (.mul (-3958896) (.sub (.v 7) (.v 5)))) (.mul 544855 (.v 8))) (.mul 50 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-2990960) (.v 15))) (.mul 746944 (.v 10))) (.mul 110522 (.v 11))) (.mul 237265 (.v 12))) (.mul 306188 (.v 13))) (.k 0)
private noncomputable def Bfr34:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def Bfr35:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def Bfr36:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr37:FQ.R:=.le (.v 14) (.v 15)
private noncomputable def Bfr38:FQ.R:=.le (.sub (.mul 2 (.v 15)) (.v 0)) (.v 4)
private noncomputable def Bfr39:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def Bfr40:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def Bfr41:FQ.R:=.le (.add (.mul 2 (.v 15)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def Bfr42:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 14)
private noncomputable def Bfr43:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 14))
private noncomputable def Bfr44:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def Bfr45:FQ.R:=.le (.add (.v 14) (.v 6)) (.v 4)
private noncomputable def Bfr46:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def Bfr47:FQ.R:=.le (.k 128) (.v 3)
private noncomputable def Bfr48:FQ.R:=.le (.v 3) (.v 4)
private noncomputable def Bfr49:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.v 3))
private noncomputable def Bfr50:FQ.R:=.le (.add (.mul 2 (.v 4)) (.v 5)) (.add (.v 2) (.v 1))
private noncomputable def Bfr51:FQ.R:=.le (.v 1) (.k 129)
private noncomputable def Bfr52:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def Bfr53:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def Bfr54:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def Bfr55:FQ.R:=.le (.k 128) (.v 4)
private noncomputable def Bfr56:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 2 (.v 4))
private noncomputable def Bfr57:FQ.R:=.le (.add (.k 129) (.k 1)) (.v 1)
private noncomputable def Bfr58:FQ.R:=.le (.sub (.add (.v 0) (.v 3)) (.v 2)) (.mul 2 (.k 96))
private noncomputable def Bfr59:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def Bfr60:FQ.R:=.le (.v 14) (.mul 16 (.k 8))
private noncomputable def Bfr61:FQ.R:=.eq (.v 15) (.v 14)
private noncomputable def Bfr62:FQ.R:=.le (.mul 2 (.add (.k 96) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def Bfr63:FQ.R:=.eq (.v 15) (.mul 2 (.v 14))
private noncomputable def Bfr64:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def Bfr65:FQ.R:=.eq (.v 15) (.mul 3 (.v 14))
private noncomputable def Bfr66:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def Bfr67:FQ.R:=.le (.mul 4 (.v 14)) (.v 15)
private noncomputable def Bfr68:FQ.R:=.le (.mul 4 (.v 14)) (.v 8)
private noncomputable def Bfr69:FQ.R:=.le (.mul 16 (.add (.k 8) (.k 1))) (.v 14)
private noncomputable def Bfr70:FQ.R:=.le (.mul 16 (.add (.k 8) (.k 1))) (.v 3)
private noncomputable def Bfr71:FQ.R:=.le (.v 1) (.k 145)
private noncomputable def Bfr72:FQ.R:=.le (.mul 16 (.add (.k 8) (.k 1))) (.v 4)
private noncomputable def Bfr73:FQ.R:=.le (.add (.k 145) (.k 1)) (.v 1)
private noncomputable def Bfr74:FQ.R:=.le (.sub (.add (.v 0) (.v 3)) (.v 2)) (.mul 2 (.k 108))
private noncomputable def Bfr75:FQ.R:=.le (.v 14) (.mul 16 (.k 9))
private noncomputable def Bfr76:FQ.R:=.le (.mul 2 (.add (.k 108) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def Bfr77:FQ.R:=.le (.mul 16 (.add (.k 9) (.k 1))) (.v 14)
private noncomputable def Bfr78:FQ.R:=.le (.mul 16 (.add (.k 9) (.k 1))) (.v 3)
private noncomputable def Bfr79:FQ.R:=.le (.v 1) (.k 161)
private noncomputable def Bfr80:FQ.R:=.le (.mul 16 (.add (.k 9) (.k 1))) (.v 4)
private noncomputable def Bfr81:FQ.R:=.le (.add (.k 161) (.k 1)) (.v 1)
private noncomputable def Bfr82:FQ.R:=.le (.sub (.add (.v 0) (.v 3)) (.v 2)) (.mul 2 (.k 120))
private noncomputable def Bfr83:FQ.R:=.le (.v 14) (.mul 16 (.k 10))
private noncomputable def Bfr84:FQ.R:=.le (.mul 2 (.add (.k 120) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def Bfr85:FQ.R:=.le (.mul 16 (.add (.k 10) (.k 1))) (.v 14)
private noncomputable def Bfr86:FQ.R:=.le (.mul 16 (.add (.k 10) (.k 1))) (.v 3)
private noncomputable def Bfr87:FQ.R:=.le (.v 1) (.k 177)
private noncomputable def Bfr88:FQ.R:=.le (.mul 16 (.add (.k 10) (.k 1))) (.v 4)
private noncomputable def Bfr89:FQ.R:=.le (.add (.k 177) (.k 1)) (.v 1)
private noncomputable def Bfr90:FQ.R:=.le (.sub (.add (.v 0) (.v 3)) (.v 2)) (.mul 2 (.k 132))
private noncomputable def Bfr91:FQ.R:=.le (.v 14) (.mul 16 (.k 11))
private noncomputable def Bfr92:FQ.R:=.le (.mul 2 (.add (.k 132) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def Bfr93:FQ.R:=.le (.mul 16 (.add (.k 11) (.k 1))) (.v 14)
private noncomputable def Bfr94:FQ.R:=.le (.mul 16 (.add (.k 11) (.k 1))) (.v 3)
private noncomputable def Bfr95:FQ.R:=.le (.v 1) (.k 193)
private noncomputable def Bfr96:FQ.R:=.le (.add (.k 193) (.k 1)) (.v 4)
private noncomputable def Bfr97:FQ.R:=.le (.v 14) (.mul 16 (.k 12))
private noncomputable def Bfr98:FQ.R:=.le (.mul 16 (.add (.k 12) (.k 1))) (.v 14)
private noncomputable def Bfr99:FQ.R:=.le (.mul 16 (.add (.k 12) (.k 1))) (.v 3)
private noncomputable def Bfr100:FQ.R:=.le (.v 1) (.k 209)
private noncomputable def Bfr101:FQ.R:=.le (.add (.k 209) (.k 1)) (.v 4)
private noncomputable def Bfr102:FQ.R:=.le (.v 14) (.mul 16 (.k 13))
private noncomputable def Bfr103:FQ.R:=.le (.mul 16 (.add (.k 13) (.k 1))) (.v 14)
private noncomputable def Bfr104:FQ.R:=.le (.mul 16 (.add (.k 13) (.k 1))) (.v 3)
private noncomputable def Bfr105:FQ.R:=.le (.v 1) (.k 225)
private noncomputable def Bfr106:FQ.R:=.le (.add (.k 225) (.k 1)) (.v 4)
private noncomputable def Bfr107:FQ.R:=.le (.v 14) (.mul 16 (.k 14))
private noncomputable def Bfr108:FQ.R:=.le (.mul 16 (.add (.k 14) (.k 1))) (.v 14)
private noncomputable def Bfr109:FQ.R:=.le (.mul 16 (.add (.k 14) (.k 1))) (.v 3)
private noncomputable def Bfr110:FQ.R:=.le (.v 1) (.k 241)
private noncomputable def Bfr111:FQ.R:=.le (.add (.k 241) (.k 1)) (.v 4)
private noncomputable def Bfr112:FQ.R:=.le (.v 14) (.mul 16 (.k 15))
private noncomputable def Bfr113:FQ.R:=.le (.mul 16 (.add (.k 15) (.k 1))) (.v 14)
private noncomputable def Bfr114:FQ.R:=.le (.mul 16 (.add (.k 15) (.k 1))) (.v 3)
private noncomputable def Bfr115:FQ.R:=.le (.v 1) (.k 257)
private noncomputable def Bfr116:FQ.R:=.le (.add (.k 257) (.k 1)) (.v 4)
private noncomputable def Bfr117:FQ.R:=.le (.v 14) (.mul 16 (.k 16))
private noncomputable def Bfr118:FQ.R:=.le (.mul 16 (.add (.k 16) (.k 1))) (.v 14)
private noncomputable def Bfr119:FQ.R:=.le (.mul 16 (.add (.k 16) (.k 1))) (.v 3)
private noncomputable def Bfr120:FQ.R:=.le (.v 1) (.k 273)
private noncomputable def Bfr121:FQ.R:=.le (.sub (.v 15) (.v 14)) (.v 8)
private noncomputable def Bfr122:FQ.R:=.le (.add (.k 273) (.k 1)) (.v 4)
private noncomputable def Bfr123:FQ.R:=.le (.v 14) (.mul 16 (.k 17))
private noncomputable def Bfr124:FQ.R:=.le (.mul 16 (.add (.k 17) (.k 1))) (.v 14)
private noncomputable def Bfr125:FQ.R:=.le (.mul 16 (.add (.k 17) (.k 1))) (.v 3)
private noncomputable def Bfr126:FQ.R:=.le (.v 1) (.k 289)
private noncomputable def Bfr127:FQ.R:=.le (.add (.k 289) (.k 1)) (.v 4)
private noncomputable def Bfr128:FQ.R:=.le (.v 14) (.mul 16 (.k 18))
private noncomputable def Bfr129:FQ.R:=.le (.mul 16 (.add (.k 18) (.k 1))) (.v 14)
private noncomputable def Bfr130:FQ.R:=.le (.mul 16 (.add (.k 18) (.k 1))) (.v 3)
private noncomputable def Bfr131:FQ.R:=.le (.v 1) (.k 305)
private noncomputable def Bfr132:FQ.R:=.le (.add (.k 305) (.k 1)) (.v 4)
private noncomputable def Bfr133:FQ.R:=.le (.v 14) (.mul 16 (.k 19))
private noncomputable def Bfr134:FQ.R:=.le (.mul 16 (.add (.k 19) (.k 1))) (.v 14)
private noncomputable def Bfr135:FQ.R:=.le (.mul 16 (.add (.k 19) (.k 1))) (.v 3)
private noncomputable def Bfr136:FQ.R:=.le (.v 1) (.k 321)
private noncomputable def Bfr137:FQ.R:=.le (.add (.k 321) (.k 1)) (.v 4)
private noncomputable def Bfr138:FQ.R:=.le (.v 14) (.mul 16 (.k 20))
private noncomputable def Bfr139:FQ.R:=.le (.mul 16 (.add (.k 20) (.k 1))) (.v 14)
private noncomputable def Bfr140:FQ.R:=.le (.v 4) (.k 337)
private noncomputable def Bfr141:FQ.R:=.le (.add (.k 337) (.k 1)) (.v 4)
private noncomputable def Bfr142:FQ.R:=.le (.v 14) (.mul 16 (.k 21))
private noncomputable def Bfr143:FQ.R:=.le (.mul 16 (.add (.k 21) (.k 1))) (.v 14)
private noncomputable def Bfr144:FQ.R:=.le (.v 4) (.k 353)
private noncomputable def Bfr145:FQ.R:=.le (.add (.k 353) (.k 1)) (.v 4)
private noncomputable def Bfr146:FQ.R:=.le (.v 14) (.mul 16 (.k 22))
private noncomputable def Bfr147:FQ.R:=.le (.mul 16 (.add (.k 22) (.k 1))) (.v 14)
private noncomputable def Bfr148:FQ.R:=.le (.v 4) (.k 369)
private noncomputable def Bfr149:FQ.R:=.le (.add (.k 369) (.k 1)) (.v 4)
private noncomputable def Bfr150:FQ.R:=.le (.v 14) (.mul 16 (.k 23))
private noncomputable def Bfr151:FQ.R:=.le (.mul 16 (.add (.k 23) (.k 1))) (.v 14)
private noncomputable def Bfr152:FQ.R:=.le (.v 4) (.k 385)
private noncomputable def Bfr153:FQ.R:=.le (.add (.k 385) (.k 1)) (.v 4)
private noncomputable def Bfr154:FQ.R:=.le (.v 14) (.mul 16 (.k 24))
private noncomputable def Bfr155:FQ.R:=.le (.mul 16 (.add (.k 24) (.k 1))) (.v 14)
private noncomputable def Bfr156:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def Bfr157:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def Bfr158:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def Bfr159:FQ.R:=.le (.mul 3 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr160:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def Bfr161:FQ.R:=.le (.v 17) (.v 14)
private noncomputable def Bfr162:FQ.R:=.le (.mul (-4) (.v 14)) (.v 13)
private noncomputable def Bfr163:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 15))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def Bfr164:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def Bfr165:FQ.R:=.le (.sub (.v 16) (.mul 2 (.v 14))) (.v 12)
private noncomputable def Bfr166:FQ.R:=.le (.v 16) (.v 14)
private noncomputable def Bfr167:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def Bfr168:FQ.R:=.le (.sub (.v 17) (.mul 2 (.v 14))) (.v 12)
private noncomputable def Bfr169:FQ.R:=.le (.v 17) (.mul 2 (.v 14))
private noncomputable def Bfr170:FQ.R:=.le (.mul 2 (.v 14)) (.v 11)
private noncomputable def Bfr171:FQ.R:=.le (.mul 1 (.v 14)) (.v 13)
private noncomputable def Bfr172:FQ.R:=.le (.v 16) (.mul 2 (.v 14))
private noncomputable def Bfr173:FQ.R:=.le (.sub (.v 17) (.v 14)) (.v 11)
private noncomputable def Bfr174:FQ.R:=.le (.v 17) (.mul 3 (.v 14))
private noncomputable def Bfr175:FQ.R:=.le (.mul 6 (.v 14)) (.v 13)
private noncomputable def Bfr176:FQ.R:=.le (.sub (.v 16) (.v 14)) (.v 11)
private noncomputable def Bfr177:FQ.R:=.le (.v 16) (.mul 3 (.v 14))
private noncomputable def Bfr178:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def Bfr179:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def Bfr180:FQ.R:=.le (.mul 4 (.v 14)) (.v 11)
private noncomputable def Bfr181:FQ.R:=.le (.mul 3 (.v 14)) (.v 12)
private noncomputable def Bfr182:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def Bfr183:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def Bfr184:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def Bfr185:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def Bfr186:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def Bfr187:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def Bfr188:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr189:FQ.R:=.le (.mul 2 (.v 14)) (.v 15)
private noncomputable def Bfr190:FQ.R:=.le (.add (.mul (-2) (.v 14)) (.mul 2 (.v 17))) (.v 13)
private noncomputable def Bfr191:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def Bfr192:FQ.R:=.le (.add (.mul (-2) (.v 14)) (.mul 2 (.v 16))) (.v 13)
private noncomputable def Bfr193:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def Bfr194:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def Bfr195:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def Bfr196:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def Bfr197:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def Bfr198:FQ.R:=.le (.v 6) (.v 7)
private noncomputable def Bfr199:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def Bfr200:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 4))
private noncomputable def Bfr201:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.v 6))
private noncomputable def Bfr202:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.v 6))
private noncomputable def Bfr203:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def Bfr204:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def Bfr205:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 15)) (.v 16)) (.v 4))
private noncomputable def Bfr206:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.v 14))
private noncomputable def Bfr207:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.v 14))
private noncomputable def Bfr208:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 12))
private noncomputable def Bfr209:FQ.R:=.le (.mul 4 (.add (.k 12) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6)))
private noncomputable def Bfr210:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 5)) (.v 0))
private noncomputable def Bfr211:FQ.R:=.eq (.v 4) (.v 3)
private noncomputable def Bfr212:FQ.R:=.le (.add (.sub (.sub (.v 2) (.mul 2 (.v 0))) (.v 5)) (.mul 3 (.v 1))) (.mul 2 (.neg (.k 30)))
private noncomputable def Bfr213:FQ.R:=.le (.sub (.sub (.v 0) (.v 4)) (.v 1)) (.mul 2 (.neg (.k 15)))
private noncomputable def Bfr214:FQ.R:=.le (.v 3) (.mul 16 (.k 9))
private noncomputable def Bfr215:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 16)) (.mul 3 (.v 6))) (.mul 2 (.neg (.k 33)))
private noncomputable def Bfr216:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 25))
private noncomputable def Bfr217:FQ.R:=.le (.mul 4 (.add (.k 25) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul 2 (.v 6)))
private noncomputable def Bfr218:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 17))
private noncomputable def Bfr219:FQ.R:=.le (.mul 4 (.add (.k 17) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6)))
private noncomputable def Bfr220:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 28))
private noncomputable def Bfr221:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 4 (.v 4))
private noncomputable def Bfr222:FQ.R:=.le (.mul 4 (.add (.k 17) (.k 1))) (.add (.sub (.sub (.v 3) (.v 1)) (.v 5)) (.mul 2 (.v 2)))
private noncomputable def Bfr223:FQ.R:=.le (.mul 4 (.add (.k 28) (.k 1))) (.add (.add (.v 0) (.v 5)) (.mul 2 (.v 2)))
private noncomputable def Bfr224:FQ.R:=.le (.v 4) (.mul 16 (.k 11))
private noncomputable def Bfr225:FQ.R:=.le (.mul 2 (.add (.neg (.k 33)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 16)) (.mul 3 (.v 6)))
private noncomputable def Bfr226:FQ.R:=.le (.mul 2 (.add (.neg (.k 15)) (.k 1))) (.sub (.sub (.v 4) (.v 15)) (.v 6))
private noncomputable def Bfr227:FQ.R:=.le (.mul 2 (.add (.neg (.k 30)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 16)) (.mul 3 (.v 6)))
private noncomputable def Bfr228:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.v 14))
private noncomputable def Bfr229:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def Bfr230:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 15)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr231:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 14))
private noncomputable def Bfr232:FQ.R:=.le (.mul 7 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr233:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def Bfr234:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def Bfr235:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def Bfr236:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr237:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def Bfr238:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def Bfr239:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr240:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def Bfr241:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def Bfr242:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def Bfr243:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def Bfr244:FQ.R:=.le (.mul 8 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr245:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.v 14))
private noncomputable def Bfr246:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.v 14))
private noncomputable def Bfr247:FQ.R:=.le (.mul 11 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr248:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.v 14))
private noncomputable def Bfr249:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.v 14))
private noncomputable def Bfr250:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 63))
private noncomputable def Bfr251:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def Bfr252:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 2))
private noncomputable def Bfr253:FQ.R:=.eq (.v 6) (.mul 3 (.v 5))
private noncomputable def Bfr254:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def Bfr255:FQ.R:=.le (.mul 4 (.add (.k 63) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 7)) (.mul 2 (.v 3)))
private noncomputable def Bfr256:FQ.R:=.le (.v 5) (.mul 16 (.k 8))
private noncomputable def Bfr257:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 71))
private noncomputable def Bfr258:FQ.R:=.le (.mul 4 (.add (.k 71) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 7)) (.mul 2 (.v 3)))
private noncomputable def Bfr259:FQ.R:=.le (.v 5) (.mul 16 (.k 9))
private noncomputable def Bfr260:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 79))
private noncomputable def Bfr261:FQ.R:=.le (.mul 4 (.add (.k 79) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 7)) (.mul 2 (.v 3)))
private noncomputable def Bfr262:FQ.R:=.le (.v 5) (.mul 16 (.k 10))
private noncomputable def Bfr263:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 87))
private noncomputable def Bfr264:FQ.R:=.le (.mul 4 (.add (.k 87) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 7)) (.mul 2 (.v 3)))
private noncomputable def Bfr265:FQ.R:=.le (.v 5) (.mul 16 (.k 11))
private noncomputable def Bfr266:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 95))
private noncomputable def Bfr267:FQ.R:=.le (.mul 4 (.add (.k 95) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 7)) (.mul 2 (.v 3)))
private noncomputable def Bfr268:FQ.R:=.le (.v 5) (.mul 16 (.k 12))
private noncomputable def Bfr269:FQ.R:=.le (.mul 17 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr270:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 33638215 (.sub (.v 0) (.v 1))) (.mul 1819232 (.v 1))) (.mul (-29684566) (.v 2))) (.mul 7372929 (.v 3))) (.mul 7469954 (.sub (.v 4) (.v 5)))) (.mul (-3691073) (.v 6))) (.mul (-4841122) (.sub (.v 7) (.v 5)))) (.mul 652177 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 876866 (.v 10))) (.mul 131375 (.v 11))) (.mul 250773 (.v 12))) (.mul 376351 (.v 13))) (.k 0)
private noncomputable def Bfr271:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def Bfr272:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def Bfr273:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def Bfr274:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def Bfr275:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def Bfr276:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def Bfr277:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def Bfr278:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def Bfr279:FQ.R:=.le (.add (.sub (.v 14) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def Bfr280:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 14))
private noncomputable def Bfr281:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def Bfr282:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def Bfr283:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul (-2) (.v 6))
private noncomputable def Bfr284:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 31))
private noncomputable def Bfr285:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr286:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 33638215 (.sub (.v 0) (.v 1))) (.mul 1819232 (.v 1))) (.mul (-29684566) (.v 2))) (.mul 7372929 (.v 3))) (.mul 7469954 (.sub (.v 4) (.v 5)))) (.mul (-3691073) (.v 6))) (.mul (-4841122) (.sub (.v 7) (.v 5)))) (.mul 652177 (.v 8))) (.mul 50 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-3535871) (.v 15))) (.mul 876866 (.v 10))) (.mul 131375 (.v 11))) (.mul 250773 (.v 12))) (.mul 376351 (.v 13))) (.k 0)
private noncomputable def Bfr287:FQ.R:=.le (.mul 16 (.add (.k 20) (.k 1))) (.v 3)
private noncomputable def Bfr288:FQ.R:=.le (.v 1) (.k 337)
private noncomputable def Bfr289:FQ.R:=.le (.mul 16 (.add (.k 21) (.k 1))) (.v 3)
private noncomputable def Bfr290:FQ.R:=.le (.v 1) (.k 353)
private noncomputable def Bfr291:FQ.R:=.le (.mul 16 (.add (.k 22) (.k 1))) (.v 3)
private noncomputable def Bfr292:FQ.R:=.le (.v 1) (.k 369)
private noncomputable def Bfr293:FQ.R:=.le (.mul 16 (.add (.k 23) (.k 1))) (.v 3)
private noncomputable def Bfr294:FQ.R:=.le (.v 1) (.k 385)
private noncomputable def Bfr295:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def Bfr296:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def Bfr297:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def Bfr298:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def Bfr299:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def Bfr300:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def Bfr301:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 7)
private noncomputable def Bfr302:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 13))
private noncomputable def Bfr303:FQ.R:=.le (.v 4) (.v 5)
private noncomputable def Bfr304:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 1))
private noncomputable def Bfr305:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def Bfr306:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def Bfr307:FQ.R:=.le (.mul 4 (.add (.k 12) (.k 1))) (.add (.sub (.sub (.v 3) (.v 1)) (.v 6)) (.mul 2 (.v 2)))
private noncomputable def Bfr308:FQ.R:=.le (.v 4) (.mul 16 (.k 8))
private noncomputable def Bfr309:FQ.R:=.le (.add (.sub (.sub (.v 2) (.mul 2 (.v 0))) (.v 5)) (.mul 3 (.v 1))) (.mul 2 (.neg (.k 25)))
private noncomputable def Bfr310:FQ.R:=.le (.mul 4 (.add (.k 13) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def Bfr311:FQ.R:=.le (.v 3) (.mul 16 (.k 8))
private noncomputable def Bfr312:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 16)) (.mul 3 (.v 6))) (.mul 2 (.neg (.k 28)))
private noncomputable def Bfr313:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 22))
private noncomputable def Bfr314:FQ.R:=.le (.mul 4 (.add (.k 22) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul 2 (.v 6)))
private noncomputable def Bfr315:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 16))
private noncomputable def Bfr316:FQ.R:=.le (.mul 4 (.add (.k 16) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6)))
private noncomputable def Bfr317:FQ.R:=.le (.mul 4 (.add (.k 16) (.k 1))) (.add (.sub (.sub (.v 3) (.v 1)) (.v 5)) (.mul 2 (.v 2)))
private noncomputable def Bfr318:FQ.R:=.le (.mul 4 (.add (.k 25) (.k 1))) (.add (.add (.v 0) (.v 5)) (.mul 2 (.v 2)))
private noncomputable def Bfr319:FQ.R:=.le (.v 4) (.mul 16 (.k 10))
private noncomputable def Bfr320:FQ.R:=.le (.mul 2 (.add (.neg (.k 28)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 16)) (.mul 3 (.v 6)))
private noncomputable def Bfr321:FQ.R:=.le (.mul 2 (.add (.neg (.k 25)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 16)) (.mul 3 (.v 6)))
private noncomputable def Bfr322:FQ.R:=.le (.sub (.sub (.v 4) (.v 15)) (.v 6)) (.mul 2 (.neg (.k 14)))
private noncomputable def Bfr323:FQ.R:=.le (.mul 2 (.add (.neg (.k 25)) (.k 1))) (.add (.sub (.sub (.v 2) (.mul 2 (.v 0))) (.v 5)) (.mul 3 (.v 1)))
private noncomputable def Bfr324:FQ.R:=.le (.mul 2 (.add (.neg (.k 14)) (.k 1))) (.sub (.sub (.v 0) (.v 4)) (.v 1))
private noncomputable def Bfr325:FQ.R:=.le (.k 0) (.sub (.v 16) (.v 17))
private noncomputable def Bfr326:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def Bfr327:FQ.R:=.le (.sub (.sub (.v 4) (.v 15)) (.v 6)) (.mul 2 (.neg (.k 20)))
private noncomputable def Bfr328:FQ.R:=.le (.mul 2 (.add (.neg (.k 20)) (.k 1))) (.sub (.sub (.v 4) (.v 15)) (.v 6))
private noncomputable def Bfr329:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def Bfr330:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def Bfr331:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def Bfr332:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 64))
private noncomputable def Bfr333:FQ.R:=.le (.mul 4 (.add (.k 64) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6)))
private noncomputable def Bfr334:FQ.R:=.le (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.v 6)) (.mul 2 (.neg (.k 1)))
private noncomputable def Bfr335:FQ.R:=.eq (.v 4) (.mul 3 (.v 3))
private noncomputable def Bfr336:FQ.R:=.le (.mul 4 (.add (.k 64) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def Bfr337:FQ.R:=.le (.mul 2 (.add (.neg (.k 1)) (.k 1))) (.sub (.sub (.mul 3 (.v 0)) (.mul 2 (.v 4))) (.v 1))
private noncomputable def Bfr338:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 72))
private noncomputable def Bfr339:FQ.R:=.le (.mul 4 (.add (.k 72) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def Bfr340:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 80))
private noncomputable def Bfr341:FQ.R:=.le (.mul 4 (.add (.k 80) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def Bfr342:FQ.R:=.le (.v 3) (.mul 16 (.k 10))
private noncomputable def Bfr343:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 88))
private noncomputable def Bfr344:FQ.R:=.le (.mul 4 (.add (.k 88) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def Bfr345:FQ.R:=.le (.v 3) (.mul 16 (.k 11))
private noncomputable def Bfr346:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 96))
private noncomputable def Bfr347:FQ.R:=.le (.mul 4 (.add (.k 96) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def Bfr348:FQ.R:=.le (.v 3) (.mul 16 (.k 12))
private noncomputable def Bfr349:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 104))
private noncomputable def Bfr350:FQ.R:=.le (.mul 4 (.add (.k 104) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def Bfr351:FQ.R:=.le (.v 3) (.mul 16 (.k 13))
private noncomputable def Bfr352:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 112))
private noncomputable def Bfr353:FQ.R:=.le (.mul 4 (.add (.k 112) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def Bfr354:FQ.R:=.le (.v 3) (.mul 16 (.k 14))
private noncomputable def Bfr355:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 120))
private noncomputable def Bfr356:FQ.R:=.le (.mul 4 (.add (.k 120) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def Bfr357:FQ.R:=.le (.v 3) (.mul 16 (.k 15))
private noncomputable def Bfr358:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 128))
private noncomputable def Bfr359:FQ.R:=.le (.mul 4 (.add (.k 128) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def Bfr360:FQ.R:=.le (.v 3) (.mul 16 (.k 16))
private noncomputable def Bfr361:FQ.R:=.eq (.v 3) (.mul 3 (.v 2))
private noncomputable def Bfr362:FQ.R:=.le (.mul 2 (.add (.neg (.k 1)) (.k 1))) (.sub (.sub (.mul 3 (.v 0)) (.mul 2 (.v 3))) (.v 1))
private noncomputable def Bfr363:FQ.R:=.le (.sub (.sub (.v 0) (.v 3)) (.v 1)) (.mul 2 (.neg (.k 137)))
private noncomputable def Bfr364:FQ.R:=.le (.v 2) (.mul 16 (.k 17))
private noncomputable def Bfr365:FQ.R:=.le (.sub (.sub (.v 0) (.v 3)) (.v 1)) (.mul 2 (.neg (.k 145)))
private noncomputable def Bfr366:FQ.R:=.le (.v 2) (.mul 16 (.k 18))
private noncomputable def Bfr367:FQ.R:=.le (.sub (.sub (.v 0) (.v 3)) (.v 1)) (.mul 2 (.neg (.k 153)))
private noncomputable def Bfr368:FQ.R:=.le (.v 2) (.mul 16 (.k 19))
private noncomputable def Bfr369:FQ.R:=.le (.sub (.sub (.v 0) (.v 3)) (.v 1)) (.mul 2 (.neg (.k 161)))
private noncomputable def Bfr370:FQ.R:=.le (.v 2) (.mul 16 (.k 20))
private noncomputable def Bfr371:FQ.R:=.le (.sub (.sub (.v 0) (.v 3)) (.v 1)) (.mul 2 (.neg (.k 169)))
private noncomputable def Bfr372:FQ.R:=.le (.v 2) (.mul 16 (.k 21))
private noncomputable def Bfr373:FQ.R:=.le (.mul 2 (.add (.neg (.k 1)) (.k 1))) (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.v 6))
private noncomputable def Bfr374:FQ.R:=.le (.mul 2 (.add (.neg (.k 169)) (.k 1))) (.sub (.sub (.v 4) (.v 15)) (.v 6))
private noncomputable def Bfr375:FQ.R:=.le (.mul 2 (.add (.neg (.k 161)) (.k 1))) (.sub (.sub (.v 4) (.v 15)) (.v 6))
private noncomputable def Bfr376:FQ.R:=.le (.mul 2 (.add (.neg (.k 153)) (.k 1))) (.sub (.sub (.v 4) (.v 15)) (.v 6))
private noncomputable def Bfr377:FQ.R:=.le (.mul 2 (.add (.neg (.k 145)) (.k 1))) (.sub (.sub (.v 4) (.v 15)) (.v 6))
private noncomputable def Bfr378:FQ.R:=.le (.mul 2 (.add (.neg (.k 137)) (.k 1))) (.sub (.sub (.v 4) (.v 15)) (.v 6))
private noncomputable def Bfr379:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
@[reducible] private noncomputable def Bfrc0:List FQ.C:=[⟨[Bfr182,Bfr183,Bfr184],[1,1,1]⟩]
private theorem Bfrk0:FQ.allOk 2 Bfrc0=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc1:List FQ.C:=[⟨[Bfr182,Bfr361,Bfr362,Bfr363,Bfr364],[2,1,1,3,3]⟩,⟨[Bfr182,Bfr361,Bfr362,Bfr365,Bfr366],[2,1,1,3,3]⟩,⟨[Bfr182,Bfr361,Bfr362,Bfr367,Bfr368],[2,1,1,3,3]⟩,⟨[Bfr182,Bfr361,Bfr362,Bfr369,Bfr370],[2,1,1,3,3]⟩,⟨[Bfr182,Bfr361,Bfr362,Bfr371,Bfr372],[2,1,1,3,3]⟩,⟨[Bfr237,Bfr5,Bfr379,Bfr46,Bfr300],[3,2,1,1,2]⟩]
private theorem Bfrk1:FQ.allOk 4 Bfrc1=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc2:List FQ.C:=[⟨[Bfr54,Bfr55,Bfr56,Bfr57,Bfr58],[4,2,(-1),4,4]⟩,⟨[Bfr54,Bfr56,Bfr72,Bfr73,Bfr74],[4,(-1),2,4,4]⟩,⟨[Bfr54,Bfr56,Bfr80,Bfr81,Bfr82],[4,(-1),2,4,4]⟩,⟨[Bfr54,Bfr56,Bfr88,Bfr89,Bfr90],[4,(-1),2,4,4]⟩]
private theorem Bfrk2:FQ.allOk 5 Bfrc2=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc3:List FQ.C:=[⟨[Bfr47,Bfr48,Bfr49,Bfr50,Bfr51,Bfr52,Bfr53],[10,12,1,6,10,(-6),2]⟩,⟨[Bfr48,Bfr49,Bfr50,Bfr70,Bfr71,Bfr52,Bfr53],[12,1,6,10,10,(-6),2]⟩,⟨[Bfr48,Bfr49,Bfr50,Bfr78,Bfr79,Bfr52,Bfr53],[12,1,6,10,10,(-6),2]⟩,⟨[Bfr48,Bfr49,Bfr50,Bfr86,Bfr87,Bfr52,Bfr53],[12,1,6,10,10,(-6),2]⟩,⟨[Bfr48,Bfr49,Bfr50,Bfr94,Bfr95,Bfr52,Bfr53],[12,1,6,10,10,(-6),2]⟩,⟨[Bfr48,Bfr49,Bfr50,Bfr99,Bfr100,Bfr52,Bfr53],[12,1,6,10,10,(-6),2]⟩,⟨[Bfr48,Bfr49,Bfr50,Bfr104,Bfr105,Bfr52,Bfr53],[12,1,6,10,10,(-6),2]⟩,⟨[Bfr48,Bfr49,Bfr50,Bfr109,Bfr110,Bfr52,Bfr53],[12,1,6,10,10,(-6),2]⟩,⟨[Bfr48,Bfr49,Bfr50,Bfr114,Bfr115,Bfr52,Bfr53],[12,1,6,10,10,(-6),2]⟩,⟨[Bfr48,Bfr49,Bfr50,Bfr119,Bfr120,Bfr52,Bfr53],[12,1,6,10,10,(-6),2]⟩,⟨[Bfr48,Bfr49,Bfr50,Bfr125,Bfr126,Bfr52,Bfr53],[12,1,6,10,10,(-6),2]⟩,⟨[Bfr48,Bfr49,Bfr50,Bfr130,Bfr131,Bfr52,Bfr53],[12,1,6,10,10,(-6),2]⟩,⟨[Bfr48,Bfr49,Bfr50,Bfr135,Bfr136,Bfr52,Bfr53],[12,1,6,10,10,(-6),2]⟩,⟨[Bfr210,Bfr211,Bfr212,Bfr213,Bfr214],[(-1),1,1,3,1]⟩,⟨[Bfr54,Bfr221,Bfr222,Bfr223,Bfr224],[16,1,4,4,4]⟩,⟨[Bfr237,Bfr3,Bfr238,Bfr239,Bfr240,Bfr52],[2,1,1,1,(-3),1]⟩,⟨[Bfr242,Bfr238,Bfr243,Bfr240,Bfr52],[1,1,1,(-5),1]⟩,⟨[Bfr47,Bfr48,Bfr49,Bfr50,Bfr52,Bfr53,Bfr51],[10,12,1,6,(-6),2,10]⟩,⟨[Bfr48,Bfr49,Bfr50,Bfr52,Bfr53,Bfr70,Bfr71],[12,1,6,(-6),2,10,10]⟩,⟨[Bfr48,Bfr49,Bfr50,Bfr52,Bfr53,Bfr78,Bfr79],[12,1,6,(-6),2,10,10]⟩,⟨[Bfr48,Bfr49,Bfr50,Bfr52,Bfr53,Bfr86,Bfr87],[12,1,6,(-6),2,10,10]⟩,⟨[Bfr48,Bfr49,Bfr50,Bfr52,Bfr53,Bfr94,Bfr95],[12,1,6,(-6),2,10,10]⟩,⟨[Bfr48,Bfr49,Bfr50,Bfr52,Bfr53,Bfr99,Bfr100],[12,1,6,(-6),2,10,10]⟩,⟨[Bfr48,Bfr49,Bfr50,Bfr52,Bfr53,Bfr104,Bfr105],[12,1,6,(-6),2,10,10]⟩,⟨[Bfr48,Bfr49,Bfr50,Bfr52,Bfr53,Bfr109,Bfr110],[12,1,6,(-6),2,10,10]⟩,⟨[Bfr48,Bfr49,Bfr50,Bfr52,Bfr53,Bfr114,Bfr115],[12,1,6,(-6),2,10,10]⟩,⟨[Bfr48,Bfr49,Bfr50,Bfr52,Bfr53,Bfr119,Bfr120],[12,1,6,(-6),2,10,10]⟩,⟨[Bfr48,Bfr49,Bfr50,Bfr52,Bfr53,Bfr125,Bfr126],[12,1,6,(-6),2,10,10]⟩,⟨[Bfr48,Bfr49,Bfr50,Bfr52,Bfr53,Bfr130,Bfr131],[12,1,6,(-6),2,10,10]⟩,⟨[Bfr48,Bfr49,Bfr50,Bfr52,Bfr53,Bfr135,Bfr136],[12,1,6,(-6),2,10,10]⟩,⟨[Bfr48,Bfr49,Bfr50,Bfr52,Bfr53,Bfr287,Bfr288],[12,1,6,(-6),2,10,10]⟩,⟨[Bfr48,Bfr49,Bfr50,Bfr52,Bfr53,Bfr289,Bfr290],[12,1,6,(-6),2,10,10]⟩]
private theorem Bfrk3:FQ.allOk 6 Bfrc3=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc4:List FQ.C:=[⟨[Bfr48,Bfr49,Bfr50,Bfr52,Bfr53,Bfr291,Bfr292],[12,1,6,(-6),2,10,10]⟩,⟨[Bfr48,Bfr49,Bfr50,Bfr52,Bfr53,Bfr293,Bfr294],[12,1,6,(-6),2,10,10]⟩,⟨[Bfr210,Bfr211,Bfr309,Bfr310,Bfr311],[1,2,2,3,2]⟩,⟨[Bfr54,Bfr221,Bfr317,Bfr318,Bfr319],[16,1,4,4,4]⟩,⟨[Bfr47,Bfr48,Bfr210,Bfr323,Bfr324],[1,1,1,1,3]⟩,⟨[Bfr182,Bfr210,Bfr335,Bfr336,Bfr337,Bfr311],[4,3,2,3,2,6]⟩,⟨[Bfr182,Bfr210,Bfr335,Bfr337,Bfr339,Bfr214],[4,3,2,2,3,6]⟩,⟨[Bfr182,Bfr210,Bfr335,Bfr337,Bfr341,Bfr342],[4,3,2,2,3,6]⟩,⟨[Bfr182,Bfr210,Bfr335,Bfr337,Bfr344,Bfr345],[4,3,2,2,3,6]⟩,⟨[Bfr182,Bfr210,Bfr335,Bfr337,Bfr347,Bfr348],[4,3,2,2,3,6]⟩,⟨[Bfr182,Bfr210,Bfr335,Bfr337,Bfr350,Bfr351],[4,3,2,2,3,6]⟩,⟨[Bfr182,Bfr210,Bfr335,Bfr337,Bfr353,Bfr354],[4,3,2,2,3,6]⟩,⟨[Bfr182,Bfr210,Bfr335,Bfr337,Bfr356,Bfr357],[4,3,2,2,3,6]⟩,⟨[Bfr182,Bfr210,Bfr335,Bfr337,Bfr359,Bfr360],[4,3,2,2,3,6]⟩]
private theorem Bfrk4:FQ.allOk 6 Bfrc4=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc5:List FQ.C:=[⟨[Bfr195,Bfr197,Bfr281,Bfr282,Bfr283,Bfr284],[4,2,4,4,1,4]⟩,⟨[Bfr54,Bfr303,Bfr304,Bfr221,Bfr305,Bfr306,Bfr307,Bfr308],[10,2,(-1),1,(-6),2,5,2]⟩]
private theorem Bfrk5:FQ.allOk 7 Bfrc5=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc6:List FQ.C:=[⟨[Bfr237,Bfr251,Bfr252,Bfr238,Bfr253,Bfr240,Bfr254,Bfr255,Bfr256],[6,2,1,2,2,(-10),(-2),3,6]⟩,⟨[Bfr237,Bfr251,Bfr252,Bfr238,Bfr253,Bfr240,Bfr254,Bfr258,Bfr259],[6,2,1,2,2,(-10),(-2),3,6]⟩,⟨[Bfr237,Bfr251,Bfr252,Bfr238,Bfr253,Bfr240,Bfr254,Bfr261,Bfr262],[6,2,1,2,2,(-10),(-2),3,6]⟩,⟨[Bfr237,Bfr251,Bfr252,Bfr238,Bfr253,Bfr240,Bfr254,Bfr264,Bfr265],[6,2,1,2,2,(-10),(-2),3,6]⟩,⟨[Bfr237,Bfr251,Bfr252,Bfr238,Bfr253,Bfr240,Bfr254,Bfr267,Bfr268],[6,2,1,2,2,(-10),(-2),3,6]⟩]
private theorem Bfrk6:FQ.allOk 8 Bfrc6=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc7:List FQ.C:=[⟨[Bfr193,Bfr194,Bfr1,Bfr195,Bfr196,Bfr197,Bfr198,Bfr199,Bfr200,Bfr201],[14,6,1,2,2,2,2,5,(-1),1]⟩,⟨[Bfr193,Bfr194,Bfr1,Bfr195,Bfr196,Bfr197,Bfr198,Bfr199,Bfr200,Bfr202],[14,6,1,2,2,1,2,5,(-1),1]⟩]
private theorem Bfrk7:FQ.allOk 9 Bfrc7=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc8:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12,Bfr13,Bfr14],[2,1089710,6327627,11404940,1199,31351550,1493888,20004621614,10000000000,4622813,7917792,12029320,221044,474530,612376]⟩,⟨[Bfr270,Bfr1,Bfr194,Bfr4,Bfr5,Bfr36,Bfr6,Bfr271,Bfr7,Bfr9,Bfr272,Bfr12,Bfr13,Bfr14,Bfr233],[3,1956531,18970406,9027328,83242898,12214051,2630598,459675,13340592,10613544,2309315,394125,752319,1129053,15000000000]⟩,⟨[Bfr270,Bfr1,Bfr2,Bfr193,Bfr194,Bfr36,Bfr6,Bfr185,Bfr7,Bfr9,Bfr272,Bfr12,Bfr13,Bfr14,Bfr273],[1,652177,30756742,228305730,61818734,31818983,876866,5000000000,66266798,34447815,(-26977861),131375,250773,376351,83242898]⟩,⟨[Bfr270,Bfr1,Bfr4,Bfr5,Bfr6,Bfr185,Bfr271,Bfr8,Bfr10,Bfr272,Bfr12,Bfr13,Bfr14,Bfr274,Bfr46],[1,652177,756991,31818983,876866,4998685584,1871841,1314416,1819232,3021890,131375,250773,376351,10394819,26046102]⟩]
private theorem Bfrk8:FQ.allOk 14 Bfrc8=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc9:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr7,Bfr8,Bfr15,Bfr9,Bfr10,Bfr11,Bfr12,Bfr13,Bfr16,Bfr17],[2,1089710,6327627,11404940,1199,31351550,20004621614,10000000000,1493888,4622813,7917792,12029320,221044,474530,1493888,612376]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr15,Bfr9,Bfr10,Bfr20,Bfr21],[2,1089710,221044,474530,18356947,11404940,1199,31351550,1493888,20004621614,10000000000,98,4622813,19947112,(-3007330),612376]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr2,Bfr3,Bfr4,Bfr5,Bfr7,Bfr8,Bfr15,Bfr9,Bfr10,Bfr20,Bfr16,Bfr17],[2,1089710,221044,474530,18356947,11404940,1199,31351550,20004621614,10000000000,3331114,4622813,19947112,(-3007330),1493888,612376]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr2,Bfr3,Bfr5,Bfr6,Bfr7,Bfr8,Bfr15,Bfr9,Bfr10,Bfr22,Bfr23,Bfr24],[2,1089710,221044,474530,18356947,11404940,31351550,1493888,20004624012,10000000000,1170300,4624012,19945913,1199,3007330,612376]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr3,Bfr5,Bfr6,Bfr7,Bfr8,Bfr25,Bfr15,Bfr26,Bfr11,Bfr27,Bfr28,Bfr29,Bfr30],[2,1089710,221044,12993906,31351550,1493888,19998408636,10000000000,3032648,1215125,6212978,19947112,4624012,3135451,474530,612376]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr3,Bfr5,Bfr7,Bfr8,Bfr25,Bfr15,Bfr26,Bfr11,Bfr27,Bfr28,Bfr16,Bfr17],[2,1089710,221044,474530,12993906,31351550,19998408636,10000000000,3032648,3459235,6212978,19947112,4624012,3135451,1493888,612376]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr3,Bfr5,Bfr6,Bfr7,Bfr8,Bfr25,Bfr15,Bfr26,Bfr11,Bfr27,Bfr31,Bfr32],[2,1089710,221044,474530,12993906,31351550,1493888,19998408636,10000000000,3032648,201790,6212978,19947112,4624012,2523075,612376]⟩,⟨[Bfr270,Bfr1,Bfr3,Bfr5,Bfr6,Bfr185,Bfr272,Bfr12,Bfr13,Bfr14,Bfr275,Bfr186,Bfr276,Bfr187,Bfr277,Bfr278],[1,652177,1819232,31818983,876866,5000000000,(-19586980),131375,250773,376351,12214051,29684566,12214051,2628832,3691073,27056934]⟩,⟨[Bfr270,Bfr1,Bfr2,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr8,Bfr10,Bfr272,Bfr12,Bfr13,Bfr14,Bfr279,Bfr280],[1,652177,3384623,8682034,30106198,1712785,876866,4998685584,1314416,7075696,4735875,131375,250773,376351,8683234,4341617]⟩,⟨[Bfr270,Bfr1,Bfr2,Bfr193,Bfr194,Bfr5,Bfr36,Bfr7,Bfr8,Bfr15,Bfr9,Bfr272,Bfr12,Bfr13,Bfr16,Bfr17],[3,1956531,9027328,18974006,18970406,83242898,12214051,30032314598,15000000000,2630598,20100547,2309315,394125,752319,2630598,1129053]⟩,⟨[Bfr270,Bfr1,Bfr18,Bfr19,Bfr2,Bfr193,Bfr194,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr15,Bfr10,Bfr20,Bfr21],[4,2608708,525500,1003092,34091912,20553420,41579276,10515328,127275932,3507464,39989484672,20000000000,325033,48856204,(-7372929),1505404]⟩,⟨[Bfr270,Bfr1,Bfr18,Bfr19,Bfr2,Bfr193,Bfr194,Bfr5,Bfr7,Bfr8,Bfr15,Bfr9,Bfr10,Bfr20,Bfr16,Bfr17],[4,2608708,525500,1003092,44607240,41584076,41579276,127275932,40010515328,20000000000,8348709,10515328,48856204,(-7372929),3507464,1505404]⟩,⟨[Bfr270,Bfr1,Bfr18,Bfr19,Bfr2,Bfr194,Bfr5,Bfr6,Bfr7,Bfr8,Bfr15,Bfr9,Bfr10,Bfr22,Bfr23,Bfr24],[4,2608708,525500,1003092,23815202,41579276,127275932,3507464,40010515328,20000000000,3181750,10515328,28064166,20792038,7372929,1505404]⟩,⟨[Bfr270,Bfr1,Bfr18,Bfr194,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr15,Bfr26,Bfr11,Bfr27,Bfr28,Bfr29,Bfr30],[2,1304354,262750,18665156,55870779,7767187,1753732,19994742336,10000000000,1465277,7382146,1126541,13024851,3734977,501546,752702]⟩,⟨[Bfr270,Bfr1,Bfr18,Bfr19,Bfr194,Bfr5,Bfr36,Bfr7,Bfr8,Bfr15,Bfr26,Bfr11,Bfr27,Bfr28,Bfr16,Bfr17],[2,1304354,262750,501546,18665156,55870779,7767187,19994742336,10000000000,4222867,7382146,1126541,13024851,3734977,1753732,752702]⟩,⟨[Bfr270,Bfr1,Bfr18,Bfr19,Bfr2,Bfr194,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr11,Bfr31,Bfr32,Bfr285,Bfr60],[4,2608708,525500,1003092,2602176,34728136,120424792,6851140,3507464,39989484672,20000000000,28302784,1622933,1505404,17366468,8318242]⟩,⟨[Bfr270,Bfr1,Bfr18,Bfr19,Bfr194,Bfr35,Bfr5,Bfr6,Bfr7,Bfr8,Bfr26,Bfr11,Bfr27,Bfr31,Bfr32,Bfr69],[2,1304354,262750,501546,18665156,7767187,63637966,1753732,19994742336,10000000000,7382146,16660915,5257664,2982275,752702,182496]⟩]
private theorem Bfrk9:FQ.allOk 15 Bfrc9=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc10:List FQ.C:=[⟨[Bfr33,Bfr1,Bfr18,Bfr19,Bfr34,Bfr3,Bfr35,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr15,Bfr37,Bfr32,Bfr38],[1,544855,110522,237265,3106439,3390464,1771124,12941631,2734144,746944,10011321343,5000000000,13633349,4679160,7101340,306188,5046150]⟩,⟨[Bfr33,Bfr1,Bfr18,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr15,Bfr37,Bfr42,Bfr24,Bfr38],[3,1634565,331566,711795,9319317,10171392,37053769,9973556,2240832,30026879533,15000000000,33815551,17103945,24846268,475783,918564,16909574]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr15,Bfr37,Bfr43,Bfr12,Bfr24,Bfr38],[3,1634565,711795,9319317,10171392,37053769,9973556,2240832,30026879533,15000000000,33815551,16959728,24846268,475783,331566,918564,16909574]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr59,Bfr43,Bfr12,Bfr24,Bfr60,Bfr61,Bfr62],[6,3269130,1423590,69342446,74107538,19947112,4481664,60038578552,30000000000,52450588,15180514,9406353,663132,1837128,50628414,17945760,33819148]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr59,Bfr43,Bfr12,Bfr24,Bfr75,Bfr61,Bfr76],[6,3269130,1423590,69342446,74107538,19947112,4481664,60038578552,30000000000,52450588,15180514,9406353,663132,1837128,50628414,17945760,33819148]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr59,Bfr43,Bfr12,Bfr24,Bfr83,Bfr61,Bfr84],[6,3269130,1423590,69342446,74107538,19947112,4481664,60038578552,30000000000,52450588,15180514,9406353,663132,1837128,50628414,17945760,33819148]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr59,Bfr43,Bfr12,Bfr24,Bfr91,Bfr61,Bfr92],[6,3269130,1423590,69342446,74107538,19947112,4481664,60038578552,30000000000,52450588,15180514,9406353,663132,1837128,50628414,17945760,33819148]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr43,Bfr12,Bfr24,Bfr96,Bfr97,Bfr61],[3,1634565,711795,9319317,27080966,37053769,9973556,2240832,30026879533,15000000000,33815551,475783,331566,918564,16909574,16859420,8972880]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr43,Bfr12,Bfr24,Bfr101,Bfr102,Bfr61],[3,1634565,711795,9319317,27080966,37053769,9973556,2240832,30026879533,15000000000,33815551,475783,331566,918564,16909574,16859420,8972880]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr43,Bfr12,Bfr24,Bfr106,Bfr107,Bfr61],[3,1634565,711795,9319317,27080966,37053769,9973556,2240832,30026879533,15000000000,33815551,475783,331566,918564,16909574,16859420,8972880]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr43,Bfr12,Bfr24,Bfr111,Bfr112,Bfr61],[3,1634565,711795,9319317,27080966,37053769,9973556,2240832,30026879533,15000000000,33815551,475783,331566,918564,16909574,16859420,8972880]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr43,Bfr12,Bfr24,Bfr116,Bfr117,Bfr61],[3,1634565,711795,9319317,27080966,37053769,9973556,2240832,30026879533,15000000000,33815551,475783,331566,918564,16909574,16859420,8972880]⟩,⟨[Bfr33,Bfr18,Bfr19,Bfr34,Bfr3,Bfr5,Bfr6,Bfr7,Bfr8,Bfr25,Bfr121,Bfr15,Bfr156,Bfr157,Bfr158,Bfr159,Bfr24],[2,221044,474530,5944680,30547458,31083352,1493888,20043443046,10000000000,48067058,1089710,2685623,268198,4892210,18874320,2873231,612376]⟩,⟨[Bfr33,Bfr1,Bfr3,Bfr4,Bfr178,Bfr5,Bfr6,Bfr7,Bfr8,Bfr179,Bfr15,Bfr160,Bfr61,Bfr180,Bfr181,Bfr175,Bfr46],[3,1634565,7788093,3079262,4510995,47027325,2240832,30002383299,15000000000,9319317,153,951566,8972880,331566,711795,918564,69903511]⟩,⟨[Bfr33,Bfr1,Bfr3,Bfr5,Bfr36,Bfr6,Bfr185,Bfr15,Bfr59,Bfr164,Bfr61,Bfr180,Bfr181,Bfr175,Bfr186,Bfr187,Bfr188],[3,1634565,34671223,37053769,9973556,2240832,15000000000,153,7590257,1903132,8972880,331566,711795,918564,26225294,6936018,16909574]⟩,⟨[Bfr33,Bfr1,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr37,Bfr59,Bfr207,Bfr12,Bfr29,Bfr30,Bfr69,Bfr226],[3,1634565,34671223,37053769,9973556,2240832,30019289276,15000000000,26225294,7936694,7590257,475783,331566,711795,918564,3484639,16909574]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr34,Bfr3,Bfr5,Bfr6,Bfr7,Bfr8,Bfr25,Bfr15,Bfr229,Bfr230,Bfr61,Bfr231,Bfr12,Bfr17],[1,544855,237265,552589,5702470,15675775,746944,10007902195,5000000000,10214201,448800,3588931,1276925,8098660,(-1503665),110522,306188]⟩,⟨[Bfr33,Bfr1,Bfr18,Bfr19,Bfr34,Bfr3,Bfr194,Bfr5,Bfr6,Bfr25,Bfr15,Bfr229,Bfr230,Bfr61,Bfr232,Bfr24,Bfr233],[1,544855,110522,237265,552589,13604665,7902195,15675775,746944,2312006,4815,3588931,1276925,8098660,1503665,306188,5000000000]⟩,⟨[Bfr33,Bfr1,Bfr18,Bfr19,Bfr34,Bfr3,Bfr5,Bfr6,Bfr7,Bfr8,Bfr25,Bfr15,Bfr229,Bfr230,Bfr61,Bfr24,Bfr244],[1,544855,110522,237265,552589,5702470,15675775,746944,10007902195,5000000000,10214201,1508480,3588931,1276925,8098660,306188,1503665]⟩,⟨[Bfr33,Bfr18,Bfr19,Bfr34,Bfr3,Bfr5,Bfr6,Bfr7,Bfr8,Bfr25,Bfr15,Bfr229,Bfr230,Bfr63,Bfr64,Bfr30,Bfr247],[1,110522,237265,552589,5702470,15675775,746944,10007902195,5000000000,10214201,235277,3588931,1276925,7553805,(-544855),306188,1503665]⟩,⟨[Bfr33,Bfr18,Bfr19,Bfr34,Bfr3,Bfr5,Bfr6,Bfr7,Bfr8,Bfr25,Bfr121,Bfr15,Bfr229,Bfr230,Bfr65,Bfr30,Bfr269],[1,110522,237265,552589,5702470,15675775,746944,10007902195,5000000000,10214201,544855,1158607,3588931,1276925,7553805,306188,1503665]⟩,⟨[Bfr286,Bfr1,Bfr18,Bfr19,Bfr34,Bfr194,Bfr35,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr15,Bfr37,Bfr32,Bfr38],[1,652177,131375,250773,3691023,13023651,2206897,28483265,3335718,876866,10000689211,5000000000,3318043,5502202,8393229,376351,5964550]⟩,⟨[Bfr286,Bfr1,Bfr18,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr15,Bfr37,Bfr42,Bfr24,Bfr38],[12,7826124,1576500,3009276,44292276,156283812,332971592,48856204,10522392,119972960180,60000000000,4506164,81372285,118373924,2309315,4516212,80402188]⟩,⟨[Bfr286,Bfr1,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr15,Bfr37,Bfr43,Bfr12,Bfr24,Bfr38],[12,7826124,3009276,44292276,156283812,332971592,48856204,10522392,119972960180,60000000000,4506164,80639470,118373924,2309315,1576500,4516212,80402188]⟩,⟨[Bfr286,Bfr1,Bfr19,Bfr5,Bfr6,Bfr7,Bfr8,Bfr15,Bfr59,Bfr156,Bfr45,Bfr158,Bfr43,Bfr12,Bfr24,Bfr46,Bfr61],[4,2608708,1003092,124247768,3507464,39989484672,20000000000,79094,1807564,3028164,13543492,36743548,(-5858847),525500,1505404,104818044,14143484]⟩,⟨[Bfr286,Bfr1,Bfr19,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr59,Bfr43,Bfr12,Bfr24,Bfr186,Bfr187,Bfr60,Bfr61,Bfr62],[6,3913062,1504638,19885856,166485796,24428102,5261196,30000000000,18054956,11204931,788250,2258106,42454176,15772992,60183000,21215226,40201094]⟩,⟨[Bfr286,Bfr1,Bfr19,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr59,Bfr43,Bfr12,Bfr24,Bfr186,Bfr187,Bfr75,Bfr61,Bfr76],[6,3913062,1504638,19885856,166485796,24428102,5261196,30000000000,18054956,11204931,788250,2258106,42454176,15772992,60183000,21215226,40201094]⟩,⟨[Bfr286,Bfr1,Bfr19,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr59,Bfr43,Bfr12,Bfr24,Bfr186,Bfr187,Bfr83,Bfr61,Bfr84],[6,3913062,1504638,19885856,166485796,24428102,5261196,30000000000,18054956,11204931,788250,2258106,42454176,15772992,60183000,21215226,40201094]⟩,⟨[Bfr286,Bfr1,Bfr19,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr59,Bfr43,Bfr12,Bfr24,Bfr186,Bfr187,Bfr91,Bfr61,Bfr92],[6,3913062,1504638,19885856,166485796,24428102,5261196,30000000000,18054956,11204931,788250,2258106,42454176,15772992,60183000,21215226,40201094]⟩,⟨[Bfr286,Bfr1,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr186,Bfr187,Bfr96,Bfr97,Bfr61],[12,7826124,3009276,44292276,75881624,332971592,48856204,10522392,60000000000,2309315,1576500,4516212,84908352,31545984,80402188,80164906,42430452]⟩,⟨[Bfr286,Bfr1,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr186,Bfr187,Bfr101,Bfr102,Bfr61],[12,7826124,3009276,44292276,75881624,332971592,48856204,10522392,60000000000,2309315,1576500,4516212,84908352,31545984,80402188,80164906,42430452]⟩,⟨[Bfr286,Bfr1,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr186,Bfr187,Bfr106,Bfr107,Bfr61],[12,7826124,3009276,44292276,75881624,332971592,48856204,10522392,60000000000,2309315,1576500,4516212,84908352,31545984,80402188,80164906,42430452]⟩]
private theorem Bfrk10:FQ.allOk 16 Bfrc10=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc11:List FQ.C:=[⟨[Bfr286,Bfr1,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr186,Bfr187,Bfr111,Bfr112,Bfr61],[12,7826124,3009276,44292276,75881624,332971592,48856204,10522392,60000000000,2309315,1576500,4516212,84908352,31545984,80402188,80164906,42430452]⟩,⟨[Bfr286,Bfr1,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr186,Bfr187,Bfr116,Bfr117,Bfr61],[12,7826124,3009276,44292276,75881624,332971592,48856204,10522392,60000000000,2309315,1576500,4516212,84908352,31545984,80402188,80164906,42430452]⟩,⟨[Bfr286,Bfr18,Bfr19,Bfr34,Bfr3,Bfr5,Bfr6,Bfr7,Bfr8,Bfr25,Bfr121,Bfr15,Bfr156,Bfr157,Bfr158,Bfr159,Bfr24],[4,525500,1003092,13744644,4218584,126256484,3507464,40104145144,20000000000,114660472,2608708,6416799,1019448,11534776,44778412,6863205,1505404]⟩,⟨[Bfr286,Bfr1,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr295,Bfr15,Bfr59,Bfr160,Bfr61,Bfr180,Bfr181,Bfr175,Bfr46,Bfr296],[3,1956531,12727618,95456949,2630598,30014232291,15000000000,22118787,162,31184457,4841122,10607613,394125,752319,1129053,38504753,42257526]⟩,⟨[Bfr286,Bfr1,Bfr3,Bfr36,Bfr6,Bfr271,Bfr7,Bfr8,Bfr15,Bfr160,Bfr61,Bfr180,Bfr181,Bfr175,Bfr46,Bfr297,Bfr298],[6,3913062,128544984,22118787,5261196,40201094,59984227008,30000000000,324,2309315,21215226,788250,1504638,2258106,80394988,18054956,168795111]⟩,⟨[Bfr286,Bfr1,Bfr5,Bfr6,Bfr271,Bfr7,Bfr8,Bfr15,Bfr164,Bfr61,Bfr180,Bfr181,Bfr175,Bfr46,Bfr299,Bfr297,Bfr300],[1,652177,33638215,876866,14842883,9997371168,5000000000,54,(-7372929),3535871,131375,250773,376351,29684566,12214051,11151860,1819232]⟩,⟨[Bfr286,Bfr1,Bfr34,Bfr193,Bfr194,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr15,Bfr164,Bfr61,Bfr180,Bfr181,Bfr175,Bfr301],[2,1304354,7382046,26049702,26047302,48795083,14842883,1753732,19994742336,10000000000,108,14939908,7071742,262750,501546,752702,20100547]⟩,⟨[Bfr286,Bfr1,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr15,Bfr59,Bfr164,Bfr61,Bfr180,Bfr181,Bfr175,Bfr186,Bfr187,Bfr188],[3,1956531,9942928,83242898,12214051,2630598,15000000000,162,9027478,2309315,10607613,394125,752319,1129053,21227088,7886496,20100547]⟩,⟨[Bfr286,Bfr1,Bfr18,Bfr194,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr15,Bfr37,Bfr59,Bfr228,Bfr13,Bfr17,Bfr328],[12,7826124,1576500,39771712,332971592,48856204,10522392,120053362368,60000000000,84908352,24848661,37971736,36109912,2309315,3009276,4516212,80402188]⟩,⟨[Bfr286,Bfr1,Bfr19,Bfr34,Bfr194,Bfr5,Bfr6,Bfr7,Bfr8,Bfr25,Bfr15,Bfr229,Bfr230,Bfr61,Bfr231,Bfr12,Bfr17],[4,2608708,1003092,1983800,41579276,127275932,3507464,39999021764,20000000000,9537092,2527322,16905474,6390146,39704068,(-7372929),525500,1505404]⟩,⟨[Bfr286,Bfr1,Bfr18,Bfr19,Bfr34,Bfr194,Bfr5,Bfr6,Bfr7,Bfr8,Bfr25,Bfr15,Bfr229,Bfr230,Bfr61,Bfr24,Bfr244],[4,2608708,525500,1003092,1983800,41579276,127275932,3507464,39999021764,20000000000,9537092,7715256,16905474,6390146,39704068,1505404,7372929]⟩,⟨[Bfr286,Bfr18,Bfr19,Bfr34,Bfr194,Bfr5,Bfr6,Bfr7,Bfr8,Bfr25,Bfr15,Bfr229,Bfr230,Bfr63,Bfr64,Bfr30,Bfr247],[4,525500,1003092,1983800,41579276,127275932,3507464,39999021764,20000000000,9537092,1369007,16905474,6390146,37095360,(-2608708),1505404,7372929]⟩,⟨[Bfr286,Bfr18,Bfr19,Bfr34,Bfr194,Bfr5,Bfr6,Bfr7,Bfr8,Bfr25,Bfr121,Bfr15,Bfr229,Bfr230,Bfr65,Bfr30,Bfr269],[4,525500,1003092,1983800,41579276,127275932,3507464,39999021764,20000000000,9537092,2608708,5902513,16905474,6390146,37095360,1505404,7372929]⟩]
private theorem Bfrk11:FQ.allOk 16 Bfrc11=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc12:List FQ.C:=[⟨[Bfr33,Bfr1,Bfr18,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr15,Bfr37,Bfr40,Bfr32,Bfr41],[5,2724275,552610,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,6753448,18864348,2080294,1530940,16909574]⟩,⟨[Bfr33,Bfr1,Bfr18,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr15,Bfr37,Bfr42,Bfr24,Bfr41],[5,2724275,552610,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3142214,18864348,3611234,1530940,16909574]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr2,Bfr3,Bfr44,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr15,Bfr45,Bfr43,Bfr12,Bfr24,Bfr41,Bfr46],[1,544855,237265,37619,8030002,1495480,11852763,3823012,746944,9997687994,5000000000,16718,3144058,407841,110522,306188,1495480,9277877]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr15,Bfr43,Bfr12,Bfr24,Bfr41,Bfr63,Bfr64],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,24396488,3611234,552610,1530940,16909574,(-21588623),(-2724275)]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr15,Bfr43,Bfr12,Bfr24,Bfr41,Bfr65,Bfr66],[15,3558975,46596585,101585682,168359271,66777354,11204160,150168216813,75000000000,50710737,50728722,129782508,10833702,1657830,4592820,50728722,(-62041594),2724275]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr15,Bfr43,Bfr12,Bfr24,Bfr41,Bfr67,Bfr68],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,67573734,3611234,552610,1530940,16909574,18864348,2724275]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr2,Bfr3,Bfr44,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr45,Bfr43,Bfr12,Bfr24,Bfr41,Bfr69,Bfr46],[1,544855,237265,37619,8030002,1495480,11852763,3823012,746944,9997687994,5000000000,3144058,407841,110522,306188,1495480,16718,9277877]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr43,Bfr12,Bfr24,Bfr41,Bfr69,Bfr63,Bfr64],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,24396488,(-21588623),(-2724275)]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr43,Bfr12,Bfr24,Bfr41,Bfr69,Bfr65,Bfr66],[15,3558975,46596585,101585682,168359271,66777354,11204160,150168216813,75000000000,50710737,50728722,10833702,1657830,4592820,50728722,129782508,(-62041594),2724275]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr43,Bfr12,Bfr24,Bfr41,Bfr69,Bfr67,Bfr68],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,67573734,18864348,2724275]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr2,Bfr3,Bfr44,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr45,Bfr43,Bfr12,Bfr24,Bfr41,Bfr77,Bfr46],[1,544855,237265,37619,8030002,1495480,11852763,3823012,746944,9997687994,5000000000,3144058,407841,110522,306188,1495480,16718,9277877]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr43,Bfr12,Bfr24,Bfr41,Bfr77,Bfr63,Bfr64],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,24396488,(-21588623),(-2724275)]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr43,Bfr12,Bfr24,Bfr41,Bfr77,Bfr65,Bfr66],[15,3558975,46596585,101585682,168359271,66777354,11204160,150168216813,75000000000,50710737,50728722,10833702,1657830,4592820,50728722,129782508,(-62041594),2724275]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr43,Bfr12,Bfr24,Bfr41,Bfr77,Bfr67,Bfr68],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,67573734,18864348,2724275]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr2,Bfr3,Bfr44,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr45,Bfr43,Bfr12,Bfr24,Bfr41,Bfr85,Bfr46],[1,544855,237265,37619,8030002,1495480,11852763,3823012,746944,9997687994,5000000000,3144058,407841,110522,306188,1495480,16718,9277877]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr43,Bfr12,Bfr24,Bfr41,Bfr85,Bfr63,Bfr64],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,24396488,(-21588623),(-2724275)]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr43,Bfr12,Bfr24,Bfr41,Bfr85,Bfr65,Bfr66],[15,3558975,46596585,101585682,168359271,66777354,11204160,150168216813,75000000000,50710737,50728722,10833702,1657830,4592820,50728722,129782508,(-62041594),2724275]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr43,Bfr12,Bfr24,Bfr41,Bfr85,Bfr67,Bfr68],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,67573734,18864348,2724275]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr2,Bfr3,Bfr44,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr45,Bfr43,Bfr12,Bfr24,Bfr41,Bfr93,Bfr46],[1,544855,237265,37619,8030002,1495480,11852763,3823012,746944,9997687994,5000000000,3144058,407841,110522,306188,1495480,16718,9277877]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr43,Bfr12,Bfr24,Bfr41,Bfr93,Bfr63,Bfr64],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,24396488,(-21588623),(-2724275)]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr43,Bfr12,Bfr24,Bfr41,Bfr93,Bfr65,Bfr66],[15,3558975,46596585,101585682,168359271,66777354,11204160,150168216813,75000000000,50710737,50728722,10833702,1657830,4592820,50728722,129782508,(-62041594),2724275]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr43,Bfr12,Bfr24,Bfr41,Bfr93,Bfr67,Bfr68],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,67573734,18864348,2724275]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr2,Bfr3,Bfr44,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr45,Bfr43,Bfr12,Bfr24,Bfr41,Bfr98,Bfr46],[1,544855,237265,37619,8030002,1495480,11852763,3823012,746944,9997687994,5000000000,3144058,407841,110522,306188,1495480,16718,9277877]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr43,Bfr12,Bfr24,Bfr41,Bfr98,Bfr63,Bfr64],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,24396488,(-21588623),(-2724275)]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr43,Bfr12,Bfr24,Bfr41,Bfr98,Bfr65,Bfr66],[15,3558975,46596585,101585682,168359271,66777354,11204160,150168216813,75000000000,50710737,50728722,10833702,1657830,4592820,50728722,129782508,(-62041594),2724275]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr43,Bfr12,Bfr24,Bfr41,Bfr98,Bfr67,Bfr68],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,67573734,18864348,2724275]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr2,Bfr3,Bfr44,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr45,Bfr43,Bfr12,Bfr24,Bfr41,Bfr103,Bfr46],[1,544855,237265,37619,8030002,1495480,11852763,3823012,746944,9997687994,5000000000,3144058,407841,110522,306188,1495480,16718,9277877]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr43,Bfr12,Bfr24,Bfr41,Bfr103,Bfr63,Bfr64],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,24396488,(-21588623),(-2724275)]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr43,Bfr12,Bfr24,Bfr41,Bfr103,Bfr65,Bfr66],[15,3558975,46596585,101585682,168359271,66777354,11204160,150168216813,75000000000,50710737,50728722,10833702,1657830,4592820,50728722,129782508,(-62041594),2724275]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr43,Bfr12,Bfr24,Bfr41,Bfr103,Bfr67,Bfr68],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,67573734,18864348,2724275]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr2,Bfr3,Bfr44,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr45,Bfr43,Bfr12,Bfr24,Bfr41,Bfr108,Bfr46],[1,544855,237265,37619,8030002,1495480,11852763,3823012,746944,9997687994,5000000000,3144058,407841,110522,306188,1495480,16718,9277877]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr43,Bfr12,Bfr24,Bfr41,Bfr108,Bfr63,Bfr64],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,24396488,(-21588623),(-2724275)]⟩]
private theorem Bfrk12:FQ.allOk 17 Bfrc12=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc13:List FQ.C:=[⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr43,Bfr12,Bfr24,Bfr41,Bfr108,Bfr65,Bfr66],[15,3558975,46596585,101585682,168359271,66777354,11204160,150168216813,75000000000,50710737,50728722,10833702,1657830,4592820,50728722,129782508,(-62041594),2724275]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr43,Bfr12,Bfr24,Bfr41,Bfr108,Bfr67,Bfr68],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,67573734,18864348,2724275]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr2,Bfr3,Bfr44,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr45,Bfr43,Bfr12,Bfr24,Bfr41,Bfr113,Bfr46],[1,544855,237265,37619,8030002,1495480,11852763,3823012,746944,9997687994,5000000000,3144058,407841,110522,306188,1495480,16718,9277877]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr43,Bfr12,Bfr24,Bfr41,Bfr113,Bfr63,Bfr64],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,24396488,(-21588623),(-2724275)]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr43,Bfr12,Bfr24,Bfr41,Bfr113,Bfr65,Bfr66],[15,3558975,46596585,101585682,168359271,66777354,11204160,150168216813,75000000000,50710737,50728722,10833702,1657830,4592820,50728722,129782508,(-62041594),2724275]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr43,Bfr12,Bfr24,Bfr41,Bfr113,Bfr67,Bfr68],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,67573734,18864348,2724275]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr2,Bfr3,Bfr44,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr45,Bfr43,Bfr12,Bfr24,Bfr41,Bfr118,Bfr46],[1,544855,237265,37619,8030002,1495480,11852763,3823012,746944,9997687994,5000000000,3144058,407841,110522,306188,1495480,16718,9277877]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr121,Bfr43,Bfr12,Bfr24,Bfr41,Bfr122,Bfr123],[12,2847180,37277268,98539444,143322866,44786434,8963328,120117302552,60000000000,101016734,14676630,6538260,4349237,1326264,3674256,14676630,43177246,42976630]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr2,Bfr3,Bfr44,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr45,Bfr43,Bfr12,Bfr24,Bfr41,Bfr124,Bfr46],[1,544855,237265,37619,8030002,1495480,11852763,3823012,746944,9997687994,5000000000,3144058,407841,110522,306188,1495480,16718,9277877]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr121,Bfr43,Bfr12,Bfr24,Bfr41,Bfr127,Bfr128],[12,2847180,37277268,98539444,143322866,44786434,8963328,120117302552,60000000000,101016734,14676630,6538260,4349237,1326264,3674256,14676630,43177246,42976630]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr2,Bfr3,Bfr44,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr45,Bfr43,Bfr12,Bfr24,Bfr41,Bfr129,Bfr46],[1,544855,237265,37619,8030002,1495480,11852763,3823012,746944,9997687994,5000000000,3144058,407841,110522,306188,1495480,16718,9277877]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr121,Bfr43,Bfr12,Bfr24,Bfr41,Bfr132,Bfr133],[12,2847180,37277268,98539444,143322866,44786434,8963328,120117302552,60000000000,101016734,14676630,6538260,4349237,1326264,3674256,14676630,43177246,42976630]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr2,Bfr3,Bfr44,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr45,Bfr43,Bfr12,Bfr24,Bfr41,Bfr134,Bfr46],[1,544855,237265,37619,8030002,1495480,11852763,3823012,746944,9997687994,5000000000,3144058,407841,110522,306188,1495480,16718,9277877]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr121,Bfr43,Bfr12,Bfr24,Bfr41,Bfr137,Bfr138],[12,2847180,37277268,98539444,143322866,44786434,8963328,120117302552,60000000000,101016734,14676630,6538260,4349237,1326264,3674256,14676630,43177246,42976630]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr39,Bfr37,Bfr45,Bfr43,Bfr12,Bfr24,Bfr41,Bfr139,Bfr140],[2,1089710,474530,11612920,21481984,9869566,1493888,20024360746,10000000000,9661586,13341252,6212878,1927453,221044,612376,9661586,11075908,11042472]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr121,Bfr43,Bfr12,Bfr24,Bfr41,Bfr141,Bfr142],[12,2847180,37277268,98539444,143322866,44786434,8963328,120117302552,60000000000,101016734,14676630,6538260,4349237,1326264,3674256,14676630,43177246,42976630]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr39,Bfr37,Bfr45,Bfr43,Bfr12,Bfr24,Bfr41,Bfr143,Bfr144],[2,1089710,474530,11612920,21481984,9869566,1493888,20024360746,10000000000,9661586,13341252,6212878,1927453,221044,612376,9661586,11075908,11042472]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr121,Bfr43,Bfr12,Bfr24,Bfr41,Bfr145,Bfr146],[12,2847180,37277268,98539444,143322866,44786434,8963328,120117302552,60000000000,101016734,14676630,6538260,4349237,1326264,3674256,14676630,43177246,42976630]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr39,Bfr37,Bfr45,Bfr43,Bfr12,Bfr24,Bfr41,Bfr147,Bfr148],[2,1089710,474530,11612920,21481984,9869566,1493888,20024360746,10000000000,9661586,13341252,6212878,1927453,221044,612376,9661586,11075908,11042472]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr121,Bfr43,Bfr12,Bfr24,Bfr41,Bfr149,Bfr150],[12,2847180,37277268,98539444,143322866,44786434,8963328,120117302552,60000000000,101016734,14676630,6538260,4349237,1326264,3674256,14676630,43177246,42976630]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr39,Bfr37,Bfr45,Bfr43,Bfr12,Bfr24,Bfr41,Bfr151,Bfr152],[2,1089710,474530,11612920,21481984,9869566,1493888,20024360746,10000000000,9661586,13341252,6212878,1927453,221044,612376,9661586,11075908,11042472]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr121,Bfr43,Bfr12,Bfr24,Bfr41,Bfr153,Bfr154],[12,2847180,37277268,98539444,143322866,44786434,8963328,120117302552,60000000000,101016734,14676630,6538260,4349237,1326264,3674256,14676630,43177246,42976630]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr37,Bfr43,Bfr12,Bfr24,Bfr41,Bfr155],[5,2724275,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,18864348,3611234,552610,1530940,16909574,83590]⟩,⟨[Bfr33,Bfr1,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr15,Bfr37,Bfr164,Bfr12,Bfr165,Bfr166,Bfr162,Bfr167],[3,1634565,9319317,10171392,37053769,9973556,2240832,30026879533,15000000000,33815551,12005430,24846268,1903132,331566,711795,7742992,918564,8454787]⟩,⟨[Bfr33,Bfr1,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr15,Bfr37,Bfr164,Bfr172,Bfr170,Bfr13,Bfr171,Bfr167],[3,1634565,9319317,10171392,37053769,9973556,2240832,30026879533,15000000000,33815551,9518390,24846268,1903132,8454787,331566,711795,918564,8454787]⟩,⟨[Bfr33,Bfr1,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr15,Bfr37,Bfr164,Bfr176,Bfr165,Bfr177,Bfr175,Bfr167],[3,1634565,9319317,10171392,37053769,9973556,2240832,30026879533,15000000000,33815551,6368218,24846268,1903132,331566,711795,7411426,918564,8454787]⟩,⟨[Bfr33,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr121,Bfr15,Bfr160,Bfr191,Bfr176,Bfr165,Bfr189,Bfr192,Bfr167],[3,9319317,20368422,38005335,9021990,2240832,30004582341,15000000000,11518359,1634565,3140433,951566,11148596,331566,711795,4183641,918564,2880489]⟩,⟨[Bfr33,Bfr1,Bfr19,Bfr193,Bfr194,Bfr36,Bfr6,Bfr7,Bfr8,Bfr15,Bfr37,Bfr59,Bfr203,Bfr204,Bfr205,Bfr43,Bfr12,Bfr24],[1,544855,237265,17833137,794182,3683921,746944,9997687994,5000000000,16718,9000894,2889488,5995927,13070061,(-5995927),3336259,110522,306188]⟩,⟨[Bfr33,Bfr1,Bfr18,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr15,Bfr37,Bfr205,Bfr206,Bfr21],[5,2724275,552610,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,512566,18864348,(-16909574),3611234,1530940]⟩,⟨[Bfr33,Bfr1,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr15,Bfr37,Bfr59,Bfr205,Bfr207,Bfr12,Bfr29,Bfr30,Bfr208],[3,1634565,34671223,37053769,9973556,2240832,30019289276,15000000000,26225294,3484639,7936694,7590257,(-8454787),475783,331566,711795,918564,8454787]⟩,⟨[Bfr33,Bfr1,Bfr34,Bfr3,Bfr5,Bfr6,Bfr7,Bfr8,Bfr39,Bfr203,Bfr205,Bfr61,Bfr207,Bfr12,Bfr29,Bfr30,Bfr209,Bfr60],[12,6538260,46515700,49938388,49935376,8963328,120027729684,60000000000,18491252,69086962,(-48415517),(-60939514),16499501,1326264,2847180,3674256,39162697,15254182]⟩,⟨[Bfr33,Bfr1,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr59,Bfr205,Bfr61,Bfr207,Bfr12,Bfr29,Bfr30,Bfr77,Bfr215,Bfr216],[24,13076520,487172136,296430152,79788448,17926656,239944511856,120000000000,270524408,(-27608668),16565704,(-9306383),2652528,5694360,7348512,268444,80059256,52450588]⟩]
private theorem Bfrk13:FQ.allOk 17 Bfrc13=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc14:List FQ.C:=[⟨[Bfr33,Bfr1,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr205,Bfr61,Bfr207,Bfr12,Bfr29,Bfr30,Bfr217,Bfr83],[12,6538260,104915564,108323864,148215076,39894224,8963328,120107518132,60000000000,135262204,(-33819148),(-31746776),10357919,1326264,2847180,3674256,33819148,19880592]⟩,⟨[Bfr33,Bfr1,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr37,Bfr59,Bfr205,Bfr207,Bfr12,Bfr29,Bfr30,Bfr85,Bfr218],[3,1634565,34671223,37053769,9973556,2240832,30019289276,15000000000,26225294,7936694,7590257,(-8454787),475783,331566,711795,918564,3484639,8454787]⟩,⟨[Bfr33,Bfr1,Bfr3,Bfr5,Bfr6,Bfr7,Bfr8,Bfr39,Bfr37,Bfr59,Bfr203,Bfr205,Bfr207,Bfr12,Bfr29,Bfr30,Bfr219,Bfr220],[6,3269130,34636546,27384526,4481664,60006614328,30000000000,6828788,29261338,7250514,33335062,(-23603549),6040873,663132,1423590,1837128,10141629,6418672]⟩,⟨[Bfr33,Bfr1,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr37,Bfr59,Bfr203,Bfr205,Bfr207,Bfr12,Bfr29,Bfr30,Bfr93],[5,2724275,35239273,39210183,5349544,3734720,50020875744,25000000000,32435774,18864348,1377379,16909574,(-16909574),3611234,552610,1186325,1530940,171207]⟩,⟨[Bfr33,Bfr1,Bfr34,Bfr3,Bfr5,Bfr6,Bfr7,Bfr8,Bfr39,Bfr37,Bfr203,Bfr205,Bfr207,Bfr12,Bfr29,Bfr30,Bfr77,Bfr225],[36,19614780,139547100,149815164,149806128,26889984,360083189052,180000000000,55473756,261143936,207260886,(-184409248),49498503,3978792,8541540,11022768,32562848,78325394]⟩,⟨[Bfr33,Bfr1,Bfr34,Bfr3,Bfr5,Bfr6,Bfr7,Bfr8,Bfr39,Bfr37,Bfr203,Bfr205,Bfr207,Bfr12,Bfr29,Bfr30,Bfr69,Bfr227],[36,19614780,139547100,149815164,149806128,26889984,360083189052,180000000000,55473756,261143936,207260886,(-184409248),49498503,3978792,8541540,11022768,32562848,78325394]⟩,⟨[Bfr33,Bfr1,Bfr18,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr15,Bfr37,Bfr205,Bfr228,Bfr13,Bfr17],[5,2724275,552610,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,255568,18864348,(-16909574),3611234,1186325,1530940]⟩,⟨[Bfr33,Bfr1,Bfr18,Bfr19,Bfr3,Bfr44,Bfr5,Bfr6,Bfr185,Bfr8,Bfr15,Bfr234,Bfr205,Bfr229,Bfr61,Bfr232,Bfr24,Bfr46],[1,544855,110522,237265,5149881,552589,15675775,746944,4998843997,1156003,4815,3106439,8766728,1206828,8098660,1503665,306188,19742613]⟩,⟨[Bfr33,Bfr1,Bfr18,Bfr19,Bfr34,Bfr3,Bfr5,Bfr6,Bfr185,Bfr15,Bfr205,Bfr229,Bfr61,Bfr232,Bfr24,Bfr186,Bfr235,Bfr187],[1,544855,110522,237265,3106439,8256320,15675775,746944,5000000000,4815,2553850,7419706,8098660,1503665,306188,(-5108899),2553850,2312006]⟩,⟨[Bfr33,Bfr1,Bfr18,Bfr19,Bfr3,Bfr44,Bfr5,Bfr6,Bfr185,Bfr8,Bfr15,Bfr234,Bfr205,Bfr61,Bfr232,Bfr24,Bfr236,Bfr46],[1,544855,110522,237265,4948743,1156003,15675775,746944,4998843997,1156003,4815,3709853,9973556,8098660,1503665,306188,201138,24771063]⟩,⟨[Bfr33,Bfr1,Bfr18,Bfr19,Bfr2,Bfr3,Bfr5,Bfr6,Bfr185,Bfr8,Bfr15,Bfr234,Bfr205,Bfr61,Bfr232,Bfr24,Bfr241,Bfr46],[1,544855,110522,237265,4071423,1078458,15675775,746944,4998843997,1156003,4815,4865856,12285562,8098660,1503665,306188,2312006,24569925]⟩,⟨[Bfr33,Bfr18,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr15,Bfr205,Bfr63,Bfr64,Bfr30,Bfr245],[5,552610,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,4689000,(-16909574),(-21588623),(-2724275),1530940,3611234]⟩,⟨[Bfr33,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr15,Bfr205,Bfr63,Bfr64,Bfr30,Bfr246,Bfr12],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,1630376,(-16909574),(-21588623),(-2724275),1530940,3611234,552610]⟩,⟨[Bfr33,Bfr18,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr121,Bfr15,Bfr205,Bfr65,Bfr30,Bfr248],[5,552610,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,2724275,1885944,(-16909574),(-21588623),1530940,3611234]⟩,⟨[Bfr33,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr121,Bfr15,Bfr234,Bfr203,Bfr205,Bfr229,Bfr65,Bfr30,Bfr12,Bfr29,Bfr46],[6,38571713,62323583,4356893,4481664,59986127964,30000000000,3269130,16374,4951547,13687087,1167554,4541842,(-2794450),1837128,663132,1423590,57076262]⟩,⟨[Bfr33,Bfr3,Bfr5,Bfr6,Bfr185,Bfr121,Bfr15,Bfr59,Bfr205,Bfr65,Bfr30,Bfr249,Bfr12,Bfr29,Bfr186,Bfr235,Bfr187,Bfr250],[1,34828705,15675775,746944,5000000000,544855,22261847,19152679,(-1156003),134099,306188,(-1503665),110522,237265,5417246,9973556,2312006,11129559]⟩,⟨[Bfr33,Bfr3,Bfr5,Bfr6,Bfr185,Bfr121,Bfr59,Bfr205,Bfr65,Bfr30,Bfr249,Bfr12,Bfr29,Bfr186,Bfr235,Bfr187,Bfr69,Bfr257],[1,34828705,15675775,746944,5000000000,544855,19152679,(-1156003),134099,306188,(-1503665),110522,237265,5417246,9973556,2312006,22261847,11129559]⟩,⟨[Bfr33,Bfr3,Bfr5,Bfr6,Bfr185,Bfr121,Bfr59,Bfr205,Bfr65,Bfr30,Bfr249,Bfr12,Bfr29,Bfr186,Bfr235,Bfr187,Bfr77,Bfr260],[1,34828705,15675775,746944,5000000000,544855,19152679,(-1156003),134099,306188,(-1503665),110522,237265,5417246,9973556,2312006,22261847,11129559]⟩,⟨[Bfr33,Bfr3,Bfr5,Bfr6,Bfr185,Bfr121,Bfr59,Bfr205,Bfr65,Bfr30,Bfr249,Bfr12,Bfr29,Bfr186,Bfr235,Bfr187,Bfr85,Bfr263],[1,34828705,15675775,746944,5000000000,544855,19152679,(-1156003),134099,306188,(-1503665),110522,237265,5417246,9973556,2312006,22261847,11129559]⟩,⟨[Bfr33,Bfr3,Bfr5,Bfr6,Bfr185,Bfr121,Bfr59,Bfr205,Bfr65,Bfr30,Bfr249,Bfr12,Bfr29,Bfr186,Bfr235,Bfr187,Bfr93,Bfr266],[1,34828705,15675775,746944,5000000000,544855,19152679,(-1156003),134099,306188,(-1503665),110522,237265,5417246,9973556,2312006,22261847,11129559]⟩,⟨[Bfr33,Bfr34,Bfr3,Bfr5,Bfr6,Bfr185,Bfr121,Bfr205,Bfr229,Bfr65,Bfr30,Bfr249,Bfr12,Bfr29,Bfr186,Bfr235,Bfr187,Bfr98],[1,3106439,8256320,15675775,746944,5000000000,544855,2553850,7419706,7553805,306188,(-1503665),110522,237265,(-5108899),2553850,2312006,2729]⟩,⟨[Bfr33,Bfr18,Bfr19,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr121,Bfr15,Bfr205,Bfr229,Bfr68,Bfr30],[3,331566,711795,9319317,21761630,38005335,9021990,2240832,30010531465,15000000000,4364173,4367770,237340,1759276,(-4367770),7222468,1397225,918564]⟩,⟨[Bfr286,Bfr1,Bfr18,Bfr19,Bfr34,Bfr193,Bfr194,Bfr44,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr15,Bfr37,Bfr40,Bfr32,Bfr41],[20,13043540,2627500,5015460,73820460,19290456,180070832,80402188,528151924,108227736,17537320,199947423360,100000000000,32266416,90086956,9722203,7527020,80402188]⟩,⟨[Bfr286,Bfr1,Bfr18,Bfr19,Bfr34,Bfr193,Bfr194,Bfr44,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr15,Bfr37,Bfr42,Bfr24,Bfr41],[20,13043540,2627500,5015460,73820460,19290456,180070832,80402188,528151924,108227736,17537320,199947423360,100000000000,15017193,90086956,17249223,7527020,80402188]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr193,Bfr194,Bfr44,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr15,Bfr43,Bfr12,Bfr24,Bfr41,Bfr63,Bfr64],[20,5015460,73820460,19290456,180070832,80402188,528151924,108227736,17537320,199947423360,100000000000,116569506,17249223,2627500,7527020,80402188,(-103130496),(-13043540)]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr193,Bfr194,Bfr44,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr121,Bfr15,Bfr43,Bfr12,Bfr24,Bfr41,Bfr65],[20,5015460,73820460,19290456,180070832,80402188,528151924,108227736,17537320,199947423360,100000000000,13043540,206656462,17249223,2627500,7527020,80402188,(-103130496)]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr193,Bfr194,Bfr44,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr15,Bfr43,Bfr12,Bfr24,Bfr41,Bfr67,Bfr68],[20,5015460,73820460,19290456,180070832,80402188,528151924,108227736,17537320,199947423360,100000000000,322830498,17249223,2627500,7527020,80402188,90086956,13043540]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr15,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr63,Bfr64],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,116569506,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,(-103130496),(-13043540)]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr15,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr65,Bfr66],[60,15046380,221461380,540212496,1584455772,324683208,52611960,300000000000,619969386,51747669,7882500,22581060,241206564,(-57871368),(-241206564),157729920,(-296347948),13043540]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr15,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr67,Bfr68],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,322830498,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,90086956,13043540]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr69,Bfr63,Bfr64],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,116569506,(-103130496),(-13043540)]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr69,Bfr65,Bfr66],[60,15046380,221461380,540212496,1584455772,324683208,52611960,300000000000,51747669,7882500,22581060,241206564,(-57871368),(-241206564),157729920,619969386,(-296347948),13043540]⟩]
private theorem Bfrk14:FQ.allOk 17 Bfrc14=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc15:List FQ.C:=[⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr69,Bfr67,Bfr68],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,322830498,90086956,13043540]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr77,Bfr63,Bfr64],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,116569506,(-103130496),(-13043540)]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr77,Bfr65,Bfr66],[60,15046380,221461380,540212496,1584455772,324683208,52611960,300000000000,51747669,7882500,22581060,241206564,(-57871368),(-241206564),157729920,619969386,(-296347948),13043540]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr77,Bfr67,Bfr68],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,322830498,90086956,13043540]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr85,Bfr63,Bfr64],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,116569506,(-103130496),(-13043540)]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr85,Bfr65,Bfr66],[60,15046380,221461380,540212496,1584455772,324683208,52611960,300000000000,51747669,7882500,22581060,241206564,(-57871368),(-241206564),157729920,619969386,(-296347948),13043540]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr85,Bfr67,Bfr68],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,322830498,90086956,13043540]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr93,Bfr63,Bfr64],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,116569506,(-103130496),(-13043540)]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr93,Bfr65,Bfr66],[60,15046380,221461380,540212496,1584455772,324683208,52611960,300000000000,51747669,7882500,22581060,241206564,(-57871368),(-241206564),157729920,619969386,(-296347948),13043540]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr93,Bfr67,Bfr68],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,322830498,90086956,13043540]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr98,Bfr63,Bfr64],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,116569506,(-103130496),(-13043540)]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr98,Bfr65,Bfr66],[60,15046380,221461380,540212496,1584455772,324683208,52611960,300000000000,51747669,7882500,22581060,241206564,(-57871368),(-241206564),157729920,619969386,(-296347948),13043540]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr98,Bfr67,Bfr68],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,322830498,90086956,13043540]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr103,Bfr63,Bfr64],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,116569506,(-103130496),(-13043540)]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr103,Bfr65,Bfr66],[60,15046380,221461380,540212496,1584455772,324683208,52611960,300000000000,51747669,7882500,22581060,241206564,(-57871368),(-241206564),157729920,619969386,(-296347948),13043540]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr103,Bfr67,Bfr68],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,322830498,90086956,13043540]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr108,Bfr63,Bfr64],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,116569506,(-103130496),(-13043540)]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr108,Bfr65,Bfr66],[60,15046380,221461380,540212496,1584455772,324683208,52611960,300000000000,51747669,7882500,22581060,241206564,(-57871368),(-241206564),157729920,619969386,(-296347948),13043540]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr108,Bfr67,Bfr68],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,322830498,90086956,13043540]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr113,Bfr63,Bfr64],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,116569506,(-103130496),(-13043540)]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr113,Bfr65,Bfr66],[60,15046380,221461380,540212496,1584455772,324683208,52611960,300000000000,51747669,7882500,22581060,241206564,(-57871368),(-241206564),157729920,619969386,(-296347948),13043540]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr113,Bfr67,Bfr68],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,322830498,90086956,13043540]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr121,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr122,Bfr123],[4,1003092,14764092,29138800,109068068,18207864,3507464,20000000000,2608708,1731003,525500,1505404,5767388,16768008,(-5767388),10515328,17188416,17109322]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr121,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr127,Bfr128],[4,1003092,14764092,29138800,109068068,18207864,3507464,20000000000,2608708,1731003,525500,1505404,5767388,16768008,(-5767388),10515328,17188416,17109322]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr121,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr132,Bfr133],[4,1003092,14764092,29138800,109068068,18207864,3507464,20000000000,2608708,1731003,525500,1505404,5767388,16768008,(-5767388),10515328,17188416,17109322]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr121,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr137,Bfr138],[4,1003092,14764092,29138800,109068068,18207864,3507464,20000000000,2608708,1731003,525500,1505404,5767388,16768008,(-5767388),10515328,17188416,17109322]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr121,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr141,Bfr142],[4,1003092,14764092,29138800,109068068,18207864,3507464,20000000000,2608708,1731003,525500,1505404,5767388,16768008,(-5767388),10515328,17188416,17109322]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr121,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr145,Bfr146],[4,1003092,14764092,29138800,109068068,18207864,3507464,20000000000,2608708,1731003,525500,1505404,5767388,16768008,(-5767388),10515328,17188416,17109322]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr121,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr149,Bfr150],[4,1003092,14764092,29138800,109068068,18207864,3507464,20000000000,2608708,1731003,525500,1505404,5767388,16768008,(-5767388),10515328,17188416,17109322]⟩,⟨[Bfr286,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr121,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr153,Bfr154],[4,1003092,14764092,29138800,109068068,18207864,3507464,20000000000,2608708,1731003,525500,1505404,5767388,16768008,(-5767388),10515328,17188416,17109322]⟩,⟨[Bfr286,Bfr1,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr37,Bfr43,Bfr12,Bfr24,Bfr41,Bfr186,Bfr235,Bfr187,Bfr155],[20,13043540,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,90086956,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,395470]⟩,⟨[Bfr286,Bfr1,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr15,Bfr37,Bfr164,Bfr160,Bfr12,Bfr165,Bfr166,Bfr162,Bfr167],[6,3913062,22146138,80394988,168738878,22175020,5261196,59984227008,30000000000,28549353,59186962,112466,2253082,788250,1504638,18595909,2258106,20100547]⟩]
private theorem Bfrk15:FQ.allOk 17 Bfrc15=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc16:List FQ.C:=[⟨[Bfr286,Bfr1,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr15,Bfr37,Bfr164,Bfr160,Bfr172,Bfr170,Bfr13,Bfr171,Bfr167],[6,3913062,22146138,80394988,168738878,22175020,5261196,59984227008,30000000000,22820474,59186962,112466,2253082,20100547,788250,1504638,2258106,20100547]⟩,⟨[Bfr286,Bfr1,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr15,Bfr37,Bfr164,Bfr160,Bfr176,Bfr165,Bfr177,Bfr175,Bfr167],[6,3913062,22146138,80394988,168738878,22175020,5261196,59984227008,30000000000,15515095,59186962,112466,2253082,788250,1504638,17807659,2258106,20100547]⟩,⟨[Bfr286,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr271,Bfr7,Bfr8,Bfr121,Bfr15,Bfr164,Bfr191,Bfr176,Bfr165,Bfr189,Bfr192,Bfr167],[3,4990616,25779506,83242898,12214051,2630598,6082453,29992113504,15000000000,1956531,3820836,2309315,7208994,394125,752319,4967118,1129053,3404550]⟩,⟨[Bfr286,Bfr1,Bfr19,Bfr193,Bfr194,Bfr36,Bfr6,Bfr7,Bfr8,Bfr15,Bfr37,Bfr59,Bfr203,Bfr204,Bfr205,Bfr43,Bfr12,Bfr24],[4,2608708,1003092,362057880,124247768,35415092,3507464,39989484672,20000000000,79094,77717356,31166328,45930420,149249912,(-45930420),33299827,525500,1505404]⟩,⟨[Bfr286,Bfr1,Bfr18,Bfr19,Bfr193,Bfr194,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr15,Bfr37,Bfr59,Bfr203,Bfr205,Bfr206,Bfr21],[20,13043540,2627500,5015460,19290456,173489104,447749736,27825548,17537320,199947423360,100000000000,3099807,90086956,6581728,80402188,(-80402188),17249223,7527020]⟩,⟨[Bfr286,Bfr1,Bfr194,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr15,Bfr37,Bfr59,Bfr205,Bfr207,Bfr12,Bfr29,Bfr30,Bfr302,Bfr46],[12,7826124,39771712,332971592,48856204,10522392,119968454016,60000000000,16692776,37971736,36109912,(-40201094),2309315,1576500,3009276,4516212,40201094,84908352]⟩,⟨[Bfr286,Bfr1,Bfr3,Bfr5,Bfr6,Bfr185,Bfr15,Bfr59,Bfr205,Bfr61,Bfr207,Bfr12,Bfr29,Bfr30,Bfr186,Bfr235,Bfr187,Bfr208],[4,2608708,100740572,127275932,3507464,20000000000,21849660,93463644,(-5257664),3628156,(-7372929),525500,1003092,1505404,25274620,48856204,10515328,54113868]⟩,⟨[Bfr286,Bfr1,Bfr3,Bfr5,Bfr6,Bfr185,Bfr59,Bfr205,Bfr61,Bfr207,Bfr12,Bfr29,Bfr30,Bfr302,Bfr186,Bfr235,Bfr187,Bfr69],[4,2608708,100740572,127275932,3507464,20000000000,93463644,(-5257664),3628156,(-7372929),525500,1003092,1505404,54113868,25274620,48856204,10515328,21849660]⟩,⟨[Bfr286,Bfr1,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr37,Bfr59,Bfr203,Bfr205,Bfr207,Bfr12,Bfr29,Bfr30,Bfr69,Bfr312,Bfr313],[12,7826124,276366024,20553420,10522392,119968454016,60000000000,32845172,104184408,42454176,(-37637812),3361431,1576500,3009276,4516212,7357748,19277956,24094320]⟩,⟨[Bfr286,Bfr1,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr205,Bfr61,Bfr207,Bfr12,Bfr29,Bfr30,Bfr314,Bfr75],[24,15652248,249388928,151763248,665943184,97712408,21044784,240106724736,120000000000,169816704,(-80402188),(-75943472),24719177,3153000,6018552,9032424,80402188,47016636]⟩,⟨[Bfr286,Bfr1,Bfr194,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr37,Bfr59,Bfr203,Bfr205,Bfr207,Bfr12,Bfr29,Bfr30,Bfr77,Bfr315],[4,2608708,32125760,92122008,6851140,3507464,39989484672,20000000000,17374376,2602376,14151392,(-15758930),3128337,525500,1003092,1505404,847128,1607538]⟩,⟨[Bfr286,Bfr1,Bfr193,Bfr194,Bfr5,Bfr6,Bfr7,Bfr8,Bfr37,Bfr59,Bfr203,Bfr205,Bfr207,Bfr12,Bfr29,Bfr30,Bfr316,Bfr216],[8,5217416,41106840,71028544,156839456,7014928,79978969344,40000000000,41599892,12130008,48856204,(-34943430),8393023,1051000,2006184,3010808,8755890,5156884]⟩,⟨[Bfr286,Bfr1,Bfr193,Bfr194,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr37,Bfr59,Bfr203,Bfr205,Bfr207,Bfr12,Bfr29,Bfr30,Bfr85],[20,13043540,19290456,173489104,447749736,27825548,17537320,199947423360,100000000000,90086956,6581728,80402188,(-80402188),17249223,2627500,5015460,7527020,1020564]⟩,⟨[Bfr286,Bfr1,Bfr34,Bfr193,Bfr194,Bfr5,Bfr6,Bfr7,Bfr8,Bfr37,Bfr203,Bfr205,Bfr207,Bfr12,Bfr29,Bfr30,Bfr69,Bfr320],[6,3913062,6373146,30830130,62368914,117629592,5261196,59984227008,30000000000,38156306,36642153,(-29685766),7261683,788250,1504638,2258106,3088724,6956387]⟩,⟨[Bfr286,Bfr1,Bfr34,Bfr193,Bfr194,Bfr44,Bfr6,Bfr7,Bfr8,Bfr37,Bfr203,Bfr205,Bfr207,Bfr12,Bfr29,Bfr30,Bfr321,Bfr322],[2,1304354,80544110,127906302,59999502,39209864,1753732,19994742336,10000000000,50899058,31818983,(-50134694),12223027,262750,501546,752702,20894153,42298588]⟩,⟨[Bfr286,Bfr1,Bfr18,Bfr193,Bfr194,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr37,Bfr59,Bfr203,Bfr205,Bfr228,Bfr13,Bfr17,Bfr69],[20,13043540,2627500,19290456,173489104,447749736,27825548,17537320,199947423360,100000000000,90086956,6581728,80402188,(-80402188),17249223,5015460,7527020,1213341]⟩,⟨[Bfr286,Bfr1,Bfr18,Bfr19,Bfr34,Bfr194,Bfr5,Bfr6,Bfr25,Bfr15,Bfr234,Bfr205,Bfr229,Bfr230,Bfr61,Bfr232,Bfr24,Bfr233],[4,2608708,525500,1003092,1983800,41579276,127275932,3507464,10515328,342327,489118,1467354,16660915,6145587,39704068,7372929,1505404,20000000000]⟩,⟨[Bfr286,Bfr1,Bfr18,Bfr19,Bfr34,Bfr194,Bfr5,Bfr6,Bfr185,Bfr8,Bfr15,Bfr205,Bfr229,Bfr61,Bfr232,Bfr24,Bfr329,Bfr330],[12,7826124,1576500,3009276,54021876,67130260,381827796,10522392,59984227008,15772992,1026981,38340876,69886860,119112204,22118787,4516212,28803784,9537092]⟩,⟨[Bfr286,Bfr1,Bfr18,Bfr19,Bfr194,Bfr5,Bfr6,Bfr185,Bfr8,Bfr15,Bfr59,Bfr234,Bfr205,Bfr61,Bfr232,Bfr24,Bfr241,Bfr331],[4,2608708,525500,1003092,24853632,127275932,3507464,19994742336,5257664,342327,75175188,23295620,59371532,39704068,7372929,1505404,10515328,18709444]⟩,⟨[Bfr286,Bfr18,Bfr19,Bfr193,Bfr194,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr15,Bfr59,Bfr203,Bfr205,Bfr63,Bfr64,Bfr30,Bfr245],[20,2627500,5015460,19290456,173489104,447749736,27825548,17537320,199947423360,100000000000,23305525,6581728,80402188,(-80402188),(-103130496),(-13043540),7527020,17249223]⟩,⟨[Bfr286,Bfr19,Bfr193,Bfr194,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr15,Bfr59,Bfr203,Bfr205,Bfr63,Bfr64,Bfr30,Bfr246,Bfr12],[20,5015460,19290456,173489104,447749736,27825548,17537320,199947423360,100000000000,8683802,6581728,80402188,(-80402188),(-103130496),(-13043540),7527020,17249223,2627500]⟩,⟨[Bfr286,Bfr18,Bfr19,Bfr193,Bfr194,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr121,Bfr15,Bfr59,Bfr203,Bfr205,Bfr65,Bfr30,Bfr248],[20,2627500,5015460,19290456,173489104,447749736,27825548,17537320,199947423360,100000000000,13043540,9897143,6581728,80402188,(-80402188),(-103130496),7527020,17249223]⟩,⟨[Bfr286,Bfr34,Bfr193,Bfr194,Bfr5,Bfr36,Bfr6,Bfr39,Bfr121,Bfr15,Bfr203,Bfr205,Bfr65,Bfr30,Bfr249,Bfr12,Bfr29,Bfr233],[60,32831456,110448008,540212496,1395825848,136053284,52611960,52576640,39130620,872640,188629924,(-241206564),(-309391488),22581060,51747669,7882500,15046380,300000000000]⟩,⟨[Bfr286,Bfr5,Bfr36,Bfr6,Bfr185,Bfr8,Bfr121,Bfr15,Bfr205,Bfr65,Bfr30,Bfr249,Bfr12,Bfr29,Bfr329,Bfr330,Bfr46,Bfr332],[8,247885236,6666628,7014928,39989484672,10515328,5217416,66669898,5579489,34228530,3010808,(-11412544),1051000,2006184,38245962,610300,210199716,33276773]⟩,⟨[Bfr286,Bfr34,Bfr193,Bfr194,Bfr44,Bfr6,Bfr185,Bfr8,Bfr121,Bfr203,Bfr205,Bfr65,Bfr30,Bfr249,Bfr12,Bfr29,Bfr333,Bfr334],[6,31728412,383718906,179998506,117629592,5261196,29992113504,7886496,3913062,95456949,(-213042909),(-198879736),2258106,36669081,788250,1504638,43632,104951959]⟩,⟨[Bfr286,Bfr5,Bfr36,Bfr6,Bfr185,Bfr8,Bfr121,Bfr205,Bfr65,Bfr30,Bfr249,Bfr12,Bfr29,Bfr329,Bfr330,Bfr46,Bfr69,Bfr338],[8,247885236,6666628,7014928,39989484672,10515328,5217416,5579489,34228530,3010808,(-11412544),1051000,2006184,38245962,610300,210199716,66669898,33276773]⟩,⟨[Bfr286,Bfr5,Bfr36,Bfr6,Bfr185,Bfr8,Bfr121,Bfr205,Bfr65,Bfr30,Bfr249,Bfr12,Bfr29,Bfr329,Bfr330,Bfr46,Bfr77,Bfr340],[8,247885236,6666628,7014928,39989484672,10515328,5217416,5579489,34228530,3010808,(-11412544),1051000,2006184,38245962,610300,210199716,66669898,33276773]⟩,⟨[Bfr286,Bfr5,Bfr36,Bfr6,Bfr185,Bfr8,Bfr121,Bfr205,Bfr65,Bfr30,Bfr249,Bfr12,Bfr29,Bfr329,Bfr330,Bfr46,Bfr85,Bfr343],[8,247885236,6666628,7014928,39989484672,10515328,5217416,5579489,34228530,3010808,(-11412544),1051000,2006184,38245962,610300,210199716,66669898,33276773]⟩,⟨[Bfr286,Bfr5,Bfr36,Bfr6,Bfr185,Bfr8,Bfr121,Bfr205,Bfr65,Bfr30,Bfr249,Bfr12,Bfr29,Bfr329,Bfr330,Bfr46,Bfr93,Bfr346],[8,247885236,6666628,7014928,39989484672,10515328,5217416,5579489,34228530,3010808,(-11412544),1051000,2006184,38245962,610300,210199716,66669898,33276773]⟩,⟨[Bfr286,Bfr5,Bfr36,Bfr6,Bfr185,Bfr8,Bfr121,Bfr205,Bfr65,Bfr30,Bfr249,Bfr12,Bfr29,Bfr329,Bfr330,Bfr46,Bfr98,Bfr349],[8,247885236,6666628,7014928,39989484672,10515328,5217416,5579489,34228530,3010808,(-11412544),1051000,2006184,38245962,610300,210199716,66669898,33276773]⟩,⟨[Bfr286,Bfr5,Bfr36,Bfr6,Bfr185,Bfr8,Bfr121,Bfr205,Bfr65,Bfr30,Bfr249,Bfr12,Bfr29,Bfr329,Bfr330,Bfr46,Bfr103,Bfr352],[8,247885236,6666628,7014928,39989484672,10515328,5217416,5579489,34228530,3010808,(-11412544),1051000,2006184,38245962,610300,210199716,66669898,33276773]⟩,⟨[Bfr286,Bfr5,Bfr36,Bfr6,Bfr185,Bfr8,Bfr121,Bfr205,Bfr65,Bfr30,Bfr249,Bfr12,Bfr29,Bfr329,Bfr330,Bfr46,Bfr108,Bfr355],[8,247885236,6666628,7014928,39989484672,10515328,5217416,5579489,34228530,3010808,(-11412544),1051000,2006184,38245962,610300,210199716,66669898,33276773]⟩]
private theorem Bfrk16:FQ.allOk 17 Bfrc16=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc17:List FQ.C:=[⟨[Bfr286,Bfr5,Bfr36,Bfr6,Bfr185,Bfr8,Bfr121,Bfr205,Bfr65,Bfr30,Bfr249,Bfr12,Bfr29,Bfr329,Bfr330,Bfr46,Bfr113,Bfr358],[8,247885236,6666628,7014928,39989484672,10515328,5217416,5579489,34228530,3010808,(-11412544),1051000,2006184,38245962,610300,210199716,66669898,33276773]⟩,⟨[Bfr286,Bfr34,Bfr5,Bfr6,Bfr185,Bfr8,Bfr121,Bfr205,Bfr65,Bfr30,Bfr249,Bfr12,Bfr29,Bfr329,Bfr330,Bfr46,Bfr373,Bfr143],[4,16628992,127275932,3507464,19994742336,5257664,2608708,24428102,37095360,1505404,(-7372929),525500,1003092,20789638,3638464,115099800,11647810,58176]⟩,⟨[Bfr286,Bfr5,Bfr36,Bfr6,Bfr185,Bfr8,Bfr121,Bfr205,Bfr65,Bfr30,Bfr249,Bfr12,Bfr29,Bfr329,Bfr330,Bfr46,Bfr139,Bfr374],[4,123942618,3333314,3507464,19994742336,5257664,2608708,19428131,17114265,1505404,(-5706272),525500,1003092,19122981,305150,105099858,33334949,33276773]⟩,⟨[Bfr286,Bfr5,Bfr36,Bfr6,Bfr185,Bfr8,Bfr121,Bfr205,Bfr65,Bfr30,Bfr249,Bfr12,Bfr29,Bfr329,Bfr330,Bfr46,Bfr134,Bfr375],[4,123942618,3333314,3507464,19994742336,5257664,2608708,19428131,17114265,1505404,(-5706272),525500,1003092,19122981,305150,105099858,33334949,33276773]⟩,⟨[Bfr286,Bfr5,Bfr36,Bfr6,Bfr185,Bfr8,Bfr121,Bfr205,Bfr65,Bfr30,Bfr249,Bfr12,Bfr29,Bfr329,Bfr330,Bfr46,Bfr129,Bfr376],[4,123942618,3333314,3507464,19994742336,5257664,2608708,19428131,17114265,1505404,(-5706272),525500,1003092,19122981,305150,105099858,33334949,33276773]⟩,⟨[Bfr286,Bfr5,Bfr36,Bfr6,Bfr185,Bfr8,Bfr121,Bfr205,Bfr65,Bfr30,Bfr249,Bfr12,Bfr29,Bfr329,Bfr330,Bfr46,Bfr124,Bfr377],[4,123942618,3333314,3507464,19994742336,5257664,2608708,19428131,17114265,1505404,(-5706272),525500,1003092,19122981,305150,105099858,33334949,33276773]⟩,⟨[Bfr286,Bfr5,Bfr36,Bfr6,Bfr185,Bfr8,Bfr121,Bfr205,Bfr65,Bfr30,Bfr249,Bfr12,Bfr29,Bfr329,Bfr330,Bfr46,Bfr118,Bfr378],[4,123942618,3333314,3507464,19994742336,5257664,2608708,19428131,17114265,1505404,(-5706272),525500,1003092,19122981,305150,105099858,33334949,33276773]⟩,⟨[Bfr286,Bfr34,Bfr194,Bfr5,Bfr6,Bfr185,Bfr121,Bfr15,Bfr205,Bfr229,Bfr65,Bfr30,Bfr249,Bfr12,Bfr29,Bfr186,Bfr235,Bfr187],[4,14764092,28798984,127275932,3507464,20000000000,2608708,58176,12780292,36075912,37095360,1505404,(-7372929),525500,1003092,(-54364368),12780292,10515328]⟩,⟨[Bfr286,Bfr3,Bfr6,Bfr185,Bfr8,Bfr121,Bfr15,Bfr234,Bfr203,Bfr205,Bfr65,Bfr30,Bfr249,Bfr12,Bfr29,Bfr236,Bfr46,Bfr298],[36,612152512,31567176,179952681024,47318976,23478372,523584,83476644,94637952,155791980,81490368,13548636,(-19037385),4729500,9027828,15079256,705171824,956207484]⟩,⟨[Bfr286,Bfr193,Bfr194,Bfr5,Bfr36,Bfr6,Bfr185,Bfr8,Bfr121,Bfr15,Bfr59,Bfr205,Bfr65,Bfr30,Bfr249,Bfr12,Bfr29,Bfr241],[4,293305968,66858696,57389072,69886860,3507464,19994742336,5257664,2608708,58176,65638096,(-80402188),(-149269600),1505404,27570501,525500,1003092,80402188]⟩,⟨[Bfr286,Bfr18,Bfr19,Bfr34,Bfr194,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr121,Bfr15,Bfr234,Bfr203,Bfr205,Bfr229,Bfr68,Bfr30],[14,1839250,3510822,7633974,127978628,359793594,17548838,12276124,139963196352,70000000000,1336230,10442040,9978683,34061665,(-4125616),20290821,7794248,5268914]⟩]
private theorem Bfrk17:FQ.allOk 17 Bfrc17=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc18:List FQ.C:=[⟨[Bfr33,Bfr1,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr15,Bfr37,Bfr160,Bfr12,Bfr29,Bfr161,Bfr162,Bfr163],[10,5448550,31064390,53278852,126684450,30073300,7469440,100112144542,50000000000,33807158,33819148,14653739,37728696,14444936,1105220,2372650,8454787,3061880,8454787]⟩,⟨[Bfr33,Bfr1,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr15,Bfr37,Bfr160,Bfr168,Bfr169,Bfr170,Bfr171,Bfr163],[10,5448550,31064390,53278852,126684450,30073300,7469440,100112144542,50000000000,33807158,33819148,26091442,37728696,14444936,2372650,6082137,1105220,3061880,8454787]⟩,⟨[Bfr33,Bfr1,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr15,Bfr37,Bfr160,Bfr173,Bfr168,Bfr174,Bfr175,Bfr163],[10,5448550,31064390,53278852,126684450,30073300,7469440,100112144542,50000000000,33807158,33819148,35318705,37728696,14444936,1105220,2372650,4976917,3061880,8454787]⟩,⟨[Bfr33,Bfr34,Bfr3,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr25,Bfr39,Bfr121,Bfr15,Bfr160,Bfr29,Bfr173,Bfr168,Bfr189,Bfr190,Bfr163],[10,31064390,53278852,126684450,30073300,7469440,100112144542,50000000000,33807158,33819148,5448550,70078505,14444936,1146843,1105220,1225807,43177246,3061880,8454787]⟩,⟨[Bfr286,Bfr1,Bfr34,Bfr193,Bfr194,Bfr44,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr15,Bfr37,Bfr164,Bfr12,Bfr29,Bfr161,Bfr162,Bfr163],[20,13043540,73820460,19290456,180070832,80402188,528151924,108227736,17537320,199947423360,100000000000,34862869,90086956,68996892,2627500,5015460,20100547,7527020,20100547]⟩,⟨[Bfr286,Bfr1,Bfr34,Bfr193,Bfr194,Bfr44,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr15,Bfr37,Bfr164,Bfr168,Bfr169,Bfr170,Bfr171,Bfr163],[20,13043540,73820460,19290456,180070832,80402188,528151924,108227736,17537320,199947423360,100000000000,62667882,90086956,68996892,5015460,15085087,2627500,7527020,20100547]⟩,⟨[Bfr286,Bfr1,Bfr34,Bfr193,Bfr194,Bfr44,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr15,Bfr37,Bfr164,Bfr173,Bfr168,Bfr174,Bfr175,Bfr163],[20,13043540,73820460,19290456,180070832,80402188,528151924,108227736,17537320,199947423360,100000000000,85217895,90086956,68996892,2627500,5015460,12457587,7527020,20100547]⟩,⟨[Bfr286,Bfr34,Bfr193,Bfr194,Bfr44,Bfr5,Bfr36,Bfr6,Bfr7,Bfr8,Bfr121,Bfr15,Bfr164,Bfr29,Bfr173,Bfr168,Bfr189,Bfr190,Bfr163],[20,73820460,19290456,180070832,80402188,528151924,108227736,17537320,199947423360,100000000000,13043540,168101445,68996892,2596453,2627500,2419007,103130496,7527020,20100547]⟩,⟨[Bfr286,Bfr1,Bfr18,Bfr34,Bfr193,Bfr194,Bfr6,Bfr7,Bfr8,Bfr325,Bfr326,Bfr203,Bfr205,Bfr61,Bfr228,Bfr13,Bfr17,Bfr327,Bfr60],[2,1304354,262750,80544110,127906302,59999502,1753732,19994742336,10000000000,39209864,39209864,31818983,(-71028847),(-30004905),12223027,501546,752702,104981047,31372980]⟩,⟨[Bfr286,Bfr1,Bfr18,Bfr19,Bfr34,Bfr5,Bfr6,Bfr185,Bfr8,Bfr325,Bfr326,Bfr15,Bfr234,Bfr205,Bfr61,Bfr232,Bfr24,Bfr236,Bfr46],[4,2608708,525500,1003092,66981546,127275932,3507464,19994742336,5257664,5257664,5257664,342327,18037956,48856204,39704068,7372929,1505404,23418470,142156734]⟩]
private theorem Bfrk18:FQ.allOk 18 Bfrc18=true:=by decide +kernel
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut ezr erz kz z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi un ut hmin ezr erz kz z0x1 z0x2 z0x3 z0x4
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut hmin ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi un ut hmin ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz un ut hmin ezr erz hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz un ut uv hmin ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi un ut uv hmin ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv hmin ez kz kwz z0x0 z0x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.so h.cz un ut uv hmin hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hmin hg z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg z0x1 z0x2 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hmin hg z0x0 z0x1 z0x2 d0x0
   ·rcases step53 r (129) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 2 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut hmin her z0x0 z0x1 z0x2 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 0 hmin hg z0x0 d0x0 d1x0 d2x1 d2x3
    ·rcases splitMultiple53 h.hd (by decide) (8) with d2x0|d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases splitMultiple53 hwke (by decide) (96) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk2 0 h.q.he.2 hmin z0x0 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 3 ζ h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut uv ie z0x0 z0x1 z0x2 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 3 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin z0x0 z0x1 z0x2 d0x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 4 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin z0x0 z0x1 z0x2 d0x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 5 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin z0x0 z0x1 z0x2 d0x0 d3x0 d3x1
     ·rcases step53 r (145) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 6 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut her z0x0 z0x1 z0x2 d0x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 1 hg z0x0 d0x0 d2x0 d3x0 d4x1 d4x3
      ·rcases splitMultiple53 h.hd (by decide) (9) with d4x0|d4x0
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·rcases splitMultiple53 hwke (by decide) (108) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk2 1 h.q.he.2 z0x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 4 ζ h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut uv ie z0x0 z0x1 z0x2 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 7 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d2x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 8 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d2x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 9 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d2x0 d5x0 d5x1
       ·rcases step53 r (161) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 10 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut her z0x0 z0x1 z0x2 d0x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 2 hg z0x0 d0x0 d4x0 d5x0 d6x1 d6x3
        ·rcases splitMultiple53 h.hd (by decide) (10) with d6x0|d6x0
         ·rcases h.bucket hg with d7x0|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩
          ·rcases splitMultiple53 hwke (by decide) (120) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk2 2 h.q.he.2 z0x0 d4x0 d5x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 5 ζ h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut uv ie z0x0 z0x1 z0x2 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 11 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d4x0 d7x0 d7x1
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 12 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d4x0 d7x0 d7x1
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 13 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d4x0 d7x0 d7x1
         ·rcases step53 r (177) with d7x0|d7x0
          ·rcases h.vCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4,d8x5⟩
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 14 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut her z0x0 z0x1 z0x2 d0x0 d6x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 3 hg z0x0 d0x0 d6x0 d7x0 d8x1 d8x3
          ·rcases splitMultiple53 h.hd (by decide) (11) with d8x0|d8x0
           ·rcases h.bucket hg with d9x0|⟨d9x0,d9x1⟩|⟨d9x0,d9x1⟩|⟨d9x0,d9x1⟩
            ·rcases splitMultiple53 hwke (by decide) (132) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk2 3 h.q.he.2 z0x0 d6x0 d7x0 d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 6 ζ h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut uv ie z0x0 z0x1 z0x2 d8x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 15 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d6x0 d9x0 d9x1
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 16 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d6x0 d9x0 d9x1
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 17 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d6x0 d9x0 d9x1
           ·rcases step53 r (193) with d9x0|d9x0
            ·rcases h.vCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4,d10x5⟩
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 18 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut her z0x0 z0x1 z0x2 d0x0 d8x0 d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 4 hg z0x0 d0x0 d8x0 d9x0 d10x1 d10x3
            ·rcases splitMultiple53 h.hd (by decide) (12) with d10x0|d10x0
             ·rcases h.bucket hg with d11x0|⟨d11x0,d11x1⟩|⟨d11x0,d11x1⟩|⟨d11x0,d11x1⟩
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 7 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv z0x0 z0x1 z0x2 d9x0 d10x0 d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 19 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d8x0 d11x0 d11x1
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 20 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d8x0 d11x0 d11x1
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 21 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d8x0 d11x0 d11x1
             ·rcases step53 r (209) with d11x0|d11x0
              ·rcases h.vCases with d12x0|⟨d12x0,d12x1,d12x2,d12x3,d12x4,d12x5⟩
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 22 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut her z0x0 z0x1 z0x2 d0x0 d10x0 d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 5 hg z0x0 d0x0 d10x0 d11x0 d12x1 d12x3
              ·rcases splitMultiple53 h.hd (by decide) (13) with d12x0|d12x0
               ·rcases h.bucket hg with d13x0|⟨d13x0,d13x1⟩|⟨d13x0,d13x1⟩|⟨d13x0,d13x1⟩
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv z0x0 z0x1 z0x2 d11x0 d12x0 d13x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 23 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d10x0 d13x0 d13x1
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 24 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d10x0 d13x0 d13x1
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 25 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d10x0 d13x0 d13x1
               ·rcases step53 r (225) with d13x0|d13x0
                ·rcases h.vCases with d14x0|⟨d14x0,d14x1,d14x2,d14x3,d14x4,d14x5⟩
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 26 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut her z0x0 z0x1 z0x2 d0x0 d12x0 d14x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 6 hg z0x0 d0x0 d12x0 d13x0 d14x1 d14x3
                ·rcases splitMultiple53 h.hd (by decide) (14) with d14x0|d14x0
                 ·rcases h.bucket hg with d15x0|⟨d15x0,d15x1⟩|⟨d15x0,d15x1⟩|⟨d15x0,d15x1⟩
                  ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv z0x0 z0x1 z0x2 d13x0 d14x0 d15x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 27 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d12x0 d15x0 d15x1
                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 28 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d12x0 d15x0 d15x1
                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 29 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d12x0 d15x0 d15x1
                 ·rcases step53 r (241) with d15x0|d15x0
                  ·rcases h.vCases with d16x0|⟨d16x0,d16x1,d16x2,d16x3,d16x4,d16x5⟩
                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 30 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut her z0x0 z0x1 z0x2 d0x0 d14x0 d16x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 7 hg z0x0 d0x0 d14x0 d15x0 d16x1 d16x3
                  ·rcases splitMultiple53 h.hd (by decide) (15) with d16x0|d16x0
                   ·rcases h.bucket hg with d17x0|⟨d17x0,d17x1⟩|⟨d17x0,d17x1⟩|⟨d17x0,d17x1⟩
                    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv z0x0 z0x1 z0x2 d15x0 d16x0 d17x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 31 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d14x0 d17x0 d17x1
                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 0 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d14x0 d17x0 d17x1
                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 1 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d14x0 d17x0 d17x1
                   ·rcases step53 r (257) with d17x0|d17x0
                    ·rcases h.vCases with d18x0|⟨d18x0,d18x1,d18x2,d18x3,d18x4,d18x5⟩
                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 2 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut her z0x0 z0x1 z0x2 d0x0 d16x0 d18x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 8 hg z0x0 d0x0 d16x0 d17x0 d18x1 d18x3
                    ·rcases splitMultiple53 h.hd (by decide) (16) with d18x0|d18x0
                     ·rcases h.bucket hg with d19x0|⟨d19x0,d19x1⟩|⟨d19x0,d19x1⟩|⟨d19x0,d19x1⟩
                      ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 11 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv z0x0 z0x1 z0x2 d17x0 d18x0 d19x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 3 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d16x0 d19x0 d19x1
                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 4 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d16x0 d19x0 d19x1
                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 5 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d16x0 d19x0 d19x1
                     ·rcases step53 r (273) with d19x0|d19x0
                      ·rcases h.vCases with d20x0|⟨d20x0,d20x1,d20x2,d20x3,d20x4,d20x5⟩
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 6 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut her z0x0 z0x1 z0x2 d0x0 d18x0 d20x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 9 hg z0x0 d0x0 d18x0 d19x0 d20x1 d20x3
                      ·rcases splitMultiple53 h.hd (by decide) (17) with d20x0|d20x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 7 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm z0x0 z0x1 z0x2 d0x0 d19x0 d20x0
                       ·rcases step53 r (289) with d21x0|d21x0
                        ·rcases h.vCases with d22x0|⟨d22x0,d22x1,d22x2,d22x3,d22x4,d22x5⟩
                         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 8 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut her z0x0 z0x1 z0x2 d0x0 d20x0 d22x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 10 hg z0x0 d0x0 d20x0 d21x0 d22x1 d22x3
                        ·rcases splitMultiple53 h.hd (by decide) (18) with d22x0|d22x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 9 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm z0x0 z0x1 z0x2 d0x0 d21x0 d22x0
                         ·rcases step53 r (305) with d23x0|d23x0
                          ·rcases h.vCases with d24x0|⟨d24x0,d24x1,d24x2,d24x3,d24x4,d24x5⟩
                           ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 10 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut her z0x0 z0x1 z0x2 d0x0 d22x0 d24x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 11 hg z0x0 d0x0 d22x0 d23x0 d24x1 d24x3
                          ·rcases splitMultiple53 h.hd (by decide) (19) with d24x0|d24x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 11 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm z0x0 z0x1 z0x2 d0x0 d23x0 d24x0
                           ·rcases step53 r (321) with d25x0|d25x0
                            ·rcases h.vCases with d26x0|⟨d26x0,d26x1,d26x2,d26x3,d26x4,d26x5⟩
                             ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 12 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut her z0x0 z0x1 z0x2 d0x0 d24x0 d26x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 12 hg z0x0 d0x0 d24x0 d25x0 d26x1 d26x3
                            ·rcases splitMultiple53 h.hd (by decide) (20) with d26x0|d26x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 13 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm z0x0 z0x1 z0x2 d0x0 d25x0 d26x0
                             ·rcases step53 r (337) with d27x0|d27x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 14 ζ h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut av hg her z0x0 z0x1 z0x2 d0x0 d26x0 d27x0
                              ·rcases splitMultiple53 h.hd (by decide) (21) with d28x0|d28x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 15 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm z0x0 z0x1 z0x2 d0x0 d27x0 d28x0
                               ·rcases step53 r (353) with d29x0|d29x0
                                ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 16 ζ h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut av hg her z0x0 z0x1 z0x2 d0x0 d28x0 d29x0
                                ·rcases splitMultiple53 h.hd (by decide) (22) with d30x0|d30x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 17 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm z0x0 z0x1 z0x2 d0x0 d29x0 d30x0
                                 ·rcases step53 r (369) with d31x0|d31x0
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 18 ζ h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut av hg her z0x0 z0x1 z0x2 d0x0 d30x0 d31x0
                                  ·rcases splitMultiple53 h.hd (by decide) (23) with d32x0|d32x0
                                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 19 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm z0x0 z0x1 z0x2 d0x0 d31x0 d32x0
                                   ·rcases step53 r (385) with d33x0|d33x0
                                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 20 ζ h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut av hg her z0x0 z0x1 z0x2 d0x0 d32x0 d33x0
                                    ·rcases splitMultiple53 h.hd (by decide) (24) with d34x0|d34x0
                                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 21 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm z0x0 z0x1 z0x2 d0x0 d33x0 d34x0
                                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 22 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg z0x0 z0x1 z0x2 d0x0 d34x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv cm hmin ef gr hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 0 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 23 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hmin hg hk hL xmu wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg hs xmu wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 24 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hmin hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg hs lmu xmu wax0 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 25 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hmin hg hk lmu xmu wax0 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 13 ζ h.q.hc h.q.hi h.q.hr h.q.hs h.bi h.cz un ut ue hmin hs g0x0 wax0 wax1 wax2 d0x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk0 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 14 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pole.1 hmin ie hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 3 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm hmin hs hX lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 26 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hmin hs rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 27 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.so h.cz un ut hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg high.eq wax0 wax1
   ·rcases splitMultiple53 hgap (by decide) (12) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 29 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hmin hg ie high.eq wax0 wax1 wax2 wax3 d0x0
    ·rcases splitMultiple53 h.hd (by decide) (8) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 30 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz un ut av la high.eq g0x0 wax0 wax1 wax2 wax3 d0x0 d1x0
     ·rcases splitMultiple53 hgre (by decide) (-30) with d2x0|d2x0
      ·rcases splitMultiple53 hrp (by decide) (-15) with d3x0|d3x0
       ·rcases splitMultiple53 h.hd (by decide) (9) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 13 high.eq g0x0 d2x0 d3x0 d4x0
        ·rcases splitMultiple53 hgre (by decide) (-33) with d5x0|d5x0
         ·rcases splitMultiple53 hkpe (by decide) (25) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 31 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut ie high.eq g0x0 wax0 wax1 wax2 wax3 d4x0 d5x0 d6x0
          ·rcases splitMultiple53 h.hd (by decide) (10) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 0 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv high.eq g0x0 wax0 wax1 wax2 wax3 d6x0 d7x0
           ·rcases splitMultiple53 hgap (by decide) (17) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 1 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hg ie high.eq wax0 wax1 wax2 wax3 d7x0 d8x0
            ·rcases splitMultiple53 hkpe (by decide) (28) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 2 ζ h.q.hc h.q.hi h.bi h.cz un ut av hg ie la high.eq wax0 wax1 wax2 wax3 d8x0 d9x0
             ·rcases splitMultiple53 h.hd (by decide) (11) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 14 h.q.he.2 wax0 d8x0 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 3 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hg ie la high.eq wax0 wax1 wax2 wax3 d10x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz un ut av hg la high.eq wax0 wax1 wax2 wax3 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 15 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hg ie wax0 wax1 wax2 wax3 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz un ut av hg la high.eq wax0 wax1 wax2 wax3 d1x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 16 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv hmin high.w2 high.w5 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz uv hmin high.w2 high.w5 g0x0 wax0 wax1 d0x0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut hmin lm high.eq high.w2 g0x0 wax0 wax1 d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 hmin high.eq high.w2 g0x0 wax0 wax1 d1x0 d1x1 d1x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 d0x1 d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 15 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 d0x1 d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 16 ie high.w2 d0x1 d1x0 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 d0x1 d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 16 ie high.w2 d0x1 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv hmin high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 12 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin high.eq g0x0 g0x1 y d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 19 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv hmin high.w2 high.w5 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm hmin high.eq g0x0 y d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 14 ζ h.q.hi h.bi h.so h.cz un ut cm hmin lm la high.eq high.w2 g0x0 y d0x1 d0x2 d1x0
    ·rcases splitMultiple53 hgap (by decide) (63) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 15 ζ h.q.hi h.bi h.cz h.pay.pole.1 cm hmin ie high.eq g0x0 y d0x0 d0x1 d0x2 d1x0 d1x1 d1x5 d2x0
     ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 0 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d1x0 d1x1 d2x0 d3x0
      ·rcases splitMultiple53 hgap (by decide) (71) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 16 ζ h.q.hi h.bi h.cz h.pay.pole.1 cm ie high.eq g0x0 y d0x0 d0x1 d0x2 d1x0 d1x1 d1x5 d3x0 d4x0
       ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 1 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d1x0 d1x1 d4x0 d5x0
        ·rcases splitMultiple53 hgap (by decide) (79) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 17 ζ h.q.hi h.bi h.cz h.pay.pole.1 cm ie high.eq g0x0 y d0x0 d0x1 d0x2 d1x0 d1x1 d1x5 d5x0 d6x0
         ·rcases splitMultiple53 h.hd (by decide) (10) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 2 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d1x0 d1x1 d6x0 d7x0
          ·rcases splitMultiple53 hgap (by decide) (87) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 18 ζ h.q.hi h.bi h.cz h.pay.pole.1 cm ie high.eq g0x0 y d0x0 d0x1 d0x2 d1x0 d1x1 d1x5 d7x0 d8x0
           ·rcases splitMultiple53 h.hd (by decide) (11) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 3 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d1x0 d1x1 d8x0 d9x0
            ·rcases splitMultiple53 hgap (by decide) (95) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 19 ζ h.q.hi h.bi h.cz h.pay.pole.1 cm ie high.eq g0x0 y d0x0 d0x1 d0x2 d1x0 d1x1 d1x5 d9x0 d10x0
             ·rcases splitMultiple53 h.hd (by decide) (12) with d11x0|d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 4 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d1x0 d1x1 d10x0 d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 20 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 cm high.eq high.w2 g0x0 y d0x0 d0x1 d0x2 d1x0 d1x1 d1x5 d11x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 20 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv cm hmin high.w2 high.w5 g0x0 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 21 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm hmin high.eq high.w2 g0x1 y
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 1 ζ h.q.hc h.q.hv.2 h.q.hr h.bi h.so h.cz re un ezr z0x0 z0x1 z0x2 z0x3 d0x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 2 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pole.1 un ezr z0x0 z0x1 z0x2 z0x3 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 3 ζ h.q.hc h.q.hr h.bi h.cz h.pay.pole.1 re ut erz z0x0 z0x1 z0x2 z0x3 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 7 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 z0x2 z0x3 d0x1 d2x0 d2x1 d2x5 ve vr
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 8 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 8 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 8 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 8 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 8 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 9 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so un ut hmin ezr z0x0 z0x1 z0x2 z0x3 z0x4
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz un ut hmin erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi un ut hmin ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz un ut hmin ezr erz hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 13 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.so h.cz un ut hmin ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.so un ut hmin ez kz kwz z0x0 z0x1 z0x2
  ·rcases splitGap53 h.q.hp (by decide) (31) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 0 h.q.hv.1 hmin ez kwz z0x0 d0x0
   ·rcases splitMultiple53 h.hd (by decide) (8) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.so h.cz un ut kz z0x0 z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 16 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hK h.bi h.cz un ut ez kz kwz z0x0 z0x1 d1x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.hK h.bi h.so h.cz un ut uv hmin hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hmin hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hmin hg z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hmin hg z0x1 z0x2 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 23 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hmin hg z0x0 z0x1 z0x2 d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 24 ζ h.q.hc h.q.hX h.bi h.cz un ut hmin ie ef her hw z0x0 z0x1 z0x2 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 24 ζ h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hmin z0x0 z0x1 z0x2 d0x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 25 ζ h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut cm hmin z0x0 z0x1 z0x2 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 26 ζ h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hmin z0x0 z0x1 z0x2 d0x0 d2x0 d2x1
    ·rcases step53 r (129) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 17 hmin hg z0x0 d0x0 d1x1 d1x3 d2x0
     ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases splitMultiple53 hwke (by decide) (96) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk2 0 h.q.he.2 hmin z0x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 25 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ie z0x0 z0x1 z0x2 d1x0 d1x5 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 27 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 hmin z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 28 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 hmin z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 29 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 hmin z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d4x0 d4x1
      ·rcases step53 r (145) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 18 hg z0x0 d0x0 d1x1 d1x3 d3x0 d4x0
       ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
        ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
         ·rcases splitMultiple53 hwke (by decide) (108) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk2 1 h.q.he.2 z0x0 d3x0 d4x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 26 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ie z0x0 z0x1 z0x2 d1x0 d1x5 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 30 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d3x0 d6x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 31 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d3x0 d6x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 0 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d3x0 d6x0 d6x1
        ·rcases step53 r (161) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 19 hg z0x0 d0x0 d1x1 d1x3 d5x0 d6x0
         ·rcases splitMultiple53 h.hd (by decide) (10) with d7x0|d7x0
          ·rcases h.bucket hg with d8x0|⟨d8x0,d8x1⟩|⟨d8x0,d8x1⟩|⟨d8x0,d8x1⟩
           ·rcases splitMultiple53 hwke (by decide) (120) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk2 2 h.q.he.2 z0x0 d5x0 d6x0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 27 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ie z0x0 z0x1 z0x2 d1x0 d1x5 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 1 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d5x0 d8x0 d8x1
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 2 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d5x0 d8x0 d8x1
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 3 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d5x0 d8x0 d8x1
          ·rcases step53 r (177) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 20 hg z0x0 d0x0 d1x1 d1x3 d7x0 d8x0
           ·rcases splitMultiple53 h.hd (by decide) (11) with d9x0|d9x0
            ·rcases h.bucket hg with d10x0|⟨d10x0,d10x1⟩|⟨d10x0,d10x1⟩|⟨d10x0,d10x1⟩
             ·rcases splitMultiple53 hwke (by decide) (132) with d11x0|d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk2 3 h.q.he.2 z0x0 d7x0 d8x0 d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 28 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ie z0x0 z0x1 z0x2 d1x0 d1x5 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 4 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d7x0 d10x0 d10x1
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 5 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d7x0 d10x0 d10x1
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 6 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d7x0 d10x0 d10x1
            ·rcases step53 r (193) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 21 hg z0x0 d0x0 d1x1 d1x3 d9x0 d10x0
             ·rcases splitMultiple53 h.hd (by decide) (12) with d11x0|d11x0
              ·rcases h.bucket hg with d12x0|⟨d12x0,d12x1⟩|⟨d12x0,d12x1⟩|⟨d12x0,d12x1⟩
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 29 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d1x5 d10x0 d11x0 d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 7 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d9x0 d12x0 d12x1
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 8 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d9x0 d12x0 d12x1
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 9 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d9x0 d12x0 d12x1
              ·rcases step53 r (209) with d12x0|d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 22 hg z0x0 d0x0 d1x1 d1x3 d11x0 d12x0
               ·rcases splitMultiple53 h.hd (by decide) (13) with d13x0|d13x0
                ·rcases h.bucket hg with d14x0|⟨d14x0,d14x1⟩|⟨d14x0,d14x1⟩|⟨d14x0,d14x1⟩
                 ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 30 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d1x5 d12x0 d13x0 d14x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 10 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d11x0 d14x0 d14x1
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 11 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d11x0 d14x0 d14x1
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 12 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d11x0 d14x0 d14x1
                ·rcases step53 r (225) with d14x0|d14x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 23 hg z0x0 d0x0 d1x1 d1x3 d13x0 d14x0
                 ·rcases splitMultiple53 h.hd (by decide) (14) with d15x0|d15x0
                  ·rcases h.bucket hg with d16x0|⟨d16x0,d16x1⟩|⟨d16x0,d16x1⟩|⟨d16x0,d16x1⟩
                   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk10 31 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d1x5 d14x0 d15x0 d16x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 13 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d13x0 d16x0 d16x1
                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 14 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d13x0 d16x0 d16x1
                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 15 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d13x0 d16x0 d16x1
                  ·rcases step53 r (241) with d16x0|d16x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 24 hg z0x0 d0x0 d1x1 d1x3 d15x0 d16x0
                   ·rcases splitMultiple53 h.hd (by decide) (15) with d17x0|d17x0
                    ·rcases h.bucket hg with d18x0|⟨d18x0,d18x1⟩|⟨d18x0,d18x1⟩|⟨d18x0,d18x1⟩
                     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 0 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d1x5 d16x0 d17x0 d18x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 16 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d15x0 d18x0 d18x1
                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 17 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d15x0 d18x0 d18x1
                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 18 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d15x0 d18x0 d18x1
                    ·rcases step53 r (257) with d18x0|d18x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 25 hg z0x0 d0x0 d1x1 d1x3 d17x0 d18x0
                     ·rcases splitMultiple53 h.hd (by decide) (16) with d19x0|d19x0
                      ·rcases h.bucket hg with d20x0|⟨d20x0,d20x1⟩|⟨d20x0,d20x1⟩|⟨d20x0,d20x1⟩
                       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 1 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d1x5 d18x0 d19x0 d20x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 19 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d17x0 d20x0 d20x1
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 20 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d17x0 d20x0 d20x1
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 21 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d17x0 d20x0 d20x1
                      ·rcases step53 r (273) with d20x0|d20x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 26 hg z0x0 d0x0 d1x1 d1x3 d19x0 d20x0
                       ·rcases splitMultiple53 h.hd (by decide) (17) with d21x0|d21x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 22 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 cm z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d20x0 d21x0
                        ·rcases step53 r (289) with d22x0|d22x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 27 hg z0x0 d0x0 d1x1 d1x3 d21x0 d22x0
                         ·rcases splitMultiple53 h.hd (by decide) (18) with d23x0|d23x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 23 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 cm z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d22x0 d23x0
                          ·rcases step53 r (305) with d24x0|d24x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 28 hg z0x0 d0x0 d1x1 d1x3 d23x0 d24x0
                           ·rcases splitMultiple53 h.hd (by decide) (19) with d25x0|d25x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 24 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 cm z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d24x0 d25x0
                            ·rcases step53 r (321) with d26x0|d26x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 29 hg z0x0 d0x0 d1x1 d1x3 d25x0 d26x0
                             ·rcases splitMultiple53 h.hd (by decide) (20) with d27x0|d27x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 25 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 cm z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d26x0 d27x0
                              ·rcases step53 r (337) with d28x0|d28x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 30 hg z0x0 d0x0 d1x1 d1x3 d27x0 d28x0
                               ·rcases splitMultiple53 h.hd (by decide) (21) with d29x0|d29x0
                                ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 26 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 cm z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d28x0 d29x0
                                ·rcases step53 r (353) with d30x0|d30x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 31 hg z0x0 d0x0 d1x1 d1x3 d29x0 d30x0
                                 ·rcases splitMultiple53 h.hd (by decide) (22) with d31x0|d31x0
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 27 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 cm z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d30x0 d31x0
                                  ·rcases step53 r (369) with d32x0|d32x0
                                   ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 0 hg z0x0 d0x0 d1x1 d1x3 d31x0 d32x0
                                   ·rcases splitMultiple53 h.hd (by decide) (23) with d33x0|d33x0
                                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 28 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 cm z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d32x0 d33x0
                                    ·rcases step53 r (385) with d34x0|d34x0
                                     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 1 hg z0x0 d0x0 d1x1 d1x3 d33x0 d34x0
                                     ·rcases splitMultiple53 h.hd (by decide) (24) with d35x0|d35x0
                                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 29 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 cm z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d34x0 d35x0
                                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 30 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 hg z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d35x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv cm hmin ef gr hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 4 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hmin hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 31 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut hmin hg hk hs hL xmu wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hmin hg hk xmu wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 0 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut hmin hg hk hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hmin hg hk lmu xmu wax0 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 1 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut hmin hg hk hs lmu xmu wax0 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (1) with d1x0|d1x0
     ·rcases step53 e (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 3 ζ h.q.hc h.q.hr h.bi h.cz un ut uk hmin ie hs g0x0 wax0 wax1 wax2 d0x0 d2x0
      ·rcases step53 b (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 4 ζ h.q.hc h.q.hi h.so h.cz re un ut hmin hs g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 5 ζ h.q.hc h.bi h.cz re un ut hmin hk g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hmin hk g0x0 wax0 wax1 wax2 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk0 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 7 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 hmin ie hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 7 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut cm hmin hk hX lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 2 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz re un ut cm hmin hk rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 3 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.so h.cz un ut hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hmin hg ie la high.eq wax0 wax1
   ·rcases splitMultiple53 hgre (by decide) (-25) with d0x0|d0x0
    ·rcases splitMultiple53 hgap (by decide) (13) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 5 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz un ut hmin hg ie high.eq wax0 wax1 wax2 wax3 d1x0 d2x0
      ·rcases splitMultiple53 hgap (by decide) (12) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 6 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 hmin ie high.eq g0x0 wax0 wax1 wax2 wax3 d2x0 d2x1 d2x5 d3x0
       ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 1 h.q.he.2 hg high.eq wax0 d2x1 d2x3 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 7 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 wax3 d1x0 d2x0 d2x1 d2x5 d4x0
     ·rcases splitMultiple53 h.hd (by decide) (8) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 2 high.eq g0x0 d0x0 d1x0 d2x0
      ·rcases splitMultiple53 hgre (by decide) (-28) with d3x0|d3x0
       ·rcases splitMultiple53 hkpe (by decide) (22) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 8 ζ h.q.hc h.bi h.so h.cz un ut hg ie la high.eq wax0 wax1 wax2 wax3 d2x0 d3x0 d4x0
        ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 9 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv high.eq g0x0 wax0 wax1 wax2 wax3 d4x0 d5x0
         ·rcases splitMultiple53 hgap (by decide) (16) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 10 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz un ut hg ie la high.eq wax0 wax1 wax2 wax3 d5x0 d6x0
          ·rcases splitMultiple53 hkpe (by decide) (25) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 11 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.cz un ut hg ie la high.eq wax0 wax1 wax2 wax3 d6x0 d7x0
           ·rcases splitMultiple53 h.hd (by decide) (10) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 3 h.q.he.2 wax0 d6x0 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 12 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hg ie la high.eq wax0 wax1 wax2 wax3 d8x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz un ut hg la high.eq wax0 wax1 wax2 wax3 d2x0 d3x0
    ·rcases splitMultiple53 hrp (by decide) (-14) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 14 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.cz un ut hg la high.eq wax0 wax1 wax2 wax3 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 4 hmin hg high.eq d0x0 d1x0
   ·rcases splitMultiple53 hrp (by decide) (-20) with d0x0|d0x0
    ·rcases splitMultiple53 h.hd (by decide) (8) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz un ut yn ya la high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 15 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hg ie la high.eq wax0 wax1 wax2 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 8 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.so h.cz un ut uv hmin hg ie wax0 wax1 wax2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz un ut uv hmin high.w2 high.w5 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz uv hmin lm high.eq high.w2 high.w5 g0x0 wax0 wax1 d0x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut hmin high.eq high.w2 g0x0 wax0 wax1 d0x1 d0x2
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.pole.1 ut yn ya hmin lm high.eq g0x0 wax0 wax1 d0x1 d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 15 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 18 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 wax1 d0x1 d0x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 18 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 wax1 d0x1 d0x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz un ut uv hmin high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 19 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hmin ie la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 20 ζ h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hmin ie la high.eq g0x0 g0x1 y d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz un ut uv hmin high.w2 high.w5 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 21 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut cm hmin ie la high.eq g0x0 y d0x0
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 22 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz av cm hmin la high.eq g0x0 y d0x0 d0x1 d0x2 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitMultiple53 hgap (by decide) (64) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 23 ζ h.bi h.so h.cz h.pay.pole.1 ut cm hmin high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d3x0
      ·rcases splitMultiple53 htri (by decide) (-1) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 24 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.cz h.pay.pole.1 ut cm la high.eq g0x0 y d0x0 d0x1 d0x2 d3x0 d4x0
       ·rcases splitMultiple53 h.hd (by decide) (8) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 5 h.q.he.2 high.eq g0x0 d3x0 d4x0 d5x0
        ·rcases splitMultiple53 hgap (by decide) (72) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 25 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d5x0 d6x0
         ·rcases splitMultiple53 h.hd (by decide) (9) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 6 h.q.he.2 high.eq g0x0 d4x0 d6x0 d7x0
          ·rcases splitMultiple53 hgap (by decide) (80) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 26 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d7x0 d8x0
           ·rcases splitMultiple53 h.hd (by decide) (10) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 7 h.q.he.2 high.eq g0x0 d4x0 d8x0 d9x0
            ·rcases splitMultiple53 hgap (by decide) (88) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 27 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d9x0 d10x0
             ·rcases splitMultiple53 h.hd (by decide) (11) with d11x0|d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 8 h.q.he.2 high.eq g0x0 d4x0 d10x0 d11x0
              ·rcases splitMultiple53 hgap (by decide) (96) with d12x0|d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 28 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d11x0 d12x0
               ·rcases splitMultiple53 h.hd (by decide) (12) with d13x0|d13x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 9 h.q.he.2 high.eq g0x0 d4x0 d12x0 d13x0
                ·rcases splitMultiple53 hgap (by decide) (104) with d14x0|d14x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 29 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d13x0 d14x0
                 ·rcases splitMultiple53 h.hd (by decide) (13) with d15x0|d15x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 10 h.q.he.2 high.eq g0x0 d4x0 d14x0 d15x0
                  ·rcases splitMultiple53 hgap (by decide) (112) with d16x0|d16x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 30 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d15x0 d16x0
                   ·rcases splitMultiple53 h.hd (by decide) (14) with d17x0|d17x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 11 h.q.he.2 high.eq g0x0 d4x0 d16x0 d17x0
                    ·rcases splitMultiple53 hgap (by decide) (120) with d18x0|d18x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 31 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d17x0 d18x0
                     ·rcases splitMultiple53 h.hd (by decide) (15) with d19x0|d19x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 12 h.q.he.2 high.eq g0x0 d4x0 d18x0 d19x0
                      ·rcases splitMultiple53 hgap (by decide) (128) with d20x0|d20x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk17 0 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d19x0 d20x0
                       ·rcases splitMultiple53 h.hd (by decide) (16) with d21x0|d21x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 13 h.q.he.2 high.eq g0x0 d4x0 d20x0 d21x0
                        ·rcases splitMultiple53 hrp (by decide) (-137) with d22x0|d22x0
                         ·rcases splitMultiple53 h.hd (by decide) (17) with d23x0|d23x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk1 0 h.q.he.2 g0x0 d4x0 d22x0 d23x0
                          ·rcases splitMultiple53 hrp (by decide) (-145) with d24x0|d24x0
                           ·rcases splitMultiple53 h.hd (by decide) (18) with d25x0|d25x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk1 1 h.q.he.2 g0x0 d4x0 d24x0 d25x0
                            ·rcases splitMultiple53 hrp (by decide) (-153) with d26x0|d26x0
                             ·rcases splitMultiple53 h.hd (by decide) (19) with d27x0|d27x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk1 2 h.q.he.2 g0x0 d4x0 d26x0 d27x0
                              ·rcases splitMultiple53 hrp (by decide) (-161) with d28x0|d28x0
                               ·rcases splitMultiple53 h.hd (by decide) (20) with d29x0|d29x0
                                ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk1 3 h.q.he.2 g0x0 d4x0 d28x0 d29x0
                                ·rcases splitMultiple53 hrp (by decide) (-169) with d30x0|d30x0
                                 ·rcases splitMultiple53 h.hd (by decide) (21) with d31x0|d31x0
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk1 4 h.q.he.2 g0x0 d4x0 d30x0 d31x0
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk17 1 ζ h.q.he.2 h.bi h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d4x0 d31x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk17 2 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d29x0 d30x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk17 3 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d27x0 d28x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk17 4 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d25x0 d26x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk17 5 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d23x0 d24x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk17 6 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d21x0 d22x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk17 7 ζ h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 cm hmin high.eq high.w2 g0x0 y d0x0 d0x1 d0x2 d2x0 d2x1 d2x5
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk17 8 ζ h.q.hi h.cz h.pay.pole.1 ut cm hmin lm la high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk1 5 h.q.he.2 h.bi d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 15 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk17 9 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut cm hmin ie high.eq g0x0 y d0x0 d0x1 d0x2 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk17 9 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut cm hmin ie high.eq g0x0 y d0x0 d0x1 d0x2 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz un ut uv cm hmin high.w2 high.w5 g0x0 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk17 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut cm hmin lm la high.eq high.w2 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsStationaryP128Bound64

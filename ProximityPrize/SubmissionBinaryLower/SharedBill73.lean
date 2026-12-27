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
theorem commonBillShift73 (sel:FifthJet.Trial):JRulesB72 .e sel 128 ⟨7424,7424,-20480,4676,5564,-10240,-2748,0,274,20480,0,772707852288,-3112,0,305,0,164⟩ 0 104:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[Zero,JSpec72,eSpec] at jetCost
  simp only[Zero] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases (Narrow73.zero0 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,z0x1,z0x3,d0x3]
   ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,z0x1,z0x3,d0x4]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[un,h.q.hc,erz,ezr,h.q.hL,z0x1,d1x1,d0x0,z0x0]
    ·linarith only[un,h.q.hc,erz,ezr,h.q.hL,z0x1,d1x2,d0x0,z0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.limit,re,h.q.he.2,h.q.hc,d0x1,h.pay.pole.1,ut,h.q.hL,z0x1,d1x0,d2x1,z0x0]
     ·linarith only[h.limit,re,h.q.he.2,h.q.hc,d0x1,h.pay.pole.1,ut,h.q.hL,z0x1,d1x0,d2x2,z0x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·linarith only[h.q.hi,ez,vr,h.q.hv.2,h.q.hc,d0x1,ut,h.pay.pole.1,h.q.hL,z0x1,d1x1,d2x1,z0x0]
     ·linarith only[h.q.hi,ez,vr,h.q.hv.2,h.q.hc,d0x1,ut,h.pay.pole.1,h.q.hL,z0x1,d1x1,d2x2,z0x0]
     ·exfalso;linarith only[z0x0,d2x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[z0x0,d2x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[erz,re,h.q.hc,d1x0,h.pay.pole.1,ut,h.q.hL,z0x1,d2x1,z0x0]
     ·linarith only[erz,re,h.q.hc,d1x0,h.pay.pole.1,ut,h.q.hL,z0x1,d2x2,z0x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·linarith only[ez,h.q.hv.2,vr,h.q.hi,h.q.hc,erz,h.pay.pole.1,ut,h.q.hL,z0x1,d2x1,z0x0]
     ·linarith only[ez,h.q.hv.2,vr,h.q.hi,h.q.hc,erz,h.pay.pole.1,ut,h.q.hL,z0x1,d2x2,z0x0]
     ·exfalso;linarith only[z0x0,d2x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[z0x0,d2x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[re,erz,h.q.hc,d1x0,h.pay.pole.1,ut,h.q.hL,z0x1,d2x1,z0x0]
     ·linarith only[re,erz,h.q.hc,d1x0,h.pay.pole.1,ut,h.q.hL,z0x1,d2x2,z0x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·linarith only[erz,h.q.hc,un,h.pay.pole.1,ezr,h.q.hL,z0x1,d2x1,z0x0]
     ·linarith only[erz,h.q.hc,un,h.pay.pole.1,ezr,h.q.hL,z0x1,d2x2,z0x0]
     ·exfalso;linarith only[z0x0,d2x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[z0x0,d2x0]
   ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[ezr,erz,h.q.hc,h.pay.pole.1,un,h.q.hL,z0x1,d1x1,z0x0]
    ·linarith only[ezr,erz,h.q.hc,h.pay.pole.1,un,h.q.hL,z0x1,d1x2,z0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[erz,re,h.q.hc,h.pay.pole.1,ut,h.q.hL,z0x1,d1x0,d2x1,z0x0]
     ·linarith only[erz,re,h.q.hc,h.pay.pole.1,ut,h.q.hL,z0x1,d1x0,d2x2,z0x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·linarith only[erz,h.q.hc,h.pay.pole.1,ezr,un,h.q.hL,z0x1,d2x1,z0x0]
     ·linarith only[erz,h.q.hc,h.pay.pole.1,ezr,un,h.q.hL,z0x1,d2x2,z0x0]
     ·exfalso;linarith only[z0x0,d2x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[z0x0,d2x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[erz,re,h.q.hc,h.pay.pole.1,ut,h.q.hL,z0x1,d1x0,d2x1,z0x0]
     ·linarith only[erz,re,h.q.hc,h.pay.pole.1,ut,h.q.hL,z0x1,d1x0,d2x2,z0x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·linarith only[erz,h.pay.pole.1,vr,h.q.hv.2,h.q.hc,h.q.hi,ut,ez,h.q.hL,z0x1,d2x1,z0x0]
     ·linarith only[erz,h.pay.pole.1,vr,h.q.hv.2,h.q.hc,h.q.hi,ut,ez,h.q.hL,z0x1,d2x2,z0x0]
     ·exfalso;linarith only[z0x0,d2x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[z0x0,d2x0]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases (Narrow73.zero2 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1⟩
    ·linarith only[un,h.q.hc,erz,ezr,h.q.hL,z0x1,d1x1,d0x0,z0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero2 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩
     ·linarith only[h.limit,re,h.q.he.2,h.q.hc,d0x1,h.pay.pole.1,ut,h.q.hL,z0x1,d1x0,d2x1,z0x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·linarith only[h.q.hi,ut,vr,h.q.hv.2,h.q.hc,d0x1,ez,h.pay.pole.1,h.q.hL,z0x1,d1x1,d2x1,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero2 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩
     ·linarith only[erz,re,h.q.hc,d1x0,h.pay.pole.1,ut,h.q.hL,z0x1,d2x1,z0x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·linarith only[ez,h.q.hv.2,vr,h.q.hi,h.q.hc,erz,h.pay.pole.1,ut,h.q.hL,z0x1,d2x1,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero2 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩
     ·linarith only[re,erz,h.q.hc,d1x0,h.pay.pole.1,ut,h.q.hL,z0x1,d2x1,z0x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·linarith only[vr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,h.pay.pole.1,ut,h.q.hL,z0x1,d2x1,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
   ·rcases (Narrow73.zero2 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1⟩
    ·linarith only[ezr,erz,h.q.hc,h.pay.pole.1,un,h.q.hL,z0x1,d1x1,z0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero2 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩
     ·linarith only[erz,re,h.q.hc,h.pay.pole.1,ut,h.q.hL,z0x1,d1x0,d2x1,z0x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·linarith only[erz,h.q.hc,un,h.pay.pole.1,ezr,h.q.hL,z0x1,d2x1,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero2 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩
     ·linarith only[erz,re,h.q.hc,h.pay.pole.1,ut,h.q.hL,z0x1,d1x0,d2x1,z0x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·linarith only[erz,ez,vr,h.q.hv.2,h.q.hc,h.q.hi,ut,h.pay.pole.1,h.q.hL,z0x1,d2x1,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases (Narrow73.zero3 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1⟩
    ·linarith only[un,h.q.hc,erz,ezr,h.q.hL,z0x1,d1x1,d0x0,z0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero3 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩
     ·linarith only[h.limit,re,h.q.he.2,h.q.hc,d0x1,h.pay.pole.1,ut,h.q.hL,z0x1,d1x0,d2x1,z0x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·linarith only[h.q.hi,ut,vr,h.q.hv.2,h.q.hc,d0x1,ez,h.pay.pole.1,h.q.hL,z0x1,d1x1,d2x1,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero3 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩
     ·linarith only[erz,re,h.q.hc,d1x0,h.pay.pole.1,ut,h.q.hL,z0x1,d2x1,z0x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·linarith only[ez,h.q.hv.2,vr,h.q.hi,h.q.hc,erz,h.pay.pole.1,ut,h.q.hL,z0x1,d2x1,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero3 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩
     ·linarith only[re,erz,h.q.hc,d1x0,h.pay.pole.1,ut,h.q.hL,z0x1,d2x1,z0x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·linarith only[vr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,h.pay.pole.1,ut,h.q.hL,z0x1,d2x1,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
   ·rcases (Narrow73.zero3 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1⟩
    ·linarith only[ezr,erz,h.q.hc,h.pay.pole.1,un,h.q.hL,z0x1,d1x1,z0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero3 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩
     ·linarith only[erz,re,h.q.hc,h.pay.pole.1,ut,h.q.hL,z0x1,d1x0,d2x1,z0x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·linarith only[erz,ut,vr,h.q.hv.2,h.q.hc,h.q.hi,h.pay.pole.1,ez,h.q.hL,z0x1,d2x1,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases (Narrow73.zero3 jetCost z0x0 (by decide)) with ⟨d2x0,d2x1⟩
     ·linarith only[erz,re,h.q.hc,h.pay.pole.1,ut,h.q.hL,z0x1,d1x0,d2x1,z0x0]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases jetCost with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·linarith only[erz,ut,vr,h.q.hv.2,h.q.hc,h.q.hi,h.pay.pole.1,ez,h.q.hL,z0x1,d2x1,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
     ·exfalso;linarith only[d2x0,z0x0]
  ·rcases (Narrow73.zero4 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[ez,kwz,h.q.he.2,h.q.hc,h.q.hi,kz,h.pay.pole.1,ut,h.q.hL,z0x1,d0x2,z0x0]
   ·linarith only[ez,kwz,h.q.he.2,h.q.hc,h.q.hi,kz,h.pay.pole.1,ut,h.q.hL,z0x1,d0x2,z0x0]
   ·linarith only[ez,kwz,h.q.he.2,h.q.hc,h.q.hi,kz,h.pay.pole.1,ut,h.q.hL,z0x1,d0x1,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hi,d0x0,ie,h.q.hK,h.so,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,h.q.hL,z0x1,jetCost,hg]
   ·linarith only[z0x0,d0x0,ie,h.so,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x1,jetCost,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,d0x0,h.pay.pole.1,ut,h.q.hL,z0x1,jetCost,hg]
   ·rcases splitGap53 h.q.hp (by decide) (70) with d1x0|d1x0
    ·rcases step53 r (140) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.1,z0x0,h.so,h.q.ha,h.q.hv.2,h.b0,d0x0,d2x0,hg]
     ·linarith only[hg,z0x0,d2x0,h.q.hv.2,h.so,h.q.hc,h.b0,av,d0x0,h.pay.pole.1,un,h.q.hL,z0x1,jetCost,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[cm,z0x0,ie,d1x0,d2x0,h.b0,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x1,h.so,jetCost,h.q.he.1]
     ·linarith only[h.q.hi,z0x0,d2x1,h.q.ha,d0x0,ie,h.b0,h.so,h.q.he.1,h.pay.pole.1,ut,h.q.hL,z0x1,jetCost,d2x0]
     ·linarith only[d2x1,h.q.he.1,h.so,h.q.ha,d0x0,z0x0,h.b0,ie,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x1,jetCost,d2x0]
     ·linarith only[z0x0,h.q.he.1,h.so,h.q.ha,d2x1,d0x0,h.b0,ie,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x1,jetCost,d2x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[h.so,ie,h.q.hc,her,gr,h.b0,h.q.he.1,h.q.hi,h.pay.pole.1,ut,d0x1,z0x2,jetCost,z0x0]
   ·linarith only[hw,ef,ie,h.q.he.2,gr,h.b0,cm,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x2,jetCost,d0x0]
  ·linarith only[hw,ef,ie,h.q.he.2,gr,h.b0,ut,cm,h.pay.pole.1,h.q.hi,h.q.hL,z0x2,jetCost,z0x0]
  ·linarith only[hw,ef,ie,h.q.he.2,gr,h.b0,h.pay.pole.1,cm,h.q.hi,ut,h.q.hL,z0x1,jetCost,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   specialize eqn3 g0x0
   simp only[JSpec72,eSpec] at eqn3
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn3 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,wax0,wax1,lmu3,d2x0,d3x1,hg]
       ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,hg,wax1,wax0,d2x0,d3x3,d3x1]
       ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,hg,wax1,wax0,d2x0,d3x3,d3x1]
       ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,d3x2,hg,wax1,wax0,d2x0,d3x0]
      ·rcases eqn3 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax0,wax1,lmu,h.so,d3x1,hg]
       ·linarith only[hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax1,wax0,h.so,d3x3,d3x1]
       ·linarith only[hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax1,wax0,h.so,d3x3,d3x1]
       ·linarith only[hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d3x2,hg,wax1,wax0,h.so,d3x0]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hv.2,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d3x0,wax1,lmu2,h.so,d4x1,hg]
        ·linarith only[hk,h.q.hv.2,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax1,d3x0,h.so,d4x3,d4x1]
        ·linarith only[hk,h.q.hv.2,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax1,d3x0,h.so,d4x3,d4x1]
        ·linarith only[hk,h.q.hv.2,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d4x2,hg,wax1,d3x0,h.so,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax1,wax0,av,d4x1,d2x0,d3x1]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax1,wax0,av,d4x3,d2x0,d3x1]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax1,wax0,av,d4x3,d2x0,d3x1]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d4x2,hg,wax1,wax0,av,d2x0,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax1,wax0,av,d4x1,d2x0,d3x1]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax1,wax0,av,d4x3,d2x0,d3x1]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax1,wax0,av,d4x3,d2x0,d3x1]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d4x2,hg,wax1,wax0,av,d2x0,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax1,d3x0,wax0,av,d4x1,d2x0]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax1,d3x0,wax0,av,d4x3,d2x0]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax1,d3x0,wax0,av,d4x3,d2x0]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d4x2,hg,wax1,d3x0,wax0,av,d2x0]
      ·rcases eqn3 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hk,h.q.hv.2,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax0,wax1,lmu2,d2x0,h.so,d3x1,hg]
       ·linarith only[hk,h.q.hv.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax1,wax0,d2x0,h.so,d3x3,d3x1]
       ·linarith only[hk,h.q.hv.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax1,wax0,d2x0,h.so,d3x3,d3x1]
       ·linarith only[hk,h.q.hv.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d3x2,hg,wax1,wax0,d2x0,h.so,d3x0]
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu2 with d2x0|d2x0
      ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
       ·rcases nu with d4x0|d4x0
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hv.2,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d5x0,wax1,h.so,d5x1,lmu3,hg]
         ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax1,wax0,d4x0,av,d5x3,d5x1]
         ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax1,wax0,d4x0,av,d5x3,d5x1]
         ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d5x2,hg,wax1,wax0,d4x0,av,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hv.2,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax0,wax1,lmu3,h.so,d5x1,d4x0,hg]
         ·linarith only[hk,h.q.hv.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax1,wax0,h.so,d5x3,d4x0,d5x1]
         ·linarith only[hk,h.q.hv.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax1,wax0,h.so,d5x3,d4x0,d5x1]
         ·linarith only[hk,h.q.hv.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d5x2,hg,wax1,wax0,h.so,d4x0,d5x0]
       ·rcases nu with d4x0|d4x0
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exfalso;linarith only[d5x0,d3x1,hg]
         ·exfalso;linarith only[d3x1,hg,d5x0]
         ·exfalso;linarith only[d3x1,d5x0,hg]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[h.q.hv.2,hk,ie,h.q.hc,h.b0,h.q.hi,h.pay.pole.1,ut,hg,wax1,d5x0,d0x0,h.so,d6x1,d6x0]
          ·linarith only[h.so,hk,h.q.he.1,ie,h.q.hc,h.b0,h.q.hi,wax0,h.pay.pole.1,h.q.ha,hg,wax1,d5x0,d4x0,av,d6x3]
          ·linarith only[h.so,hk,h.q.he.1,ie,h.q.hc,h.b0,h.q.hi,wax0,h.pay.pole.1,h.q.ha,hg,wax1,d5x0,d4x0,av,d6x3]
          ·linarith only[h.so,hk,h.q.he.1,ie,h.q.hc,h.b0,h.q.hi,wax0,h.pay.pole.1,h.q.ha,d6x2,hg,wax1,d5x0,d4x0,av]
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exfalso;linarith only[d5x0,d3x1,hg]
         ·exfalso;linarith only[d3x1,hg,d5x0]
         ·exfalso;linarith only[d3x1,hg,d5x0]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[h.q.hv.2,hk,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax1,d5x0,wax0,h.so,d6x1,d4x0]
          ·linarith only[h.q.hv.2,hk,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax1,d5x0,wax0,h.so,d6x3,d4x0]
          ·linarith only[h.q.hv.2,hk,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax1,d5x0,wax0,h.so,d6x3,d4x0]
          ·linarith only[h.q.hv.2,hk,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d6x2,hg,wax1,d5x0,wax0,h.so,d4x0]
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hv.2,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d4x0,wax1,lmu3,h.so,d5x1,d2x0,hg]
         ·linarith only[hk,h.q.hv.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax1,d4x0,h.so,d5x3,d2x0,d5x1]
         ·linarith only[hk,h.q.hv.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax1,d4x0,h.so,d5x3,d2x0,d5x1]
         ·linarith only[hk,h.q.hv.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d5x2,hg,wax1,d4x0,h.so,d2x0,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hv.2,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax1,d5x0,h.so,d5x1,d4x1]
         ·linarith only[h.so,hk,h.q.he.1,d3x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax1,wax0,av,d5x3,d4x1]
         ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,d3x0,wax1,wax0,av,d5x3,d4x1]
         ·linarith only[h.so,hk,h.q.he.1,d3x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d5x2,hg,wax1,wax0,av,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hv.2,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax1,d5x0,h.so,d5x1,d4x1]
         ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,d3x0,wax1,wax0,av,d5x3,d4x1]
         ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,d3x0,wax1,wax0,av,d5x3,d4x1]
         ·linarith only[h.so,hk,h.q.he.1,d3x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d5x2,hg,wax1,wax0,av,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hv.2,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax1,d4x0,d5x0,h.so,d5x1]
         ·linarith only[h.so,hk,h.q.he.1,d3x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax1,d4x0,wax0,av,d5x3]
         ·linarith only[h.so,hk,h.q.he.1,d3x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax1,d4x0,wax0,av,d5x3]
         ·linarith only[h.so,hk,h.q.he.1,d3x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d5x2,hg,wax1,d4x0,wax0,av]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pole.1,ut,wax0,wax1,lmu3,d3x0,d4x1,hg]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,h.pay.pole.1,ut,hg,wax1,wax0,d3x0,d4x3,d4x1]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,h.pay.pole.1,ut,hg,wax1,wax0,d3x0,d4x3,d4x1]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,h.pay.pole.1,ut,d4x2,hg,wax1,wax0,d3x0,d4x0]
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exfalso;linarith only[d4x0,d1x1,hg]
        ·exfalso;linarith only[d1x1,hg,d4x0]
        ·exfalso;linarith only[d1x1,d4x0,hg]
        ·linarith only[h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,d4x2,hg,wax1,wax0,d3x0,hk,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exfalso;linarith only[d4x0,d1x1,hg]
        ·exfalso;linarith only[d1x1,hg,d4x0]
        ·exfalso;linarith only[d1x1,d4x0,hg]
        ·linarith only[h.q.hv.2,d3x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d4x2,hg,wax1,wax0,h.so,hk,d4x0]
      ·rcases nu with d3x0|d3x0
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exfalso;linarith only[d4x0,d1x1,hg]
        ·exfalso;linarith only[d1x1,hg,d4x0]
        ·exfalso;linarith only[d1x1,d4x0,hg]
        ·linarith only[h.so,h.q.he.1,d3x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d4x2,hg,wax1,wax0,av,hk,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exfalso;linarith only[d4x0,d1x1,hg]
        ·exfalso;linarith only[d1x1,hg,d4x0]
        ·exfalso;linarith only[d1x1,d4x0,hg]
        ·linarith only[h.so,h.q.hv.2,h.q.hi,hk,h.q.hc,h.b0,ie,h.pay.pole.1,ut,d4x2,hg,wax1,wax0,d3x0,d4x0]
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn3 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,wax3,hg,d3x0,d3x1,wax1]
       ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,wax3,wax0,hg,d2x0,d3x3,wax1]
       ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,wax3,hg,wax0,d2x0,d3x3,wax1]
       ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,d3x2,wax3,hg,wax0,d2x0,d3x0]
      ·rcases eqn3 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,wax3,hg,d3x0,av,d3x1,wax1]
       ·linarith only[h.so,hk,d2x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax3,wax0,hg,d3x3,wax1]
       ·linarith only[h.so,hk,d2x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax3,hg,wax0,d3x3,wax1]
       ·linarith only[h.so,hk,d2x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d3x2,wax3,hg,wax0,d3x0]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hv.2,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax3,hg,d3x0,h.so,d4x1,wax1]
        ·linarith only[hk,h.q.hv.2,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax3,hg,d3x0,h.so,d4x3,wax1]
        ·linarith only[hk,h.q.hv.2,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax3,hg,d3x0,h.so,d4x3,wax1]
        ·linarith only[hk,h.q.hv.2,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d4x2,wax3,hg,d3x0,h.so,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,wax3,hg,d4x0,av,d4x1,wax1]
        ·linarith only[h.so,hk,d1x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax3,d3x0,hg,d4x3,wax1]
        ·linarith only[h.so,hk,d1x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax3,hg,d3x0,d4x3,wax1]
        ·linarith only[h.so,hk,d1x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d4x2,wax3,hg,d3x0,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,wax3,d0x0,hg,d4x0,av,d4x1,wax1]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,wax3,hg,wax0,av,d4x3,d2x0,wax1]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,wax3,hg,wax0,av,d4x3,d2x0,wax1]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d4x2,wax3,hg,wax0,av,d2x0,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,wax3,hg,d3x0,d4x0,av,d4x1]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,wax3,hg,d3x0,wax0,av,d4x3,d2x0]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,wax3,hg,d3x0,wax0,av,d4x3,d2x0]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d4x2,wax3,hg,d3x0,wax0,av,d2x0]
      ·rcases eqn3 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,wax3,hg,av,d3x1,d3x0,wax1]
       ·linarith only[h.so,hk,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax3,wax0,hg,d2x0,d3x3,wax1]
       ·linarith only[h.so,hk,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax3,hg,d2x0,d3x3,wax0,wax1]
       ·linarith only[h.so,hk,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d3x2,wax3,hg,d2x0,wax0,d3x0]
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu2 with d2x0|d2x0
      ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
       ·rcases nu with d4x0|d4x0
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hv.2,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax3,hg,h.so,d5x1,d5x0,wax1]
         ·linarith only[h.so,hk,d0x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax3,d5x0,hg,d5x3,wax1]
         ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,wax3,hg,wax0,d4x0,av,d5x3,wax1]
         ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d5x2,wax3,hg,wax0,d4x0,av,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hv.2,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax3,hg,d5x0,h.so,d5x1,wax1]
         ·linarith only[h.so,hk,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax3,wax0,hg,d5x3,d4x0,wax1]
         ·linarith only[h.so,hk,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax3,hg,wax0,d5x3,d4x0,wax1]
         ·linarith only[h.so,hk,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d5x2,wax3,hg,wax0,d4x0,d5x0]
       ·rcases nu with d4x0|d4x0
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exfalso;linarith only[d3x1,hg,d5x0]
         ·exfalso;linarith only[d3x1,d5x0,hg]
         ·exfalso;linarith only[d3x1,d5x0,hg]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[h.q.hv.2,hk,h.q.hi,h.q.hc,h.b0,ie,h.pay.pole.1,ut,wax3,hg,d5x0,d0x0,h.so,d6x1,d6x0]
          ·linarith only[h.q.hv.2,hk,h.q.hi,h.q.hc,h.b0,ie,h.pay.pole.1,ut,wax3,hg,d5x0,d0x0,h.so,d6x3,d6x0]
          ·linarith only[h.so,hk,h.q.he.1,h.q.hi,h.q.hc,h.b0,wax0,ie,h.pay.pole.1,h.q.ha,wax3,hg,d5x0,d4x0,av,d6x3]
          ·linarith only[h.so,hk,h.q.he.1,h.q.hi,h.q.hc,h.b0,wax0,ie,h.pay.pole.1,h.q.ha,d6x2,wax3,hg,d5x0,d4x0,av]
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exfalso;linarith only[d3x1,hg,d5x0]
         ·exfalso;linarith only[d3x1,d5x0,hg]
         ·exfalso;linarith only[d3x1,hg,d5x0]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[h.q.hv.2,hk,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax3,hg,d5x0,d6x0,d0x0,h.so,d6x1]
          ·linarith only[h.q.hv.2,hk,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax3,hg,d5x0,wax0,h.so,d6x3,d4x0]
          ·linarith only[h.q.hv.2,hk,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax3,hg,d5x0,wax0,h.so,d6x3,d4x0]
          ·linarith only[h.q.hv.2,hk,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d6x2,wax3,hg,d5x0,wax0,h.so,d4x0]
      ·rcases nu with d3x0|d3x0
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hv.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax3,hg,d4x0,h.so,d5x1,d2x0,wax1]
         ·linarith only[hk,h.q.hv.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax3,hg,d4x0,h.so,d5x3,d2x0,wax1]
         ·linarith only[hk,h.q.hv.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax3,hg,d4x0,h.so,d5x3,d2x0,wax1]
         ·linarith only[hk,h.q.hv.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d5x2,wax3,hg,d4x0,h.so,d2x0,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hv.2,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax3,hg,d5x0,h.so,d5x1,wax1]
         ·linarith only[h.so,hk,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax3,d4x0,hg,d5x3,d2x0,wax1]
         ·linarith only[h.so,hk,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax3,hg,d4x0,d5x3,d2x0,wax1]
         ·linarith only[h.so,hk,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d5x2,wax3,hg,d4x0,d2x0,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hv.2,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax3,hg,d5x0,h.so,d5x1,wax1]
         ·linarith only[h.so,hk,d0x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax3,hg,d5x0,d5x3,wax1]
         ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,wax3,d3x0,hg,wax0,av,d5x3,wax1]
         ·linarith only[h.so,hk,h.q.he.1,d3x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d5x2,wax3,hg,wax0,av,d5x0]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hv.2,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax3,hg,d4x0,d5x0,h.so,d5x1]
         ·linarith only[h.so,hk,d0x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,wax3,hg,d4x0,d5x0,d5x3]
         ·linarith only[h.so,hk,h.q.he.1,d3x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,wax3,hg,d4x0,wax0,av,d5x3]
         ·linarith only[h.so,hk,h.q.he.1,d3x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d5x2,wax3,hg,d4x0,wax0,av]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pole.1,ut,wax3,hg,d4x0,d4x1,wax1]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,h.pay.pole.1,ut,wax3,wax0,hg,d3x0,d4x3,wax1]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,h.pay.pole.1,ut,wax3,hg,wax0,d3x0,d4x3,wax1]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,h.pay.pole.1,ut,d4x2,wax3,hg,wax0,d3x0,d4x0]
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exfalso;linarith only[d1x1,hg,d4x0]
        ·exfalso;linarith only[d1x1,d4x0,hg]
        ·exfalso;linarith only[d1x1,d4x0,hg]
        ·linarith only[h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,d4x2,wax3,hg,wax0,d3x0,hk,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exfalso;linarith only[d1x1,hg,d4x0]
        ·exfalso;linarith only[d1x1,d4x0,hg]
        ·exfalso;linarith only[d1x1,d4x0,hg]
        ·linarith only[h.so,d3x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d4x2,wax3,hg,wax0,hk,d4x0]
      ·rcases nu with d3x0|d3x0
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exfalso;linarith only[d1x1,hg,d4x0]
        ·exfalso;linarith only[d1x1,d4x0,hg]
        ·exfalso;linarith only[d1x1,d4x0,hg]
        ·linarith only[h.so,h.q.he.1,d3x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d4x2,wax3,hg,wax0,av,hk,d4x0]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exfalso;linarith only[d1x1,hg,d4x0]
        ·exfalso;linarith only[d1x1,d4x0,hg]
        ·exfalso;linarith only[d1x1,d4x0,hg]
        ·linarith only[h.so,h.q.hv.2,h.q.hi,hk,h.q.hc,h.b0,ie,h.pay.pole.1,ut,d4x2,wax3,hg,wax0,d3x0,d4x0]
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn3 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,hg,d0x0,wax1,d3x0,d3x1,wax3]
       ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,hg,d0x0,wax1,d3x0,d3x3,wax3]
       ·linarith only[hk,h.q.he.1,h.so,h.q.ha,wax0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,hg,d0x0,lmu3,d2x0,d3x3,wax3]
       ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,d3x2,hg,d3x0,wax0,d2x0,wax3]
      ·rcases nearDiv53 nuq3 with d3x0|⟨d3x0,d3x1⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,d0x0,wax1,d4x0,av,d4x1,wax3]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,d0x0,wax1,d4x0,av,d4x3,wax3]
        ·linarith only[h.so,hk,h.q.he.1,d3x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,d0x0,lmu3,av,d4x3,wax3]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d4x2,hg,d4x0,d3x0,av,wax3]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exfalso;linarith only[d3x1,hg,d5x0]
         ·exfalso;linarith only[d3x1,d5x0,hg]
         ·exfalso;linarith only[d3x1,d5x0,hg]
         ·linarith only[h.so,hk,h.q.he.1,ie,h.q.hc,h.b0,h.q.hi,d4x0,h.pay.pole.1,h.q.ha,d5x2,hg,d5x0,av,d1x0,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exfalso;linarith only[d3x1,hg,d5x0]
         ·exfalso;linarith only[d3x1,hg,d5x0]
         ·exfalso;linarith only[d3x1,d5x0,hg]
         ·linarith only[h.so,hk,h.q.he.1,h.q.hi,h.q.hc,h.b0,d4x0,ie,h.pay.pole.1,h.q.ha,d5x2,hg,d5x0,av,d1x0,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exfalso;linarith only[d3x1,hg,d5x0]
         ·exfalso;linarith only[d3x1,d5x0,hg]
         ·exfalso;linarith only[d3x1,hg,d5x0]
         ·linarith only[h.so,hk,h.q.he.1,av,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d5x2,hg,d5x0,d4x0,d1x0,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exfalso;linarith only[d3x1,d5x0,hg]
         ·exfalso;linarith only[d3x1,d5x0,hg]
         ·exfalso;linarith only[d3x1,hg,d5x0]
         ·linarith only[h.so,wax0,hk,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d5x2,hg,d4x0,d2x0,wax3]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn3 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,d0x0,wax1,d3x0,av,d3x1,wax3]
       ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,d0x0,wax1,d3x0,av,d3x3,wax3]
       ·linarith only[h.so,hk,h.q.he.1,wax0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,d0x0,lmu3,av,d3x3,d2x0,wax3]
       ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d3x2,hg,d3x0,wax0,av,d2x0,wax3]
      ·rcases nearDiv53 nuq3 with d3x0|⟨d3x0,d3x1⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,d0x0,wax1,av,d4x1,d4x0,wax3]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,d0x0,wax1,av,d4x3,d4x0,wax3]
        ·linarith only[h.so,hk,h.q.he.1,d3x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,d0x0,av,d4x3,lmu3,wax3]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d4x2,hg,d4x0,av,d3x0,wax3]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exfalso;linarith only[d3x1,hg,d4x0]
        ·exfalso;linarith only[d3x1,d4x0,hg]
        ·exfalso;linarith only[d3x1,hg,d4x0]
        ·linarith only[h.so,wax0,hk,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d4x2,hg,d4x0,d2x0,wax3]
    ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu2 with d2x0|d2x0
      ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
       ·rcases nu with d4x0|d4x0
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hv.2,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax1,h.so,d5x1,d5x0,wax3]
         ·linarith only[h.so,hk,d0x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax1,d5x0,d5x3,wax3]
         ·linarith only[h.so,hk,h.q.he.1,wax0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,d2x0,lmu2,d4x0,av,d5x3,wax3]
         ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d5x2,hg,d5x0,wax0,d4x0,av,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·linarith only[hk,h.q.hv.2,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax1,d5x0,h.so,d5x1,wax3]
         ·linarith only[h.so,hk,d0x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax1,d5x0,d5x3,wax3]
         ·linarith only[h.so,hk,h.q.he.1,d3x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,d2x0,lmu2,av,d5x3,wax3]
         ·linarith only[h.so,hk,h.q.he.1,d2x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d5x2,hg,d5x0,d3x0,av,wax3]
       ·rcases nu with d4x0|d4x0
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exfalso;linarith only[d3x1,hg,d5x0]
         ·exfalso;linarith only[d3x1,d5x0,hg]
         ·exfalso;linarith only[d3x1,hg,d5x0]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[h.q.hv.2,hk,h.so,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,d5x0,d0x0,d6x1,d6x0,wax3]
          ·linarith only[h.q.hv.2,hk,h.so,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,d5x0,d0x0,d6x3,d6x0,wax3]
          ·linarith only[h.so,hk,h.q.he.1,av,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,d5x0,d4x0,wax0,d6x3,wax3]
          ·linarith only[h.so,hk,h.q.he.1,av,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d6x2,hg,d5x0,d4x0,wax0,wax3]
        ·rcases eqn2 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exfalso;linarith only[d3x1,hg,d5x0]
         ·exfalso;linarith only[d3x1,d5x0,hg]
         ·exfalso;linarith only[d3x1,hg,d5x0]
         ·rcases eqn3 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2⟩
          ·linarith only[h.q.hv.2,hk,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,d5x0,d6x0,d0x0,h.so,d6x1,wax3]
          ·linarith only[h.q.hv.2,hk,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,d5x0,d6x0,d0x0,h.so,d6x3,wax3]
          ·linarith only[h.so,wax0,hk,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,d5x0,d6x3,d4x0,wax3]
          ·linarith only[h.so,wax0,hk,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d6x2,hg,d5x0,d4x0,wax3]
      ·rcases nu with d3x0|d3x0
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hv.2,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax1,d4x0,h.so,d4x1,wax3]
        ·linarith only[h.so,hk,d0x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax1,d4x0,d4x3,wax3]
        ·linarith only[h.so,hk,h.q.he.1,wax0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,d3x0,lmu,av,d4x3,wax3]
        ·linarith only[h.so,hk,h.q.he.1,d3x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d4x2,hg,d4x0,wax0,av,wax3]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,h.pay.pole.1,ut,hg,d0x0,wax1,d4x0,d4x1,wax3]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,h.pay.pole.1,ut,hg,d0x0,wax1,d4x0,d4x3,wax3]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,wax0,h.q.hc,h.b0,ie,h.pay.pole.1,ut,hg,d0x0,lmu3,d3x0,d4x3,wax3]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,h.pay.pole.1,ut,d4x2,hg,d4x0,wax0,d3x0,wax3]
     ·rcases nu2 with d2x0|d2x0
      ·rcases nu with d3x0|d3x0
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exfalso;linarith only[d1x1,hg,d4x0]
        ·exfalso;linarith only[d1x1,d4x0,hg]
        ·exfalso;linarith only[d1x1,d4x0,hg]
        ·linarith only[h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,d4x2,hg,d4x0,wax0,d3x0,hk,wax3]
       ·rcases eqn2 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exfalso;linarith only[d1x1,hg,d5x0]
         ·exfalso;linarith only[d1x1,d5x0,hg]
         ·exfalso;linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.he.1,d2x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d5x2,hg,d5x0,d4x0,av,hk,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exfalso;linarith only[d1x1,hg,d5x0]
         ·exfalso;linarith only[d1x1,d5x0,hg]
         ·exfalso;linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.he.1,d2x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d5x2,hg,d5x0,d4x0,av,hk,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exfalso;linarith only[d1x1,hg,d5x0]
         ·exfalso;linarith only[d1x1,d5x0,hg]
         ·exfalso;linarith only[d1x1,d5x0,hg]
         ·linarith only[h.so,h.q.he.1,d2x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d5x2,hg,d5x0,d4x0,av,hk,wax3]
        ·rcases eqn3 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2⟩
         ·exfalso;linarith only[d1x1,d5x0,hg]
         ·exfalso;linarith only[d1x1,d5x0,hg]
         ·exfalso;linarith only[d5x0,d1x1,hg]
         ·linarith only[h.so,d3x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d5x2,hg,d4x0,wax0,hk,wax3]
      ·rcases nu with d3x0|d3x0
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exfalso;linarith only[d1x1,hg,d4x0]
        ·exfalso;linarith only[d1x1,d4x0,hg]
        ·exfalso;linarith only[d1x1,d4x0,hg]
        ·linarith only[h.so,h.q.he.1,d3x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d4x2,hg,d4x0,wax0,av,hk,wax3]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·exfalso;linarith only[d1x1,hg,d4x0]
        ·exfalso;linarith only[d1x1,hg,d4x0]
        ·exfalso;linarith only[d1x1,hg,d4x0]
        ·linarith only[h.so,h.q.hv.2,h.q.hi,hk,h.q.hc,h.b0,ie,h.pay.pole.1,ut,d4x2,hg,d4x0,wax0,d3x0,wax3]
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,hg,wax0,d3x0,d4x1,d1x0,wax2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,hg,wax0,d3x0,d4x3,d1x0,wax2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,hg,wax0,d3x0,d4x3,d1x0,wax2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,d4x2,hg,wax0,d3x0,d1x0,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,hg,wax0,d4x0,d4x1,wax2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,hg,wax0,d3x0,d4x3,d1x0,wax2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,hg,wax0,d3x0,d4x3,d1x0,wax2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,d4x2,hg,wax0,d3x0,d1x0,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,hg,wax0,d4x0,d4x1,wax2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,hg,wax0,d4x0,d4x3,wax2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,hg,wax0,d3x0,d4x3,d1x0,wax2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,d4x2,hg,wax0,d3x0,d1x0,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,hg,wax0,d4x0,d4x1,wax2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,hg,wax0,d4x0,d4x3,wax2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pole.1,ut,hg,wax0,d4x0,d4x3,wax2]
        ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,g0x0,h.b0,ie,h.q.hi,h.pay.pole.1,ut,d4x2,cm,lmu3,h.q.hr,wax2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,d3x0,av,d4x1,d1x0,wax2]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,d3x0,av,d4x3,d1x0,wax2]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,d3x0,av,d4x3,d1x0,wax2]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d4x2,hg,wax0,d3x0,av,d1x0,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,d4x0,av,d4x1,wax2]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,d3x0,av,d4x3,d1x0,wax2]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,d3x0,av,d4x3,d1x0,wax2]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d4x2,hg,wax0,d3x0,av,d1x0,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,d4x0,av,d4x1,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,d4x0,av,d4x3,wax2]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,d3x0,av,d4x3,d1x0,wax2]
        ·linarith only[h.so,hk,h.q.he.1,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d4x2,hg,wax0,d3x0,av,d1x0,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,d4x0,av,d4x1,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,d4x0,av,d4x3,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,d4x0,av,d4x3,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,g0x0,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d4x2,cm,lmu3,av,h.q.hr,wax2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hv.2,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d3x0,h.so,d4x1,wax2]
        ·linarith only[hk,h.q.hv.2,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d3x0,h.so,d4x3,wax2]
        ·linarith only[hk,h.q.hv.2,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d3x0,h.so,d4x3,wax2]
        ·linarith only[hk,h.q.hv.2,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d4x2,hg,wax0,d3x0,h.so,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,d4x0,av,d4x1,wax2]
        ·linarith only[h.so,hk,d1x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d3x0,d4x3,wax2]
        ·linarith only[h.so,hk,d1x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d3x0,d4x3,wax2]
        ·linarith only[h.so,hk,d1x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d4x2,hg,wax0,d3x0,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,d4x0,av,d4x1,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,d4x0,av,d4x3,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,d4x0,av,d4x3,wax2]
        ·linarith only[h.so,hk,d1x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d4x2,hg,wax0,d3x0,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,d4x0,av,d4x1,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,d4x0,av,d4x3,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,d4x0,av,d4x3,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,g0x0,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d4x2,cm,lmu3,av,h.q.hr,wax2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hv.2,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d3x0,h.so,d4x1,wax2]
        ·linarith only[hk,h.q.hv.2,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d3x0,h.so,d4x3,wax2]
        ·linarith only[hk,h.q.hv.2,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d3x0,h.so,d4x3,wax2]
        ·linarith only[hk,h.q.hv.2,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d4x2,hg,wax0,d3x0,h.so,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,av,d4x1,d4x0,wax2]
        ·linarith only[h.so,hk,d1x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d4x3,d3x0,wax2]
        ·linarith only[h.so,hk,d1x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d4x3,d3x0,wax2]
        ·linarith only[h.so,hk,d1x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d4x2,hg,wax0,d3x0,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,av,d4x1,d4x0,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,av,d4x3,d4x0,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,av,d4x3,d4x0,wax2]
        ·linarith only[h.so,hk,d1x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d4x2,hg,wax0,d3x0,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,av,d4x1,d4x0,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,av,d4x3,d4x0,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,av,d4x3,d4x0,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d0x0,g0x0,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d4x2,cm,av,h.q.hr,lmu3,wax2]
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hv.2,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,h.so,d4x1,d4x0,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,d3x0,av,d4x3,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,d3x0,av,d4x3,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d4x2,hg,wax0,d3x0,av,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hv.2,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,h.so,d4x1,d4x0,wax2]
        ·linarith only[h.so,hk,d0x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d4x0,d4x3,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,d3x0,av,d4x3,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d4x2,hg,wax0,d3x0,av,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hv.2,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,h.so,d4x1,d4x0,wax2]
        ·linarith only[h.so,hk,d0x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d4x0,d4x3,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,d3x0,av,d4x3,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d4x2,hg,wax0,d3x0,av,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hv.2,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,h.so,d4x1,d4x0,wax2]
        ·linarith only[h.so,hk,d0x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d4x0,d4x3,wax2]
        ·linarith only[h.so,hk,d0x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d4x0,d4x3,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,g0x0,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d4x2,cm,lmu2,av,h.q.hr,wax2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hv.2,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d4x0,h.so,d4x1,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,d3x0,av,d4x3,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,d3x0,av,d4x3,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d4x2,hg,wax0,d3x0,av,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hv.2,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d4x0,h.so,d4x1,wax2]
        ·linarith only[h.so,hk,d0x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d4x0,d4x3,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,d3x0,av,d4x3,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d4x2,hg,wax0,d3x0,av,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hv.2,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d4x0,h.so,d4x1,wax2]
        ·linarith only[h.so,hk,d0x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d4x0,d4x3,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,hg,wax0,d3x0,av,d4x3,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d4x2,hg,wax0,d3x0,av,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hv.2,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d4x0,h.so,d4x1,wax2]
        ·linarith only[h.so,hk,d0x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d4x0,d4x3,wax2]
        ·linarith only[h.so,hk,d0x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d4x0,d4x3,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d1x0,g0x0,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d4x2,cm,lmu2,av,h.q.hr,wax2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hv.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d3x0,h.so,d4x1,d1x0,wax2]
        ·linarith only[hk,h.q.hv.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d3x0,h.so,d4x3,d1x0,wax2]
        ·linarith only[hk,h.q.hv.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d3x0,h.so,d4x3,d1x0,wax2]
        ·linarith only[hk,h.q.hv.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d4x2,hg,wax0,d3x0,h.so,d1x0,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hv.2,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d4x0,h.so,d4x1,wax2]
        ·linarith only[h.so,hk,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d3x0,d4x3,d1x0,wax2]
        ·linarith only[h.so,hk,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d3x0,d4x3,d1x0,wax2]
        ·linarith only[h.so,hk,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d4x2,hg,wax0,d3x0,d1x0,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hv.2,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d4x0,h.so,d4x1,wax2]
        ·linarith only[h.so,hk,d0x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d4x0,d4x3,wax2]
        ·linarith only[h.so,hk,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d3x0,d4x3,d1x0,wax2]
        ·linarith only[h.so,hk,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,d4x2,hg,wax0,d3x0,d1x0,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[hk,h.q.hv.2,d0x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d4x0,h.so,d4x1,wax2]
        ·linarith only[h.so,hk,d0x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d4x0,d4x3,wax2]
        ·linarith only[h.so,hk,d0x0,h.q.he.2,h.q.hc,h.b0,h.q.hi,ie,h.pay.pole.1,ut,hg,wax0,d4x0,d4x3,wax2]
        ·linarith only[h.so,hk,h.q.he.1,d2x0,g0x0,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,d4x2,cm,lmu,av,h.q.hr,wax2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,h.pay.pole.1,ut,hg,wax0,d3x0,d4x1,d1x0,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,h.pay.pole.1,ut,hg,wax0,d3x0,d4x3,d1x0,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,h.pay.pole.1,ut,hg,wax0,d3x0,d4x3,d1x0,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,h.pay.pole.1,ut,d4x2,hg,wax0,d3x0,d1x0,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pole.1,ut,hg,wax0,d4x0,d4x1,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,h.pay.pole.1,ut,hg,wax0,d3x0,d4x3,d1x0,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,h.pay.pole.1,ut,hg,wax0,d3x0,d4x3,d1x0,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,h.pay.pole.1,ut,d4x2,hg,wax0,d3x0,d1x0,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pole.1,ut,hg,wax0,d4x0,d4x1,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pole.1,ut,hg,wax0,d4x0,d4x3,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,h.pay.pole.1,ut,hg,wax0,d3x0,d4x3,d1x0,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,h.pay.pole.1,ut,d4x2,hg,wax0,d3x0,d1x0,wax2]
       ·rcases eqn3 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pole.1,ut,hg,wax0,d4x0,d4x1,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pole.1,ut,hg,wax0,d4x0,d4x3,wax2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pole.1,ut,hg,wax0,d4x0,d4x3,wax2]
        ·linarith only[h.so,hk,h.q.hs,h.q.hi,g0x0,h.b0,ie,h.pay.pole.1,ut,d4x2,cm,wax0,rv,wax2]
  ·have y2:=rest2 (by omega)
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,ie,cm,h.pay.pole.1,ut,hL,y,lmu3,d2x0,y3,g0x0]
     ·linarith only[cm,hk,d2x0,h.q.he.1,d0x0,h.so,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,y,h.q.hr,lmu3,av,y3,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,d1x0,h.q.he.1,d0x0,h.so,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,lmu3,y,lmu2,av,y3,d2x0,g0x0]
     ·linarith only[cm,hk,h.q.he.1,d0x0,h.so,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,h.q.hr,y,d2x0,av,y3,lmu3,g0x0]
   ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,hk,d0x0,h.q.he.1,d2x0,h.so,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,lmu2,y,d3x0,av,y3,lmu3,g0x0]
      ·linarith only[cm,hk,d0x0,h.q.he.1,d2x0,h.so,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,y,d1x0,lmu2,av,y3,d3x0,g0x0]
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,hk,d0x0,h.q.he.1,d3x0,h.so,h.b0,h.q.hi,ie,h.pay.pole.1,h.q.ha,lmu,y,lmu3,av,y3,g0x0]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,ie,h.b0,cm,h.pay.pole.1,ut,d1x0,y,lmu3,d3x0,y3,g0x0]
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·linarith only[d1x0,h.q.he.1,lmu2,h.q.ha,d2x0,h.q.hi,h.b0,ie,cm,h.pay.pole.1,ut,h.so,y,d3x0,y3,hk,g0x0]
      ·linarith only[cm,h.q.hr,d3x0,h.q.he.1,d2x0,h.so,h.b0,h.q.hi,lmu2,h.pay.pole.1,h.q.ha,ie,y,av,y3,hk,g0x0]
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,d1x0,h.q.he.1,d3x0,h.so,h.b0,h.q.hi,lmu,h.pay.pole.1,h.q.ha,ie,y,av,y3,hk,g0x0]
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·exfalso;linarith only[d4x0,g0x0]
       ·linarith only[h.so,d1x0,h.q.hs,h.q.hi,hk,h.b0,ie,h.pay.pole.1,ut,d4x1,rv,y,d3x0,y3,g0x0]
       ·linarith only[h.so,d1x0,h.q.hs,h.q.hi,d4x1,h.b0,ie,h.pay.pole.1,ut,hk,rv,y,d3x0,y3,d4x0]
       ·linarith only[h.so,d1x0,h.q.hs,h.q.hi,d4x1,h.b0,ie,h.pay.pole.1,ut,hk,rv,y,d3x0,y3,d4x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,eSpec] at extraJ
   have extra:=mainY g0x0
   simp only[Main] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·linarith only[hw,av,un,h.pay.pole.1,ie,h.so,h.q.hc,h.b0,h.q.hv.1,hg,high.eq,wax1,wax2,d0x2,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (57) with d0x0|d0x0
    ·rcases step53 k (69) with d1x0|d1x0
     ·exfalso;linarith only[d1x0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,h.b0,hg,wax0]
     ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨d2x0,d2x1⟩
      ·linarith only[high.eq,la,av,h.q.he.2,h.q.hc,h.b0,d1x0,hg,d0x0,h.pay.pole.1,un,h.q.hL,wax1,d2x1,wax0]
    ·rcases h.highCash64 high with ⟨d1x0,d1x1⟩|d1x0|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
     ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨d2x0,d2x1⟩
      ·linarith only[h.q.he.1,d0x0,high.eq,h.b0,av,d1x0,g0x0,h.q.hi,cm,h.q.hL,wax1,ie,d2x1,h.so,wax0]
     ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨d2x0,d2x1⟩
      ·linarith only[d0x0,high.eq,h.q.hi,h.q.he.1,g0x0,wax0,ie,h.pay.pole.1,ut,h.q.hL,wax1,d1x0,d2x1,cm]
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exfalso;linarith only[ay,d1x1,d2x0]
      ·rcases step53 r (116) with d3x0|d3x0
       ·exfalso;linarith only[wax0,d1x1,h.q.hv.1,ie,h.b0,high.eq,hg,h.so,d0x0,d3x0]
       ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨d4x0,d4x1⟩
        ·linarith only[h.pay.pole.1,ie,d3x0,h.so,wax0,g0x0,h.b0,high.eq,cm,ut,h.q.hL,wax1,h.q.hi,d4x1,d1x1]
     ·exfalso;linarith only[h.q.hv.2,high.eq,h.so,h.q.he.2,hw,h.b0,d1x2,hg,h.q.hv.1,wax0]
   ·rcases step53 r (102) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (50) with d1x0|d1x0
     ·exfalso;linarith only[h.b0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,d1x0,hg,h.q.he.2,wax0]
     ·exfalso;linarith only[d0x0,d1x0,high.eq,h.b0,h.q.ha,h.q.hv.1,h.so,hg,ie,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (51) with d2x0|d2x0
      ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨d3x0,d3x1,d3x2,d3x3⟩
       ·linarith only[h.pay.pole.1,h.so,cm,g0x0,h.b0,d1x0,d2x0,d0x0,ut,wax1,wax3,d3x3,wax0]
      ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨d3x0,d3x1,d3x2,d3x3⟩
       ·linarith only[cm,d2x0,h.pay.pole.1,g0x0,h.b0,d1x0,h.q.he.1,ut,wax1,wax3,h.so,d3x3,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (51) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,d1x1,d2x0,d1x3,hg,high.eq,wax0]
      ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨d3x0,d3x1,d3x2,d3x3⟩
       ·linarith only[high.eq,d2x0,h.pay.pole.1,h.q.hi,g0x0,d1x0,ie,cm,ut,wax1,wax3,d1x1,d3x3,wax0]
   ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases step53 r (89) with d1x0|d1x0
     ·linarith only[h.q.hv.1,h.so,d1x0,h.q.ha,high.eq,h.q.hc,h.b0,hg,ie,h.pay.pole.1,ut,h.q.hL,wax2,d0x2,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (83) with d3x0|d3x0
       ·rcases step53 e (0) with d4x0|d4x0
        ·exfalso;linarith only[d4x0,h.b0,ie,d1x0,h.q.hv.1,d3x0,h.so,wax0]
        ·linarith only[d4x0,d2x0,g0x0,h.b0,cm,d1x0,h.so,h.pay.pole.1,ut,h.q.hL,wax2,wax0,d0x2]
       ·linarith only[h.q.he.1,h.q.hi,d1x0,d3x0,g0x0,d2x0,cm,h.pay.pole.1,ut,h.q.hL,wax2,d0x2,wax0]
      ·linarith only[ie,high.eq,h.q.hi,h.so,d2x1,h.q.hc,d2x0,h.b0,hg,h.pay.pole.1,ut,h.q.hL,wax2,d0x2,wax0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨d1x0,d1x1,d1x2,_⟩
     ·linarith only[h.q.hi,high.w2,lm,g0x0,ie,cm,high.eq,uv,wax1,wax2,av,d1x2,d0x0,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
     ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨d2x0,d2x1,d2x2,_⟩
      ·linarith only[av,h.q.hv.2,d0x1,lm,h.q.hc,hg,h.q.he.2,h.pay.pole.1,un,wax1,wax2,d1x0,d2x2,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨d3x0,d3x1,d3x2,_⟩
       ·linarith only[high.eq,d2x0,h.q.he.1,h.q.hi,g0x0,d0x1,cm,h.pay.pole.1,ut,wax1,wax2,d1x0,d3x2,wax0]
      ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨d3x0,d3x1,d3x2,_⟩
       ·linarith only[high.eq,high.w2,d2x0,h.q.hi,g0x0,ie,cm,h.pay.pole.1,ut,wax1,wax2,d2x1,d3x2,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨d2x0,d2x1,d2x2,_⟩
      ·linarith only[cm,h.q.ha,lm,g0x0,h.q.hi,d0x1,d1x0,h.pay.pole.1,ut,wax1,wax2,high.eq,d2x2,wax0]
     ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,high.eq,lm,d0x1,d2x0,ay,ie]
      ·rcases step53 k (106) with d3x0|d3x0
       ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨d4x0,d4x1,d4x2,_⟩
        ·linarith only[h.q.he.2,cm,ya,lm,d3x0,g0x0,d2x0,high.eq,h.pay.pole.1,ut,wax1,wax2,ie,d4x2,wax0]
       ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨d4x0,d4x1,d4x2,_⟩
        ·linarith only[h.q.he.1,hg,d0x1,d1x0,h.q.hi,h.q.hc,high.eq,d3x0,h.pay.pole.1,ut,wax1,wax2,wax0,d4x2]
     ·exfalso;linarith only[d1x0,high.w2,d0x1,ie,d1x1]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,d0x1,ay,high.eq,lm,ie,d2x0]
      ·rcases step53 k (106) with d3x0|d3x0
       ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨d4x0,d4x1,d4x2,_⟩
        ·linarith only[h.q.he.2,d3x0,lm,high.eq,g0x0,cm,ya,d2x0,h.pay.pole.1,ut,wax1,wax2,ie,d4x2,wax0]
       ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨d4x0,d4x1,d4x2,_⟩
        ·linarith only[d3x0,high.eq,ie,d0x1,wax0,h.q.hc,d1x0,h.pay.pole.1,ut,wax1,wax2,h.q.hi,d4x2,hg]
     ·exfalso;linarith only[d0x1,d1x0,high.w2,ie,d1x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hi,high.w2,ie,g0x0,lm,cm,high.eq,uv,h.q.hL,y7,av,d1x1,d0x0,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
      ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d2x0,d2x1⟩
       ·linarith only[lm,h.q.hv.2,d0x1,av,h.q.hc,hg,h.q.he.2,h.pay.pole.1,un,h.q.hL,y7,d1x0,d2x1,wax0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d3x0,d3x1⟩
        ·linarith only[d0x1,d2x0,cm,h.q.he.1,g0x0,h.q.hi,high.eq,h.pay.pole.1,ut,h.q.hL,y7,d1x0,d3x1,wax0]
       ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d3x0,d3x1⟩
        ·linarith only[ie,high.w2,cm,d2x0,g0x0,h.q.hi,high.eq,h.pay.pole.1,ut,h.q.hL,y7,d2x1,d3x1,wax0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d2x0,d2x1⟩
       ·linarith only[cm,h.q.ha,lm,g0x0,h.q.hi,d0x1,d1x0,h.pay.pole.1,ut,h.q.hL,y7,high.eq,d2x1,wax0]
      ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exfalso;linarith only[h.q.hv.1,high.eq,lm,ie,d0x1,ay,d2x0]
       ·rcases step53 k (138) with d3x0|d3x0
        ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d4x0,d4x1⟩
         ·linarith only[h.q.he.2,ya,high.eq,lm,g0x0,d3x0,cm,d2x0,h.pay.pole.1,ut,h.q.hL,y7,ie,d4x1,wax0]
        ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d4x0,d4x1⟩
         ·linarith only[h.q.he.1,hg,d0x1,h.q.hi,h.q.hc,high.eq,d3x0,h.pay.pole.1,ut,h.q.hL,y7,d1x0,d4x1,eq7]
      ·exfalso;linarith only[d1x0,d0x1,high.w2,ie,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exfalso;linarith only[h.q.hv.1,d0x1,ay,high.eq,lm,ie,d2x0]
       ·rcases step53 k (138) with d3x0|d3x0
        ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d4x0,d4x1⟩
         ·linarith only[h.q.he.2,cm,d3x0,lm,g0x0,high.eq,ya,d2x0,h.pay.pole.1,ut,h.q.hL,y7,ie,d4x1,wax0]
        ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d4x0,d4x1⟩
         ·linarith only[high.eq,ie,d0x1,d3x0,h.q.hc,eq7,d1x0,h.pay.pole.1,ut,h.q.hL,y7,h.q.hi,d4x1,hg]
      ·exfalso;linarith only[d1x0,d0x1,high.w2,ie,d1x1]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hi,high.w2,ie,g0x0,cm,high.eq,lm,uv,h.q.hL,wax1,av,d1x1,d0x0,ge8]
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·linarith only[high.eq,ie,d0x1,h.q.he.1,g0x0,cm,h.q.hi,high.w2,h.pay.pole.1,ut,h.q.hL,wax1,d1x1,ge8]
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·linarith only[ie,cm,d0x1,h.q.hi,g0x0,high.w2,lm,h.pay.pole.1,ut,h.q.hL,wax1,high.eq,d1x1,ge8]
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·linarith only[lm,d0x2,high.eq,d0x1,g0x0,h.q.hi,cm,h.pay.pole.1,ut,h.q.hL,wax1,ie,d1x1,ge8]
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hi,cm,d0x1,d0x2,g0x0,high.eq,lm,h.pay.pole.1,ut,h.q.hL,wax1,ie,d1x1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hi,high.eq,h.q.he.1,g0x1,h.q.ha,d0x0,h.b0,ie,h.so,h.pay.pole.1,ut,h.q.hL,y,y3,g0x0]
   ·linarith only[h.so,av,g0x1,high.eq,h.q.he.1,h.b0,g0x0,ie,h.pay.pole.1,un,d0x1,y,y3,d0x0]
   ·linarith only[d0x0,h.q.hi,lm,g0x1,ie,high.eq,h.q.he.1,g0x0,high.w2,h.pay.pole.1,ut,h.q.hL,y,y3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hi,g0x1,h.q.he.1,d0x0,h.q.ha,high.eq,h.b0,ie,h.so,h.pay.pole.1,ut,h.q.hL,y,y3,g0x0]
   ·linarith only[g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,ie,h.q.ha,h.pay.pole.1,h.so,d0x1,y,y3,g0x0]
   ·linarith only[d0x0,g0x0,h.q.hi,lm,high.eq,ie,h.q.he.1,cm,high.w2,h.pay.pole.1,ut,h.q.hL,y,y3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   linarith only[h.q.hi,high.eq,h.q.he.1,h.q.ha,g0x1,lm,h.b0,ie,h.so,h.pay.pole.1,ut,h.q.hL,y,y3,g0x0]

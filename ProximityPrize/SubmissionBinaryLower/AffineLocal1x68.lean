import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

set_option linter.all false
section
set_option linter.all false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
end
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cashG256x68p47a988ab15:MixRules62 .psi 256 ⟨1651725210,1203138469,-1729518106,346902196,1023598789,-1370484985,-260323979,0,37152691,2740974970,27853215,41464926,-553670159,100,53705823,0,5737012⟩ 47869960:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases compatibleZero67x0 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·linarith only[z0x0,ezr,erz,ue,kwz,h.q.hi,h.pay.pole.1,h.cz,z0x1,z0x3,d0x3,un,h.q.hc,h.pay.pos,h.bi]
   ·linarith only[z0x0,ezr,erz,ue,kwz,h.q.hi,h.pay.pole.1,z0x1,z0x3,un,h.q.hc,h.pay.pos,d0x3,d0x4,h.bi]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[z0x0,d0x0,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.he.1,az,hz.hw]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[z0x0,h.pay.floor,ezr,ez,av,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,d1x1,h.bi]
     ·linarith only[z0x0,h.pay.floor,ezr,ez,av,erz,h.q.hL,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,d2x2,d1x1,h.bi]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[z0x0,ezr,ez,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d3x1,z0x1,d2x1,d0x0,az,h.bi,hz.hw]
      ·linarith only[z0x0,ezr,ez,erz,h.q.hL,h.q.hv.1,h.q.hr,h.q.hc,d3x1,z0x1,d3x2,d2x1,d0x0,az,h.bi,hz.hw]
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[z0x0,ezr,ez,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,un,h.q.hc,d2x1,z0x1,d0x0,h.bi,h.limit,d1x1,h.q.he.2]
     ·linarith only[z0x0,ezr,ez,h.q.hL,h.q.hi,h.pay.pole.1,un,h.q.hc,d2x1,z0x1,d2x2,d0x0,h.bi,h.limit,d1x1,h.q.he.2]
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,ez,d1x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0,d3x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit,re]
      ·linarith only[z0x0,h.q.hv.2,d1x2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit,re]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,d2x2,ut,d1x3,h.bi,d1x0,h.limit]
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d1x0]
        ·exfalso;linarith only[d1x1,d5x0]
        ·linarith only[z0x0,ezr,erz,h.q.hL,d5x0,h.cz,h.q.hr,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0,d4x0,d3x0]
        ·linarith only[z0x0,ezr,erz,h.q.hL,d5x1,h.cz,h.q.hr,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0,d4x0,d3x0]
        ·linarith only[z0x0,ezr,erz,h.q.hL,d5x0,h.cz,h.q.hr,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0,d4x0,d3x0]
        ·linarith only[z0x0,ezr,erz,h.q.hL,d5x0,h.cz,h.q.hr,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0,d4x0,d3x0]
        ·linarith only[z0x0,ezr,erz,h.q.hL,d5x0,h.cz,h.q.hr,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0,d4x0,d3x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x1,d4x0,h.cz,h.q.hr,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit,d3x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0,d3x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit,d3x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,ezr,erz,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.hc,d2x1,z0x1,d1x3,h.bi,d3x0,h.q.he.2]
     ·linarith only[z0x0,ezr,ez,erz,h.q.hL,h.pay.pole.1,h.q.hv.1,un,h.q.hc,d2x1,z0x1,d2x2,d1x3,h.bi,h.limit,h.q.he.2]
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[z0x0,ez,h.q.hv.2,d1x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0]
     ·linarith only[z0x0,ez,h.q.hv.2,d1x2,erz,h.q.hL,h.q.hv.1,h.q.hr,h.q.hc,d2x1,z0x1,d2x2,ut,d1x3,h.bi,d1x0]
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0,d4x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d3x1,d3x0,h.cz,h.q.hr,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,d4x0,re]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0,hz.hw]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0,d4x0,re]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0,hz.hw]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0,d4x0,re]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,ezr,ez,h.q.hL,h.q.hi,h.pay.pole.1,un,h.q.hc,d2x1,z0x1,d2x2,d0x0,d1x3,h.bi,h.limit,h.q.he.2]
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0,d4x0]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d3x1,h.cz,h.q.hr,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0,d4x0,re]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0,d4x0,re]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0,d4x0,re]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,ezr,ez,erz,h.q.hL,h.q.hi,h.pay.pole.1,un,h.q.hc,d2x1,z0x1,d2x2,d1x3,h.bi,h.limit,h.q.he.2]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[z0x0,d0x0,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.he.1,az,hz.hw]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     linarith only[z0x0,h.pay.floor,ezr,h.q.hv.2,av,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,d1x1,h.bi]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      linarith only[z0x0,ezr,ez,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d3x1,z0x1,d2x1,d0x0,az,h.bi,hz.hw]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     linarith only[z0x0,ezr,ez,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,un,h.q.hc,d2x1,z0x1,d0x0,h.bi,h.limit,d1x1,h.q.he.2]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     linarith only[z0x0,h.q.hv.2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0,h.limit]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     linarith only[z0x0,ezr,ez,erz,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.hc,d2x1,z0x1,d1x3,h.bi,h.limit,h.q.he.2]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     linarith only[z0x0,ez,h.q.hv.2,d1x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     linarith only[z0x0,ezr,ez,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,un,h.q.hc,d2x1,z0x1,d0x0,d1x3,h.bi,h.limit,h.q.he.2]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     linarith only[z0x0,ezr,ez,erz,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,un,h.q.hc,d2x1,z0x1,d1x3,h.bi,h.limit,h.q.he.2]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.he.1,z0x0,az,hz.hw]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[h.pay.floor,ezr,ez,erz,h.q.hL,h.cz,h.q.ha,h.q.hv.1,h.q.hr,h.q.hc,z0x1,d2x1,z0x0,d1x1,h.bi,hz.hw]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      linarith only[ezr,ez,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,z0x1,d3x1,z0x0,d2x1,d0x0,az,h.bi,hz.hw]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[ezr,ez,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,un,h.q.hc,z0x1,d2x1,z0x0,d0x0,h.bi,h.limit,d1x1,h.q.he.2]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[h.q.hv.2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,d2x1,ut,z0x0,d1x3,h.bi,d1x0,h.limit]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[ezr,ez,erz,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.hc,z0x1,d2x1,z0x0,d1x3,h.bi,h.limit,h.q.he.2]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[ez,h.q.hv.2,d1x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,z0x1,d2x1,ut,z0x0,d1x3,h.bi,d1x0]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[ezr,ez,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,un,h.q.hc,z0x1,d2x1,z0x0,d0x0,d1x3,h.bi,h.limit,h.q.he.2]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[ezr,ez,erz,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,un,h.q.hc,z0x1,d2x1,z0x0,d1x3,h.bi,h.limit,h.q.he.2]
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[ez,uv,h.q.hL,kwz,h.q.hi,h.cz,h.q.hc,h.pay.pos,d0x2,kz,ut,z0x1,z0x0,h.bi,uk]
   ·linarith only[ez,uv,h.q.hL,kwz,h.q.hi,h.q.hc,h.pay.pos,d0x1,d0x2,kz,ut,z0x1,z0x0,h.bi,uk]
   ·linarith only[ez,d0x1,uv,h.q.hL,kwz,h.q.hi,h.cz,h.q.hc,h.pay.pos,kz,ut,z0x1,d0x0,h.bi,uk]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[h.pay.floor,z0x1,d1x1,h.q.hv.2,ie,av,uv,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.pay.pos,hg,d0x0,cm,h.bi,uk]
    ·linarith only[z0x1,h.so,ie,h.q.hL,d1x0,h.q.hi,h.cz,h.q.he.1,h.pay.pos,hg,d1x2,ut,d0x0,cm,h.bi,um]
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[z0x1,d1x1,d0x0,h.so,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.he.1,h.pay.pos,hg,z0x0,cm,h.bi]
    ·linarith only[z0x1,d0x0,h.so,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,hg,d1x2,z0x0,cm,h.bi]
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     linarith only[z0x0,h.so,ie,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.pay.pos,hg,z0x1,d2x2,ut,d0x0,cm,h.bi,um]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[z0x0,d2x1,h.so,ie,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.pay.pos,z0x1,d3x2,d1x0,ut,d0x0,h.bi,um]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[z0x0,d2x0,h.so,ie,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.pay.pos,z0x1,d3x2,d2x1,ut,d0x0,h.bi,um]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[z0x0,h.so,ie,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.pay.pos,z0x1,d3x2,ut,d2x0,d2x1,d0x0,h.bi,um]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     linarith only[z0x0,d0x0,h.so,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,hg,z0x1,d2x2,cm,h.bi]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[z0x0,d2x1,d0x0,h.so,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,z0x1,d3x2,d1x0,h.bi]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[z0x0,d2x0,d0x0,h.so,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,z0x1,d3x2,d2x1,h.bi]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[z0x0,d0x0,h.so,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,z0x1,d3x2,d2x0,d2x1,h.bi]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.so,ie,h.b0,h.cz,d0x1,h.q.he.1,h.pay.pos,hg,d1x2,z0x0,ut,z0x2,cm,h.bi,gr,um]
    ·exfalso;linarith only[d0x0,d1x0]
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[h.pay.floor,her,ie,av,uv,h.q.hL,h.b0,h.cz,d1x1,ut,d0x0,z0x2,cm,h.bi,gr,um,hw]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   linarith only[h.pay.floor,ie,av,uv,h.q.hL,h.b0,h.cz,hg,z0x2,d0x1,ut,z0x0,cm,h.bi,gr,um,hw]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   linarith only[h.pay.floor,ie,av,uv,h.q.hL,h.q.hi,h.cz,hg,z0x1,d0x1,ut,z0x0,cm,h.bi,gr,um,hw]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1⟩:=eqn2
     linarith only[h.so,av,h.q.hi,h.pay.pole.1,h.cz,hL,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,hg,d2x1,wax1,hs,d0x0,h.bi,d2x0]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1⟩:=eqn2
      linarith only[h.so,ie,h.q.hi,h.cz,hL,h.q.he.1,h.q.hc,h.pay.pos,hg,d3x1,wax1,ut,hs,d0x0,h.bi,d3x0,um]
     ·obtain ⟨d3x0,d3x1⟩:=eqn2
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     linarith only[h.so,av,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,hg,d2x3,wax1,wax3,hs,d0x0,h.bi,d2x0]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      linarith only[h.so,ie,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.pay.pos,hg,d3x3,wax1,wax3,ut,hs,d0x0,h.bi,d3x0,um]
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     linarith only[h.so,av,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,hg,d2x3,wax1,hs,d0x0,wax3,h.bi,d2x0]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      linarith only[g0x0,h.so,ie,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.pay.pos,d3x3,wax1,ut,hs,wax3,d0x0,h.bi,d1x0,um]
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     linarith only[g0x0,h.so,ie,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,un,h.q.he.1,h.q.hc,h.pay.pos,ur,hs,d0x0,d2x2,wax2,lmu2,h.bi]
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     linarith only[g0x0,h.so,ie,h.q.hi,h.pay.pole.1,h.cz,un,h.q.he.1,h.q.hc,h.pay.pos,ur,hs,wax0,d2x2,wax2,h.bi]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[y2,y,h.so,av,h.q.hi,h.pay.pole.1,h.cz,hL,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,g0x0,hs,d0x0,d1x0,cm,lmu2,h.bi]
    ·linarith only[y2,y,h.so,av,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,g0x0,hs,d0x0,d1x0,cm,lmu2,lmu,h.bi]
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·linarith only[y2,y,h.so,ie,av,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.he.1,h.pay.pos,g0x0,hs,d2x0,d0x0,cm,lmu,h.bi,d1x0]
     ·linarith only[y2,y,h.so,ie,h.q.hi,h.cz,h.q.he.1,h.pay.pos,g0x0,ut,hs,d0x0,d2x0,cm,lmu2,h.bi,d1x0,um]
    ·rcases nu with d2x0|d2x0
     ·linarith only[y2,y,h.so,ie,av,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.he.1,h.pay.pos,g0x0,ur,hs,d2x0,d0x0,cm,lmu,h.bi]
     ·linarith only[y2,y,h.so,ie,h.q.hi,h.pay.pole.1,h.cz,un,h.q.he.1,h.pay.pos,g0x0,ur,hs,d1x0,d0x0,d2x0,cm,h.bi]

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
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    linarith only[wax0,high.eq,h.so,ie,av,hw,la,h.b0,h.pay.pole.1,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pos,hg,d0x2,wax2]
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases step53 r (230) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
     ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.ha,hg,d2x0,h.q.he.2]
     ·exfalso;linarith only[wax0,high.eq,h.so,ie,h.b0,h.q.hv.1,h.q.ha,hg,d2x0,d1x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[wax0,high.eq,d1x0,la,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,hg,d0x1,wax1,d3x0,d4x0,d2x0]
       ·exfalso;linarith only[wax0,high.eq,d4x1,hg,d4x3,d3x0,h.q.he.2]
      ·rcases step53 k (141) with d4x0|d4x0
       ·linarith only[wax0,g0x0,h.so,ie,h.q.hL,h.b0,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,d0x1,wax1,d3x0,d4x0,d2x0]
       ·linarith only[wax0,g0x0,d4x0,ie,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,d0x1,wax1,d3x0,h.bi,d2x0]
     ·rcases step53 k (141) with d3x0|d3x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exfalso;linarith only[wax0,high.eq,h.so,ie,h.b0,h.q.hv.1,hg,d2x2,d3x0,d4x0]
       ·linarith only[wax0,high.eq,d4x0,h.so,h.q.hL,h.b0,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,d2x1,hg,d2x2,d0x1,wax1,d3x0,um]
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exfalso;linarith only[d2x1,d4x0]
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exfalso;linarith only[d2x1,d5x0]
        ·rcases step53 r (232) with d6x0|d6x0
         ·exfalso;linarith only[wax0,high.eq,d3x0,hg,d2x2,d6x0]
         ·linarith only[wax0,g0x0,high.eq,d3x0,d6x0,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.pay.pos,d0x1,wax1,d5x1,h.bi,d4x1,um]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    linarith only[wax0,high.eq,h.so,av,la,h.q.hi,h.b0,h.pay.pole.1,h.cz,wax1,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,hg,d0x3,wax3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (89) with d1x0|d1x0
    ·linarith only[wax0,high.eq,h.so,ie,av,h.q.hL,h.b0,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.hc,h.pay.pos,hg,wax2,d0x2,d1x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[d3x0,d4x0,d2x0]
       ·rcases step53 k (166) with d5x0|d5x0
        ·linarith only[wax0,g0x0,h.so,ie,h.q.hL,h.b0,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,wax2,d0x2,d1x0,d4x0,d5x0,d2x0]
        ·linarith only[wax0,g0x0,d5x0,ie,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.pay.pos,wax2,d0x2,d1x0,d4x0,h.bi,d2x0]
      ·linarith only[wax0,g0x0,high.eq,ie,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.he.1,h.q.hc,h.pay.pos,wax2,d0x2,d1x0,h.bi,d3x0,d2x0]
      ·linarith only[wax0,high.eq,h.so,ie,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.he.1,h.q.hc,h.pay.pos,d3x1,hg,wax2,d0x2,h.bi,d2x0]
      ·linarith only[wax0,high.eq,h.pay.floor,h.so,h.q.hv.2,h.q.hL,h.b0,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hc,hg,wax2,d0x2,d3x2,d2x0,h.q.he.2]
     ·linarith only[wax0,high.eq,h.so,uv,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.pay.pos,d2x1,hg,d2x2,wax2,d0x2,h.bi,um]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
      ·rcases splitGap53 h.modT (by decide) (87) with d4x0|d4x0
       ·rcases step53 r (170) with d5x0|d5x0
        ·exfalso;linarith only[lm,h.q.hv.2,ie,h.q.hv.1,h.q.ha,hg,d5x0]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[wax0,g0x0,high.eq,lm,h.pay.floor,d5x0,av,h.cz,wax1,h.q.hc,d2x2,wax2,d1x1,d4x0,d3x0,h.bi,d6x0]
         ·exfalso;linarith only[d0x0,d6x4]
       ·rcases step53 r (170) with d5x0|d5x0
        ·exfalso;linarith only[lm,h.q.hv.2,ie,h.q.hv.1,h.q.ha,hg,d5x0]
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·linarith only[wax0,g0x0,high.eq,lm,h.pay.floor,d5x0,h.q.hv.2,h.cz,wax1,h.q.hc,d2x2,wax2,d1x1,d3x0,h.bi,d6x0,d7x0]
          ·exfalso;linarith only[lm,h.q.hv.2,h.q.hv.1,hg,d7x2,d3x0,h.q.he.2]
         ·exfalso;linarith only[un,d4x0,d6x4]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases step53 p (304) with d5x0|d5x0
        ·rcases step53 T (340) with d6x0|d6x0
         ·rcases step53 k (213) with d7x0|d7x0
          ·exfalso;linarith only[wax0,high.eq,g0x0,lm,ie,h.q.hv.1,un,high.w5,d1x1,d7x0,d5x0,d6x0]
          ·linarith only[wax0,g0x0,high.eq,h.pay.floor,d7x0,ie,h.cz,wax1,h.q.hv.1,h.q.hc,d2x2,wax2,d1x1,h.bi,d6x0,d4x0,d5x0]
         ·rcases step53 k (213) with d7x0|d7x0
          ·linarith only[wax0,g0x0,high.eq,h.pay.floor,ie,h.cz,wax1,h.q.hv.1,h.q.hc,d2x2,wax2,d3x0,high.w5,d1x1,h.bi,d7x0,d4x0]
          ·linarith only[wax0,g0x0,high.eq,h.pay.floor,d7x0,ie,h.cz,wax1,h.q.hv.1,h.q.hc,d2x2,wax2,d3x0,d1x1,h.bi,d4x0,d5x0]
        ·rcases step53 k (213) with d6x0|d6x0
         ·linarith only[wax0,g0x0,high.eq,d5x0,ie,h.cz,wax1,h.q.hv.1,h.q.hc,d2x2,wax2,d3x0,high.w5,d1x1,h.bi,d6x0,d4x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
          ·linarith only[wax0,g0x0,high.eq,h.pay.floor,ie,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,d2x2,wax2,d3x0,d1x1,d7x0,h.bi,ay,d4x0]
          ·rcases step53 T (347) with d8x0|d8x0
           ·linarith only[wax0,g0x0,high.eq,d6x0,ie,h.q.hi,h.cz,wax1,h.q.hc,d2x2,wax2,d7x0,d3x0,d1x1,ya,h.bi,d8x0,d4x0]
           ·linarith only[wax0,g0x0,high.eq,h.pay.floor,d6x0,d8x0,ie,h.q.hi,h.cz,wax1,h.q.hc,d2x2,wax2,d7x0,d3x0,ya,h.bi,d4x0]
       ·rcases step53 k (213) with d5x0|d5x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
         ·exfalso;linarith only[wax0,high.eq,g0x0,lm,ie,h.q.hv.1,d3x0,d6x0,d5x0,ay]
         ·rcases step53 r (172) with d7x0|d7x0
          ·exfalso;linarith only[lm,ie,h.q.hv.1,hg,d6x0,d3x0,ya,d7x0]
          ·linarith only[wax0,g0x0,high.eq,h.pay.floor,d7x0,ie,h.cz,wax1,h.q.hv.1,h.q.hc,d2x2,wax2,high.w5,d1x1,h.bi,d5x0,um]
        ·rcases step53 r (172) with d6x0|d6x0
         ·exfalso;linarith only[wax0,high.eq,d5x0,hg,d4x2,d6x0]
         ·rcases splitGap53 h.q.hp (by decide) (86) with d7x0|d7x0
          ·linarith only[wax0,g0x0,high.eq,h.pay.floor,d6x0,d5x0,uv,h.q.hi,h.cz,wax1,h.q.hc,d4x0,d2x2,wax2,d1x1,d7x0,h.bi]
          ·linarith only[wax0,g0x0,high.eq,h.pay.floor,d5x0,uv,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,d4x0,d2x2,wax2,d7x0,d1x1,h.bi]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
     ·rcases step53 r (170) with d3x0|d3x0
      ·exfalso;linarith only[high.eq,lm,h.q.hv.2,d0x1,h.q.hv.1,h.q.ha,hg,d3x0]
      ·linarith only[wax0,g0x0,high.eq,d3x0,h.q.hv.2,h.cz,wax1,h.q.hc,d1x2,wax2,ut,d0x2,d0x3,d2x0,h.bi,d0x0,high.w2]
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d3x0,d0x0]
      ·linarith only[wax0,g0x0,high.eq,ie,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,d1x2,wax2,d2x0,ut,d0x3,h.bi,d0x0,d3x0]
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[d3x1,d4x0,ay]
       ·rcases step53 p (829) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[wax0,g0x0,high.eq,ie,d0x1,h.cz,wax1,h.q.hc,d1x2,wax2,d2x0,ut,d3x3,h.bi,d0x0,d6x0,d5x0]
         ·exfalso;linarith only[d6x1,d3x1]
        ·linarith only[wax0,g0x0,high.eq,d5x0,ie,d0x1,h.q.hi,h.cz,wax1,h.q.hc,d3x1,d1x2,wax2,d2x0,ut,h.bi,d0x0]
      ·linarith only[wax0,g0x0,high.eq,ie,d0x1,h.q.hi,h.cz,wax1,h.q.hc,d1x2,wax2,d2x0,ut,d0x2,d3x3,h.bi,d0x0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (213) with d3x0|d3x0
      ·exfalso;linarith only[wax0,high.eq,g0x0,lm,d0x1,d2x0,d3x0,h.q.he.2]
      ·linarith only[wax0,high.eq,d3x0,h.q.hi,h.cz,wax1,h.q.hc,d0x1,hg,d1x2,wax2,ut,d0x2,d0x3,h.bi,d0x0,d2x0]
     ·exfalso;linarith only[d2x0,d2x1,h.q.hi,d0x2,h.q.he.2,high.w2]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     linarith only[wax0,g0x0,high.eq,lm,ie,h.cz,wax1,h.q.hv.1,h.q.he.1,h.q.hc,d1x2,wax2,ut,d0x1,d0x3,h.bi,d0x0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     linarith only[wax0,g0x0,high.eq,lm,ie,h.cz,wax1,h.q.hv.1,h.q.he.1,h.q.hc,d1x2,wax2,ut,d0x1,d0x3,h.bi,d0x0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
       ·linarith only[g0x0,high.eq,lm,h.pay.floor,ie,av,h.q.hL,h.cz,h.q.ha,h.q.hc,d2x1,y7,wax0,d1x1,d3x0,h.bi,high.w2]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·linarith only[g0x0,high.eq,lm,h.pay.floor,ie,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.q.hc,d2x1,y7,d3x0,wax0,d1x1,h.bi,d4x0]
        ·rcases step53 k (277) with d5x0|d5x0
         ·linarith only[g0x0,high.eq,h.pay.floor,ie,h.q.hL,h.cz,h.q.hv.1,h.q.hc,d2x1,y7,d3x0,high.w5,wax0,d1x1,h.bi,d5x0,um]
         ·linarith only[eq7,g0x0,high.eq,h.pay.floor,d5x0,uv,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.q.hc,d4x0,d4x2,d2x1,y7,d1x1,h.bi]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
      ·linarith only[g0x0,high.eq,ie,h.q.hL,h.cz,h.q.ha,h.q.hv.1,h.q.hc,d1x1,y7,ut,wax0,d0x3,d2x0,h.bi,d0x0,high.w2]
      ·linarith only[g0x0,high.eq,ie,h.q.hL,d0x1,h.q.hi,h.cz,h.q.he.1,h.q.hc,d1x1,y7,d2x0,ut,wax0,d0x3,h.bi,d0x0]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[g0x0,lm,ie,h.q.hL,h.q.hi,h.cz,h.q.hc,d0x1,d1x1,y7,ut,high.w5,wax0,d0x3,h.bi,d0x0,high.w2]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,d1x1,y7,ut,wax0,d0x1,d0x3,h.bi,d0x0]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,d1x1,y7,ut,wax0,d0x1,d0x3,h.bi,d0x0]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[g0x0,high.eq,lm,h.pay.floor,ie,av,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.q.hc,wax1,d2x1,ge8,d1x1,h.bi,high.w2]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[g0x0,high.eq,ie,h.q.hL,d0x1,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,wax1,d1x1,ut,ge8,d0x3,h.bi,d0x0,high.w2]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[g0x0,lm,ie,h.q.hL,h.q.hi,h.cz,h.q.hc,d0x1,wax1,d1x1,ut,high.w5,ge8,d0x3,h.bi,d0x0,high.w2]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,wax1,d1x1,ut,ge8,d0x1,d0x3,h.bi,d0x0]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,wax1,d1x1,ut,ge8,d0x1,d0x3,h.bi,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[g0x0,high.eq,g0x1,h.so,av,la,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.hv.1,h.q.he.1,h.pay.pos,y2,y,d0x0]
   ·linarith only[d0x0,g0x0,high.eq,g0x1,h.so,av,la,h.q.hi,h.b0,h.pay.pole.1,h.cz,d0x1,h.q.hv.1,h.q.he.1,h.pay.pos,y2,y]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[g0x0,high.eq,g0x1,lm,h.pay.floor,ie,av,h.q.hL,h.q.hi,h.cz,h.q.he.1,y2,y,d0x0,d2x1,h.bi,high.w2]
    ·linarith only[g0x0,high.eq,g0x1,ie,h.q.hL,d1x1,h.cz,h.q.hv.1,h.q.he.1,y2,y,d0x0,ut,d1x3,h.bi,d1x0,high.w2]
    ·linarith only[g0x0,g0x1,lm,ie,h.q.hL,h.q.hi,h.cz,d1x1,y2,y,d0x0,ut,high.w5,d1x3,h.bi,d1x0,high.w2]
    ·linarith only[g0x0,high.eq,g0x1,lm,ie,h.q.hL,h.cz,h.q.hv.1,h.q.he.1,y2,y,d0x0,ut,d1x1,d1x3,h.bi,d1x0]
    ·linarith only[g0x0,high.eq,g0x1,lm,ie,h.q.hL,h.cz,h.q.hv.1,h.q.he.1,y2,y,d0x0,ut,d1x1,d1x3,h.bi,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[g0x0,high.eq,h.so,av,la,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.hv.1,h.q.he.1,h.pay.pos,y2,y,g0x1,d0x0]
   ·linarith only[g0x0,high.eq,lm,h.so,av,la,h.q.hi,h.pay.pole.1,h.cz,d0x1,h.q.he.1,h.pay.pos,y2,y,g0x1,h.bi,high.w2]
   ·linarith only[g0x0,high.eq,lm,h.pay.floor,ie,av,h.q.hL,h.pay.pole.1,h.cz,h.q.ha,h.q.he.1,y2,y,d0x0,g0x1,h.bi,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[high.eq,lm,h.so,av,la,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.he.1,h.pay.pos,y2,y,g0x0,g0x1,h.bi,high.w2]
theorem cashG128x68pba7eeb91ab:MixRules62 .psi 128 ⟨1634494341,1208885142,-1734954671,336017154,1038957533,-1374958687,-246754605,0,27748842,5000,27934555,40718399,-561942521,100,55504641,0,26109764⟩ 17490347:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases compatibleZero67x0 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·linarith only[z0x0,ezr,erz,ue,kwz,h.q.hi,h.pay.pole.1,h.cz,z0x1,z0x3,d0x3,un,h.q.hc,h.pay.pos,h.bi]
   ·linarith only[z0x0,ezr,erz,ue,kwz,h.q.hi,h.pay.pole.1,z0x1,z0x3,un,h.q.hc,h.pay.pos,d0x3,d0x4,h.bi]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exfalso;linarith only[d2x0,d0x0]
     ·linarith only[z0x0,ezr,ez,h.q.hv.2,h.q.hL,h.cz,h.q.hv.1,h.q.hc,d1x1,z0x1,ut,rb,h.bi,d0x0,h.limit,d2x1]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d0x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·linarith only[z0x0,ez,d2x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d1x1,z0x1,ut,d2x3,h.bi,d0x0,d3x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit,re]
      ·linarith only[z0x0,h.q.hv.2,d2x2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit,re]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d0x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d0x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[z0x0,ezr,erz,h.q.hL,d5x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,d2x3,h.bi,d0x0,d4x0]
        ·linarith only[z0x0,ezr,erz,h.q.hL,d5x1,h.cz,h.q.hr,h.q.hc,d1x1,z0x1,ut,d2x3,h.bi,d0x0,d4x0,d3x0]
        ·linarith only[z0x0,ezr,erz,h.q.hL,d5x0,h.cz,h.q.hr,h.q.hc,d1x1,z0x1,ut,d2x3,h.bi,d0x0,d4x0,d3x0]
        ·linarith only[z0x0,ezr,erz,h.q.hL,d5x0,h.cz,h.q.hr,h.q.hc,d1x1,z0x1,ut,d2x3,h.bi,d0x0,d4x0,d3x0]
        ·linarith only[z0x0,ezr,erz,h.q.hL,d5x0,h.cz,h.q.hr,h.q.hc,d1x1,z0x1,ut,d2x3,h.bi,d0x0,d4x0,d3x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x1,d4x0,h.cz,h.q.hr,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit,d3x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d1x1,z0x1,ut,d2x3,h.bi,d0x0,d3x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit,d3x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
      ·linarith only[z0x0,ezr,erz,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.hc,d1x1,z0x1,d2x3,h.bi,d3x0,h.q.he.2]
     ·linarith only[z0x0,ez,h.q.hv.2,d2x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d1x1,z0x1,ut,d2x3,h.bi,d0x0]
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exfalso;linarith only[z0x0,d3x0,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.he.1,az,hz.hw]
      ·exfalso;linarith only[d3x0,d0x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d0x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[z0x0,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,d2x3,h.bi,d0x0,d5x0]
        ·linarith only[z0x0,ez,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
        ·linarith only[z0x0,ez,erz,h.q.hL,d5x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
        ·linarith only[z0x0,ez,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,d2x3,h.bi,d0x0]
        ·linarith only[z0x0,ez,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
        ·linarith only[z0x0,ez,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d0x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[z0x0,ezr,erz,h.q.hL,d4x1,d4x0,h.cz,h.q.hr,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,d5x0,re]
        ·linarith only[z0x0,ez,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
        ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d5x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,d2x3,h.bi,d0x0]
        ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d1x1,z0x1,ut,d2x3,h.bi,d0x0,hz.hw]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d0x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[z0x0,ezr,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,d1x1,z0x1,ut,d2x3,h.bi,d0x0,d5x0,re]
        ·linarith only[z0x0,ez,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
        ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d5x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d1x1,z0x1,ut,d2x3,h.bi,d0x0,hz.hw]
        ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d0x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[z0x0,ezr,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,d1x1,z0x1,ut,d2x3,h.bi,d0x0,d5x0,re]
        ·linarith only[z0x0,ez,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
        ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d5x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,d2x3,h.bi,d0x0]
        ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d0x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·linarith only[z0x0,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,d2x3,h.bi,d0x0,d4x0]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit,re]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,d2x3,h.bi,d0x0]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d3x1,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hr,un,h.q.hc,d1x1,z0x1,d2x3,h.bi,d4x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,d2x3,h.bi,d0x0]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,d2x3,h.bi,d0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,d1x1,z0x1,ut,d2x3,h.bi,d0x0,d4x0,re]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,d2x3,h.bi,d0x0]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,d1x1,z0x1,ut,d2x3,h.bi,d0x0,d4x0,re]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,d2x3,h.bi,d0x0]
       ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,ut,h.bi,d0x0,h.limit]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exfalso;linarith only[d2x0,d0x0]
     ·linarith only[z0x0,ezr,ez,h.q.hv.2,h.q.hL,h.q.hv.1,h.q.hc,d1x1,z0x1,d1x2,ut,rb,h.bi,d0x0,h.limit,d2x1]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d1x1,z0x1,d1x2,ut,d2x3,h.bi,d0x0,h.limit]
     ·linarith only[z0x0,ezr,ez,erz,h.q.hL,h.pay.pole.1,h.q.hv.1,un,h.q.hc,d1x1,z0x1,d1x2,d2x3,h.bi,h.limit,h.q.he.2]
     ·linarith only[z0x0,ez,h.q.hv.2,d2x2,erz,h.q.hL,h.q.hv.1,h.q.hr,h.q.hc,d1x1,z0x1,d1x2,ut,d2x3,h.bi,d0x0]
     ·linarith only[z0x0,ezr,ez,h.q.hL,h.q.hi,un,h.q.hc,d1x1,z0x1,d1x2,rb,d2x3,h.bi,d0x0,h.limit,h.q.he.2]
     ·linarith only[z0x0,ezr,ez,erz,h.q.hL,h.q.hi,h.pay.pole.1,un,h.q.hc,d1x1,z0x1,d1x2,d2x3,h.bi,h.limit,h.q.he.2]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.modT (by decide) (66) with d3x0|d3x0
      ·linarith only[z0x0,h.pay.floor,ezr,av,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,d1x1,d3x0,h.bi]
      ·linarith only[z0x0,h.pay.floor,ezr,h.q.hv.2,erz,h.q.hL,h.cz,h.q.ha,h.q.hv.1,h.q.hr,un,h.q.hc,d2x1,z0x1,d3x0,h.bi]
     ·linarith only[z0x0,h.pay.floor,ezr,h.q.hv.2,av,erz,h.q.hL,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,d2x2,d1x1,h.bi]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[z0x0,d0x0,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.he.1,az,hz.hw]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     linarith only[z0x0,h.pay.floor,ezr,ez,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d2x1,z0x1,d1x1,az,h.bi,hz.hw]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      linarith only[z0x0,ezr,ez,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d3x1,z0x1,d2x1,d0x0,az,h.bi,hz.hw]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     linarith only[z0x0,ezr,ez,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,un,h.q.hc,d2x1,z0x1,d0x0,h.bi,h.limit,d1x1,h.q.he.2]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     linarith only[z0x0,h.q.hv.2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0,h.limit]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     linarith only[z0x0,ezr,ez,erz,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.hc,d2x1,z0x1,d1x3,h.bi,h.limit,h.q.he.2]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     linarith only[z0x0,ez,h.q.hv.2,d1x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d2x1,z0x1,ut,d1x3,h.bi,d1x0]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     linarith only[z0x0,ezr,ez,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,un,h.q.hc,d2x1,z0x1,d0x0,d1x3,h.bi,h.limit,h.q.he.2]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     linarith only[z0x0,ezr,ez,erz,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,un,h.q.hc,d2x1,z0x1,d1x3,h.bi,h.limit,h.q.he.2]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.he.1,z0x0,az,hz.hw]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[h.pay.floor,ezr,ez,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,z0x1,d2x1,z0x0,d1x1,az,h.bi,hz.hw]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      linarith only[ezr,ez,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,z0x1,d3x1,z0x0,d2x1,d0x0,az,h.bi,hz.hw]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[ezr,ez,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,un,h.q.hc,z0x1,d2x1,z0x0,d0x0,h.bi,h.limit,d1x1,h.q.he.2]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[h.q.hv.2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,d2x1,ut,z0x0,d1x3,h.bi,d1x0,h.limit]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[ezr,ez,erz,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.hc,z0x1,d2x1,z0x0,d1x3,h.bi,h.limit,h.q.he.2]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[ez,h.q.hv.2,d1x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,z0x1,d2x1,ut,z0x0,d1x3,h.bi,d1x0]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[ezr,ez,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,un,h.q.hc,z0x1,d2x1,z0x0,d0x0,d1x3,h.bi,h.limit,h.q.he.2]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[ezr,ez,erz,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,un,h.q.hc,z0x1,d2x1,z0x0,d1x3,h.bi,h.limit,h.q.he.2]
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[ez,uv,h.q.hL,kwz,h.q.hi,h.cz,h.q.hc,h.pay.pos,d0x2,kz,ut,z0x1,z0x0,h.bi,uk]
   ·linarith only[ez,uv,h.q.hL,kwz,h.q.hi,h.q.hc,h.pay.pos,d0x1,d0x2,kz,ut,z0x1,z0x0,h.bi,uk]
   ·linarith only[ez,d0x1,uv,h.q.hL,kwz,h.q.hi,h.cz,h.q.hc,h.pay.pos,kz,ut,z0x1,d0x0,h.bi,uk]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with d3x0|d3x0
      ·rcases step53 p (5069) with d4x0|d4x0
       ·rcases step53 w (-1286) with d5x0|d5x0
        ·exfalso;linarith only[h.pay.floor,h.q.hv.2,ie,h.q.hv.1,h.q.ha,h.q.hK,d5x0,d4x0]
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·exfalso;linarith only[d5x0,h.q.hv.2,h.q.hv.1,d6x0,h.q.hK,d3x0,h.q.he.2]
         ·linarith only[h.pay.floor,z0x1,d1x1,h.q.hv.2,av,h.q.hL,h.cz,hg,d6x0,ut,h.q.hK,d0x0,cm,d3x0,h.bi,d2x0,h.q.he.2]
       ·rcases step53 w (-1286) with d5x0|d5x0
        ·rcases step53 p (5073) with d6x0|d6x0
         ·exfalso;linarith only[lf,h.q.hv.2,h.q.hv.1,h.q.hK,d3x0,uk,h.q.he.2,d5x0,d6x0,d2x0]
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·linarith only[z0x1,d1x1,lf,h.q.hv.2,h.q.hL,h.cz,hg,ut,d7x0,h.q.hK,d0x0,cm,d3x0,h.bi,d2x0,h.q.he.2]
          ·linarith only[z0x1,d1x1,lf,h.q.hv.2,h.q.hL,h.cz,hg,d7x0,ut,d0x0,cm,d3x0,h.bi,d2x0,h.q.he.2,d5x0]
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·exfalso;linarith only[d5x0,h.q.hv.2,h.q.hv.1,d6x0,h.q.hK,d3x0,h.q.he.2]
         ·linarith only[d4x0,z0x1,d1x1,h.q.hv.2,h.q.hL,h.cz,hg,d6x0,ut,h.q.hK,d0x0,cm,d3x0,h.bi,d2x0,h.q.he.2]
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·linarith only[d4x0,h.pay.floor,z0x1,d1x1,lf,h.q.hv.2,av,uv,h.q.hL,h.cz,un,h.q.hc,d3x0,h.q.hK,h.bi,d2x0,h.q.he.2]
       ·linarith only[d4x0,d4x1,h.pay.floor,z0x1,d1x1,lf,h.q.hv.2,av,uv,h.q.hL,h.cz,ut,h.q.hK,d0x0,h.bi,d2x0,h.q.he.2]
       ·linarith only[d4x0,h.pay.floor,z0x1,d1x1,lf,h.q.hv.2,av,uv,h.q.hL,h.cz,d4x1,ut,h.q.hK,d0x0,h.bi,d2x0,h.q.he.2]
       ·linarith only[h.pay.floor,z0x1,d1x1,lf,h.q.hv.2,av,uv,h.q.hL,h.cz,ut,d4x0,d4x1,h.q.hK,d0x0,h.bi,d2x0,h.q.he.2]
     ·linarith only[h.pay.floor,z0x1,d1x1,d2x2,h.q.hv.2,h.q.hL,h.cz,h.q.ha,h.pay.pos,hg,h.q.hK,d0x0,cm,h.bi,d2x1,uk,h.q.he.2]
    ·linarith only[z0x1,h.so,ie,uv,h.q.hL,d1x0,h.pay.pole.1,h.cz,h.pay.pos,hg,d1x2,ut,d0x0,cm,h.bi,h.q.he.2]
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[z0x1,d1x1,d0x0,h.so,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.pay.pos,hg,z0x0,cm,h.bi,h.q.he.2]
    ·linarith only[z0x1,d0x0,h.so,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.pay.pos,hg,d1x2,z0x0,cm,h.bi,h.q.he.2]
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     linarith only[z0x0,h.so,h.q.hv.2,uv,h.q.hL,h.pay.pole.1,h.cz,h.pay.pos,hg,z0x1,d2x2,ut,d0x0,cm,h.bi,h.q.he.2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[z0x0,d2x1,h.so,h.q.hv.2,uv,h.q.hL,h.pay.pole.1,h.cz,h.pay.pos,z0x1,d3x2,d1x0,ut,d0x0,h.bi,h.q.he.2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[z0x0,d2x0,h.so,h.q.hv.2,uv,h.q.hL,h.pay.pole.1,h.cz,h.pay.pos,z0x1,d3x2,d2x1,ut,d0x0,h.bi,h.q.he.2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[z0x0,h.so,ie,uv,h.q.hL,h.pay.pole.1,h.cz,h.pay.pos,z0x1,d3x2,ut,d2x0,d2x1,d0x0,h.bi,h.q.he.2]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     linarith only[z0x0,d0x0,h.so,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.pay.pos,hg,z0x1,d2x2,cm,h.bi,h.q.he.2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d1x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[z0x0,d2x1,d0x0,h.so,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.pay.pos,z0x1,d3x2,d1x0,h.bi,h.q.he.2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[z0x0,d2x0,d0x0,h.so,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.pay.pos,z0x1,d3x2,d2x1,h.bi,h.q.he.2]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[z0x0,d0x0,h.so,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.pay.pos,z0x1,d3x2,d2x0,d2x1,h.bi,h.q.he.2]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[her,h.so,uv,h.q.hi,h.pay.pole.1,h.cz,d0x1,un,h.pay.pos,d1x2,z0x0,z0x2,cm,h.bi,gr,h.q.he.2]
    ·exfalso;linarith only[d0x0,d1x0]
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[h.pay.floor,her,ie,av,uv,h.q.hL,h.b0,h.pay.pole.1,h.cz,d1x1,d0x0,z0x2,cm,h.bi,gr,h.q.he.2,hw]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   linarith only[h.pay.floor,her,h.q.hv.2,av,uv,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,z0x2,d0x1,z0x0,cm,h.bi,gr,h.q.he.2,hw]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   linarith only[h.pay.floor,her,h.q.hv.2,av,uv,h.q.hL,h.b0,h.pay.pole.1,h.cz,z0x1,d0x1,z0x0,cm,h.bi,gr,h.q.he.2,hw]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1⟩:=eqn2
     linarith only[h.so,av,h.q.hi,h.pay.pole.1,h.cz,hL,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,d2x1,wax1,hs,d0x0,h.bi,d2x0,h.q.he.2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1⟩:=eqn2
      linarith only[h.so,ie,uv,h.q.hi,h.cz,hL,h.q.hc,h.pay.pos,hg,d3x1,wax1,ut,hs,d0x0,h.bi,d3x0,h.q.he.2]
     ·obtain ⟨d3x0,d3x1⟩:=eqn2
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     linarith only[h.so,av,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,d2x3,wax1,wax3,hs,d0x0,h.bi,d2x0,h.q.he.2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      linarith only[h.so,ie,uv,h.q.hi,h.cz,h.q.hc,h.pay.pos,hg,d3x3,wax1,wax3,ut,hs,d0x0,h.bi,d3x0,h.q.he.2]
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     linarith only[h.so,av,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,d2x3,wax1,hs,d0x0,wax3,h.bi,d2x0,h.q.he.2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      linarith only[g0x0,h.so,ie,uv,h.q.hi,h.cz,h.q.hc,h.pay.pos,d3x3,wax1,ut,hs,wax3,d0x0,h.bi,d1x0,h.q.he.2]
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     linarith only[g0x0,h.so,av,ue,h.q.hi,h.pay.pole.1,h.cz,un,h.q.hc,h.pay.pos,rv,hs,d0x0,d2x2,wax2,lmu2,h.bi,h.q.he.2]
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 w (0) with d4x0|d4x0
      ·linarith only[g0x0,hk,ue,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,wax0,d2x2,wax2,h.bi,d3x0,uk,re,d4x0]
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases step53 i (0) with d6x0|d6x0
        ·linarith only[g0x0,d4x0,h.so,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,hs,wax0,d2x2,wax2,d6x0,h.bi,d5x0,h.q.he.2]
        ·linarith only[g0x0,hk,d6x0,h.so,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,wax0,d2x2,wax2,h.bi,d3x0,d5x0,h.q.he.2,re]
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·exfalso;linarith only[d5x1,d6x0]
        ·linarith only[g0x0,hk,h.q.hv.2,ue,h.cz,h.q.hc,h.pay.pos,d5x0,d5x2,wax0,d2x2,wax2,d6x1,h.bi,d3x0,uk,h.q.he.2]
     ·have vr:=hv d3x0
      rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
      ·linarith only[g0x0,d3x0,h.so,h.q.hv.2,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,hs,wax0,d2x2,wax2,d0x0,h.bi,d4x0,d3x5,h.q.he.2]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exfalso;linarith only[vr,d5x0,h.q.he.2]
       ·linarith only[g0x0,d3x0,h.so,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,d5x0,hs,wax0,d2x2,wax2,h.bi,d3x5,h.q.he.2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[y2,y,h.so,av,h.q.hi,h.pay.pole.1,h.cz,hL,h.q.ha,h.q.hv.1,h.pay.pos,g0x0,hs,d0x0,d1x0,cm,lmu2,h.bi,h.q.he.2]
    ·linarith only[y2,y,h.so,av,h.q.hi,h.pay.pole.1,h.cz,un,h.pay.pos,g0x0,rv,hs,d0x0,d1x0,cm,lmu2,h.bi,h.q.he.2,re]
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·linarith only[y2,y,h.so,av,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.pay.pos,g0x0,hs,d2x0,d0x0,cm,lmu,h.bi,d1x0,h.q.he.2]
     ·linarith only[y2,y,h.so,ie,uv,h.pay.pole.1,h.cz,h.pay.pos,g0x0,ut,hs,d0x0,d2x0,cm,lmu2,h.bi,d1x0,h.q.he.2]
    ·rcases nu with d2x0|d2x0
     ·linarith only[y2,y,h.so,av,ue,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,un,h.pay.pos,g0x0,hs,d2x0,d1x1,cm,lmu,h.bi,h.q.he.2]
     ·linarith only[y2,y,h.so,uv,ue,h.q.hi,h.cz,h.pay.pos,g0x0,rv,ut,hs,d1x0,d1x1,d2x0,cm,h.bi,h.q.he.2]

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
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    linarith only[wax0,high.eq,h.so,av,hw,la,h.b0,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pos,hg,d0x2,wax2,ut,h.q.he.2]
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases step53 r (115) with d2x0|d2x0
     ·rcases step53 i (0) with d3x0|d3x0
      ·exfalso;linarith only[wax0,high.eq,h.so,h.b0,h.q.hv.1,h.q.ha,hg,d3x0,d2x0]
      ·rcases step53 r (114) with d4x0|d4x0
       ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.ha,hg,d4x0]
       ·rcases step53 k (69) with d5x0|d5x0
        ·exfalso;linarith only[wax0,d4x0,h.so,h.q.hv.2,h.b0,h.q.hv.1,d5x0]
        ·linarith only[d0x0,g0x0,d3x0,d4x0,d5x0,h.q.hv.2,h.q.hL,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,d0x1,wax1,h.bi,d1x0,h.q.he.2]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·linarith only[wax0,g0x0,d2x0,h.so,h.q.hL,h.q.hi,h.cz,h.q.hc,h.pay.pos,d4x0,d0x1,wax1,h.bi,d3x0,d1x0,h.q.he.2]
       ·linarith only[wax0,g0x0,high.eq,d2x0,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,d0x1,wax1,h.bi,d4x0,d3x0,d1x0,h.q.he.2]
       ·linarith only[wax0,high.eq,h.so,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,hg,d4x1,d0x1,wax1,h.bi,d3x0,d1x0,h.q.he.2]
       ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,hg,d4x2,h.q.he.2]
      ·rcases step53 r (116) with d4x0|d4x0
       ·exfalso;linarith only[wax0,high.eq,d3x1,hg,d3x3,d4x0]
       ·linarith only[wax0,g0x0,d3x1,d3x0,high.eq,d4x0,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,d0x1,wax1,h.bi,d1x0,h.q.he.2]
    ·linarith only[wax0,high.eq,h.so,uv,h.q.hL,h.q.hi,h.cz,h.q.hc,h.pay.pos,hg,d1x1,d1x2,d0x1,wax1,h.bi,um,h.q.he.2]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    linarith only[wax0,high.eq,h.so,av,la,h.q.hi,h.b0,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pos,hg,d0x3,wax3,ut,h.q.he.2]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (44) with d2x0|d2x0
     ·linarith only[wax0,high.eq,av,la,h.q.hL,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hc,h.pay.pos,hg,wax2,d0x2,d2x0,d1x0,h.q.he.2]
     ·linarith only[wax0,g0x0,high.eq,h.so,uv,la,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,wax2,d0x2,d2x0,d1x0,h.q.he.2]
    ·linarith only[wax0,high.eq,h.so,uv,h.q.hL,h.q.hi,h.cz,h.q.hc,h.pay.pos,hg,d1x1,d1x2,wax2,d0x2,h.bi,um,h.q.he.2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.modT (by decide) (46) with d4x0|d4x0
       ·linarith only[wax0,g0x0,high.eq,lm,h.pay.floor,av,h.cz,wax1,h.q.ha,h.q.hc,d2x2,wax2,d1x1,d4x0,h.bi,d3x0,h.q.he.2]
       ·linarith only[wax0,g0x0,high.eq,lm,h.pay.floor,h.q.hv.2,av,h.cz,wax1,h.q.hv.1,h.q.hc,d2x2,wax2,d4x0,h.bi,h.q.he.2,high.w2]
      ·exfalso;linarith only[d0x0,d3x4]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases step53 p (373) with d2x0|d2x0
     ·linarith only[wax0,g0x0,high.eq,h.q.hv.2,d0x1,h.cz,wax1,h.q.hv.1,h.q.hc,d1x2,wax2,ut,d0x2,d0x3,h.bi,d0x0,d2x0]
     ·linarith only[wax0,g0x0,high.eq,d2x0,av,h.pay.pole.1,h.cz,wax1,un,h.q.hc,d1x2,wax2,d0x2,d0x3,h.bi,h.q.he.2,high.w2]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[wax0,g0x0,high.eq,lm,h.cz,wax1,h.q.ha,h.q.hc,d0x1,d1x2,wax2,ut,d0x3,h.bi,d0x0,d2x0,h.q.he.2]
     ·exfalso;linarith only[d2x0,d2x1,h.q.hi,d0x2,h.q.he.2,high.w2]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     linarith only[wax0,g0x0,high.eq,lm,ie,h.cz,wax1,h.q.hv.1,h.q.hc,d1x2,wax2,ut,d0x1,d0x3,h.bi,d0x0,h.q.he.2]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     linarith only[wax0,g0x0,high.eq,lm,h.q.hv.2,ie,h.cz,wax1,h.q.hv.1,h.q.hc,d1x2,wax2,ut,d0x1,d0x3,h.bi,d0x0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[g0x0,high.eq,lm,h.pay.floor,h.q.hv.2,av,uv,h.q.hL,h.cz,h.q.hc,d2x1,y7,wax0,d1x1,h.bi,h.q.he.2,high.w2]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[g0x0,high.eq,h.q.hv.2,h.q.hL,h.cz,h.q.hv.1,h.q.hc,d1x1,y7,ut,wax0,d0x2,d0x3,h.bi,d0x0,h.q.he.2,high.w2]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.cz,h.q.hc,d1x1,y7,ut,high.w5,wax0,d0x3,h.bi,d0x0,h.q.he.2,high.w2]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[g0x0,high.eq,lm,h.q.hv.2,ie,h.q.hL,h.cz,h.q.hv.1,h.q.hc,d1x1,y7,ut,wax0,d0x1,d0x3,h.bi,d0x0]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.cz,h.q.hv.1,h.q.hc,d1x1,y7,ut,wax0,d0x1,d0x3,h.bi,d0x0,h.q.he.2]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[g0x0,high.eq,lm,h.pay.floor,h.q.hv.2,av,uv,h.q.hL,h.cz,h.q.hc,wax1,d2x1,ge8,d1x1,h.bi,h.q.he.2,high.w2]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[g0x0,high.eq,h.q.hv.2,h.q.hL,h.cz,h.q.hv.1,h.q.hc,wax1,d1x1,ut,ge8,d0x2,d0x3,h.bi,d0x0,h.q.he.2,high.w2]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.cz,h.q.hc,wax1,d1x1,ut,high.w5,ge8,d0x3,h.bi,d0x0,h.q.he.2,high.w2]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.cz,h.q.hv.1,h.q.hc,wax1,d1x1,ut,ge8,d0x1,d0x3,h.bi,d0x0,h.q.he.2]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.cz,h.q.hv.1,h.q.hc,wax1,d1x1,ut,ge8,d0x1,d0x3,h.bi,d0x0,h.q.he.2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[g0x0,high.eq,g0x1,h.so,av,la,h.q.hL,h.q.hi,h.b0,h.cz,h.q.hv.1,h.pay.pos,y2,y,ut,d0x0,h.q.he.2]
   ·linarith only[d0x0,g0x0,high.eq,g0x1,h.so,av,la,h.q.hi,h.b0,h.cz,d0x1,h.q.hv.1,h.pay.pos,y2,y,ut,h.q.he.2]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (84) with d4x0|d4x0
       ·exfalso;linarith only[g0x0,lm,h.q.hv.2,h.q.hv.1,h.q.ha,d4x0,h.q.he.2]
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 T (99) with d6x0|d6x0
         ·rcases splitGap53 h.modT (by decide) (24) with d7x0|d7x0
          ·rcases step53 p (30) with d8x0|d8x0
           ·rcases step53 b (0) with d9x0|d9x0
            ·linarith only[g0x0,high.eq,g0x1,lm,h.pay.floor,h.q.hL,h.cz,y2,y,d0x0,d4x0,d2x1,d7x0,d9x0,d3x0,d5x0,d8x0]
            ·linarith only[g0x0,high.eq,g0x1,lm,d9x0,h.q.hL,h.cz,y2,y,d0x0,d4x0,d2x1,d7x0,h.bi,d3x0,d5x0,h.q.he.2]
           ·rcases step53 b (0) with d9x0|d9x0
            ·rcases splitGap53 h.modT (by decide) (22) with d10x0|d10x0
             ·linarith only[g0x0,high.eq,g0x1,lm,h.q.hL,h.q.hi,h.cz,y2,y,d0x0,d4x0,d2x1,d10x0,d9x0,d3x0,d5x0,h.q.he.2]
             ·linarith only[g0x0,high.eq,g0x1,lm,h.pay.floor,h.q.hL,h.cz,y2,y,d0x0,d4x0,d10x0,d2x1,d9x0,d3x0,d5x0,h.q.he.2]
            ·linarith only[g0x0,high.eq,g0x1,lm,d9x0,d8x0,h.q.hL,h.cz,y2,y,d0x0,d4x0,d2x1,h.bi,d3x0,d5x0,h.q.he.2]
          ·exfalso;linarith only[un,d7x0,d6x0]
         ·rcases step53 k (180) with d7x0|d7x0
          ·exfalso;linarith only[high.eq,g0x0,lm,h.q.hv.2,ie,h.q.hv.1,d0x0,d7x0]
          ·rcases step53 p (27) with d8x0|d8x0
           ·rcases step53 b (0) with d9x0|d9x0
            ·linarith only[g0x0,high.eq,g0x1,lm,h.pay.floor,d7x0,d6x0,h.q.hL,h.cz,y2,y,d4x0,d9x0,d3x0,d5x0,h.q.he.2,d8x0]
            ·linarith only[g0x0,high.eq,g0x1,lm,h.pay.floor,d9x0,d7x0,h.q.hL,h.cz,y2,y,d4x0,d2x1,h.bi,d3x0,d5x0,h.q.he.2]
           ·linarith only[g0x0,high.eq,g0x1,lm,h.pay.floor,d8x0,d6x0,h.q.hL,h.cz,y2,y,d0x0,d4x0,h.bi,d3x0,d5x0,h.q.he.2]
        ·rcases splitGap53 h.q.hp (by decide) (85) with d6x0|d6x0
         ·exfalso;linarith only[g0x0,lm,h.q.hv.2,h.q.hv.1,d5x2,d6x0,h.q.he.2]
         ·linarith only[g0x0,high.eq,g0x1,h.pay.floor,h.q.hv.2,ie,h.q.hL,h.cz,y2,y,d0x0,d6x0,high.w5,d2x1,h.bi,d3x0,um]
      ·exfalso;linarith only[d1x0,d3x4]
    ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
     ·exfalso;linarith only[g0x0,lm,h.q.hv.2,h.q.hv.1,h.q.ha,d2x0,h.q.he.2]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 a (0) with d4x0|d4x0
       ·linarith only[g0x0,high.eq,g0x1,lm,h.q.hL,h.cz,y2,y,d0x0,d2x0,ut,d1x3,h.bi,d1x0,d4x0,d3x0,high.w2]
       ·rcases step53 p (158) with d5x0|d5x0
        ·linarith only[g0x0,high.eq,g0x1,h.q.hv.2,h.q.hL,d1x1,h.cz,h.q.hv.1,y2,y,d0x0,ut,d1x3,h.bi,d1x0,h.q.he.2,d5x0]
        ·linarith only[g0x0,high.eq,g0x1,d4x0,d5x0,h.q.hv.2,h.q.hL,h.cz,y2,y,d0x0,ut,d1x2,h.bi,d1x0,d3x0,h.q.he.2]
      ·linarith only[g0x0,d3x1,d3x0,high.eq,g0x1,h.q.hv.2,h.q.hL,h.pay.pole.1,h.cz,y2,y,d0x0,d1x3,h.bi,d3x5,h.q.he.2,high.w2]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·rcases step53 i (0) with d4x0|d4x0
       ·rcases step53 k (181) with d5x0|d5x0
        ·exfalso;linarith only[high.eq,g0x0,lm,d1x1,d0x0,d4x0,d2x0,d5x0]
        ·linarith only[g0x0,high.eq,g0x1,lm,d5x0,h.q.hL,h.q.hi,h.cz,h.q.ha,y2,y,ut,d1x3,d3x0,d1x0,d2x0,h.q.he.2]
       ·exfalso;linarith only[d4x0,d1x1,d2x0,h.q.he.2]
      ·exfalso;linarith only[d3x0,d1x1,h.bi,d2x0,h.q.he.2]
     ·exfalso;linarith only[d2x0,d2x1,h.q.hi,d1x2,h.q.he.2,high.w2]
    ·linarith only[g0x0,high.eq,g0x1,lm,ie,h.q.hL,h.cz,h.q.hv.1,y2,y,d0x0,ut,d1x1,d1x3,h.bi,d1x0,h.q.he.2]
    ·linarith only[g0x0,high.eq,g0x1,lm,h.q.hv.2,ie,h.q.hL,h.cz,h.q.hv.1,y2,y,d0x0,ut,d1x1,d1x3,h.bi,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[g0x0,high.eq,h.so,av,la,h.q.hL,h.q.hi,h.b0,h.cz,h.q.hv.1,h.pay.pos,y2,y,g0x1,ut,d0x0,h.q.he.2]
   ·linarith only[d0x0,g0x0,high.eq,lm,h.so,av,la,h.q.hi,h.b0,h.cz,d0x1,h.pay.pos,y2,y,g0x1,ut,h.q.he.2]
   ·linarith only[g0x0,high.eq,lm,h.pay.floor,h.q.hv.2,av,h.q.hL,h.pay.pole.1,h.cz,h.q.ha,y2,y,d0x0,g0x1,h.bi,h.q.he.2,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[high.eq,lm,h.so,av,la,h.q.hL,h.q.hi,h.cz,h.pay.pos,y2,y,ut,g0x0,g0x1,h.bi,h.q.he.2,high.w2]
theorem cashG32x68p0e0e53e45e:MixRules62 .psi 32 ⟨1718283214,1180940685,-1708518186,407884523,945335809,1353204332,-303314041,0,91192342,5000,27539021,39592624,-527983765,100,63321523,0,20029710⟩ 15739381:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases compatibleZero67x0 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·linarith only[ezr,erz,kwz,h.q.hi,h.pay.pole.1,h.cz,z0x1,z0x3,d0x3,h.q.hr,h.q.he.1,h.q.hc,h.pay.pos,h.bi,uk]
   ·linarith only[ezr,erz,kwz,h.q.hi,h.pay.pole.1,z0x1,z0x3,h.q.hr,h.q.he.1,h.q.hc,h.pay.pos,d0x3,d0x4,h.bi,uk]
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d2x0,d3x0]
      ·linarith only[z0x0,d1x0,ezr,erz,h.q.hL,h.cz,h.q.ha,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.pay.pos,d0x1,z0x1,d3x1,h.bi]
     ·linarith only[z0x0,d1x0,h.so,h.q.hv.2,h.q.hL,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,d0x1,z0x1,ut,d2x0,h.limit,d2x1]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·linarith only[z0x0,d2x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0,d3x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x1,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,d2x2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·linarith only[z0x0,d1x0,ezr,erz,h.q.hL,h.pay.pole.1,h.cz,h.q.hr,un,h.q.he.1,h.q.hc,d0x1,z0x1,d2x3,h.bi,d3x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
     ·linarith only[z0x0,h.q.hv.2,d2x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[z0x0,d1x0,erz,h.q.hL,h.cz,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0,d5x0,d3x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit,d3x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[z0x0,d1x0,erz,h.q.hL,h.cz,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0,d5x0,d3x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[z0x0,d1x0,erz,h.q.hL,h.cz,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0,d5x0,d3x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[z0x0,d1x0,erz,h.q.hL,h.cz,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0,d5x0,d3x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exfalso;linarith only[z0x0,d3x0,d1x0,h.q.hv.2,d2x2,h.q.he.1,vr,vw]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[z0x0,d1x0,erz,h.q.hL,h.cz,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0,d5x0,d3x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit,d3x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[z0x0,d1x0,erz,h.q.hL,h.cz,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0,d5x0,d3x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[z0x0,d1x0,erz,h.q.hL,h.cz,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0,d5x0,d3x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[z0x0,d1x0,erz,h.q.hL,h.cz,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0,d5x0,d3x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exfalso;linarith only[z0x0,d3x0,d1x0,h.q.hv.2,d2x2,h.q.he.1,vr,vw]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[z0x0,h.pay.floor,ezr,av,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.pay.pos,d0x1,z0x1,d2x1,h.bi]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d2x0,d3x0]
      ·linarith only[z0x0,ezr,h.q.hv.2,av,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,d3x1,d1x0,h.bi]
     ·linarith only[z0x0,ezr,h.q.hv.2,uv,h.q.hL,h.pay.pole.1,h.cz,un,h.q.he.1,h.q.hc,d0x1,z0x1,d1x0,h.bi,h.limit,d2x1]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·linarith only[z0x0,d2x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0,d3x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
      ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d3x0,h.pay.pole.1,h.cz,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,h.limit]
      ·linarith only[z0x0,h.q.hv.2,d2x2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·linarith only[z0x0,ezr,erz,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hr,un,h.q.he.1,h.q.hc,d0x1,z0x1,d2x3,h.bi,d3x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
     ·linarith only[z0x0,h.q.hv.2,d2x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[z0x0,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0,d5x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit,d3x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[z0x0,erz,h.q.hL,d4x1,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,d5x0,d3x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[z0x0,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0,d5x0,d3x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[z0x0,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0,d5x0,d3x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[z0x0,d3x1,d3x0,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.he.1,h.q.hc,vr,d0x1,z0x1,d1x0,d2x3,h.bi,d3x5]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[z0x0,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0,d5x0,d3x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit,d3x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[z0x0,erz,h.q.hL,d4x1,h.cz,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0,d5x0,d3x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[z0x0,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0,d5x0,d3x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[z0x0,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0,d5x0,d3x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,h.bi,d2x0]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
        ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,h.bi,d2x0,h.limit]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[z0x0,d3x1,d3x0,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.he.1,h.q.hc,vr,d0x1,z0x1,d2x3,h.bi,d3x5,vw]
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d2x0,d3x0]
      ·linarith only[z0x0,d1x0,ezr,erz,h.q.hL,h.q.ha,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.pay.pos,d0x1,z0x1,d0x2,d3x1,h.bi]
     ·linarith only[z0x0,d1x0,h.so,h.q.hv.2,h.q.hL,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,d0x1,z0x1,d0x2,ut,d2x0,h.limit,d2x1]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,d0x2,ut,d2x3,h.bi,d2x0,h.limit]
     ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,h.pay.pole.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,d0x2,ut,d2x3,h.bi,h.limit]
     ·linarith only[z0x0,h.q.hv.2,d2x2,erz,h.q.hL,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,d0x2,ut,d2x3,h.bi,d2x0]
     ·linarith only[z0x0,d1x0,ezr,h.q.hv.2,erz,h.q.hL,h.pay.pole.1,un,h.q.he.1,h.q.hc,d0x1,z0x1,d0x2,d2x3,h.bi,h.limit]
     ·linarith only[z0x0,d1x0,ezr,h.q.hv.2,erz,h.q.hL,h.pay.pole.1,un,h.q.he.1,h.q.hc,d0x1,z0x1,d0x2,d2x3,h.bi,h.limit]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[z0x0,h.pay.floor,ezr,av,erz,h.q.hL,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.pay.pos,d0x1,z0x1,d0x2,d2x1,h.bi]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[z0x0,ezr,d2x1,h.q.hv.2,erz,h.q.hL,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,d0x1,z0x1,d0x2,d1x0,az,h.bi]
     ·linarith only[z0x0,ezr,h.q.hv.2,uv,h.q.hL,h.pay.pole.1,un,h.q.he.1,h.q.hc,d0x1,z0x1,d0x2,d1x0,h.bi,h.limit,d2x1]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,d0x2,ut,d2x3,h.bi,d2x0,h.limit]
     ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,h.pay.pole.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,d0x2,ut,d2x3,h.bi,h.limit]
     ·linarith only[z0x0,h.q.hv.2,d2x2,erz,h.q.hL,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,d0x2,ut,d2x3,h.bi,d2x0]
     ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,h.pay.pole.1,un,h.q.he.1,h.q.hc,d0x1,z0x1,d0x2,d1x0,d2x3,h.bi,h.limit]
     ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,h.pay.pole.1,un,h.q.he.1,h.q.hc,d0x1,z0x1,d0x2,d1x0,d2x3,h.bi,h.limit]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
   rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
   ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
    ·linarith only[z0x0,d2x0,h.q.hv.2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,d0x1,z0x1,ut,az,h.bi,d1x0]
    ·exfalso;linarith only[d2x0,d1x0]
    ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,h.cz,h.q.ha,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x0,h.bi,d1x0]
   ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
    ·exfalso;linarith only[d1x0,d2x0]
    ·linarith only[z0x0,h.pay.floor,ezr,h.q.hv.2,erz,h.q.hL,h.cz,h.q.ha,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,d2x1,h.bi]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    linarith only[h.q.hv.2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,d1x1,ut,z0x0,rb,h.bi,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[h.pay.floor,ezr,h.q.hv.2,erz,h.q.hL,h.cz,h.q.ha,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,d2x1,z0x0,d1x1,h.bi]
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hv.2,uv,h.q.hL,kwz,h.cz,h.q.he.1,h.q.hc,h.pay.pos,d0x2,kz,ut,z0x1,z0x0,h.bi,uk]
   ·linarith only[h.q.hv.2,uv,h.q.hL,kwz,h.q.he.1,h.q.hc,h.pay.pos,d0x1,d0x2,kz,ut,z0x1,z0x0,h.bi,uk]
   ·linarith only[d0x1,h.q.hv.2,uv,h.q.hL,kwz,h.cz,h.q.he.1,h.q.hc,h.pay.pos,kz,ut,z0x1,d0x0,h.bi,uk]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[h.pay.floor,z0x1,d1x1,h.q.hv.2,ie,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,un,h.pay.pos,hg,d0x0,cm,h.bi,uk]
    ·linarith only[z0x1,h.so,ie,h.q.hL,d1x0,h.q.hi,h.cz,h.q.he.1,h.pay.pos,hg,d1x2,ut,d0x0,cm,h.bi,um]
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[z0x1,d1x1,d0x0,h.so,ie,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hv.1,un,h.pay.pos,hg,z0x0,cm,h.bi]
    ·linarith only[z0x1,d0x0,h.so,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,hg,d1x2,z0x0,cm,h.bi]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·linarith only[z0x0,h.so,ie,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.pay.pos,hg,z0x1,d1x2,ut,d2x0,cm,h.bi,um]
    ·linarith only[z0x0,d2x0,h.so,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,hg,z0x1,d1x2,cm,h.bi]
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d0x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[z0x0,d2x1,h.so,ie,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.pay.pos,z0x1,d3x2,d0x0,ut,d1x0,h.bi,um]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[z0x0,d2x0,h.so,ie,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.pay.pos,z0x1,d3x2,d2x1,ut,d1x0,h.bi,um]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[z0x0,h.so,ie,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.pay.pos,z0x1,d3x2,ut,d2x0,d2x1,d1x0,h.bi,um]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d0x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[z0x0,d2x1,d1x0,h.so,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,z0x1,d3x2,d0x0,h.bi]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[z0x0,d2x0,d1x0,h.so,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,z0x1,d3x2,d2x1,h.bi]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[z0x0,d1x0,h.so,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,z0x1,d3x2,d2x0,d2x1,h.bi]
  ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.so,ie,h.q.hi,h.cz,d0x1,h.q.he.1,h.pay.pos,hg,d0x2,z0x0,ut,z0x2,cm,h.bi,gr,um]
   ·linarith only[h.pay.floor,her,ie,av,uv,h.q.hL,h.q.hi,h.cz,d0x1,ut,d0x0,z0x2,cm,h.bi,gr,um,hw]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   linarith only[h.pay.floor,her,ie,av,uv,h.q.hL,h.q.hi,h.cz,z0x2,d0x1,ut,z0x0,cm,h.bi,gr,um,hw]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   linarith only[h.pay.floor,her,ie,av,uv,h.q.hL,h.b0,h.cz,z0x1,d0x1,ut,z0x0,cm,h.bi,gr,um,hw]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1⟩:=eqn2
     linarith only[h.so,av,h.q.hi,h.pay.pole.1,h.cz,hL,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,hg,d2x1,wax1,hs,d0x0,h.bi,d2x0]
    ·obtain ⟨d2x0,d2x1⟩:=eqn2
     linarith only[h.so,ie,h.q.hi,h.cz,hL,h.q.he.1,h.q.hc,h.pay.pos,hg,d2x1,wax1,ut,hs,d0x0,h.bi,d2x0,um]
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     linarith only[h.so,av,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,hg,d2x3,wax1,wax3,hs,d0x0,h.bi,d2x0]
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     linarith only[h.so,ie,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.pay.pos,hg,d2x3,wax1,wax3,ut,hs,d0x0,h.bi,d2x0,um]
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     linarith only[h.so,av,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,hg,d2x3,wax1,hs,d0x0,wax3,h.bi,d2x0]
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     linarith only[h.so,ie,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.pay.pos,hg,d2x3,wax1,ut,hs,wax3,d0x0,h.bi,d2x0,um]
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     linarith only[g0x0,h.so,ie,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,un,h.q.he.1,h.q.hc,h.pay.pos,ur,hs,d0x0,d2x2,wax2,lmu2,h.bi]
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     linarith only[g0x0,h.so,ie,h.q.hi,h.pay.pole.1,h.cz,un,h.q.he.1,h.q.hc,h.pay.pos,ur,hs,wax0,d2x2,wax2,h.bi]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[y2,y,h.so,av,h.q.hi,h.pay.pole.1,h.cz,hL,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,g0x0,hs,d0x0,d1x0,cm,lmu2,h.bi]
    ·linarith only[y2,y,h.so,ie,av,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.he.1,h.pay.pos,g0x0,ur,hs,d0x0,d1x0,cm,lmu2,h.bi]
   ·rcases nu with d1x0|d1x0
    ·linarith only[y2,y,h.so,av,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,g0x0,hs,d1x0,d0x0,cm,lmu2,lmu,h.bi]
    ·linarith only[y2,y,h.so,ie,h.q.hi,h.pay.pole.1,h.cz,h.q.he.1,h.pay.pos,g0x0,rv,ur,hs,d0x0,d1x0,cm,lmu2,h.bi]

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
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    linarith only[wax0,high.eq,h.so,ie,av,hw,la,h.b0,h.pay.pole.1,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pos,hg,d0x2,wax2]
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (14) with d1x0|d1x0
    ·rcases step53 r (28) with d2x0|d2x0
     ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.ha,hg,d2x0]
     ·linarith only[wax0,high.eq,d2x0,h.so,av,la,h.q.hL,h.b0,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,hg,d0x1,wax1,ut,d1x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[wax0,g0x0,h.so,ie,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.he.1,h.q.hc,h.pay.pos,d0x1,wax1,d1x0,h.bi,d2x0]
     ·rcases step53 r (30) with d3x0|d3x0
      ·exfalso;linarith only[wax0,high.eq,h.so,ie,h.b0,h.q.hv.1,d2x2,hg,d1x0,d3x0]
      ·linarith only[wax0,g0x0,d3x0,h.so,uv,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.pay.pos,d2x0,d2x1,d0x1,wax1,h.bi]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    linarith only[wax0,high.eq,h.so,av,la,h.q.hi,h.b0,h.pay.pole.1,h.cz,wax1,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,hg,d0x3,wax3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (22) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
     ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.ha,hg,d2x0,h.q.he.2]
     ·exfalso;linarith only[wax0,high.eq,h.so,ie,h.b0,h.q.hv.1,h.q.ha,hg,d2x0,d1x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[wax0,high.eq,d1x0,la,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,hg,wax2,d0x2,d3x0,d4x0,d2x0]
       ·exfalso;linarith only[wax0,high.eq,d4x1,hg,d4x3,d3x0,h.q.he.2]
      ·rcases step53 w (42) with d4x0|d4x0
       ·linarith only[wax0,g0x0,ie,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.he.1,h.q.hc,h.pay.pos,wax2,d0x2,d3x0,h.bi,d2x0,d4x0]
       ·rcases step53 k (21) with d5x0|d5x0
        ·linarith only[wax0,g0x0,h.so,ie,h.q.hL,h.b0,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,wax2,d0x2,d3x0,d5x0,d2x0]
        ·linarith only[wax0,g0x0,d5x0,d4x0,h.so,ie,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,wax2,d0x2,h.bi,d2x0]
     ·rcases step53 k (21) with d3x0|d3x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exfalso;linarith only[wax0,high.eq,h.so,ie,h.b0,h.q.hv.1,d2x2,hg,d3x0,d4x0]
       ·linarith only[wax0,high.eq,d4x0,h.so,h.q.hL,h.b0,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,d2x1,d2x2,hg,wax2,d0x2,d3x0,um]
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exfalso;linarith only[d2x1,d4x0]
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exfalso;linarith only[d2x1,d5x0]
        ·rcases step53 r (24) with d6x0|d6x0
         ·exfalso;linarith only[wax0,high.eq,d3x0,d2x2,hg,d6x0]
         ·linarith only[wax0,g0x0,high.eq,d3x0,d6x0,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.pay.pos,wax2,d0x2,d5x1,h.bi,d4x1,um]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
      ·linarith only[wax0,g0x0,lm,av,h.cz,wax1,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,d0x2,wax2,d2x1,d3x0,h.bi,h.q.he.2,high.w2]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.modT (by decide) (10) with d5x0|d5x0
        ·rcases step53 p (18) with d6x0|d6x0
         ·rcases step53 a (1) with d7x0|d7x0
          ·exfalso;linarith only[wax0,high.eq,g0x0,h.q.hi,un,h.q.he.1,d3x0,d2x1,d5x0,d6x0,d7x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
           ·exfalso;linarith only[d7x0,d8x0,ay]
           ·rcases step53 k (26) with d9x0|d9x0
            ·exfalso;linarith only[wax0,high.eq,g0x0,lm,ie,h.q.hv.1,un,high.w5,d2x1,d5x0,d9x0,d6x0]
            ·linarith only[wax0,g0x0,high.eq,d9x0,ie,h.q.hi,h.cz,wax1,h.q.hc,d0x2,wax2,high.w5,d2x1,d5x0,h.bi,d4x0,d6x0]
         ·rcases step53 k (26) with d7x0|d7x0
          ·linarith only[wax0,g0x0,high.eq,ie,h.cz,wax1,h.q.hv.1,h.q.hc,d0x2,wax2,d3x0,high.w5,d2x1,d5x0,h.bi,d7x0,d4x0]
          ·linarith only[wax0,g0x0,high.eq,d7x0,ie,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,d0x2,wax2,d3x0,d2x1,d5x0,h.bi,d4x0]
        ·rcases step53 k (26) with d6x0|d6x0
         ·linarith only[wax0,g0x0,high.eq,ie,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pos,d0x2,wax2,d3x0,high.w5,d2x1,h.bi,d6x0,d4x0]
         ·rcases step53 T (46) with d7x0|d7x0
          ·rcases splitGap53 h.modT (by decide) (11) with d8x0|d8x0
           ·linarith only[wax0,g0x0,high.eq,d6x0,ie,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,d0x2,wax2,d3x0,d2x1,d8x0,h.bi,d4x0]
           ·exfalso;linarith only[un,d8x0,d7x0]
          ·rcases splitGap53 h.modT (by decide) (11) with d8x0|d8x0
           ·exfalso;linarith only[d7x0,d8x0,d4x0]
           ·linarith only[wax0,g0x0,high.eq,h.pay.floor,d6x0,ie,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,d0x2,wax2,d3x0,d8x0,h.bi,d4x0]
       ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
        ·linarith only[wax0,g0x0,high.eq,lm,ie,uv,h.cz,wax1,h.q.hc,h.pay.pos,d4x0,d4x2,d0x2,wax2,d2x1,d5x0,h.bi]
        ·linarith only[wax0,g0x0,high.eq,h.pay.floor,ie,uv,h.cz,wax1,h.q.he.1,h.q.hc,d4x0,d0x2,wax2,d5x0,high.w5,d2x1,h.bi]
    ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
     ·linarith only[wax0,g0x0,high.eq,ie,h.cz,wax1,h.q.ha,h.q.hv.1,h.q.hc,d0x2,wax2,ut,d1x3,d2x0,h.bi,d1x0,high.w2]
     ·rcases step53 p (79) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[wax0,g0x0,high.eq,ie,d1x1,h.cz,wax1,h.q.hc,d0x2,wax2,d2x0,ut,d1x3,h.bi,d1x0,d4x0,d3x0]
       ·exfalso;linarith only[wax0,d4x0,high.eq,g0x0,d4x1,h.q.hv.2,ie,d2x0,d1x3,d3x0]
      ·linarith only[wax0,g0x0,high.eq,d3x0,ie,d1x1,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,d0x2,wax2,d2x0,ut,h.bi,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[wax0,g0x0,high.eq,lm,h.q.hi,h.cz,wax1,h.q.ha,h.q.hc,d1x1,d0x2,wax2,ut,d1x3,h.bi,d1x0,d2x0]
     ·exfalso;linarith only[d2x0,d2x1,h.q.hi,d1x2,h.q.he.2,high.w2]
    ·linarith only[wax0,g0x0,high.eq,lm,ie,h.cz,wax1,h.q.hv.1,h.q.he.1,h.q.hc,d0x2,wax2,ut,d1x1,d1x3,h.bi,d1x0]
    ·linarith only[wax0,g0x0,high.eq,lm,ie,h.cz,wax1,h.q.hv.1,h.q.he.1,h.q.hc,d0x2,wax2,ut,d1x1,d1x3,h.bi,d1x0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·exfalso;linarith only[d1x0,d2x0]
      ·linarith only[g0x0,high.eq,lm,h.pay.floor,ie,av,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.q.hc,d0x1,y7,wax0,d2x1,h.bi,high.w2]
     ·linarith only[g0x0,high.eq,ie,h.q.hL,d1x1,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,d0x1,y7,ut,wax0,d1x3,h.bi,d1x0,high.w2]
     ·linarith only[g0x0,lm,ie,h.q.hL,h.q.hi,h.cz,h.q.hc,d1x1,d0x1,y7,ut,high.w5,wax0,d1x3,h.bi,d1x0,high.w2]
     ·linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,d0x1,y7,ut,wax0,d1x1,d1x3,h.bi,d1x0]
     ·linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,d0x1,y7,ut,wax0,d1x1,d1x3,h.bi,d1x0]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[g0x0,high.eq,lm,h.pay.floor,ie,av,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.q.hc,wax1,d2x1,ge8,d1x1,h.bi,high.w2]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[g0x0,high.eq,ie,h.q.hL,d0x1,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,wax1,d1x1,ut,ge8,d0x3,h.bi,d0x0,high.w2]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[g0x0,lm,ie,h.q.hL,h.q.hi,h.cz,h.q.hc,d0x1,wax1,d1x1,ut,high.w5,ge8,d0x3,h.bi,d0x0,high.w2]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,wax1,d1x1,ut,ge8,d0x1,d0x3,h.bi,d0x0]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,wax1,d1x1,ut,ge8,d0x1,d0x3,h.bi,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[g0x0,high.eq,g0x1,h.so,av,la,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.hv.1,h.q.he.1,h.pay.pos,y2,y,d0x0]
   ·linarith only[d0x0,g0x0,high.eq,g0x1,h.so,av,la,h.q.hi,h.b0,h.pay.pole.1,h.cz,d0x1,h.q.hv.1,h.q.he.1,h.pay.pos,y2,y]
   ·linarith only[g0x0,high.eq,g0x1,lm,ie,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.he.1,h.pay.pos,y2,y,d0x0,h.bi,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[g0x0,high.eq,h.so,av,la,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.hv.1,h.q.he.1,h.pay.pos,y2,y,g0x1,d0x0]
   ·linarith only[g0x0,high.eq,lm,h.so,av,la,h.q.hi,h.pay.pole.1,h.cz,d0x1,h.q.he.1,h.pay.pos,y2,y,g0x1,h.bi,high.w2]
   ·linarith only[g0x0,high.eq,lm,h.pay.floor,ie,av,h.q.hL,h.pay.pole.1,h.cz,un,h.q.he.1,y2,y,d0x0,g0x1,h.bi,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[high.eq,lm,h.so,av,la,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.he.1,h.pay.pos,y2,y,g0x1,cm,h.bi,high.w2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

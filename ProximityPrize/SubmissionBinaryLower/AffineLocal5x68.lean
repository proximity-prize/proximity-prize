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
theorem cashG32x68pc70e8dc82a:MixRules62 .psi 32 ⟨1833653422,1833653422,-1722762757,437384641,985830724,-1423199365,-315404317,0,58134158,1519145907,25892654,33750900,-531538527,100,53073984,0,17371865⟩ 27150301:=by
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
   ·linarith only[z0x0,ezr,erz,ue,kwz,h.q.hi,h.pay.pole.1,h.cz,z0x1,z0x3,d0x3,un,h.q.hc,h.pay.pos]
   ·linarith only[z0x0,ezr,erz,ue,kwz,h.q.hi,h.pay.pole.1,z0x1,z0x3,un,h.q.hc,h.pay.pos,d0x3,d0x4]
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d2x0,d3x0]
      ·linarith only[z0x0,d1x0,ezr,av,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.pay.pos,d0x1,z0x1,d3x1,hz.hw]
     ·linarith only[z0x0,d1x0,ez,h.q.hv.2,h.q.hL,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,d0x1,z0x1,ut,d2x0,h.limit,d2x1]
     ·linarith only[z0x0,d1x0,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,d2x0,h.limit]
     ·linarith only[z0x0,d1x0,ezr,ez,erz,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.hc,d0x1,z0x1,d2x3,h.limit]
     ·linarith only[z0x0,d1x0,d2x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d0x1,z0x1,ut,d2x3,d2x0,re]
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[z0x0,d1x0,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x0,h.limit]
        ·linarith only[z0x0,d1x0,erz,h.q.hL,d5x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x0,h.limit]
        ·linarith only[z0x0,d1x0,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,d2x0]
        ·linarith only[z0x0,d1x0,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x0,h.limit]
        ·linarith only[z0x0,d1x0,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x0,h.limit]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exfalso;linarith only[z0x0,d4x0,d1x0,h.q.hv.2,d2x2,h.q.he.1,vr,vw]
      ·linarith only[z0x0,d1x0,ez,h.q.hv.2,d2x2,erz,h.q.hL,h.cz,h.q.hc,d0x1,z0x1,ut,d2x3,d2x0,d3x0]
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[z0x0,d1x0,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x0,h.limit]
        ·linarith only[z0x0,d1x0,erz,h.q.hL,d5x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x0,h.limit]
        ·linarith only[z0x0,d1x0,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,d2x0]
        ·linarith only[z0x0,d1x0,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x0,h.limit]
        ·linarith only[z0x0,d1x0,erz,h.q.hL,d5x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x0,h.limit]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exfalso;linarith only[z0x0,d4x0,d1x0,h.q.hv.2,d2x2,h.q.he.1,vr,vw]
      ·linarith only[z0x0,d1x0,ez,h.q.hv.2,d2x2,erz,h.q.hL,h.cz,h.q.hc,d0x1,z0x1,ut,d2x3,d2x0,d3x0]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases step53 T (65) with d3x0|d3x0
      ·rcases splitGap53 h.modT (by decide) (16) with d4x0|d4x0
       ·linarith only[z0x0,ezr,av,erz,h.q.hL,h.q.hi,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,d0x1,z0x1,d2x1,d4x0]
       ·exfalso;linarith only[un,d4x0,d3x0]
      ·rcases splitGap53 h.modT (by decide) (16) with d4x0|d4x0
       ·linarith only[z0x0,h.pay.floor,ezr,d3x0,erz,h.q.hL,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,d0x1,z0x1,d2x1,az,d4x0]
       ·linarith only[z0x0,h.pay.floor,ezr,erz,h.q.hL,h.cz,h.q.ha,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,d4x0,d2x1]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d2x0,d3x0]
      ·linarith only[z0x0,ezr,erz,ue,h.q.hL,h.cz,h.q.hv.1,un,h.q.hc,d0x1,z0x1,d3x1,d1x0,az,hz.hw]
     ·linarith only[z0x0,ezr,ez,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,un,h.q.hc,d0x1,z0x1,d1x0,h.limit,d2x1,h.q.he.2]
     ·linarith only[z0x0,erz,h.q.hL,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,d2x0,h.limit]
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·linarith only[z0x0,erz,h.q.hL,d4x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x0,h.limit]
       ·linarith only[z0x0,erz,h.q.hL,d4x1,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d0x1,z0x1,ut,d2x0,h.limit,d3x0]
       ·linarith only[z0x0,erz,h.q.hL,d4x0,h.cz,h.q.ha,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x3,d2x0]
       ·linarith only[z0x0,erz,h.q.hL,d4x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x0,h.limit]
       ·linarith only[z0x0,erz,h.q.hL,d4x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x0,h.limit]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d4x0,h.q.hi,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.hc,d0x1,z0x1,d2x3,d3x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d4x0,h.q.hi,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hr,un,h.q.hc,d0x1,z0x1,d3x0]
       ·linarith only[z0x0,erz,h.q.hL,d4x0,h.q.hi,h.cz,h.q.ha,h.q.hv.1,h.q.hr,h.q.hc,d0x1,z0x1,ut,d2x3,d2x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d4x0,h.q.hi,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,d0x1,z0x1,d3x0]
       ·linarith only[z0x0,erz,h.q.hL,d4x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x0,d3x0]
     ·linarith only[z0x0,d2x2,erz,h.q.hL,h.q.hi,h.cz,h.q.ha,h.q.hv.1,h.q.hc,d0x1,z0x1,ut,d2x3,d2x0,re]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·linarith only[z0x0,erz,h.q.hL,d3x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x0,h.limit]
      ·linarith only[z0x0,erz,ue,h.q.hL,d3x1,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d0x1,z0x1,ut,d2x0,h.limit]
      ·linarith only[z0x0,erz,h.q.hL,d3x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d0x1,z0x1,ut,d2x3,d2x0,hz.hw]
      ·linarith only[z0x0,erz,h.q.hL,d3x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d0x1,z0x1,ut,d2x0,h.limit,hz.hw]
      ·linarith only[z0x0,erz,h.q.hL,d3x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d0x1,z0x1,ut,d2x0,h.limit,hz.hw]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·linarith only[z0x0,erz,h.q.hL,d3x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x0,h.limit]
      ·linarith only[z0x0,erz,ue,h.q.hL,d3x1,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d0x1,z0x1,ut,d2x0,h.limit]
      ·linarith only[z0x0,erz,h.q.hL,d3x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d0x1,z0x1,ut,d2x3,d2x0,hz.hw]
      ·linarith only[z0x0,erz,h.q.hL,d3x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.hc,d0x1,z0x1,ut,d2x0,h.limit,hz.hw]
      ·linarith only[z0x0,erz,h.q.hL,d3x0,h.q.hi,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ut,d2x0,h.limit]
   ·linarith only[z0x0,h.pay.floor,ezr,erz,h.q.hL,h.pay.pole.1,h.q.ha,h.q.hv.1,h.q.hr,un,h.q.hc,h.pay.pos,d0x1,z0x1,d0x2]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
   rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
   ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
    ·linarith only[z0x0,d2x0,h.q.hv.2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,d0x1,z0x1,ut,az,d1x0]
    ·exfalso;linarith only[d2x0,d1x0]
    ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,h.cz,h.q.ha,h.q.hv.1,h.q.hr,h.q.hc,d0x1,z0x1,ut,d2x0,d1x0,re]
   ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
    ·exfalso;linarith only[d1x0,d2x0]
    ·linarith only[z0x0,h.pay.floor,ezr,erz,h.q.hL,h.cz,h.q.ha,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,d0x1,z0x1,ur,d2x1]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    linarith only[ez,h.q.hv.2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,z0x1,d1x1,ut,z0x0,rb,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     linarith only[h.pay.floor,ezr,erz,ue,h.q.hL,h.cz,h.q.hv.1,un,h.q.hc,z0x1,d2x1,z0x0,d1x1,az,hz.hw]
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[ez,h.q.hL,kwz,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,d0x2,kz,ut,z0x1,z0x0,uk]
   ·linarith only[ez,h.q.hL,kwz,h.q.hi,h.pay.pole.1,h.q.hc,h.pay.pos,d0x1,d0x2,kz,ut,z0x1,z0x0,uk]
   ·linarith only[ez,d0x1,h.q.hL,kwz,h.q.hi,h.cz,h.q.hc,h.pay.pos,kz,ut,z0x1,d0x0,uk,h.q.he.2]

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
    ·linarith only[h.pay.floor,z0x1,d1x1,h.q.hv.2,ie,av,uv,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.pay.pos,hg,h.q.hK,d0x0,cm]
    ·linarith only[z0x1,h.so,ie,uv,h.q.hL,d1x0,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.pay.pos,hg,d1x2,ut,d0x0,cm]
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[z0x1,d1x1,d0x0,h.so,av,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,hg,z0x0,cm]
    ·linarith only[z0x1,d0x0,h.so,av,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,hg,d1x2,z0x0,cm]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·linarith only[z0x0,h.so,ie,uv,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.pay.pos,hg,z0x1,d1x2,ut,d2x0,cm]
    ·linarith only[z0x0,d2x0,h.so,av,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,hg,z0x1,d1x2,cm]
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d0x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[z0x0,d2x1,h.so,ie,uv,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.pay.pos,z0x1,d3x2,d0x0,ut,d1x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[z0x0,d2x0,h.so,ie,uv,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.pay.pos,z0x1,d3x2,d2x1,ut,d1x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[z0x0,h.so,ie,uv,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.pay.pos,z0x1,d3x2,ut,d2x0,d2x1,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,d0x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[z0x0,d2x1,d1x0,h.so,av,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,z0x1,d3x2,d0x0]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[z0x0,d2x0,d1x0,h.so,av,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,z0x1,d3x2,d2x1]
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      linarith only[z0x0,d1x0,h.so,av,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,z0x1,d3x2,d2x0,d2x1]
  ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[her,ie,uv,h.q.hi,h.b0,h.cz,d0x1,h.pay.pos,hg,d0x2,z0x0,ut,z0x2,cm,gr,ef]
   ·linarith only[h.pay.floor,her,h.q.hv.2,ie,av,uv,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,d0x1,d0x0,z0x2,cm,gr,hw]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   linarith only[h.pay.floor,her,h.q.hv.2,ie,av,uv,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,z0x2,d0x1,z0x0,cm,gr,hw]
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   linarith only[h.pay.floor,her,h.q.hv.2,ie,av,uv,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,z0x1,d0x1,z0x0,cm,gr,hw]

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
     linarith only[h.so,av,h.q.hi,h.b0,h.pay.pole.1,h.cz,hL,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,hg,d2x1,wax1,hs,d0x0,d2x0]
    ·obtain ⟨d2x0,d2x1⟩:=eqn2
     linarith only[h.so,ie,uv,h.q.hi,h.b0,h.pay.pole.1,h.cz,hL,h.q.hc,h.pay.pos,hg,d2x1,wax1,ut,hs,d0x0,d2x0]
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     linarith only[h.so,av,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,hg,d2x3,wax1,wax3,hs,d0x0,d2x0]
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     linarith only[h.so,ie,uv,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,hg,d2x3,wax1,wax3,ut,hs,d0x0,d2x0]
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     linarith only[h.so,av,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,hg,d2x3,wax1,hs,d0x0,wax3,d2x0]
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     linarith only[h.so,ie,uv,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,hg,d2x3,wax1,ut,hs,wax3,d0x0,d2x0]
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     linarith only[g0x0,av,h.q.hi,h.pay.pole.1,h.cz,h.q.hr,un,h.q.he.1,h.q.hc,h.pay.pos,rv,hs,d0x0,d2x2,wax2,lmu2,uk]
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     linarith only[g0x0,h.q.hi,h.pay.pole.1,h.cz,h.q.he.1,h.q.hc,h.pay.pos,rv,ur,hs,wax0,d2x2,wax2,h.q.hs,uk]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,y2,y,h.so,av,h.q.hi,h.b0,h.pay.pole.1,h.cz,hL,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,g0x0,d0x0,d1x0,cm,lmu2]
    ·linarith only[hk,y2,y,h.so,av,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.he.1,h.pay.pos,g0x0,ur,d0x0,d1x0,cm,lmu2,uk]
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,y2,y,h.so,av,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.he.1,h.pay.pos,g0x0,rv,ur,d1x0,d0x0,cm,lmu]
    ·linarith only[y2,y,h.so,ie,uv,h.q.hi,h.b0,h.cz,h.pay.pos,g0x0,rv,ur,ut,hs,d0x0,d1x0,cm,lmu2]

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
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·linarith only[wax0,high.eq,d2x0,la,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hc,h.pay.pos,hg,d0x1,wax1,d1x0,d3x0]
      ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,d3x2,hg,d1x0,h.q.he.2]
    ·linarith only[wax0,g0x0,high.eq,h.so,ie,av,h.q.hL,h.q.hi,h.b0,h.cz,h.q.he.1,h.q.hc,h.pay.pos,d0x1,wax1,d1x0,ut]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    linarith only[wax0,high.eq,h.so,av,la,h.q.hi,h.b0,h.pay.pole.1,h.cz,wax1,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,hg,d0x3,wax3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (22) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
     ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.ha,hg,d2x0,h.q.he.2]
     ·exfalso;linarith only[wax0,high.eq,h.so,ie,h.b0,h.q.hv.1,h.q.ha,hg,d2x0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with d4x0|d4x0
       ·linarith only[wax0,g0x0,d1x0,h.so,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,wax2,d0x2,d4x0,d2x0,d3x0]
       ·linarith only[wax0,g0x0,h.so,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.he.1,h.q.hc,h.pay.pos,wax2,d0x2,d4x0,d2x0,d3x0]
      ·linarith only[wax0,high.eq,h.so,h.q.hL,h.q.hi,h.b0,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,d3x1,d3x2,hg,wax2,d0x2,um]
     ·linarith only[wax0,d2x1,d2x0,high.eq,h.so,ie,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,hg,wax2,d0x2,d2x5]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d2x0,d3x0]
      ·rcases splitGap53 h.q.hp (by decide) (10) with d4x0|d4x0
       ·linarith only[wax0,g0x0,high.eq,lm,av,h.cz,wax1,h.q.ha,h.q.hc,h.pay.pos,d0x2,wax2,d3x1,d4x0,d1x0,h.q.he.2]
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.modT (by decide) (10) with d6x0|d6x0
         ·rcases step53 p (18) with d7x0|d7x0
          ·rcases step53 a (1) with d8x0|d8x0
           ·exfalso;linarith only[wax0,high.eq,g0x0,h.q.hi,un,h.q.he.1,d4x0,d3x1,d6x0,d7x0,d8x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d9x0|d9x0
            ·exfalso;linarith only[d8x0,d9x0,ay]
            ·rcases step53 k (26) with d10x0|d10x0
             ·exfalso;linarith only[wax0,high.eq,g0x0,lm,ie,h.q.hv.1,un,high.w5,d3x1,d6x0,d10x0,d7x0]
             ·linarith only[wax0,g0x0,high.eq,d10x0,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,d0x2,wax2,d3x1,d6x0,d1x0,d5x0,d7x0]
          ·rcases step53 k (26) with d8x0|d8x0
           ·linarith only[wax0,g0x0,high.eq,ie,h.cz,wax1,h.q.hv.1,h.q.hc,d0x2,wax2,d4x0,high.w5,d3x1,d6x0,d8x0,d5x0]
           ·linarith only[wax0,g0x0,high.eq,d8x0,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,d0x2,wax2,d4x0,d3x1,d6x0,d1x0,d5x0]
         ·rcases step53 k (26) with d7x0|d7x0
          ·linarith only[wax0,g0x0,high.eq,ie,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pos,d0x2,wax2,d4x0,high.w5,d3x1,d7x0,d5x0]
          ·rcases step53 T (46) with d8x0|d8x0
           ·rcases splitGap53 h.modT (by decide) (11) with d9x0|d9x0
            ·linarith only[wax0,g0x0,high.eq,d7x0,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,d0x2,wax2,d4x0,d3x1,d9x0,d1x0,d5x0]
            ·exfalso;linarith only[un,d9x0,d8x0]
           ·rcases splitGap53 h.modT (by decide) (11) with d9x0|d9x0
            ·exfalso;linarith only[d8x0,d9x0,d5x0]
            ·linarith only[wax0,g0x0,high.eq,h.pay.floor,d7x0,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,d0x2,wax2,d4x0,d9x0,d1x0,d5x0]
        ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
         ·rcases step53 T (49) with d7x0|d7x0
          ·linarith only[wax0,g0x0,high.eq,lm,h.pay.floor,h.cz,wax1,h.q.hc,d5x2,d0x2,wax2,d3x1,d6x0,d7x0,d1x0,um]
          ·rcases step53 k (26) with d8x0|d8x0
           ·linarith only[wax0,g0x0,d7x0,ie,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pos,d0x2,wax2,d4x0,high.w5,d8x0,um]
           ·linarith only[g0x0,lm,h.pay.floor,d8x0,d7x0,h.q.hi,h.cz,wax1,h.q.hc,d5x2,d0x2,wax2,high.w5,d6x0,d1x0,um]
         ·linarith only[wax0,g0x0,high.eq,h.pay.floor,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,d0x2,wax2,d6x0,high.w5,d3x1,d1x0,um]
     ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
      ·rcases step53 p (53) with d4x0|d4x0
       ·exfalso;linarith only[wax0,high.eq,g0x0,h.q.hv.2,d2x1,h.q.hv.1,d2x3,d3x0,h.q.he.2,d4x0]
       ·linarith only[wax0,high.eq,d4x0,h.cz,wax1,h.q.ha,h.q.hv.1,h.q.hc,hg,d0x2,wax2,ut,d3x0,d2x0,h.q.he.2,high.w2]
      ·linarith only[wax0,g0x0,high.eq,d2x1,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,d0x2,wax2,d3x0,ut,d2x3,d2x0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
      ·exfalso;linarith only[lm,h.q.ha,d2x1,hg,d3x0,d1x0,h.q.he.2]
      ·linarith only[wax0,g0x0,high.eq,lm,h.q.hi,h.cz,wax1,h.q.hc,d2x1,d0x2,wax2,d3x0,ut,d2x3,d2x0,d1x0]
     ·linarith only[wax0,g0x0,high.eq,lm,ie,h.cz,wax1,h.q.he.1,h.q.hc,d0x2,wax2,ut,d2x1,d2x3,d2x0,d1x0]
     ·linarith only[wax0,g0x0,high.eq,lm,ie,h.cz,wax1,h.q.he.1,h.q.hc,d0x2,wax2,ut,d2x1,d2x3,d2x0,d1x0]
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exfalso;linarith only[d2x0,d1x4]
     ·linarith only[wax0,g0x0,d1x1,d1x0,high.eq,ie,h.q.hi,h.pay.pole.1,h.cz,wax1,h.q.hc,d0x2,wax2,d2x3,d1x5,high.w2]
     ·exfalso;linarith only[d1x0,d1x1,h.q.hi,d2x2,h.q.he.2,high.w2]
     ·exfalso;linarith only[d1x0,d1x1,ie,d2x1,high.w2]
     ·exfalso;linarith only[d1x0,d1x1,ie,d2x1,high.w2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·exfalso;linarith only[d1x0,d2x0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with d4x0|d4x0
        ·linarith only[g0x0,lm,h.pay.floor,av,h.q.hL,h.cz,h.q.ha,h.q.hv.1,h.q.hc,d0x1,y7,wax0,d2x1,d4x0,h.q.he.2,high.w2]
        ·linarith only[g0x0,high.eq,lm,h.pay.floor,av,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.q.hc,d0x1,y7,d4x0,wax0,d2x1,d3x0]
       ·exfalso;linarith only[d1x0,d3x4]
     ·linarith only[g0x0,high.eq,lm,h.q.hL,d1x1,h.q.hi,h.cz,h.q.hv.1,h.q.hc,d0x1,y7,ut,wax0,d1x3,d1x0,high.w2]
     ·linarith only[g0x0,high.eq,ie,uv,h.q.hL,h.q.hi,h.cz,h.q.hc,d0x1,y7,ut,high.w5,wax0,d1x3,d1x0,high.w2]
     ·linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.q.hc,d0x1,y7,ut,wax0,d1x1,d1x3,d1x0]
     ·linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.q.hc,d0x1,y7,ut,wax0,d1x1,d1x3,d1x0]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[g0x0,high.eq,lm,h.pay.floor,ie,av,uv,h.q.hL,h.q.hi,h.cz,h.q.hc,wax1,d2x1,ge8,d1x1,high.w2]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[g0x0,high.eq,lm,h.q.hL,d0x1,h.q.hi,h.cz,h.q.hv.1,h.q.hc,wax1,d1x1,ut,ge8,d0x3,d0x0,high.w2]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       linarith only[g0x0,high.eq,lm,h.q.hL,h.q.hi,h.cz,h.q.ha,h.q.hc,d0x1,wax1,d2x1,ut,ge8,d0x3,d0x0,d1x0]
      ·exfalso;linarith only[d1x0,d1x1,h.q.hi,d0x2,h.q.he.2,high.w2]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.q.hc,wax1,d1x1,ut,ge8,d0x1,d0x3,d0x0]
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.q.hc,wax1,d1x1,ut,ge8,d0x1,d0x3,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[g0x0,high.eq,g0x1,h.so,av,la,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.hv.1,h.q.he.1,h.pay.pos,y2,y,d0x0]
   ·linarith only[d0x0,g0x0,high.eq,g0x1,h.so,av,la,h.q.hi,h.b0,h.pay.pole.1,h.cz,d0x1,h.q.hv.1,h.q.he.1,h.pay.pos,y2,y]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d2x0,d3x0]
      ·linarith only[g0x0,high.eq,g0x1,lm,av,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.pay.pos,y2,y,d0x0,d3x1,d1x0,high.w2]
     ·linarith only[g0x0,high.eq,g0x1,lm,h.q.hL,d2x1,h.q.hi,h.cz,h.q.hv.1,y2,y,d0x0,ut,d2x3,d2x0,high.w2]
     ·linarith only[g0x0,high.eq,g0x1,lm,h.q.hL,h.q.hi,h.cz,h.q.ha,d2x1,y2,y,d0x0,ut,d2x3,d2x0,d1x0]
     ·linarith only[g0x0,high.eq,g0x1,lm,ie,h.q.hL,h.cz,h.q.he.1,y2,y,d0x0,ut,d2x1,d2x3,d2x0,d1x0]
     ·linarith only[g0x0,high.eq,g0x1,lm,ie,h.q.hL,h.cz,h.q.he.1,y2,y,d0x0,ut,d2x1,d2x3,d2x0,d1x0]
    ·linarith only[g0x0,d1x1,d1x0,high.eq,g0x1,h.pay.floor,ie,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,y2,y,d0x0,d1x5,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[g0x0,high.eq,h.so,av,la,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.hv.1,h.q.he.1,h.pay.pos,y2,y,g0x1,d0x0]
   ·linarith only[d0x0,g0x0,lm,h.so,av,h.q.hi,h.b0,h.pay.pole.1,h.cz,d0x1,un,h.q.he.1,h.pay.pos,y2,y,g0x1,high.w2]
   ·linarith only[g0x0,high.eq,lm,h.pay.floor,ie,av,uv,h.q.hL,h.q.hi,h.cz,y2,y,d0x0,g0x1,ut,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[high.eq,h.so,av,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,y2,y,g0x1,cm,high.w2]
theorem cashG32x68p11897e1fef:MixRules62 .skip 32 ⟨1731521856,1176525461,-1704341222,360745012,989038132,1349767145,-368606339,0,141251002,5000,27476527,40484075,-467620194,100,38357282,0,34910785⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[ezr,erz,kwz,h.q.hi,h.pay.pole.1,h.cz,z0x1,z0x3,h.q.hr,h.q.he.1,h.q.hc,h.pay.pos,h.bi,uk]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[z0x0,d0x0,ezr,erz,h.q.hL,h.cz,h.q.ha,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.pay.pos,z0x1,d2x1,h.bi]
    ·linarith only[z0x0,d0x0,h.so,h.q.hv.2,h.q.hL,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,z0x1,ut,d1x0,h.limit,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[z0x0,d1x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0,d2x0]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x1,d2x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,h.q.hv.2,d1x2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[z0x0,d0x0,ezr,erz,h.q.hL,h.pay.pole.1,h.cz,h.q.hr,un,h.q.he.1,h.q.hc,z0x1,d1x3,h.bi,d2x0]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
    ·linarith only[z0x0,h.q.hv.2,d1x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,d0x0,erz,h.q.hL,h.cz,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0,d4x0,d2x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,d0x0,erz,h.q.hL,h.cz,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0,d4x0,d2x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,d0x0,erz,h.q.hL,h.cz,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0,d4x0,d2x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,d0x0,erz,h.q.hL,h.cz,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0,d4x0,d2x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exfalso;linarith only[z0x0,d2x0,d0x0,h.q.hv.2,d1x2,h.q.he.1,vr,vw]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,d0x0,erz,h.q.hL,h.cz,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0,d4x0,d2x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,d0x0,erz,h.q.hL,h.cz,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0,d4x0,d2x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,d0x0,erz,h.q.hL,h.cz,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0,d4x0,d2x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,d0x0,erz,h.q.hL,h.cz,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0,d4x0,d2x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exfalso;linarith only[z0x0,d2x0,d0x0,h.q.hv.2,d1x2,h.q.he.1,vr,vw]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[z0x0,h.pay.floor,ezr,av,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.pay.pos,z0x1,d1x1,h.bi]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[z0x0,ezr,h.q.hv.2,av,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,d2x1,d0x0,h.bi]
    ·linarith only[z0x0,ezr,h.q.hv.2,uv,h.q.hL,h.pay.pole.1,h.cz,un,h.q.he.1,h.q.hc,z0x1,d0x0,h.bi,h.limit,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[z0x0,d1x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0,d2x0]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,h.q.hv.2,d1x2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[z0x0,ezr,erz,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hr,un,h.q.he.1,h.q.hc,z0x1,d1x3,h.bi,d2x0]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
    ·linarith only[z0x0,h.q.hv.2,d1x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0,d4x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,erz,h.q.hL,d3x1,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,d4x0,d2x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0,d4x0,d2x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0,d4x0,d2x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[z0x0,d2x1,d2x0,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.he.1,h.q.hc,vr,z0x1,d0x0,d1x3,h.bi,d2x5]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0,d4x0,d2x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,erz,h.q.hL,d3x1,h.cz,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0,d4x0,d2x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0,d4x0,d2x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0,d4x0,d2x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,h.bi,d1x0,h.limit]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[z0x0,d2x1,d2x0,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.he.1,h.q.hc,vr,z0x1,d1x3,h.bi,d2x5,vw]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[z0x0,d1x0,h.q.hv.2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,z0x1,ut,az,h.bi,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exfalso;linarith only[d2x0,d0x0]
     ·linarith only[z0x0,ezr,h.q.hv.2,uv,h.q.hL,h.pay.pole.1,h.cz,un,h.q.he.1,h.q.hc,z0x1,d1x0,h.bi,h.limit,d2x1]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d2x3,h.bi,d0x0,h.limit]
     ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,h.cz,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d2x3,h.bi,d0x0,h.limit]
     ·linarith only[z0x0,h.q.hv.2,d2x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,d2x3,h.bi,d0x0]
     ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,h.pay.pole.1,h.cz,un,h.q.he.1,h.q.hc,z0x1,d1x0,d2x3,h.bi,h.limit]
     ·linarith only[z0x0,ezr,h.q.hv.2,uv,erz,h.q.hL,h.pay.pole.1,h.cz,un,h.q.he.1,h.q.hc,z0x1,d2x3,h.bi,h.limit]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[z0x0,h.pay.floor,ezr,h.q.hv.2,erz,h.q.hL,h.cz,h.q.ha,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,d1x1,h.bi]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[d1x0,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.he.1,z0x0,az,hz.hw]
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[h.q.hv.2,erz,h.q.hL,h.cz,h.q.ha,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,ut,z0x0,d1x0,h.bi,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.pay.floor,ezr,h.q.hv.2,erz,h.q.hL,h.cz,h.q.ha,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,z0x0,d1x1,h.bi]
  ·linarith only[h.q.hv.2,uv,h.q.hL,kwz,h.cz,h.q.he.1,h.q.hc,h.pay.pos,kz,ut,z0x1,z0x0,h.bi,uk]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.pay.floor,z0x1,ie,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.pay.pos,hg,h.q.hK,d0x0,cm,h.bi,uk,h.q.he.2]
   ·linarith only[z0x1,d0x0,h.so,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,hg,z0x0,cm,h.bi]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·linarith only[z0x0,h.so,ie,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.pay.pos,hg,z0x1,ut,d1x0,cm,h.bi,um]
    ·rcases splitGap53 h.q.hp (by decide) (17) with d2x0|d2x0
     ·linarith only[z0x0,d1x0,h.so,ie,av,h.q.hL,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.pay.pos,hg,z0x1,cm,d2x0]
     ·linarith only[z0x0,d1x0,h.so,ie,av,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.pay.pos,hg,z0x1,d2x0,ut,cm,h.bi]
   ·linarith only[z0x0,h.so,ie,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.pay.pos,z0x1,d0x0,ut,cm,h.bi,gr,um]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[z0x0,d0x0]
   ·linarith only[ie,h.q.hi,h.cz,d0x1,h.q.he.1,h.pay.pos,hg,z0x0,ut,z0x2,cm,h.bi,gr,um,ef]
   ·linarith only[h.pay.floor,her,ie,av,uv,h.q.hL,h.q.hi,h.cz,ut,d0x0,z0x2,cm,h.bi,gr,um,hw]
  ·linarith only[h.pay.floor,ie,av,uv,h.q.hL,h.q.hi,h.cz,hg,z0x2,ut,z0x0,cm,h.bi,gr,um,hw]
  ·linarith only[h.pay.floor,her,ie,av,uv,h.q.hL,h.b0,h.cz,z0x1,ut,z0x0,cm,h.bi,gr,um,hw]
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
    ·linarith only[h.so,av,h.q.hi,h.pay.pole.1,h.cz,hL,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,hg,wax1,hs,d0x0,h.bi,wax0]
    ·linarith only[h.so,ie,h.q.hi,h.cz,hL,h.q.he.1,h.q.hc,h.pay.pos,hg,wax1,ut,hs,d0x0,h.bi,wax0,um]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.so,av,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,hg,wax1,wax3,hs,d0x0,h.bi,wax0]
    ·linarith only[h.so,ie,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.pay.pos,hg,wax1,wax3,ut,hs,d0x0,h.bi,wax0,um]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.so,av,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,hg,wax1,hs,d0x0,wax3,h.bi,wax0]
    ·linarith only[h.so,ie,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.pay.pos,hg,wax1,ut,hs,wax3,d0x0,h.bi,wax0,um]
   ·linarith only[g0x0,h.so,ie,h.q.hi,h.pay.pole.1,h.cz,un,h.q.he.1,h.q.hc,h.pay.pos,ur,hs,wax0,wax2,h.bi]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[y,h.so,av,h.q.hi,h.pay.pole.1,h.cz,hL,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,g0x0,hs,d0x0,cm,lmu,h.bi]
   ·linarith only[y,h.so,ie,h.q.hi,h.pay.pole.1,h.cz,un,h.q.he.1,h.pay.pos,g0x0,ur,hs,d0x0,cm,lmu,h.bi]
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
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·linarith only[wax0,high.eq,h.so,ie,av,hw,la,h.b0,h.pay.pole.1,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·rcases step53 r (28) with d1x0|d1x0
     ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.ha,hg,d1x0]
     ·linarith only[wax0,high.eq,d1x0,h.so,av,la,h.q.hL,h.b0,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax1,ut,d0x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[wax0,g0x0,h.so,ie,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.he.1,h.q.hc,h.pay.pos,wax1,d0x0,h.bi,d1x0]
     ·rcases step53 r (30) with d2x0|d2x0
      ·exfalso;linarith only[wax0,high.eq,h.so,ie,h.b0,h.q.hv.1,d1x2,hg,d0x0,d2x0]
      ·linarith only[wax0,g0x0,d2x0,h.so,uv,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.pay.pos,d1x0,d1x1,wax1,h.bi]
   ·rcases step53 r (25) with d0x0|d0x0
    ·linarith only[wax0,high.eq,h.so,ie,av,h.b0,h.pay.pole.1,h.cz,wax1,h.q.hv.1,un,h.q.hc,h.pay.pos,hg,wax3,d0x0]
    ·linarith only[wax0,g0x0,high.eq,d0x0,h.so,ie,av,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,h.pay.pos,wax3,ut,h.bi]
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.ha,hg,d1x0,h.q.he.2]
     ·exfalso;linarith only[wax0,high.eq,h.so,ie,h.b0,h.q.hv.1,h.q.ha,hg,d1x0,d0x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith only[wax0,high.eq,d0x0,la,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,hg,wax2,d2x0,d3x0,d1x0]
       ·exfalso;linarith only[wax0,high.eq,d3x1,hg,d3x3,d2x0,h.q.he.2]
      ·rcases step53 w (42) with d3x0|d3x0
       ·linarith only[wax0,g0x0,ie,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.he.1,h.q.hc,h.pay.pos,wax2,d2x0,h.bi,d1x0,d3x0]
       ·rcases step53 k (21) with d4x0|d4x0
        ·linarith only[wax0,g0x0,h.so,ie,h.q.hL,h.b0,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,wax2,d2x0,d4x0,d1x0]
        ·linarith only[wax0,g0x0,d4x0,d3x0,h.so,ie,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,wax2,h.bi,d1x0]
     ·rcases step53 k (21) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·exfalso;linarith only[wax0,high.eq,h.so,ie,h.b0,h.q.hv.1,d1x2,hg,d2x0,d3x0]
       ·linarith only[wax0,high.eq,d3x0,h.so,h.q.hL,h.b0,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,d1x1,d1x2,hg,wax2,d2x0,um]
      ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
       ·exfalso;linarith only[d1x1,d3x0]
       ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
        ·exfalso;linarith only[d1x1,d4x0]
        ·rcases step53 r (24) with d5x0|d5x0
         ·exfalso;linarith only[wax0,high.eq,d2x0,d1x2,hg,d5x0]
         ·linarith only[wax0,g0x0,high.eq,d2x0,d5x0,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.pay.pos,wax2,d4x1,h.bi,d3x1,um]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
       ·linarith only[g0x0,high.eq,lm,h.pay.floor,ie,av,h.q.hL,h.cz,h.q.ha,h.q.hc,y7,wax0,d1x1,d2x0,h.bi,high.w2]
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases splitGap53 h.modT (by decide) (26) with d4x0|d4x0
         ·rcases step53 k (34) with d5x0|d5x0
          ·linarith only[g0x0,high.eq,ie,h.q.hL,h.cz,h.q.hv.1,h.q.hc,y7,d2x0,high.w5,wax0,d1x1,d4x0,h.bi,d5x0,d3x0]
          ·linarith only[eq7,g0x0,high.eq,d5x0,ie,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.q.hc,y7,d2x0,d1x1,d4x0,h.bi,d3x0]
         ·rcases step53 k (34) with d5x0|d5x0
          ·linarith only[g0x0,high.eq,h.pay.floor,ie,h.q.hL,h.cz,h.q.hv.1,h.q.hc,y7,d2x0,high.w5,wax0,d1x1,h.bi,d5x0,d3x0]
          ·rcases step53 T (110) with d6x0|d6x0
           ·rcases splitGap53 h.modT (by decide) (27) with d7x0|d7x0
            ·linarith only[eq7,g0x0,high.eq,d5x0,ie,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.q.hc,y7,d2x0,d1x1,d7x0,h.bi,d3x0]
            ·exfalso;linarith only[un,d7x0,d6x0]
           ·rcases splitGap53 h.modT (by decide) (27) with d7x0|d7x0
            ·exfalso;linarith only[d6x0,d7x0,d3x0]
            ·linarith only[eq7,g0x0,high.eq,h.pay.floor,d5x0,ie,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.q.hc,y7,d2x0,d7x0,h.bi,d3x0]
        ·rcases splitGap53 h.q.hp (by decide) (11) with d4x0|d4x0
         ·linarith only[g0x0,high.eq,lm,h.pay.floor,ie,uv,h.q.hL,h.cz,h.q.hc,d3x0,d3x2,y7,wax0,d1x1,d4x0,h.bi]
         ·linarith only[g0x0,high.eq,h.pay.floor,ie,uv,h.q.hL,h.cz,h.q.he.1,h.q.hc,d3x0,y7,d4x0,high.w5,wax0,d1x1,h.bi]
     ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
      ·linarith only[g0x0,high.eq,ie,h.q.hL,h.cz,h.q.ha,h.q.hv.1,h.q.hc,y7,ut,wax0,d0x3,d1x0,h.bi,d0x0,high.w2]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 p (239) with d3x0|d3x0
        ·linarith only[g0x0,high.eq,ie,h.q.hL,d0x1,h.cz,h.q.hc,y7,d1x0,ut,wax0,d0x3,h.bi,d0x0,d2x0,d3x0]
        ·linarith only[g0x0,high.eq,d3x0,h.q.hL,d0x1,h.q.hi,h.cz,h.q.he.1,h.q.hc,y7,d1x0,ut,wax0,h.bi,d0x0,d2x0]
       ·linarith only[g0x0,d2x1,d2x0,high.eq,ie,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,y7,d1x0,wax0,d0x3,h.bi,d2x5]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·linarith only[g0x0,high.eq,lm,h.q.hL,h.q.hi,h.cz,h.q.ha,h.q.hc,d0x1,y7,ut,wax0,d0x3,h.bi,d0x0,d1x0]
      ·exfalso;linarith only[d1x0,d1x1,h.q.hi,d0x2,h.q.he.2,high.w2]
     ·linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,y7,ut,wax0,d0x1,d0x3,h.bi,d0x0]
     ·linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,y7,ut,wax0,d0x1,d0x3,h.bi,d0x0]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·linarith only[g0x0,high.eq,lm,h.pay.floor,ie,av,h.q.hL,h.q.hi,h.cz,h.q.he.1,h.q.hc,wax1,ge8,d1x1,h.bi,high.w2]
     ·linarith only[g0x0,high.eq,ie,h.q.hL,d0x1,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,wax1,ut,ge8,d0x3,h.bi,d0x0,high.w2]
     ·linarith only[g0x0,lm,ie,h.q.hL,h.q.hi,h.cz,h.q.hc,d0x1,wax1,ut,high.w5,ge8,d0x3,h.bi,d0x0,high.w2]
     ·linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,wax1,ut,ge8,d0x1,d0x3,h.bi,d0x0]
     ·linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,wax1,ut,ge8,d0x1,d0x3,h.bi,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g0x0,high.eq,g0x1,lm,h.so,av,la,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.he.1,h.pay.pos,y,h.bi,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[g0x0,high.eq,h.so,av,la,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.hv.1,h.q.he.1,h.pay.pos,y,g0x1,d0x0]
   ·linarith only[g0x0,high.eq,lm,h.so,av,la,h.q.hi,h.pay.pole.1,h.cz,d0x1,h.q.he.1,h.pay.pos,y,g0x1,h.bi,high.w2]
   ·linarith only[g0x0,high.eq,lm,h.pay.floor,ie,av,h.q.hL,h.pay.pole.1,h.cz,un,h.q.he.1,y,d0x0,g0x1,h.bi,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.eq,lm,h.so,av,la,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.he.1,h.pay.pos,y,g0x1,cm,h.bi,high.w2]
theorem cashG256x68pb9177ed997:MixRules62 .skip 256 ⟨1726137347,1178321251,-1706040105,308905305,1042275835,-1351165141,-411672558,0,124931685,5000,27501945,40816631,-392002642,100,894040,52558944,25639517⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[z0x0,ezr,erz,ue,kwz,h.pay.pole.1,h.cz,z0x1,z0x2,z0x3,h.q.hv.1,un,h.q.hc,h.pay.pos,h.bi]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[z0x0,d0x0,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.he.1,az,hz.hw]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[z0x0,h.pay.floor,ezr,h.q.hv.2,av,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,d1x1,h.bi]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[z0x0,ezr,ez,av,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,d2x1,d0x0,h.bi]
    ·linarith only[z0x0,ezr,ez,uv,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,un,h.q.hc,h.q.hX,z0x1,d0x0,h.bi,h.limit,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[z0x0,ez,d1x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,d2x0]
     ·linarith only[z0x0,ez,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,h.q.hv.2,d1x2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[z0x0,ezr,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hr,un,h.q.hc,h.q.hX,z0x1,d1x3,h.bi,d2x0,hz.hw]
     ·linarith only[z0x0,ez,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
     ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d2x0,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,h.q.hX,z0x1,h.bi,h.limit]
     ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d2x0,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,h.q.hX,z0x1,d1x3,h.bi]
     ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d2x0,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,h.q.hX,z0x1,h.bi,h.limit]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
    ·linarith only[z0x0,ez,h.q.hv.2,d1x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,d4x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit,d2x0,re]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,erz,h.q.hL,d3x1,d3x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,d4x0,d2x0,re]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x1,d4x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,d2x0,hz.hw]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,d2x0,hz.hw]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,d4x0,d2x0,re]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x1,d4x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,d2x0,hz.hw]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit,d2x0,hz.hw]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit,d2x0,hz.hw]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,d4x0,d2x0,re]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x1,d4x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit,d2x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit,d2x0,hz.hw]
       ·linarith only[z0x0,ez,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit,d2x0,hz.hw]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[z0x0,d2x1,d2x0,ve,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,vr,h.q.hX,z0x1,d0x0,d1x3,h.bi,d2x5]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,ezr,erz,h.q.hL,d2x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,d3x0,re]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,ezr,erz,h.q.hL,d2x1,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,d3x0,re]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit,hz.hw]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,hz.hw]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit,hz.hw]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit,hz.hw]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,hz.hw]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,ezr,erz,h.q.hL,d2x0,h.pay.pole.1,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d3x0,re]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit,hz.hw]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,hz.hw]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit,hz.hw]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit,hz.hw]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,ezr,erz,h.q.hL,d2x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0,d3x0,re]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit,hz.hw]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit,hz.hw]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0,h.limit,hz.hw]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[z0x0,d0x0,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.he.1,az,hz.hw]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[z0x0,h.pay.floor,ezr,h.q.hv.2,av,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,d1x1,h.bi]
   ·linarith only[z0x0,ezr,ez,av,erz,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d0x0,h.bi]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.he.1,z0x0,az,hz.hw]
   ·linarith only[h.pay.floor,ezr,ez,d0x1,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,z0x1,h.q.hX,z0x0,az,h.bi]
   ·linarith only[ezr,ez,av,erz,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,z0x1,h.q.hX,ut,z0x0,d0x0,h.bi]
  ·linarith only[ez,uv,h.q.hL,kwz,h.q.hi,h.cz,h.q.hc,h.pay.pos,h.q.hX,kz,ut,z0x1,z0x0,h.bi,uk]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[z0x1,h.so,h.q.hv.2,uv,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.pay.pos,hg,h.q.hX,d0x0,cm,h.bi,uk,h.q.he.2]
   ·linarith only[z0x1,d0x0,h.so,av,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.pay.pos,hg,h.q.hX,z0x0,cm,h.bi,h.q.he.2]
  ·linarith only[z0x0,her,h.so,h.q.hv.2,uv,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.pay.pos,z0x1,h.q.hX,cm,h.bi,gr,h.q.he.2]
  ·linarith only[her,h.so,h.q.hv.2,uv,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.pay.pos,h.q.hX,z0x0,z0x2,cm,h.bi,gr,h.q.he.2]
  ·linarith only[h.pay.floor,her,h.q.hv.2,av,uv,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hX,z0x2,z0x0,cm,h.bi,gr,h.q.he.2,hw]
  ·linarith only[h.pay.floor,her,h.q.hv.2,av,uv,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,z0x1,h.q.hX,z0x0,cm,h.bi,gr,h.q.he.2,hw]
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
    ·linarith only[h.so,av,hX,h.q.hi,h.pay.pole.1,h.cz,hL,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax1,hs,d0x0,h.bi,wax0,h.q.he.2]
    ·linarith only[hk,h.so,ie,uv,hX,h.cz,hL,h.q.hc,h.pay.pos,hg,wax1,ut,hs,d0x0,h.bi,wax0,h.q.he.2]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.so,av,h.q.hi,h.pay.pole.1,h.cz,wax2,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax1,wax3,hs,d0x0,h.bi,wax0,h.q.he.2]
    ·linarith only[hk,h.so,ie,uv,h.cz,wax2,h.q.hc,h.pay.pos,hg,wax1,wax3,ut,hs,d0x0,h.bi,wax0,h.q.he.2]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.so,av,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax2,wax1,hs,d0x0,wax3,h.bi,wax0,h.q.he.2]
    ·linarith only[hk,h.so,ie,uv,h.cz,h.q.hc,h.pay.pos,hg,wax2,wax1,ut,hs,wax3,d0x0,h.bi,wax0,h.q.he.2]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·linarith only[g0x0,hk,ue,h.pay.pole.1,h.cz,un,h.q.hc,h.pay.pos,wax1,wax0,wax2,h.bi,d0x0,uk,re,d1x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases step53 k (0) with d4x0|d4x0
        ·exfalso;linarith only[d1x0,h.so,h.b0,h.q.hv.1,d3x0,d4x0]
        ·linarith only[g0x0,hk,d4x0,d1x0,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,wax1,wax0,wax2,h.bi,d0x0,d2x0,h.q.he.2]
       ·linarith only[g0x0,hk,d3x0,h.so,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,wax1,wax0,wax2,h.bi,d0x0,d2x0,h.q.he.2,re]
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·exfalso;linarith only[d2x1,d3x0]
       ·linarith only[g0x0,hk,h.q.hv.2,ue,h.cz,h.q.hc,h.pay.pos,d2x0,d2x2,wax1,wax0,wax2,d3x1,h.bi,d0x0,uk,h.q.he.2]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exfalso;linarith only[vr,d1x0,h.q.he.2]
     ·linarith only[g0x0,d0x0,h.so,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,d1x0,wax1,hs,wax0,wax2,h.bi,d0x5,h.q.he.2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,y,h.so,av,ue,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.pay.pos,g0x0,d0x0,cm,lmu,xmu,h.bi,h.q.he.2]
   ·linarith only[hk,y,h.so,uv,ue,h.q.hi,h.cz,h.pay.pos,g0x0,rv,ut,d0x0,cm,lmu,xmu,h.bi,h.q.he.2]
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
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·linarith only[wax0,high.eq,h.so,av,hw,la,h.b0,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pos,hg,h.q.hX,wax2,ut,h.q.he.2]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (230) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
      ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.ha,hg,d2x0,h.q.he.2]
      ·exfalso;linarith only[wax0,high.eq,h.so,ie,h.b0,h.q.hv.1,h.q.ha,hg,d2x0,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[wax0,high.eq,d1x0,h.so,la,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,hg,h.q.hX,wax1,d2x0,d0x0,h.q.he.2]
      ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
       ·exfalso;linarith only[wax0,high.eq,d2x1,hg,d2x3,d3x0,h.q.he.2]
       ·linarith only[wax0,g0x0,d2x1,d2x0,high.eq,h.pay.floor,ie,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.q.hX,wax1,d3x0,h.bi,d0x0]
    ·linarith only[wax0,high.eq,h.so,uv,h.q.hL,h.q.hi,h.cz,h.q.hc,h.pay.pos,d0x1,hg,d0x2,h.q.hX,wax1,h.bi,um,h.q.he.2]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[wax0,high.eq,av,la,wax2,h.q.hi,h.b0,h.pay.pole.1,h.cz,wax1,h.q.ha,h.q.hc,h.pay.pos,hg,wax3,d0x0,h.q.he.2]
    ·linarith only[wax0,high.eq,h.so,uv,wax2,h.q.hi,h.cz,wax1,h.q.hc,h.pay.pos,d0x1,hg,d0x2,wax3,h.bi,um,h.q.he.2]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (179) with d1x0|d1x0
     ·rcases step53 i (0) with d2x0|d2x0
      ·exfalso;linarith only[wax0,high.eq,h.so,h.b0,h.q.hv.1,h.q.ha,hg,d2x0,d1x0]
      ·rcases step53 r (178) with d3x0|d3x0
       ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.ha,hg,d3x0]
       ·rcases step53 w (333) with d4x0|d4x0
        ·linarith only[wax0,g0x0,d2x0,d3x0,h.q.hv.2,h.q.hL,h.pay.pole.1,h.cz,wax1,h.q.hc,h.pay.pos,wax2,h.bi,d0x0,h.q.he.2,d4x0]
        ·exfalso;linarith only[wax0,d4x0,h.so,h.q.hv.2,h.b0,h.q.hv.1,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·linarith only[wax0,g0x0,d1x0,h.so,h.q.hL,h.q.hi,h.cz,wax1,h.q.hc,h.pay.pos,d3x0,wax2,h.bi,d2x0,d0x0,h.q.he.2]
       ·linarith only[wax0,g0x0,high.eq,d1x0,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,wax1,h.q.hc,h.pay.pos,wax2,h.bi,d3x0,d2x0,d0x0,h.q.he.2]
       ·linarith only[wax0,high.eq,h.so,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,wax1,h.q.hc,h.pay.pos,d3x1,hg,wax2,h.bi,d2x0,d0x0,h.q.he.2]
       ·linarith only[wax0,high.eq,h.pay.floor,h.so,h.q.hv.2,h.q.hL,h.b0,h.pay.pole.1,h.cz,wax1,h.q.hv.1,h.q.hc,hg,wax2,d3x2,d0x0,h.q.he.2]
      ·rcases step53 r (180) with d3x0|d3x0
       ·exfalso;linarith only[wax0,high.eq,d2x1,hg,d2x3,d3x0]
       ·linarith only[wax0,g0x0,d2x1,d2x0,high.eq,d3x0,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,wax1,h.q.hc,h.pay.pos,wax2,h.bi,d0x0,h.q.he.2]
    ·linarith only[wax0,high.eq,h.so,uv,h.q.hL,h.q.hi,h.cz,wax1,h.q.hc,h.pay.pos,d0x1,hg,d0x2,wax2,h.bi,um,h.q.he.2]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (84) with d3x0|d3x0
        ·exfalso;linarith only[lm,h.q.hv.2,h.q.hv.1,h.q.ha,hg,d3x0,h.q.he.2]
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·rcases step53 T (867) with d5x0|d5x0
          ·rcases splitGap53 h.modT (by decide) (216) with d6x0|d6x0
           ·rcases step53 p (798) with d7x0|d7x0
            ·rcases step53 b (0) with d8x0|d8x0
             ·rcases step53 i (0) with d9x0|d9x0
              ·exfalso;linarith only[high.eq,g0x0,lm,h.pay.floor,h.q.he.1,high.w5,wax0,d9x0,d7x0]
              ·linarith only[g0x0,high.eq,lm,d9x0,h.q.hL,h.cz,h.q.hc,h.q.hX,y7,d3x0,wax0,d1x1,d6x0,d8x0,d2x0,d4x0,h.q.he.2]
             ·rcases step53 p (795) with d9x0|d9x0
              ·rcases step53 a (1) with d10x0|d10x0
               ·exfalso;linarith only[g0x0,high.eq,d8x0,ie,h.q.hv.1,un,d3x0,wax0,d1x1,d6x0,h.bi,d10x0,d9x0]
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d11x0|d11x0
                ·exfalso;linarith only[d10x0,d11x0,ay]
                ·rcases step53 k (276) with d12x0|d12x0
                 ·exfalso;linarith only[high.eq,g0x0,lm,h.q.hv.2,ie,h.q.hv.1,wax0,d12x0]
                 ·linarith only[eq7,g0x0,high.eq,d8x0,d12x0,h.q.hL,h.cz,h.q.hc,h.q.hX,y7,d1x1,d6x0,h.bi,d2x0,d4x0,h.q.he.2,d9x0]
              ·rcases step53 k (276) with d10x0|d10x0
               ·exfalso;linarith only[high.eq,g0x0,lm,h.q.hv.2,ie,h.q.hv.1,wax0,d10x0]
               ·linarith only[eq7,g0x0,high.eq,d8x0,d10x0,h.q.hL,h.cz,h.q.hc,h.q.hX,y7,d1x1,d6x0,h.bi,d2x0,d4x0,h.q.he.2,d7x0]
            ·rcases step53 b (0) with d8x0|d8x0
             ·rcases splitGap53 h.modT (by decide) (214) with d9x0|d9x0
              ·linarith only[g0x0,high.eq,lm,h.q.hL,h.q.hi,h.cz,h.q.hc,h.q.hX,y7,d3x0,wax0,d1x1,d9x0,d8x0,d2x0,d4x0,h.q.he.2]
              ·rcases step53 k (277) with d10x0|d10x0
               ·linarith only[g0x0,high.eq,lm,d7x0,h.q.hL,h.cz,h.q.hc,h.q.hX,y7,d3x0,wax0,d1x1,d8x0,d2x0,d10x0,d4x0,h.q.he.2]
               ·linarith only[eq7,g0x0,high.eq,h.pay.floor,d10x0,h.q.hL,h.q.hi,h.cz,h.q.ha,h.q.hc,h.q.hX,y7,d1x1,d8x0,d2x0,d4x0,h.q.he.2]
             ·rcases step53 k (276) with d9x0|d9x0
              ·exfalso;linarith only[high.eq,g0x0,lm,h.q.hv.2,ie,h.q.hv.1,wax0,d9x0]
              ·linarith only[eq7,g0x0,high.eq,d8x0,d9x0,h.q.hL,h.cz,h.q.hc,h.q.hX,y7,d3x0,d1x1,d6x0,h.bi,d2x0,d4x0,h.q.he.2]
           ·exfalso;linarith only[un,d6x0,d5x0]
          ·rcases step53 k (276) with d6x0|d6x0
           ·exfalso;linarith only[high.eq,g0x0,lm,h.q.hv.2,ie,h.q.hv.1,wax0,d6x0]
           ·rcases step53 p (795) with d7x0|d7x0
            ·rcases step53 b (0) with d8x0|d8x0
             ·linarith only[eq7,g0x0,high.eq,h.pay.floor,d6x0,d5x0,h.q.hL,h.cz,h.q.hc,h.q.hX,y7,d3x0,d8x0,d2x0,d4x0,h.q.he.2,d7x0]
             ·rcases step53 T (871) with d9x0|d9x0
              ·rcases splitGap53 h.modT (by decide) (217) with d10x0|d10x0
               ·linarith only[eq7,g0x0,high.eq,d8x0,d6x0,h.q.hL,h.cz,h.q.hc,h.q.hX,y7,d1x1,d10x0,h.bi,d2x0,d4x0,h.q.he.2,d7x0]
               ·exfalso;linarith only[un,d10x0,d9x0]
              ·linarith only[eq7,g0x0,high.eq,h.pay.floor,d8x0,d6x0,d9x0,h.q.hL,h.cz,h.q.hc,h.q.hX,y7,d3x0,h.bi,d2x0,d4x0,h.q.he.2]
            ·rcases step53 b (0) with d8x0|d8x0
             ·linarith only[g0x0,high.eq,lm,h.pay.floor,d7x0,d5x0,h.q.hL,h.cz,h.q.hc,h.q.hX,y7,d3x0,wax0,d8x0,d2x0,d4x0,h.q.he.2]
             ·linarith only[eq7,g0x0,high.eq,d8x0,d6x0,d7x0,h.q.hL,h.cz,h.q.hc,h.q.hX,y7,d3x0,d1x1,h.bi,d2x0,d4x0,h.q.he.2]
         ·rcases splitGap53 h.q.hp (by decide) (85) with d5x0|d5x0
          ·exfalso;linarith only[lm,h.q.hv.2,h.q.hv.1,hg,d4x2,d5x0,h.q.he.2]
          ·linarith only[g0x0,high.eq,h.pay.floor,h.q.hv.2,ie,h.q.hL,h.cz,h.q.hc,h.q.hX,y7,d5x0,high.w5,wax0,d1x1,h.bi,d2x0,um]
       ·exfalso;linarith only[d0x0,d2x4]
     ·rcases splitGap53 h.q.hp (by decide) (84) with d1x0|d1x0
      ·exfalso;linarith only[lm,h.q.hv.2,h.q.hv.1,h.q.ha,hg,d1x0,h.q.he.2]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 p (2078) with d3x0|d3x0
        ·linarith only[g0x0,high.eq,h.q.hv.2,h.q.hL,d0x1,h.cz,h.q.hv.1,h.q.hc,h.q.hX,y7,ut,wax0,d0x3,h.bi,d0x0,h.q.he.2,d3x0]
        ·rcases step53 a (0) with d4x0|d4x0
         ·linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.cz,h.q.hc,h.q.hX,y7,d1x0,ut,wax0,d0x3,h.bi,d0x0,d4x0,d2x0]
         ·linarith only[g0x0,high.eq,d4x0,d3x0,h.q.hL,d0x1,h.cz,h.q.hc,h.q.hX,y7,ut,wax0,d0x2,h.bi,d0x0,d2x0,h.q.he.2]
       ·linarith only[g0x0,d2x1,d2x0,high.eq,h.q.hv.2,h.q.hL,h.pay.pole.1,h.cz,h.q.hc,h.q.hX,y7,wax0,d0x3,h.bi,d2x5,h.q.he.2,high.w2]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 b (0) with d2x0|d2x0
       ·rcases step53 i (0) with d3x0|d3x0
        ·rcases step53 k (277) with d4x0|d4x0
         ·exfalso;linarith only[high.eq,g0x0,lm,d0x1,wax0,d3x0,d1x0,d4x0]
         ·linarith only[eq7,g0x0,high.eq,d4x0,h.q.hL,h.q.hi,h.cz,h.q.ha,h.q.hc,h.q.hX,y7,ut,d0x3,d2x0,d0x0,d1x0,h.q.he.2]
        ·exfalso;linarith only[d3x0,d0x1,d1x0,h.q.he.2]
       ·exfalso;linarith only[d2x0,d0x1,h.bi,d1x0,h.q.he.2]
      ·exfalso;linarith only[d1x0,d1x1,h.q.hi,d0x2,h.q.he.2,high.w2]
     ·linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.cz,h.q.hv.1,h.q.hc,h.q.hX,y7,ut,wax0,d0x1,d0x3,h.bi,d0x0,h.q.he.2]
     ·linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.cz,h.q.hv.1,h.q.hc,h.q.hX,y7,ut,wax0,d0x1,d0x3,h.bi,d0x0,h.q.he.2]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·linarith only[g0x0,high.eq,lm,h.pay.floor,h.q.hv.2,av,uv,h.q.hL,h.cz,h.q.hc,wax1,h.q.hX,ge8,d1x1,h.bi,h.q.he.2,high.w2]
     ·linarith only[g0x0,high.eq,h.q.hv.2,h.q.hL,h.cz,h.q.hv.1,h.q.hc,wax1,h.q.hX,ut,ge8,d0x2,d0x3,h.bi,d0x0,h.q.he.2,high.w2]
     ·linarith only[g0x0,high.eq,h.q.hv.2,uv,h.q.hL,h.cz,h.q.hc,wax1,h.q.hX,ut,high.w5,ge8,d0x3,h.bi,d0x0,h.q.he.2,high.w2]
     ·linarith only[g0x0,high.eq,lm,ie,h.q.hL,h.cz,h.q.hv.1,h.q.hc,wax1,h.q.hX,ut,ge8,d0x1,d0x3,h.bi,d0x0,h.q.he.2]
     ·linarith only[g0x0,high.eq,lm,h.q.hv.2,ie,h.q.hL,h.cz,h.q.hv.1,h.q.hc,wax1,h.q.hX,ut,ge8,d0x1,d0x3,h.bi,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[g0x0,high.eq,g0x1,h.so,av,la,h.q.hL,h.q.hi,h.b0,h.cz,h.q.hv.1,h.pay.pos,h.q.hX,y,ut,d0x0,h.q.he.2]
   ·linarith only[d0x0,g0x0,high.eq,g0x1,h.so,av,la,h.q.hi,h.b0,h.cz,d0x1,h.q.hv.1,h.pay.pos,h.q.hX,y,ut,h.q.he.2]
   ·linarith only[g0x0,high.eq,g0x1,lm,h.pay.floor,ie,av,h.q.hL,h.pay.pole.1,h.cz,h.q.ha,h.q.hX,y,d0x0,h.bi,h.q.he.2,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[g0x0,high.eq,h.so,av,la,h.q.hL,h.q.hi,h.b0,h.cz,h.q.hv.1,h.pay.pos,h.q.hX,y,g0x1,ut,d0x0,h.q.he.2]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (255) with d3x0|d3x0
      ·exfalso;linarith only[g0x0,lm,h.q.hv.2,h.q.hv.1,h.q.ha,d3x0,h.q.he.2]
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exfalso;linarith only[d4x0,d5x0,d2x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·rcases step53 r (512) with d7x0|d7x0
          ·linarith only[d0x0,g0x0,d0x2,h.q.hi,h.cz,d0x1,h.q.hv.1,h.pay.pos,y,d3x0,g0x1,d5x0,h.bi,d7x0,d2x0,high.w2]
          ·linarith only[d0x0,g0x0,high.eq,d7x0,d0x2,h.q.hi,h.cz,d0x1,h.pay.pos,y,g0x1,d5x0,d6x0,h.bi,ay,d1x0,d2x0,h.q.he.2]
         ·rcases step53 k (512) with d7x0|d7x0
          ·linarith only[d0x0,g0x0,high.eq,lm,h.so,d0x2,h.cz,d0x1,h.q.hv.1,h.pay.pos,y,d6x0,g0x1,d5x0,ya,d7x0,d2x0,h.q.he.2]
          ·linarith only[d0x0,g0x0,high.eq,d7x0,d0x2,h.q.hi,h.cz,d0x1,h.pay.pos,y,d6x0,g0x1,d5x0,ya,h.bi,d1x0,d2x0,h.q.he.2]
       ·rcases h.mains60 high with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exfalso;linarith only[d5x0,d6x0,d2x0]
         ·rcases step53 r (512) with d7x0|d7x0
          ·linarith only[d0x0,g0x0,d0x2,h.q.hi,h.cz,d0x1,h.q.hv.1,h.pay.pos,y,d3x0,g0x1,d6x0,h.bi,d7x0,d2x0,high.w2]
          ·linarith only[d0x0,g0x0,high.eq,d7x0,d0x2,h.q.hi,h.cz,d0x1,h.pay.pos,y,g0x1,d6x0,h.bi,d4x0,d1x0,d2x0,h.q.he.2]
        ·rcases step53 r (512) with d6x0|d6x0
         ·linarith only[d0x0,g0x0,d0x2,h.q.hi,h.pay.pole.1,h.cz,d0x1,h.q.hv.1,h.pay.pos,y,d3x0,g0x1,h.bi,d6x0,d2x0,high.w2]
         ·linarith only[d0x0,g0x0,high.eq,d6x0,d0x2,h.q.hi,h.pay.pole.1,h.cz,d0x1,h.pay.pos,y,g0x1,h.bi,d4x0,d1x0,d2x0,h.q.he.2]
        ·rcases step53 w (1024) with d6x0|d6x0
         ·linarith only[d0x0,g0x0,high.eq,d0x2,h.q.hi,h.pay.pole.1,h.cz,d0x1,h.pay.pos,y,d3x0,g0x1,d5x2,h.bi,d1x0,d2x0,d6x0]
         ·exfalso;linarith only[d0x0,high.eq,g0x0,d6x0,h.so,h.b0,h.q.hv.1,d5x1,d3x0,d4x0]
        ·exfalso;linarith only[high.eq,lm,ie,h.q.hv.1,d5x1,d4x0]
        ·exfalso;linarith only[high.eq,lm,ie,h.q.hv.1,d5x1,d4x0]
       ·linarith only[d0x0,g0x0,high.eq,h.q.hv.2,ie,d0x2,h.pay.pole.1,h.cz,d0x1,h.pay.pos,d4x1,y,g0x1,d4x2,h.bi,d1x0,d2x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exfalso;linarith only[d4x1,d5x0,ay]
        ·rcases step53 k (512) with d6x0|d6x0
         ·rcases step53 i (0) with d7x0|d7x0
          ·exfalso;linarith only[d0x0,high.eq,g0x0,h.so,h.b0,h.q.hv.1,d4x1,d7x0,d6x0]
          ·linarith only[d0x0,g0x0,d7x0,h.so,d0x2,h.pay.pole.1,h.cz,d0x1,h.pay.pos,y,d3x0,g0x1,h.bi,d1x0,d2x0,h.q.he.2]
         ·linarith only[d0x0,g0x0,high.eq,d6x0,d0x2,h.q.hi,h.pay.pole.1,h.cz,d0x1,h.pay.pos,d4x1,y,g0x1,h.bi,d1x0,d2x0,h.q.he.2]
     ·rcases splitGap53 h.q.hp (by decide) (256) with d3x0|d3x0
      ·exfalso;linarith only[g0x0,lm,h.q.hv.2,h.q.hv.1,d2x2,d3x0,h.q.he.2]
      ·linarith only[d0x0,g0x0,h.so,d0x2,h.q.hi,h.cz,d0x1,h.pay.pos,d2x1,y,d3x0,g0x1,h.bi,d1x0,um,h.q.he.2]
    ·rcases splitGap53 h.q.hp (by decide) (256) with d2x0|d2x0
     ·exfalso;linarith only[d1x0,high.eq,g0x0,d1x1,h.q.hv.2,d2x0,h.q.he.2,high.w2]
     ·linarith only[d0x0,g0x0,d1x1,d1x0,high.eq,h.pay.floor,ie,d0x2,h.q.hi,h.pay.pole.1,h.cz,d0x1,y,d2x0,g0x1,h.bi,d1x5]
   ·linarith only[g0x0,high.eq,lm,h.pay.floor,ie,av,h.q.hL,h.pay.pole.1,h.cz,h.q.ha,h.q.hX,y,d0x0,g0x1,h.bi,h.q.he.2,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.eq,lm,h.so,av,la,h.q.hL,h.q.hi,h.cz,h.pay.pos,h.q.hX,y,ut,g0x1,cm,h.bi,h.q.he.2,high.w2]
theorem cashA256x68p95f3ae9b55:Rules53 .a 256 ⟨1571799652,1229824034,-1695153956,485738397,905521193,-1391243589,0,0,419989068,2427798556,28230416,42026393,-831276806,209424966,52461058,32625470,34904144⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[z0x0,ezr,h.so,erz,ue,h.q.hi,h.cz,z0x1,z0x2,z0x3,un,h.q.hc,h.pay.pos,h.pay.pole.1,h.bi]
  ·linarith only[z0x0,ezr,h.so,erz,ue,h.q.hi,z0x1,z0x2,un,h.q.hc,h.pay.pos,h.pay.pole.1,z0x3,z0x4,h.bi]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[z0x0,d0x0,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.he.1,az,hz.hw]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[z0x0,h.pay.floor,ezr,ez,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,d1x1,az,h.bi,hz.hw]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[z0x0,ezr,ez,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,d2x1,d0x0,az,h.bi,hz.hw]
    ·linarith only[z0x0,ezr,ez,h.q.hL,h.cz,h.q.hv.1,un,h.q.hc,h.pay.pole.1,h.q.hX,z0x1,d0x0,h.bi,h.limit,d1x1,h.q.he.2]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[z0x0,ez,d1x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d2x0,d1x0]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
     ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d2x1,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,h.pay.pole.1,h.q.hX,z0x1,h.bi,h.limit]
     ·linarith only[z0x0,h.q.hv.2,d1x2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d1x0]
     ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,h.pay.pole.1,h.q.hX,z0x1,h.bi,h.limit]
     ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,h.pay.pole.1,h.q.hX,z0x1,h.bi,h.limit]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,hz.hw,d4x0,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,hz.hw,d1x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d4x1,d4x0,h.cz,h.q.hr,un,h.q.hc,h.pay.pole.1,h.q.hX,z0x1,h.bi,h.limit,d2x0]
       ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d2x0,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d2x0,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d2x0,d1x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d3x1,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d4x0,d2x0,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,hz.hw,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x1,d4x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d2x0,d1x0]
       ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d2x0,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d2x0,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,hz.hw,d2x0,d1x0]
      ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d2x0,d1x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d4x0,d2x0,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,hz.hw,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d2x0,d1x0]
       ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d2x0,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d2x0,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d2x0,d1x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[z0x0,ezr,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d4x0,d2x0,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,hz.hw,d2x0,d1x0]
       ·linarith only[z0x0,ezr,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d2x0,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d2x0,d1x0]
       ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d2x0,d1x0]
     ·linarith only[z0x0,ezr,erz,h.q.hL,h.q.hi,h.cz,h.q.hv.1,un,h.q.hc,h.pay.pole.1,h.q.hX,z0x1,d1x3,h.bi,d2x0,h.q.he.2]
    ·linarith only[z0x0,ezr,ez,d1x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hc,h.pay.pole.1,h.q.hX,z0x1,ut,d1x3,h.bi,hz.hw]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d3x0,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ezr,erz,h.q.hL,d3x1,d3x0,h.cz,h.q.hv.1,h.q.hr,un,h.q.hc,h.pay.pole.1,h.q.hX,z0x1,h.bi,h.limit]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,ezr,erz,h.q.hL,d2x1,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d3x0,d1x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,hz.hw,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x1,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,hz.hw,d1x0]
      ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,hz.hw,d1x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,ezr,erz,h.q.hL,d2x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d3x0,re,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d3x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
      ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,ezr,erz,h.q.hL,d2x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d3x0,re,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d3x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
      ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d3x0,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ezr,erz,h.q.hL,d3x1,d3x0,h.cz,h.q.hv.1,h.q.hr,un,h.q.hc,h.pay.pole.1,h.q.hX,z0x1,h.bi,h.limit]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,ezr,erz,h.q.hL,d2x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d3x0,d1x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x1,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,hz.hw,d1x0]
      ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
     ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,hz.hw,d1x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,ezr,erz,h.q.hL,d2x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d3x0,re,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d3x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,hz.hw,d1x0]
      ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[z0x0,ezr,erz,h.q.hL,d2x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d3x0,re,d1x0]
      ·linarith only[z0x0,ez,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d3x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d1x0]
      ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
      ·linarith only[z0x0,ez,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d1x0]
  ·linarith only[z0x0,h.pay.floor,ezr,ez,erz,h.q.hL,h.q.hr,h.q.hc,z0x1,h.q.hX,z0x2,az,rb,h.bi,hz.hw,re]
  ·linarith only[h.pay.floor,ezr,ez,erz,h.q.hL,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,z0x0,az,rb,h.bi,hz.hw,re]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases splitGap53 h.q.hp (by decide) (31) with d1x0|d1x0
    ·exfalso;linarith only[z0x0,ez,kwz,h.q.hv.1,d1x0]
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[z0x0,h.so,h.q.hL,z0x1,h.q.hi,h.cz,h.q.hc,h.pay.pos,z0x2,d1x0,ut,h.bi,d3x0,h.q.he.2,d0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[z0x0,d3x0,ve,h.q.hL,z0x1,h.q.hi,h.cz,d2x0,h.q.hc,h.pay.pos,h.pay.pole.1,d3x3,z0x2,h.bi,d3x5]
     ·linarith only[z0x0,ez,h.q.hL,z0x1,h.q.hi,h.cz,h.q.hc,h.pay.pos,z0x2,d1x0,ut,h.bi,d2x0,d2x1,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exfalso;linarith only[z0x0,ez,kwz,h.q.hv.1,d3x0]
      ·linarith only[z0x0,h.so,h.q.hL,z0x1,h.q.hi,h.cz,h.q.hc,h.pay.pos,d0x0,z0x2,d3x0,h.bi,d0x1,d2x0,h.q.he.2]
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exfalso;linarith only[z0x0,ez,kwz,h.q.hv.1,d3x0]
      ·rcases step53 T (10) with d4x0|d4x0
       ·linarith only[z0x0,h.q.hL,z0x1,h.q.hi,h.cz,h.q.hc,d2x0,d2x2,z0x2,d3x0,d1x1,h.bi,d0x1,uk,h.q.he.2,d4x0]
       ·rcases splitGap53 h.modT (by decide) (2) with d5x0|d5x0
        ·exfalso;linarith only[d4x0,d5x0,um]
        ·linarith only[h.q.hL,z0x1,h.q.hi,h.cz,h.q.hc,h.pay.pos,z0x2,d3x0,d5x0,h.bi,d0x1,uk,um,h.q.he.2]
  ·linarith only[z0x0,ez,uv,h.q.hL,kwz,h.q.hi,h.q.hc,h.pay.pos,z0x1,h.q.hX,z0x2,ut,h.bi,uk,um]
  ·linarith only[ez,z0x1,uv,h.q.hL,kwz,h.q.hi,h.cz,h.q.hc,h.pay.pos,h.q.hX,ut,z0x0,h.bi,uk,um]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[z0x1,h.q.hv.2,ie,uv,h.q.hL,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,hg,h.q.hX,d0x0,cm,h.bi,uk]
   ·linarith only[z0x1,d0x0,h.so,av,h.q.hL,h.q.hi,h.b0,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,h.pay.pole.1,hg,h.q.hX,z0x0,cm]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,ie,uv,h.q.hL,z0x0,h.q.hi,h.cz,h.pay.pos,hg,h.q.hX,z0x2,ut,d0x0,cm,h.bi,um]
   ·linarith only[d0x0,h.so,av,h.q.hL,h.q.hi,h.b0,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.pay.pos,h.pay.pole.1,hg,h.q.hX,z0x2,z0x1,cm]
  ·linarith only[z0x0,her,h.so,ie,h.q.hi,h.cz,z0x1,h.pay.pos,hg,h.q.hX,z0x2,ut,cm,h.bi,gr,um]
  ·linarith only[h.pay.floor,her,ie,av,uv,h.q.hL,h.q.hi,h.cz,h.q.hX,z0x1,ut,z0x0,cm,h.bi,gr,hw,um]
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
    ·linarith only[hk,h.so,av,hX,h.q.hi,h.b0,h.cz,hL,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,h.pay.pole.1,hg,wax1,d0x0,wax0]
    ·linarith only[hk,h.so,ie,uv,hX,h.q.hi,h.cz,hL,h.q.hc,h.pay.pos,hg,wax1,ut,d0x0,h.bi,wax0,um]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.so,av,h.q.hi,h.b0,h.cz,wax2,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,h.pay.pole.1,hg,wax3,wax1,d0x0,wax0]
    ·linarith only[hk,h.so,ie,uv,h.q.hi,h.cz,wax2,h.q.hc,h.pay.pos,hg,wax3,wax1,ut,d0x0,h.bi,wax0,um]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.so,av,h.q.hi,h.b0,h.cz,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,h.pay.pole.1,hg,wax2,wax1,d0x0,wax3,wax0]
    ·linarith only[hk,h.so,ie,uv,h.q.hi,h.cz,h.q.hc,h.pay.pos,hg,wax2,wax1,ut,wax3,d0x0,h.bi,wax0,um]
   ·linarith only[g0x0,hk,h.so,ie,h.q.hi,h.cz,un,h.q.hc,h.pay.pos,h.pay.pole.1,wax2,rv,ur,wax1,wax0,h.bi]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[hk,y,h.so,av,h.q.hi,h.cz,h.q.ha,h.q.he.1,h.pay.pos,h.pay.pole.1,g0x0,ur,hs,d0x0,cm,lmu,xmu,uk]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[hk,y,h.so,ie,uv,h.q.hi,h.cz,h.pay.pos,g0x0,ut,d0x0,cm,lmu,xmu,h.bi,d1x0,um]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,g0x0]
     ·linarith only[hk,d2x1,y,h.so,ie,h.q.hi,h.cz,un,h.pay.pos,h.pay.pole.1,g0x0,rv,ur,d1x0,d1x1,xmu,h.bi]
     ·linarith only[d2x0,hk,y,h.so,ie,h.q.hi,h.cz,un,h.pay.pos,h.pay.pole.1,d2x1,rv,ur,d1x0,d1x1,xmu,h.bi]
     ·linarith only[hk,y,h.so,ie,ue,h.q.hi,h.cz,h.q.he.1,h.pay.pos,h.pay.pole.1,ut,d2x1,d1x0,d0x0,cm,xmu,h.bi]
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
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·linarith only[wax0,high.eq,h.so,ie,av,hw,la,h.b0,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pos,h.pay.pole.1,hg,h.q.hX,wax2]
   ·linarith only[wax0,high.eq,h.so,av,la,h.q.hL,h.q.hi,h.b0,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,h.pay.pole.1,hg,h.q.hX,wax1]
   ·linarith only[wax0,high.eq,h.so,av,la,wax2,h.q.hi,h.b0,h.cz,wax1,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,h.pay.pole.1,hg,wax3]
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·linarith only[wax0,high.eq,h.so,ie,av,h.q.hL,h.b0,h.cz,wax1,h.q.hv.1,un,h.q.hc,h.pay.pos,h.pay.pole.1,hg,wax2,d0x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·exfalso;linarith only[d2x0,d3x0,d1x0]
       ·linarith only[wax0,g0x0,h.so,ie,h.q.hL,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,h.pay.pos,wax2,d0x0,d3x0,h.bi,d1x0]
      ·linarith only[wax0,g0x0,high.eq,ie,h.q.hL,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,h.pay.pos,h.pay.pole.1,wax2,d0x0,h.bi,d2x0,d1x0]
      ·linarith only[wax0,high.eq,h.so,ie,h.q.hL,h.q.hi,h.b0,h.cz,wax1,h.q.he.1,h.q.hc,h.pay.pos,h.pay.pole.1,d2x1,hg,wax2,d1x0]
      ·linarith only[wax0,high.eq,h.pay.floor,h.so,h.q.hv.2,h.q.hL,h.b0,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pole.1,hg,wax2,d2x2,d1x0,h.q.he.2]
     ·linarith only[wax0,high.eq,h.so,uv,h.q.hL,h.q.hi,h.b0,h.cz,wax1,h.q.he.1,h.q.hc,h.pay.pos,d1x1,hg,d1x2,wax2,um]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
      ·rcases splitGap53 h.modT (by decide) (87) with d3x0|d3x0
       ·rcases step53 r (170) with d4x0|d4x0
        ·exfalso;linarith only[lm,h.q.hv.2,ie,h.q.hv.1,h.q.ha,hg,d4x0]
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases step53 a (0) with d7x0|d7x0
           ·linarith only[wax0,g0x0,high.eq,d4x0,h.q.hi,h.cz,wax1,h.q.hc,h.q.hX,wax2,d1x1,d2x0,d3x0,h.bi,d7x0,d5x0,d6x0]
           ·linarith only[wax0,g0x0,high.eq,lm,d7x0,d4x0,h.cz,wax1,h.q.hc,h.q.hX,wax2,d1x1,d2x0,d3x0,h.bi,d5x0,d6x0]
          ·exfalso;linarith only[lm,h.q.hv.2,h.q.hv.1,hg,d6x2,d2x0,h.q.he.2]
         ·exfalso;linarith only[d0x0,d5x4]
       ·rcases step53 r (170) with d4x0|d4x0
        ·exfalso;linarith only[lm,h.q.hv.2,ie,h.q.hv.1,h.q.ha,hg,d4x0]
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases step53 T (355) with d7x0|d7x0
           ·rcases splitGap53 h.modT (by decide) (88) with d8x0|d8x0
            ·rcases step53 p (286) with d9x0|d9x0
             ·rcases step53 b (0) with d10x0|d10x0
              ·linarith only[wax0,g0x0,high.eq,lm,d4x0,h.cz,wax1,h.q.hc,h.q.hX,wax2,d1x1,d2x0,d8x0,d10x0,d5x0,d6x0,d9x0]
              ·linarith only[wax0,g0x0,high.eq,lm,d10x0,d4x0,h.cz,wax1,h.q.hc,h.q.hX,wax2,d1x1,d2x0,d8x0,h.bi,d5x0,d6x0]
             ·rcases step53 b (0) with d10x0|d10x0
              ·linarith only[wax0,g0x0,high.eq,lm,h.pay.floor,d4x0,d9x0,h.cz,wax1,h.q.hc,h.q.hX,wax2,d3x0,d2x0,d10x0,d5x0,d6x0]
              ·linarith only[wax0,g0x0,high.eq,lm,d10x0,d4x0,d9x0,h.cz,wax1,h.q.hc,h.q.hX,wax2,d3x0,d2x0,h.bi,d5x0,d6x0]
            ·exfalso;linarith only[un,d8x0,d7x0]
           ·rcases step53 k (212) with d8x0|d8x0
            ·exfalso;linarith only[wax0,g0x0,high.eq,lm,h.q.hv.2,ie,h.q.hv.1,d8x0]
            ·rcases step53 p (283) with d9x0|d9x0
             ·linarith only[wax0,g0x0,high.eq,h.pay.floor,d4x0,d8x0,d7x0,h.cz,wax1,h.q.hc,h.q.hX,wax2,d2x0,h.bi,d5x0,d6x0,d9x0]
             ·linarith only[wax0,g0x0,high.eq,lm,h.pay.floor,d4x0,d9x0,d7x0,h.cz,wax1,h.q.hc,h.q.hX,wax2,d2x0,h.bi,d5x0,d6x0]
          ·exfalso;linarith only[lm,h.q.hv.2,h.q.hv.1,hg,d6x2,d2x0,h.q.he.2]
         ·exfalso;linarith only[un,d3x0,d5x4]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 p (304) with d4x0|d4x0
        ·rcases step53 T (340) with d5x0|d5x0
         ·rcases step53 k (213) with d6x0|d6x0
          ·exfalso;linarith only[wax0,high.eq,g0x0,lm,ie,h.q.hv.1,un,high.w5,d1x1,d6x0,d4x0,d5x0]
          ·linarith only[wax0,g0x0,high.eq,h.pay.floor,d6x0,ie,h.cz,wax1,h.q.hc,h.q.hX,wax2,high.w5,d1x1,h.bi,d3x0,d4x0,d5x0]
         ·rcases step53 k (213) with d6x0|d6x0
          ·linarith only[wax0,g0x0,high.eq,h.pay.floor,ie,h.cz,wax1,h.q.hv.1,h.q.hc,h.q.hX,wax2,d2x0,high.w5,d1x1,h.bi,d6x0,d3x0]
          ·linarith only[wax0,g0x0,high.eq,h.pay.floor,d6x0,ie,h.cz,wax1,h.q.hv.1,h.q.hc,h.q.hX,wax2,d2x0,d1x1,h.bi,d3x0,d4x0]
        ·rcases step53 k (213) with d5x0|d5x0
         ·linarith only[wax0,g0x0,high.eq,d4x0,ie,h.cz,wax1,h.q.hv.1,h.q.hc,h.q.hX,wax2,d2x0,high.w5,d1x1,h.bi,d5x0,d3x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
          ·linarith only[wax0,g0x0,high.eq,h.pay.floor,ie,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,h.q.hX,wax2,d2x0,d1x1,d6x0,h.bi,ay,d3x0]
          ·rcases step53 T (347) with d7x0|d7x0
           ·linarith only[wax0,g0x0,high.eq,d5x0,ie,h.q.hi,h.cz,wax1,h.q.hc,h.q.hX,wax2,d6x0,d2x0,d1x1,ya,h.bi,d3x0,d7x0]
           ·linarith only[wax0,g0x0,high.eq,h.pay.floor,d5x0,d7x0,ie,h.q.hi,h.cz,wax1,h.q.hc,h.q.hX,wax2,d6x0,d2x0,ya,h.bi,d3x0]
       ·rcases step53 k (213) with d4x0|d4x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
         ·exfalso;linarith only[wax0,g0x0,high.eq,lm,ie,h.q.hv.1,d2x0,d5x0,d4x0,ay]
         ·rcases step53 r (172) with d6x0|d6x0
          ·exfalso;linarith only[lm,ie,h.q.hv.1,hg,d5x0,d2x0,ya,d6x0]
          ·linarith only[wax0,g0x0,high.eq,h.pay.floor,d6x0,ie,h.cz,wax1,h.q.hv.1,h.q.hc,h.q.hX,wax2,high.w5,d1x1,h.bi,d4x0,um]
        ·rcases step53 r (172) with d5x0|d5x0
         ·exfalso;linarith only[wax0,high.eq,d4x0,hg,d3x2,d5x0]
         ·rcases splitGap53 h.q.hp (by decide) (86) with d6x0|d6x0
          ·linarith only[wax0,g0x0,high.eq,h.pay.floor,d5x0,d4x0,uv,h.q.hi,h.cz,wax1,h.q.hc,d3x0,h.q.hX,wax2,d1x1,d6x0,h.bi]
          ·linarith only[wax0,g0x0,high.eq,h.pay.floor,d4x0,uv,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,d3x0,h.q.hX,wax2,d6x0,d1x1,h.bi]
    ·rcases splitGap53 h.q.hp (by decide) (85) with d1x0|d1x0
     ·rcases step53 r (170) with d2x0|d2x0
      ·exfalso;linarith only[high.eq,lm,h.q.hv.2,d0x1,h.q.hv.1,h.q.ha,hg,d2x0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 p (798) with d4x0|d4x0
        ·exfalso;linarith only[wax0,g0x0,high.eq,h.q.hv.2,d0x1,h.q.hv.1,d0x3,d1x0,h.q.he.2,d4x0]
        ·rcases step53 k (213) with d5x0|d5x0
         ·linarith only[wax0,g0x0,high.eq,d2x0,d4x0,h.cz,wax1,h.q.hc,h.q.hX,wax2,ut,d0x2,d1x0,h.bi,d3x0,d5x0,d0x0]
         ·linarith only[g0x0,d2x0,d5x0,h.q.hi,h.cz,wax1,h.q.ha,h.q.hc,h.q.hX,wax2,ut,d0x3,d1x0,h.bi,d3x0,d0x0]
       ·exfalso;linarith only[d3x0,high.eq,d3x1,h.q.hv.2,hg,d1x0,h.q.he.2,high.w2]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exfalso;linarith only[d3x0,d0x0]
       ·linarith only[wax0,g0x0,high.eq,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,h.q.hX,wax2,d1x0,ut,d0x3,h.bi,d3x0,d2x0,d0x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·exfalso;linarith only[d3x1,d4x0,ay]
        ·rcases step53 p (829) with d5x0|d5x0
         ·linarith only[wax0,g0x0,high.eq,ie,d0x1,h.cz,wax1,h.q.hc,h.q.hX,wax2,d1x0,ut,d3x3,h.bi,d2x0,d5x0,d0x0]
         ·linarith only[wax0,g0x0,high.eq,d5x0,d0x1,h.q.hi,h.cz,wax1,h.q.he.1,h.q.hc,d3x1,h.q.hX,wax2,ut,h.bi,d2x0,d0x0]
       ·linarith only[wax0,g0x0,high.eq,d0x1,h.q.hi,h.cz,wax1,h.q.hc,h.q.hX,wax2,d1x0,ut,d3x2,d3x3,h.bi,d2x0,d0x0]
      ·linarith only[wax0,g0x0,high.eq,d2x1,d2x0,ie,h.q.hi,h.cz,wax1,h.q.hc,h.pay.pole.1,h.q.hX,wax2,d1x0,d0x3,h.bi,d2x5]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (213) with d2x0|d2x0
      ·exfalso;linarith only[wax0,g0x0,high.eq,lm,d0x1,d1x0,d2x0,h.q.he.2]
      ·linarith only[wax0,high.eq,d2x0,h.q.hi,h.cz,wax1,h.q.ha,h.q.hc,hg,h.q.hX,wax2,ut,d0x2,d0x3,h.bi,d1x0,d0x0]
     ·exfalso;linarith only[d1x0,d1x1,h.q.hi,d0x2,h.q.he.2,high.w2]
    ·linarith only[wax0,g0x0,high.eq,lm,ie,h.cz,wax1,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hX,wax2,ut,d0x1,d0x3,h.bi,d0x0]
    ·linarith only[wax0,g0x0,high.eq,lm,ie,h.cz,wax1,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hX,wax2,ut,d0x1,d0x3,h.bi,d0x0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[g0x0,high.eq,lm,h.pay.floor,ie,av,h.q.hL,h.cz,h.q.ha,h.q.he.1,h.q.hc,h.pay.pole.1,h.q.hX,wax1,wax0,h.bi,high.w2]
    ·linarith only[g0x0,high.eq,lm,h.pay.floor,ie,av,h.q.hL,h.cz,h.q.ha,h.q.he.1,h.q.hc,h.pay.pole.1,h.q.hX,wax1,ge8,h.bi,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g0x0,high.eq,g0x1,lm,ie,av,la,h.q.hL,h.q.hi,h.b0,h.cz,h.q.ha,h.q.he.1,h.pay.pos,h.pay.pole.1,h.q.hX,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g0x0,high.eq,lm,ie,av,la,h.q.hL,h.q.hi,h.b0,h.cz,h.q.ha,h.q.he.1,h.pay.pos,h.pay.pole.1,h.q.hX,y,g0x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.eq,lm,ie,av,la,h.q.hL,h.q.hi,h.b0,h.cz,un,h.q.he.1,h.pay.pos,h.pay.pole.1,h.q.hX,y,g0x0,g0x1]
theorem cashG64x68p1667fda45c:MixRules62 .skip 64 ⟨1747436726,1171217687,-1699319872,334145618,1011505502,-1345635119,-421231938,0,132257242,1157177304,27401399,39453846,-381251092,100,0,38859892,29408602⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[z0x0,ezr,erz,ue,h.pay.pole.1,h.cz,z0x2,z0x3,h.q.hv.1,un,h.q.hc,h.pay.pos,h.bi,uk]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[z0x0,d1x0,h.q.hv.2,erz,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,h.pay.pos,h.q.hX,z0x1,ut,az,h.bi,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exfalso;linarith only[d2x0,d0x0]
     ·linarith only[z0x0,ezr,ez,uv,h.q.hi,h.pay.pole.1,h.cz,un,h.q.hc,h.q.hX,z0x1,d1x0,h.bi,h.limit,d2x1]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d0x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·linarith only[z0x0,ez,d2x2,erz,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0,d3x0]
      ·linarith only[z0x0,ez,erz,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,d3x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,d2x2,erz,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0]
      ·linarith only[z0x0,h.q.hv.2,erz,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d0x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·linarith only[z0x0,ezr,h.q.hi,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hr,un,h.q.hc,h.q.hX,z0x1,d2x3,h.bi,d3x0,hz.hw]
      ·linarith only[z0x0,ez,erz,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
      ·linarith only[z0x0,ezr,h.q.hv.2,erz,d3x0,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,h.q.hX,z0x1,h.bi,h.limit]
      ·linarith only[z0x0,ezr,h.q.hv.2,erz,d3x0,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,h.q.hX,z0x1,d2x3,h.bi]
      ·linarith only[z0x0,ezr,h.q.hv.2,erz,d3x0,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,h.q.hX,z0x1,h.bi,h.limit]
      ·linarith only[z0x0,h.q.hv.2,erz,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
     ·linarith only[z0x0,ez,h.q.hv.2,d2x2,erz,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d0x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d0x0]
         ·exfalso;linarith only[d2x1,d6x0]
         ·linarith only[z0x0,erz,d5x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0,d6x0,d3x0]
         ·linarith only[z0x0,h.q.hv.2,erz,d6x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
         ·linarith only[z0x0,h.q.hv.2,erz,d6x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,d3x0,re]
         ·linarith only[z0x0,h.q.hv.2,erz,d6x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0]
         ·linarith only[z0x0,h.q.hv.2,erz,d6x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
         ·linarith only[z0x0,h.q.hv.2,erz,d6x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d0x0]
         ·exfalso;linarith only[d2x1,d6x0]
         ·linarith only[z0x0,erz,d5x1,d5x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,d6x0,d3x0,re]
         ·linarith only[z0x0,h.q.hv.2,erz,d6x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
         ·linarith only[z0x0,ez,erz,d6x1,d6x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,d3x0]
         ·linarith only[z0x0,ez,erz,d6x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0,d3x0,hz.hw]
         ·linarith only[z0x0,ez,erz,d6x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,d3x0,hz.hw]
         ·linarith only[z0x0,ez,erz,d6x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,d3x0,hz.hw]
        ·linarith only[z0x0,ez,erz,d5x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0,d3x0,hz.hw]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d0x0]
         ·exfalso;linarith only[d2x1,d6x0]
         ·linarith only[z0x0,erz,d5x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0,d6x0,d3x0,re]
         ·linarith only[z0x0,h.q.hv.2,erz,d6x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
         ·linarith only[z0x0,ez,erz,d6x1,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,d3x0,hz.hw]
         ·linarith only[z0x0,ez,erz,d6x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0,d3x0,hz.hw]
         ·linarith only[z0x0,ez,erz,d6x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,d3x0,hz.hw]
         ·linarith only[z0x0,ez,erz,d6x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,d3x0,hz.hw]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d0x0]
         ·exfalso;linarith only[d2x1,d6x0]
         ·linarith only[z0x0,erz,d5x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0,d6x0,d3x0,re]
         ·linarith only[z0x0,h.q.hv.2,erz,d6x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
         ·linarith only[z0x0,ez,erz,d6x1,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,d3x0,hz.hw]
         ·linarith only[z0x0,h.q.hv.2,erz,d6x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0]
         ·linarith only[z0x0,ez,erz,d6x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,d3x0,hz.hw]
         ·linarith only[z0x0,ez,erz,d6x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,d3x0,hz.hw]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d0x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[z0x0,d5x0,h.q.hi,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,d3x0,re,d4x0]
        ·linarith only[z0x0,ue,d5x1,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,d3x0,re,d4x0]
        ·linarith only[z0x0,ue,d5x0,h.pay.pole.1,h.cz,h.q.ha,h.q.hr,un,h.q.hc,h.q.hX,z0x1,h.bi,d3x0,re,d4x0]
        ·linarith only[z0x0,ue,d5x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,d3x0,re,d4x0]
        ·linarith only[z0x0,ue,d5x0,h.pay.pole.1,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,h.limit,d3x0,re,d4x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[z0x0,d3x1,d3x0,ve,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,vr,h.q.hX,z0x1,d1x0,d2x3,h.bi,d3x5]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d0x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·linarith only[z0x0,ezr,erz,d3x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0,d4x0,re]
       ·linarith only[z0x0,h.q.hv.2,erz,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,ez,erz,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,ez,erz,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0]
       ·linarith only[z0x0,ez,erz,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,ez,erz,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·linarith only[z0x0,ezr,erz,d3x1,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0,d4x0,re]
       ·linarith only[z0x0,ez,erz,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,hz.hw]
       ·linarith only[z0x0,h.q.hv.2,erz,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0,hz.hw]
       ·linarith only[z0x0,h.q.hv.2,erz,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,hz.hw]
       ·linarith only[z0x0,h.q.hv.2,erz,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,hz.hw]
      ·linarith only[z0x0,h.q.hv.2,erz,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0,hz.hw]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·linarith only[z0x0,ezr,erz,d3x0,h.pay.pole.1,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d4x0,re]
       ·linarith only[z0x0,ez,erz,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,hz.hw]
       ·linarith only[z0x0,h.q.hv.2,erz,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0,hz.hw]
       ·linarith only[z0x0,h.q.hv.2,erz,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,hz.hw]
       ·linarith only[z0x0,h.q.hv.2,erz,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,hz.hw]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·linarith only[z0x0,ezr,erz,d3x0,h.cz,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0,d4x0,re]
       ·linarith only[z0x0,ez,erz,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit]
       ·linarith only[z0x0,h.q.hv.2,erz,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,hz.hw]
       ·linarith only[z0x0,ez,erz,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d2x3,h.bi,d0x0]
       ·linarith only[z0x0,h.q.hv.2,erz,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,hz.hw]
       ·linarith only[z0x0,h.q.hv.2,erz,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,h.bi,d0x0,h.limit,hz.hw]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[z0x0,h.pay.floor,ezr,h.q.hv.2,av,erz,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,d1x1,h.bi]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[z0x0,ezr,ez,h.q.hv.2,uv,h.cz,h.q.hc,h.q.hX,z0x1,ut,rb,h.bi,d0x0,h.limit,d1x1]
    ·linarith only[z0x0,h.q.hv.2,erz,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d0x0,h.limit]
    ·linarith only[z0x0,ezr,ez,h.q.hv.2,erz,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.hc,h.q.hX,z0x1,d1x3,h.bi,h.limit]
    ·linarith only[z0x0,ez,h.q.hv.2,d1x2,erz,h.cz,h.q.hv.1,h.q.hr,h.q.hc,h.q.hX,z0x1,ut,d1x3,h.bi,d0x0]
    ·linarith only[z0x0,ezr,ez,uv,h.q.hi,h.pay.pole.1,h.cz,un,h.q.hc,h.q.hX,z0x1,rb,d1x3,h.bi,h.limit]
    ·linarith only[z0x0,ezr,ez,erz,h.q.hi,h.pay.pole.1,h.cz,un,h.q.hc,h.q.hX,z0x1,d1x3,h.bi,h.limit,h.q.he.2]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[z0x0,h.pay.floor,ezr,h.q.hv.2,av,erz,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,h.q.hX,z0x1,d1x1,h.bi]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.he.1,z0x0,az,hz.hw]
   ·linarith only[h.pay.floor,ezr,ez,d0x1,erz,h.cz,h.q.hv.1,h.q.hr,h.q.hc,z0x1,h.q.hX,z0x0,az,h.bi,hz.hw]
   ·linarith only[ezr,ez,av,erz,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,z0x1,h.q.hX,ut,z0x0,d0x0,az,h.bi]
  ·linarith only[ez,kwz,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,h.q.hX,kz,ut,z0x1,z0x0,h.bi,uk]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[z0x1,h.so,h.q.hv.2,uv,h.q.hi,h.pay.pole.1,h.cz,h.pay.pos,hg,h.q.hX,d0x0,cm,h.bi,uk,h.q.he.2]
   ·linarith only[z0x1,d0x0,h.so,av,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.pay.pos,hg,h.q.hX,z0x0,cm,h.bi,h.q.he.2]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·linarith only[z0x0,her,h.so,ie,uv,h.q.hi,h.cz,d0x0,h.pay.pos,z0x1,ut,cm,h.bi,gr,um]
   ·linarith only[z0x0,h.so,ie,uv,h.q.hi,h.pay.pole.1,h.cz,h.pay.pos,z0x1,h.q.hX,d0x0,cm,h.bi,gr,h.q.he.2]
  ·linarith only[her,ie,uv,h.q.hi,h.cz,h.pay.pos,hg,h.q.hX,z0x0,ut,z0x2,cm,h.bi,gr,ef]
  ·linarith only[h.pay.floor,her,ie,av,uv,h.q.hi,h.pay.pole.1,h.cz,h.q.hX,z0x2,z0x0,cm,h.bi,gr,h.q.he.2,hw]
  ·linarith only[h.pay.floor,her,ie,av,uv,h.q.hi,h.pay.pole.1,h.cz,z0x1,h.q.hX,z0x0,cm,h.bi,gr,h.q.he.2,hw]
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
    ·linarith only[h.so,av,hX,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax1,hs,d0x0,h.bi,wax0,h.q.he.2]
    ·linarith only[hk,h.so,h.q.hv.2,uv,hX,h.cz,h.q.hc,h.pay.pos,hg,wax1,ut,hs,d0x0,h.bi,wax0,h.q.he.2]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.so,av,h.q.hi,h.pay.pole.1,h.cz,wax2,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax3,hs,d0x0,h.bi,wax0,h.q.he.2]
    ·linarith only[hk,h.so,h.q.hv.2,uv,h.cz,wax2,h.q.hc,h.pay.pos,hg,wax3,ut,hs,d0x0,h.bi,wax0,h.q.he.2]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.so,av,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax2,hs,d0x0,wax3,h.bi,wax0,h.q.he.2]
    ·linarith only[hk,h.so,h.q.hv.2,uv,h.cz,h.q.hc,h.pay.pos,hg,wax2,ut,hs,wax3,d0x0,h.bi,wax0,h.q.he.2]
   ·linarith only[g0x0,h.so,ue,h.q.hi,h.pay.pole.1,h.cz,un,h.q.hc,h.pay.pos,rv,ur,wax1,hs,wax2,h.bi]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[y,h.so,av,hX,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.pay.pos,g0x0,hs,d0x0,cm,xmu,h.bi,h.q.he.2]
   ·linarith only[y,h.so,ie,uv,ue,h.q.hi,h.cz,h.pay.pos,g0x0,rv,ut,hs,d0x0,cm,xmu,h.bi]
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
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·linarith only[wax0,high.eq,h.so,av,hw,la,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,h.q.hX,wax2]
   ·rcases step53 r (57) with d0x0|d0x0
    ·linarith only[wax0,high.eq,h.so,av,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,h.q.hX,wax1,d0x0,h.q.he.2]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (28) with d3x0|d3x0
       ·exfalso;linarith only[d0x0,d3x0,h.q.he.2]
       ·linarith only[wax0,g0x0,d0x0,h.so,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,h.q.hX,wax1,d3x0,h.bi,d1x0,d2x0]
      ·linarith only[wax0,high.eq,h.so,h.q.hi,h.cz,h.q.hc,h.pay.pos,d2x1,d2x2,hg,h.q.hX,wax1,h.bi,d1x0,um,h.q.he.2]
     ·linarith only[wax0,d1x1,d1x0,high.eq,h.so,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,hg,h.q.hX,wax1,h.bi,d1x5,h.q.he.2]
   ·rcases splitGap53 h.q.hp (by decide) (25) with d0x0|d0x0
    ·rcases step53 k (37) with d1x0|d1x0
     ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.ha,hg,d1x0]
     ·linarith only[wax0,high.eq,d1x0,av,la,wax2,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax3,d0x0]
    ·linarith only[wax0,g0x0,high.eq,h.so,ie,av,wax2,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.pay.pos,wax3,d0x0,ut,h.bi]
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 r (44) with d1x0|d1x0
     ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.ha,hg,d1x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[wax0,high.eq,d1x0,la,yn,h.q.hi,h.b0,h.pay.pole.1,h.cz,wax1,h.q.hc,h.pay.pos,hg,wax2,ya,d0x0,d2x0]
      ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,h.b0,h.q.hv.1,d2x2,hg,d0x0,h.q.he.2]
    ·linarith only[wax0,g0x0,high.eq,h.so,ie,av,h.q.hi,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pos,wax2,d0x0,ut,h.bi]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (20) with d3x0|d3x0
        ·exfalso;linarith only[lm,h.q.hv.2,h.q.hv.1,h.q.ha,hg,d3x0,h.q.he.2]
        ·rcases splitGap53 h.modT (by decide) (55) with d4x0|d4x0
         ·rcases step53 w (85) with d5x0|d5x0
          ·linarith only[high.eq,av,h.q.hi,h.cz,h.q.ha,h.q.hc,hg,h.q.hX,y7,wax0,d1x1,d4x0,h.bi,d2x0,h.q.he.2,d5x0]
          ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
           ·rcases step53 b (0) with d7x0|d7x0
            ·rcases step53 T (213) with d8x0|d8x0
             ·rcases splitGap53 h.q.hp (by decide) (21) with d9x0|d9x0
              ·linarith only[g0x0,high.eq,lm,d5x0,ie,h.cz,h.q.hc,h.q.hX,y7,wax0,d1x1,d9x0,d7x0,d8x0,d2x0,d6x0]
              ·rcases step53 p (176) with d10x0|d10x0
               ·rcases step53 T (212) with d11x0|d11x0
                ·linarith only[g0x0,high.eq,lm,h.pay.floor,ie,h.cz,h.q.hc,h.q.hX,y7,wax0,d1x1,d7x0,d11x0,d2x0,d6x0,d10x0]
                ·rcases step53 k (69) with d12x0|d12x0
                 ·exfalso;linarith only[high.eq,g0x0,lm,ie,h.q.hv.1,un,high.w5,wax0,d1x1,d12x0,d10x0,d8x0]
                 ·linarith only[eq7,g0x0,high.eq,h.pay.floor,d12x0,ie,h.cz,h.q.hc,h.q.hX,y7,d1x1,d7x0,d8x0,d2x0,d6x0,d10x0]
               ·rcases step53 k (69) with d11x0|d11x0
                ·linarith only[g0x0,high.eq,d10x0,ie,h.cz,h.q.hv.1,h.q.hc,h.q.hX,y7,d9x0,high.w5,wax0,d1x1,d7x0,d11x0,d6x0]
                ·linarith only[eq7,g0x0,high.eq,d11x0,h.q.hi,h.cz,h.q.he.1,h.q.hc,h.q.hX,y7,d9x0,d1x1,d7x0,d8x0,d2x0,d6x0]
             ·rcases splitGap53 h.modT (by decide) (53) with d9x0|d9x0
              ·exfalso;linarith only[d8x0,d9x0,d6x0]
              ·rcases splitGap53 h.q.hp (by decide) (21) with d10x0|d10x0
               ·linarith only[g0x0,high.eq,lm,d5x0,ie,h.cz,h.q.hc,h.q.hX,y7,wax0,d1x1,d4x0,d10x0,d7x0,d2x0,d6x0]
               ·linarith only[g0x0,high.eq,lm,h.pay.floor,ie,h.cz,h.q.he.1,h.q.hc,h.q.hX,y7,d10x0,d9x0,wax0,d7x0,d2x0,d6x0]
            ·linarith only[g0x0,high.eq,lm,d7x0,ie,h.cz,h.q.hc,h.q.hX,y7,d3x0,wax0,d1x1,d4x0,h.bi,d2x0,d6x0]
           ·rcases step53 b (0) with d7x0|d7x0
            ·rcases step53 k (69) with d8x0|d8x0
             ·rcases step53 e (0) with d9x0|d9x0
              ·exfalso;linarith only[high.eq,g0x0,lm,ie,h.q.hv.1,wax0,d8x0,d9x0]
              ·linarith only[g0x0,high.eq,lm,d9x0,h.cz,h.q.hc,d6x2,h.q.hX,y7,wax0,d1x1,d4x0,d7x0,d2x0,d8x0,um]
             ·linarith only[eq7,g0x0,high.eq,h.pay.floor,d8x0,h.q.hi,h.cz,h.q.hc,d6x2,h.q.hX,y7,d1x1,d7x0,d2x0,um,h.q.he.2]
            ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
             ·exfalso;linarith only[lm,h.q.hv.2,h.q.hv.1,d6x2,hg,d8x0,h.q.he.2]
             ·linarith only[g0x0,high.eq,d7x0,ie,h.cz,h.q.hc,h.q.hX,y7,d8x0,high.w5,wax0,d1x1,d4x0,h.bi,d2x0,um]
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·rcases step53 a (0) with d6x0|d6x0
           ·rcases step53 r (42) with d7x0|d7x0
            ·exfalso;linarith only[lm,ie,h.q.hv.1,h.q.ha,hg,d3x0,d7x0]
            ·linarith only[g0x0,high.eq,h.pay.floor,d7x0,h.q.hi,h.cz,h.q.hc,h.q.hX,y7,d4x0,wax0,h.bi,d6x0,d2x0,d5x0,h.q.he.2]
           ·rcases splitGap53 h.modT (by decide) (56) with d7x0|d7x0
            ·rcases step53 b (0) with d8x0|d8x0
             ·rcases step53 i (0) with d9x0|d9x0
              ·rcases splitGap53 h.q.hp (by decide) (21) with d10x0|d10x0
               ·exfalso;linarith only[lm,d6x0,hg,d10x0,d9x0,h.q.he.2]
               ·linarith only[g0x0,high.eq,lm,h.pay.floor,h.cz,h.q.he.1,h.q.hc,h.q.hX,y7,d10x0,d4x0,wax0,d9x0,d8x0,d2x0,d5x0]
              ·linarith only[g0x0,high.eq,lm,d9x0,ie,h.cz,h.q.hc,h.q.hX,y7,d3x0,wax0,d1x1,d7x0,d8x0,d2x0,d5x0]
             ·rcases step53 p (155) with d9x0|d9x0
              ·rcases step53 a (1) with d10x0|d10x0
               ·exfalso;linarith only[g0x0,high.eq,d8x0,ie,h.q.hv.1,un,d3x0,wax0,d1x1,d7x0,h.bi,d10x0,d9x0]
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d11x0|d11x0
                ·exfalso;linarith only[d10x0,d11x0,ay]
                ·rcases step53 k (68) with d12x0|d12x0
                 ·exfalso;linarith only[high.eq,g0x0,lm,h.q.hv.2,ie,h.q.hv.1,wax0,d12x0]
                 ·linarith only[eq7,g0x0,high.eq,d8x0,d12x0,ie,h.cz,h.q.hc,h.q.hX,y7,d1x1,d7x0,h.bi,d2x0,d5x0,d9x0]
              ·rcases step53 k (68) with d10x0|d10x0
               ·exfalso;linarith only[high.eq,g0x0,lm,h.q.hv.2,ie,h.q.hv.1,wax0,d10x0]
               ·linarith only[eq7,g0x0,d8x0,d6x0,d10x0,h.cz,h.q.hc,h.q.hX,y7,d3x0,d1x1,d7x0,h.bi,d2x0,d5x0,h.q.he.2]
            ·rcases step53 k (68) with d8x0|d8x0
             ·exfalso;linarith only[high.eq,g0x0,lm,h.q.hv.2,ie,h.q.hv.1,wax0,d8x0]
             ·rcases step53 p (155) with d9x0|d9x0
              ·rcases step53 b (0) with d10x0|d10x0
               ·linarith only[eq7,g0x0,high.eq,h.pay.floor,d6x0,d8x0,h.cz,h.q.hc,h.q.hX,y7,d7x0,d10x0,d2x0,d5x0,h.q.he.2,d9x0]
               ·rcases step53 T (231) with d11x0|d11x0
                ·rcases splitGap53 h.modT (by decide) (57) with d12x0|d12x0
                 ·linarith only[eq7,g0x0,high.eq,d10x0,d8x0,ie,h.cz,h.q.hc,h.q.hX,y7,d1x1,d12x0,h.bi,d2x0,d5x0,d9x0]
                 ·exfalso;linarith only[un,d12x0,d11x0]
                ·linarith only[eq7,g0x0,h.pay.floor,d10x0,d6x0,d11x0,d8x0,ie,h.cz,h.q.hc,h.q.hX,y7,d3x0,h.bi,d2x0,d5x0]
              ·rcases step53 b (0) with d10x0|d10x0
               ·linarith only[g0x0,high.eq,lm,h.pay.floor,d6x0,d8x0,ie,h.cz,h.q.hc,h.q.hX,y7,d7x0,wax0,d10x0,d2x0,d5x0]
               ·linarith only[eq7,g0x0,d10x0,d6x0,d9x0,d8x0,ie,h.cz,h.q.hc,h.q.hX,y7,d3x0,d1x1,h.bi,d2x0,d5x0]
          ·rcases splitGap53 h.q.hp (by decide) (21) with d6x0|d6x0
           ·exfalso;linarith only[lm,h.q.hv.2,h.q.hv.1,d5x2,hg,d6x0,h.q.he.2]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
            ·rcases step53 k (69) with d8x0|d8x0
             ·exfalso;linarith only[high.eq,g0x0,lm,ie,h.q.hv.1,d6x0,wax0,d7x0,d8x0,ay]
             ·linarith only[eq7,g0x0,high.eq,h.pay.floor,d8x0,h.q.hi,h.cz,h.q.hc,d5x2,h.q.hX,y7,d6x0,d4x0,h.bi,d2x0,um]
            ·rcases step53 r (44) with d8x0|d8x0
             ·exfalso;linarith only[lm,ie,h.q.hv.1,hg,d7x0,d6x0,ya,d8x0]
             ·linarith only[g0x0,high.eq,h.pay.floor,d8x0,ie,h.cz,h.q.hc,h.q.hX,y7,d4x0,high.w5,wax0,d1x1,h.bi,d2x0,um]
       ·exfalso;linarith only[d0x0,d2x4]
     ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
      ·exfalso;linarith only[lm,h.q.hv.2,h.q.hv.1,h.q.ha,hg,d1x0,h.q.he.2]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 r (42) with d3x0|d3x0
        ·exfalso;linarith only[high.eq,d0x1,h.q.ha,hg,d1x0,d3x0]
        ·rcases step53 e (0) with d4x0|d4x0
         ·linarith only[g0x0,high.eq,d3x0,d0x1,h.q.hi,h.cz,h.q.hc,h.q.hX,y7,ut,wax0,d0x3,h.bi,d0x0,d2x0,d4x0]
         ·rcases step53 p (478) with d5x0|d5x0
          ·linarith only[g0x0,high.eq,h.q.hv.2,d0x1,h.cz,h.q.hv.1,h.q.hc,h.q.hX,y7,ut,wax0,d0x3,h.bi,d0x0,h.q.he.2,d5x0]
          ·rcases step53 k (69) with d6x0|d6x0
           ·linarith only[g0x0,high.eq,d4x0,d3x0,d5x0,h.cz,h.q.hc,h.q.hX,y7,ut,wax0,d0x2,h.bi,d0x0,d2x0,d6x0]
           ·linarith only[g0x0,high.eq,d4x0,d3x0,d6x0,h.q.hi,h.cz,h.q.hc,h.q.hX,y7,ut,d0x2,d0x3,h.bi,d0x0,d2x0]
       ·linarith only[g0x0,d2x1,d2x0,high.eq,h.q.hv.2,h.pay.pole.1,h.cz,h.q.hc,h.q.hX,y7,wax0,d0x3,h.bi,d2x5,h.q.he.2,high.w2]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 b (0) with d2x0|d2x0
       ·rcases step53 i (0) with d3x0|d3x0
        ·rcases step53 k (69) with d4x0|d4x0
         ·exfalso;linarith only[high.eq,g0x0,lm,d0x1,wax0,d3x0,d1x0,d4x0]
         ·linarith only[eq7,g0x0,high.eq,d4x0,h.q.hi,h.cz,h.q.ha,h.q.hc,h.q.hX,y7,ut,d0x3,d2x0,d0x0,d1x0,h.q.he.2]
        ·exfalso;linarith only[d3x0,d0x1,d1x0,h.q.he.2]
       ·exfalso;linarith only[d2x0,d0x1,h.bi,d1x0,h.q.he.2]
      ·exfalso;linarith only[d1x0,d1x1,h.q.hi,d0x2,h.q.he.2,high.w2]
     ·linarith only[g0x0,high.eq,lm,h.q.hv.2,ie,h.cz,h.q.hv.1,h.q.hc,h.q.hX,y7,ut,wax0,d0x1,d0x3,h.bi,d0x0]
     ·linarith only[g0x0,high.eq,lm,ie,h.cz,h.q.hv.1,h.q.hc,h.q.hX,y7,ut,wax0,d0x1,d0x3,h.bi,d0x0,h.q.he.2]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·linarith only[g0x0,high.eq,lm,h.pay.floor,h.q.hv.2,ie,av,uv,h.cz,h.q.hc,wax1,h.q.hX,ge8,d1x1,h.bi,high.w2]
     ·linarith only[g0x0,high.eq,h.q.hv.2,ie,h.cz,h.q.hv.1,h.q.hc,wax1,h.q.hX,ut,ge8,d0x2,d0x3,h.bi,d0x0,high.w2]
     ·linarith only[g0x0,high.eq,h.q.hv.2,uv,h.cz,h.q.hc,wax1,h.q.hX,ut,high.w5,ge8,d0x3,h.bi,d0x0,h.q.he.2,high.w2]
     ·linarith only[g0x0,high.eq,lm,h.q.hv.2,ie,h.cz,h.q.hv.1,h.q.hc,wax1,h.q.hX,ut,ge8,d0x1,d0x3,h.bi,d0x0]
     ·linarith only[g0x0,high.eq,lm,ie,h.cz,h.q.hv.1,h.q.hc,wax1,h.q.hX,ut,ge8,d0x1,d0x3,h.bi,d0x0,h.q.he.2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g0x0,high.eq,g0x1,lm,h.so,av,la,h.q.hi,h.pay.pole.1,h.cz,h.pay.pos,h.q.hX,y,ut,h.bi,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[g0x0,high.eq,h.so,av,la,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.pay.pos,h.q.hX,y,g0x1,d0x0]
   ·linarith only[d0x0,g0x0,lm,h.so,av,la,d0x2,h.q.hi,h.pay.pole.1,h.cz,h.q.hv.1,h.pay.pos,y,g0x1,h.bi,high.w2]
   ·linarith only[g0x0,high.eq,lm,h.pay.floor,ie,av,h.pay.pole.1,h.cz,h.q.hX,y,d0x0,g0x1,ut,h.bi,h.q.he.2,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.eq,lm,h.so,av,la,h.q.hi,h.pay.pole.1,h.cz,h.pay.pos,h.q.hX,y,ut,g0x1,cm,h.bi,high.w2]
theorem cashF128x68p76ca51c093:Rules53 .f 128 ⟨1626599904,1211547583,-1677863760,374482787,1002548850,-1377015637,-110623549,0,237842541,5000,27971726,83603485,-698319815,100,54277718,22125057,13827944⟩:=by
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
  ·linarith only[t0,ezr,h.so,erz,ue,h.q.hi,h.pay.pole.1,h.cz,l0,x0,y0,un,h.q.hc,h.pay.pos,h.bi]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[ezr,ez,h.q.hv.2,h.q.hL,h.cz,h.q.hv.1,h.q.hc,t0,h.q.hX,y0,ut,rb,h.bi,d0x0,h.limit,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d0x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[ezr,d1x2,erz,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.hc,t0,h.q.hX,y0,d1x3,h.bi,d2x0,hz.hw]
     ·linarith only[ez,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
     ·linarith only[ezr,h.q.hv.2,erz,h.q.hL,d2x0,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hr,un,h.q.hc,t0,h.q.hX,y0,h.bi,h.limit]
     ·linarith only[ezr,h.q.hv.2,d1x2,erz,h.q.hL,d2x0,h.pay.pole.1,h.cz,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,hz.hw]
     ·linarith only[ezr,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
     ·linarith only[ezr,h.q.hv.2,erz,h.q.hL,d2x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d0x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d0x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d0x0,d3x0,hz.hw]
       ·linarith only[ezr,erz,h.q.hL,d4x1,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d0x0,d3x0,d2x0]
       ·linarith only[ezr,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d0x0,d3x0,d2x0]
       ·linarith only[ezr,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d0x0,d3x0,d2x0]
       ·linarith only[ezr,erz,h.q.hL,d4x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d0x0,d3x0,d2x0]
      ·linarith only[h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit,hz.hw]
      ·linarith only[h.q.hv.2,erz,h.q.hL,d3x1,d3x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit,d2x0]
      ·linarith only[ezr,h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d0x0,d2x0]
      ·linarith only[h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit,d2x0]
      ·linarith only[h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit,d2x0]
     ·linarith only[ezr,erz,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.hc,t0,h.q.hX,y0,d1x3,h.bi,d2x0,h.q.he.2]
    ·linarith only[ez,d1x2,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d0x0,re]
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exfalso;linarith only[d2x0,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.he.1,t0,az,hz.hw]
     ·exfalso;linarith only[d2x0,d0x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d0x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d0x0,d4x0]
       ·linarith only[ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[ez,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[ezr,ez,erz,h.q.hL,d4x0,h.pay.pole.1,h.cz,un,h.q.he.1,h.q.hc,t0,h.q.hX,y0,d1x3,h.bi,hz.hw]
       ·linarith only[ezr,ez,erz,h.q.hL,d4x0,h.pay.pole.1,h.cz,h.q.hv.1,un,h.q.he.1,h.q.hc,t0,h.q.hX,y0,h.bi,h.limit]
       ·linarith only[ezr,ez,erz,h.q.hL,d4x0,h.pay.pole.1,h.cz,un,h.q.he.1,h.q.hc,t0,h.q.hX,y0,h.bi,h.limit,hz.hw]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[ezr,erz,h.q.hL,d3x1,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,d4x0]
       ·linarith only[ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d0x0,hz.hw]
       ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
      ·linarith only[h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[ezr,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d0x0,d4x0,re]
       ·linarith only[ezr,ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d0x0]
       ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[ezr,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d0x0,d4x0,re]
       ·linarith only[ezr,ez,erz,h.q.hL,d4x0,h.cz,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit,hz.hw]
       ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d0x0]
       ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exfalso;linarith only[d2x0,h.so,h.q.hv.2,h.b0,h.q.hv.1,h.q.he.1,t0,az,hz.hw]
     ·exfalso;linarith only[d2x0,d0x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d0x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d0x0,d4x0]
       ·linarith only[ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[ezr,ez,erz,h.q.hL,d4x0,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hr,un,h.q.hc,t0,h.q.hX,y0,h.bi,h.limit]
       ·linarith only[ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d0x0]
       ·linarith only[ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[ezr,ez,erz,h.q.hL,d4x0,h.pay.pole.1,h.cz,un,h.q.he.1,h.q.hc,t0,h.q.hX,y0,h.bi,h.limit,hz.hw]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[ezr,erz,h.q.hL,d3x1,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d4x0]
       ·linarith only[ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d0x0,hz.hw]
       ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
      ·linarith only[h.q.hv.2,erz,h.q.hL,d3x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[ezr,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d0x0,d4x0,re]
       ·linarith only[ez,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d0x0]
       ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d0x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[ezr,erz,h.q.hL,d3x0,h.cz,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d0x0,d4x0,re]
       ·linarith only[ezr,ez,erz,h.q.hL,d4x0,h.cz,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit,hz.hw]
       ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d4x1,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ut,d1x3,h.bi,d0x0]
       ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
       ·linarith only[ez,h.q.hv.2,erz,h.q.hL,d4x0,h.cz,h.q.hv.1,h.q.hr,h.q.hc,t0,h.q.hX,y0,ut,h.bi,d0x0,h.limit]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.pay.floor,ezr,av,erz,h.q.hL,h.cz,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,t0,h.q.hX,y0,ur,d1x1,h.bi]
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
     ·exfalso;linarith only[ez,kwz,h.q.hv.1,tf,d2x0]
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·linarith only[ez,h.so,h.q.hL,kwz,h.cz,h.q.hc,h.pay.pos,h.q.hX,y0,ut,d3x0,h.bi,d1x0,d0x0,h.q.he.2]
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d4x0,d1x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith only[h.q.hL,kwz,h.q.hi,h.cz,h.q.hc,h.pay.pos,h.q.hX,y0,d3x0,d2x0,ut,h.bi,d1x0,d0x0,d6x0]
         ·linarith only[ez,d6x0,h.so,h.q.hL,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,h.q.hX,y0,d2x0,ut,h.q.hK,d5x0,d1x0,ay,d4x1]
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith only[h.q.hL,kwz,h.q.hi,h.cz,h.q.hc,h.pay.pos,h.q.hX,y0,d3x0,d2x0,ut,h.bi,d1x0,d0x0,d6x0]
         ·linarith only[ez,d6x0,h.so,h.q.hL,h.b0,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,h.q.hX,y0,ut,tf,d1x0,h.q.he.2]
       ·linarith only[h.pay.floor,ez,h.so,d4x1,d4x2,h.q.hL,h.cz,h.q.hc,h.q.hX,y0,ut,tf,h.bi,d1x0,d0x0,h.q.he.2]
       ·linarith only[h.so,d4x1,d4x2,h.q.hL,h.q.hi,h.cz,h.q.hc,h.q.hX,y0,ut,tf,d4x3,h.bi,d1x0,d0x0,h.q.he.2]
       ·linarith only[h.pay.floor,ez,h.so,d4x1,d4x2,h.q.hL,h.cz,h.q.hc,h.q.hX,y0,ut,tf,h.bi,d1x0,d0x0,h.q.he.2]
       ·linarith only[h.so,d4x1,d4x2,h.q.hL,h.q.hi,h.cz,h.q.hc,h.q.hX,y0,ut,tf,d4x3,h.bi,d1x0,d0x0,h.q.he.2]
       ·linarith only[h.so,d4x1,d4x2,h.q.hL,h.q.hi,h.cz,h.q.hc,h.q.hX,y0,ut,tf,d4x3,h.bi,d1x0,d0x0,h.q.he.2]
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
       ·exfalso;linarith only[ez,kwz,h.q.hv.1,tf,d4x0]
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exfalso;linarith only[d1x0,d5x0,d3x0]
        ·rcases splitMultiple53 hb0 (by decide) (-2) with d6x0|d6x0
         ·linarith only[ez,h.so,h.q.hL,kwz,h.cz,h.q.hc,h.pay.pos,h.q.hX,y0,d5x0,d6x0,h.bi,d0x0,d3x0,h.q.he.2]
         ·linarith only[h.so,h.q.hL,h.q.hi,h.cz,h.q.hc,h.pay.pos,h.q.hX,y0,d6x0,d4x0,d5x0,h.bi,d0x0,d3x0,h.q.he.2]
      ·rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
       ·exfalso;linarith only[ez,kwz,h.q.hv.1,tf,d4x0]
       ·rcases step53 T (15) with d5x0|d5x0
        ·rcases h.neg hz with d6x0|⟨d6x0,d6x1⟩
         ·rcases step53 T (10) with d7x0|d7x0
          ·linarith only[h.q.hL,h.q.hi,h.cz,h.q.hc,d3x0,d3x2,h.q.hX,y0,d4x0,tf,d2x1,h.bi,d7x0,d0x0,uk,h.q.he.2]
          ·linarith only[d7x0,h.q.hL,h.q.hi,h.cz,d6x0,h.q.hc,h.pay.pos,d3x0,h.q.hX,y0,d4x0,h.bi,d0x0,uk,h.q.he.2]
         ·rcases splitGap53 h.modT (by decide) (3) with d7x0|d7x0
          ·rcases splitMultiple53 hb0 (by decide) (-2) with d8x0|d8x0
           ·linarith only[h.q.hL,kwz,h.q.hi,h.cz,h.q.hc,d3x2,h.q.hX,y0,d8x0,d2x1,d7x0,h.bi,d0x0,um,h.q.he.2,d6x0]
           ·linarith only[h.q.hL,kwz,h.q.hi,h.cz,h.q.hc,d3x2,h.q.hX,y0,d8x0,d4x0,d2x1,d7x0,h.bi,d0x0,um,d6x0]
          ·exfalso;linarith only[d3x0,d7x0,d5x0]
        ·rcases splitGap53 h.modT (by decide) (3) with d6x0|d6x0
         ·exfalso;linarith only[d5x0,d6x0,um]
         ·linarith only[h.q.hL,kwz,h.q.hi,h.cz,h.q.hc,h.pay.pos,h.q.hX,y0,d4x0,d6x0,h.bi,d0x0,uk,um,h.q.he.2]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,ve,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,d1x0,h.q.hc,h.pay.pos,d0x3,h.q.hX,y0,tf,h.bi,d0x5]
    ·linarith only[d0x0,ve,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,h.q.hX,y0,kz,tf,h.bi,d1x1,d0x5]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases hf with d1x0|d1x0
    ·rcases more (by omega) with d2x0|d2x0
     ·linarith only[h.so,d2x0,av,uv,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,un,h.pay.pos,hg,h.q.hX,z0x1,d1x0,cm,h.bi,h.q.he.2]
     ·linarith only[h.so,h.q.hv.2,uv,h.q.hL,h.pay.pole.1,h.cz,h.pay.pos,hg,h.q.hX,ut,z0x0,d2x0,z0x1,cm,h.bi,h.q.he.2]
    ·rcases more (by omega) with d2x0|d2x0
     ·linarith only[h.so,d2x0,av,h.q.hL,h.q.hi,h.cz,h.q.ha,h.pay.pos,hg,h.q.hX,ut,z0x0,z0x1,cm,h.bi,d0x0,h.q.he.2]
     ·linarith only[h.so,h.q.hv.2,uv,h.q.hL,h.pay.pole.1,h.cz,h.pay.pos,hg,h.q.hX,ut,z0x0,d2x0,z0x1,cm,h.bi,h.q.he.2]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·linarith only[h.so,d3x0,av,h.q.hL,h.q.hi,h.cz,h.q.ha,h.pay.pos,hg,d0x0,h.q.hX,z0x1,d2x0,cm,h.bi,d0x1,h.q.he.2]
      ·linarith only[h.so,h.q.hv.2,av,h.q.hL,h.cz,h.q.hv.1,h.pay.pos,hg,d0x0,h.q.hX,z0x0,d1x1,d3x0,z0x1,cm,um,h.q.he.2]
     ·rcases more (by omega) with d3x0|d3x0
      ·linarith only[h.so,d3x0,av,h.q.hL,h.q.hi,h.cz,h.q.ha,h.q.hv.1,h.pay.pos,hg,d0x0,h.q.hX,z0x0,z0x1,cm,h.bi,h.q.he.2]
      ·linarith only[h.so,h.q.hv.2,av,h.q.hL,h.cz,h.q.hv.1,h.pay.pos,hg,d0x0,h.q.hX,z0x0,d1x1,d3x0,z0x1,cm,um,h.q.he.2]
  ·linarith only[her,h.so,h.q.hv.2,uv,h.q.hL,z0x0,h.q.hi,h.pay.pole.1,h.cz,h.pay.pos,z0x1,h.q.hX,cm,h.bi,gr,h.q.he.2]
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
    ·linarith only[hk,h.so,av,hX,h.q.hi,h.pay.pole.1,h.cz,hL,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax1,d0x0,h.bi,wax0,h.q.he.2]
    ·linarith only[hk,h.so,h.q.hv.2,uv,hX,h.pay.pole.1,h.cz,hL,h.q.hc,h.pay.pos,hg,wax1,ut,d0x0,h.bi,wax0,h.q.he.2]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.so,av,h.q.hi,h.pay.pole.1,h.cz,wax2,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax3,wax1,d0x0,h.bi,wax0,h.q.he.2]
    ·linarith only[hk,h.so,h.q.hv.2,uv,h.pay.pole.1,h.cz,wax2,h.q.hc,h.pay.pos,hg,wax3,wax1,ut,d0x0,h.bi,wax0,h.q.he.2]
   ·rcases nu with d0x0|d0x0
    ·linarith only[hk,h.so,av,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax2,wax1,d0x0,wax3,h.bi,wax0,h.q.he.2]
    ·linarith only[hk,h.so,h.q.hv.2,uv,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,hg,wax2,wax1,ut,wax3,d0x0,h.bi,wax0,h.q.he.2]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·linarith only[g0x0,hk,h.so,ue,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,wax1,wax2,wax0,h.bi,d0x0,re,d1x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[g0x0,hk,d1x0,h.so,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,wax1,hs,wax2,wax0,d2x0,h.q.he.2,re]
      ·linarith only[g0x0,hk,h.q.hv.2,h.cz,h.q.hc,h.pay.pos,d2x0,d2x1,ur,wax1,wax2,wax0,h.bi,d0x0,uk,h.q.he.2]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exfalso;linarith only[vr,d1x0,h.q.he.2]
     ·linarith only[g0x0,d0x0,hk,h.so,h.q.hi,h.pay.pole.1,h.cz,h.q.hc,h.pay.pos,d1x0,wax1,wax2,wax0,h.bi,d0x5,h.q.he.2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[y,h.so,av,ue,h.q.hi,h.pay.pole.1,h.cz,h.q.ha,h.q.hv.1,h.pay.pos,g0x0,hs,d0x0,cm,lmu,xmu,h.bi,h.q.he.2]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[hk,y,h.so,ie,uv,h.pay.pole.1,h.cz,h.pay.pos,g0x0,ut,d0x0,cm,lmu,xmu,h.bi,d1x0,h.q.he.2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d2x0,g0x0]
     ·linarith only[hk,d2x1,y,h.so,uv,ue,h.q.hi,h.cz,h.pay.pos,g0x0,rv,ut,d1x0,d1x1,xmu,h.bi,h.q.he.2]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·linarith only[d2x0,hk,y,h.so,ue,h.q.hi,h.pay.pole.1,h.cz,h.pay.pos,d2x1,d1x0,d1x1,xmu,h.bi,d3x0,re,d4x0]
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·linarith only[d2x0,hk,d4x0,y,h.so,h.pay.pole.1,h.cz,h.q.hv.1,h.pay.pos,d2x1,hs,d1x0,d1x1,xmu,d5x0,h.q.he.2,re]
        ·linarith only[d2x0,hk,y,h.q.hv.2,h.cz,h.pay.pos,d5x0,d5x1,d2x1,ur,d1x0,d1x1,xmu,h.bi,d3x0,uk,h.q.he.2]
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exfalso;linarith only[vr,d4x0,h.q.he.2]
       ·linarith only[d2x0,d3x0,hk,y,h.so,h.q.hi,h.pay.pole.1,h.cz,h.pay.pos,d4x0,d2x1,d1x0,d1x1,xmu,h.bi,d3x5,h.q.he.2]
     ·linarith only[hk,y,h.so,uv,ue,h.q.hi,h.cz,h.pay.pos,rv,ut,d2x1,d1x0,d1x1,cm,xmu,h.bi,h.q.he.2]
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
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·exfalso;linarith only[wax0,high.eq,h.so,h.q.hv.2,hw,h.b0,h.q.hv.1,h.q.ha,hg]
   ·linarith only[wax0,high.eq,av,hw,la,h.b0,h.pay.pole.1,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pos,hg,h.q.hX,wax2,ut,h.q.he.2]
   ·linarith only[wax0,high.eq,av,la,h.q.hL,h.q.hi,h.b0,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax1,h.q.hX,ut,h.q.he.2]
   ·linarith only[wax0,high.eq,av,la,wax2,h.q.hi,h.b0,h.pay.pole.1,h.cz,wax1,h.q.hv.1,h.q.hc,h.pay.pos,hg,wax3,ut,h.q.he.2]
   ·rcases splitGap53 h.q.hp (by decide) (44) with d0x0|d0x0
    ·linarith only[wax0,high.eq,av,la,h.q.hL,h.b0,h.pay.pole.1,h.cz,wax1,h.q.hv.1,un,h.q.hc,h.pay.pos,hg,wax2,d0x0,h.q.he.2]
    ·linarith only[wax0,high.eq,h.so,av,la,h.q.hL,h.q.hi,h.b0,h.cz,wax1,h.q.hc,h.pay.pos,hg,wax2,d0x0,ut,h.q.he.2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·linarith only[wax0,g0x0,high.eq,lm,h.pay.floor,av,uv,h.q.hi,h.cz,wax1,h.q.hc,wax2,h.q.hX,d1x1,h.bi,h.q.he.2,high.w2]
    ·rcases step53 p (373) with d1x0|d1x0
     ·linarith only[wax0,g0x0,high.eq,h.q.hv.2,d0x1,h.cz,wax1,h.q.hv.1,h.q.hc,wax2,h.q.hX,ut,d0x2,d0x3,h.bi,d0x0,d1x0]
     ·linarith only[wax0,g0x0,high.eq,d1x0,av,h.pay.pole.1,h.cz,wax1,un,h.q.hc,wax2,h.q.hX,d0x2,d0x3,h.bi,h.q.he.2,high.w2]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[wax0,g0x0,high.eq,lm,h.cz,wax1,h.q.ha,h.q.hc,d0x1,wax2,h.q.hX,ut,d0x3,h.bi,d0x0,d1x0,h.q.he.2]
     ·exfalso;linarith only[d1x0,d1x1,h.q.hi,d0x2,h.q.he.2,high.w2]
    ·linarith only[wax0,g0x0,high.eq,lm,h.q.hv.2,ie,h.cz,wax1,h.q.hv.1,h.q.hc,wax2,h.q.hX,ut,d0x1,d0x3,h.bi,d0x0]
    ·linarith only[wax0,g0x0,high.eq,lm,ie,h.cz,wax1,h.q.hv.1,h.q.hc,wax2,h.q.hX,ut,d0x1,d0x3,h.bi,d0x0,h.q.he.2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[g0x0,high.eq,lm,h.pay.floor,h.q.hv.2,av,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hc,h.q.hX,y7,wax0,h.bi,h.q.he.2,high.w2]
    ·linarith only[g0x0,high.eq,lm,h.pay.floor,h.q.hv.2,av,h.q.hL,h.pay.pole.1,h.cz,h.q.hv.1,h.q.hc,wax1,h.q.hX,ge8,h.bi,h.q.he.2,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g0x0,high.eq,g0x1,lm,av,la,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.pay.pos,h.q.hX,y,ut,h.bi,h.q.he.2,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[g0x0,high.eq,lm,av,la,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.pay.pos,h.q.hX,y,g0x1,ut,h.bi,h.q.he.2,high.w2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[high.eq,lm,av,la,h.q.hL,h.q.hi,h.pay.pole.1,h.cz,h.pay.pos,h.q.hX,y,ut,g0x0,g0x1,h.bi,h.q.he.2,high.w2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

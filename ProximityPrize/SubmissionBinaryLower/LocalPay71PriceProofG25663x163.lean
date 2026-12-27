import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.LocalBands73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

set_option linter.all false
section ProofsLocalPay71PriceProofG25663x163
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
theorem pay71PriceProofG25663x163:MixRules62 .psi 512 ⟨17020467237,19243717980,-17922038227,3163826564,11836189436,-15000000000,-2543346116,0,30000000000,30000005000,359870434,538241701,-6425298173,1365518499,652571225,0,0⟩ 635836545:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have fee73:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,z0x0,z0x1,d0x3]
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,z0x0,z0x1,d0x3,d0x4]
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,h.pay.floor,re,ur,ezr,erz,az,hz.hw,z0x0,d1x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.pay.floor,re,ur,ezr,erz,az,hz.hw,z0x0,d1x1,d2x1,d2x2]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,re,ez,ezr,erz,az,hz.hw,z0x0,d0x0,d2x1,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,re,ez,ezr,erz,az,hz.hw,z0x0,d0x0,d2x1,d3x1,d3x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x1,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,hz.hw,z0x0,d1x0,d2x1,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x2,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.limit,ut,erz,z0x0,d1x0,d1x3,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d1x0,d5x0]
        ·exfalso;linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,ut,erz,hz.hw,z0x0,d1x0,d2x1,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x2,d1x3,d2x1,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d5x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d1x0,d5x0]
        ·exfalso;linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d2x1,d3x0,d4x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0,d5x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x2,d1x3,d2x1,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d1x0,d5x0]
        ·exfalso;linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.b0,h.cz,ut,ezr,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0,d5x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x2,d1x3,d2x1,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d5x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d1x0,d5x0]
        ·exfalso;linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0,d5x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x2,d1x3,d2x1,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d5x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,ut,erz,hz.hw,z0x0,d1x0,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ezr,erz,z0x0,d1x0,d2x1,d3x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.q.ha,h.b0,h.cz,re,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.b0,h.cz,re,ut,ezr,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x2,d2x1,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,d1x3,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ez,ezr,erz,z0x0,d1x0,d1x2,d1x3,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,ut,ez,ezr,erz,z0x0,d1x0,d1x2,d1x3,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,re,ut,ue,erz,z0x0,d1x0,d2x1,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.b0,h.cz,re,ut,ezr,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,re,ut,ue,erz,z0x0,d1x0,d2x1,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.b0,h.cz,re,ut,ezr,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1,d2x2]
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,h.pay.floor,re,ur,ezr,erz,az,hz.hw,z0x0,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,re,ez,ezr,erz,az,hz.hw,z0x0,d0x0,d2x1,d3x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x1,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ez,ezr,erz,z0x0,d1x0,d1x2,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,h.pay.floor,re,ur,ezr,erz,az,hz.hw,z0x0,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,re,ez,ezr,erz,az,hz.hw,z0x0,d0x0,d2x1,d3x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x1,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ez,ezr,erz,z0x0,d1x0,d1x2,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,d0x0,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·have fee73:=LocalBands73.low mix z0x0
   rcases hf with d0x0|d0x0
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,uv,av,uk,cm,hg,ie,d0x0,d1x1]
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hg,z0x0,d0x0,d1x1]
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,z0x0,d0x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,ie,z0x0,d0x0,d1x0,d2x1,d3x2]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,ie,z0x0,d0x0,d2x0,d2x1,d3x2]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,ie,z0x0,d0x0,d2x0,d2x1,d3x2]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,d0x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,d0x0,d1x0,d2x1,d3x2]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,d0x0,d2x0,d2x1,d3x2]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,d0x0,d2x0,d2x1,d3x2]
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,um,ut,cm,hg,ie,ef,gr,z0x0,d0x1,d1x2]
    ·exfalso;linarith only[d0x0,d1x0]
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.hi,h.b0,h.cz,h.pay.floor,um,ut,av,cm,hg,ie,gr,her,hw,d0x0,d1x1]
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hL,h.q.hi,h.b0,h.cz,h.pay.floor,um,ut,av,cm,hg,ie,gr,her,hw,z0x0,d0x1]
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hL,h.q.hi,h.b0,h.cz,h.pay.floor,um,ut,uv,av,cm,hg,ie,gr,hw,z0x0,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,d0x0,d2x0,d2x1]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,hL,d0x0,d3x0,d3x1]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,d0x0,d2x0,d2x3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax1,d0x0,d3x0,d3x3]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,d0x0,d2x0,d2x3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,ie,hs,g0x0,wax1,d0x0,d1x0,d3x3]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,uk,ie,hs,lmu,g0x0,d0x0,d2x2]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ue,ie,hs,g0x0,wax0,d2x2]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,lmu2,g0x0,y2,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,h.pay.pos,h.pay.pole.1,uk,ur,cm,ie,hs,lmu2,g0x0,y2,d0x0]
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
  ·have both73:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,hw,high.eq,wax0,wax1,d0x2]
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (230) with d1x0|d1x0
     ·rcases step53 r (460) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,d0x1,d1x0,d2x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,d0x1,d1x0,d2x0]
      ·rcases step53 r (462) with d3x0|d3x0
       ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d2x2,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,uv,g0x0,wax0,d0x1,d2x0,d2x1,d3x0]
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,d0x3]
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases step53 r (358) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (178) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d2x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,d0x2,d1x0,d2x0,d3x0,d4x0]
        ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d3x0,d4x1,d4x3]
       ·rcases step53 w (666) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,d0x2,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,d0x2,d2x0,d4x0]
      ·rcases step53 k (333) with d3x0|d3x0
       ·rcases step53 e (0) with d4x0|d4x0
        ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d2x2,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,d0x2,d2x1,d2x2,d3x0,d4x0]
       ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
        ·exfalso;linarith only[d2x1,d4x0]
        ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
         ·exfalso;linarith only[d2x1,d5x0]
         ·rcases step53 r (360) with d6x0|d6x0
          ·exfalso;linarith only[hg,high.eq,wax0,d2x2,d3x0,d6x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,um,high.eq,g0x0,wax0,d0x2,d3x0,d4x1,d5x1,d6x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (170) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.ha,h.b0,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d1x1,d2x2,d3x0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases splitGap53 h.modT (by decide) (170) with d5x0|d5x0
         ·rcases step53 p (658) with d6x0|d6x0
          ·rcases step53 a (1) with d7x0|d7x0
           ·exfalso;linarith only[h.q.he.1,h.q.hi,un,high.eq,g0x0,wax0,d1x1,d3x0,d5x0,d6x0,d7x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
            ·exfalso;linarith only[ay,d7x0,d8x0]
            ·rcases step53 k (426) with d9x0|d9x0
             ·exfalso;linarith only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,wax0,d1x1,d5x0,d6x0,d9x0]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,ie,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d5x0,d6x0,d9x0]
          ·rcases step53 k (426) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d5x0,d7x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,ie,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d5x0,d7x0]
         ·rcases step53 k (426) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d6x0]
          ·rcases step53 T (686) with d7x0|d7x0
           ·rcases splitGap53 h.modT (by decide) (171) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,ie,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d6x0,d8x0]
            ·exfalso;linarith only[un,d7x0,d8x0]
           ·rcases splitGap53 h.modT (by decide) (171) with d8x0|d8x0
            ·exfalso;linarith only[d4x0,d7x0,d8x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,d2x2,d3x0,d4x0,d6x0,d8x0]
        ·rcases splitGap53 h.q.hp (by decide) (171) with d5x0|d5x0
         ·linarith only[h.q.hc,h.b0,h.cz,h.pay.floor,um,uv,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x2,d5x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.floor,uv,high.eq,high.w5,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d5x0]
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d0x3,d1x2,d2x0]
      ·rcases step53 p (1679) with d3x0|d3x0
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·linarith only[h.q.hc,h.b0,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2,d2x0,d3x0,d4x0]
        ·exfalso;linarith only[h.q.hv.2,ie,high.eq,g0x0,wax0,d0x3,d2x0,d3x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x2,d2x0,d3x0]
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2,d2x0]
      ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d2x0,d2x1]
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2]
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,d1x1,d2x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,ut,high.eq,high.w2,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,ge8,d1x1,d2x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,ut,high.eq,high.w2,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,la,high.eq,high.w2,g0x0,g0x1,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,high.w2,g0x0,g0x1,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,high.w2,g0x0,g0x1,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x163

section ProofsLocalPay71PriceProofG25663x289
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
theorem pay71PriceProofG25663x289:MixRules62 .aux 256 ⟨30000003000,5065773702,-29999997000,-56999867,17589901218,-17532885351,-57007867,0,2651908758,30000005000,1394903185,2038113812,-11160738234,1660168856,542416359,1613552303,0⟩ 276694793:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have fee73:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.oddLimit,un,ue,yn,ezr,erz,z0x0,z0x1,z0x2,d0x3]
   ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,h.oddLimit,un,ue,yn,ezr,erz,z0x0,z0x1,z0x2,d0x3,d0x4]
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,z0x0,d1x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.pay.floor,av,ezr,erz,z0x0,d1x1,d2x1,d2x2]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,um,ezr,erz,az,z0x0,d0x0,d2x1,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,um,ezr,erz,az,z0x0,d0x0,d2x1,d3x1,d3x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ez,ezr,z0x0,d0x0,d1x0,d1x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.limit,ut,ez,ezr,z0x0,d0x0,d1x0,d1x1,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0]
      ·rcases step53 p (351) with d4x0|d4x0
       ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,hz.hw,z0x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,ut,ez,erz,az,z0x0,d1x0,d2x1,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,erz,az,z0x0,d1x0,d2x1,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,z0x0,d1x0,d2x1,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,erz,az,z0x0,d1x0,d1x2,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,ut,erz,z0x0,d0x0,d1x0,d1x3,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,ez,z0x0,d0x0,d1x0,d1x3,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.limit,re,ut,ez,z0x0,d0x0,d1x0,d1x3,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ez,erz,az,z0x0,d1x0,d1x2,d1x3,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,ut,ez,erz,az,z0x0,d1x0,d1x2,d1x3,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ez,ezr,z0x0,d0x0,d1x0,d1x3,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.limit,ut,ez,ezr,z0x0,d0x0,d1x0,d1x3,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ez,ezr,z0x0,d0x0,d1x0,d1x3,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.limit,ut,ez,ezr,z0x0,d0x0,d1x0,d1x3,d2x1,d2x2]
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,z0x0,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,um,ezr,erz,az,z0x0,d0x0,d2x1,d3x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ez,ezr,z0x0,d0x0,d1x0,d1x1,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,erz,z0x0,d0x0,d1x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,ez,z0x0,d0x0,d1x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ez,erz,az,z0x0,d1x0,d1x2,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ez,ezr,z0x0,d0x0,d1x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ez,ezr,z0x0,d0x0,d1x0,d1x3,d2x1]
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.floor,av,ezr,erz,z0x0,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,um,ezr,erz,az,z0x0,d0x0,d2x1,d3x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ez,ezr,z0x0,d0x0,d1x0,d1x1,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,erz,z0x0,d0x0,d1x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,ez,z0x0,d0x0,d1x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ez,erz,az,z0x0,d1x0,d1x2,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ez,ezr,z0x0,d0x0,d1x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,ez,ezr,z0x0,d0x0,d1x0,d1x3,d2x1]
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kwz,z0x0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kwz,z0x0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kwz,d0x0,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·have fee73:=LocalBands73.low mix z0x0
   rcases hf with d0x0|d0x0
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,hg,ie,z0x0,d0x0,d1x1]
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,z0x0,d0x0,d1x1]
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,hg,ie,z0x0,d0x0,d1x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,ie,z0x0,d0x0,d1x0,d2x1,d3x2]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,ie,z0x0,d0x0,d2x0,d2x1,d3x2]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,ie,z0x0,d0x0,d2x0,d2x1,d3x2]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,z0x0,d0x0,d1x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,z0x0,d0x0,d1x0,d2x1,d3x2]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,z0x0,d0x0,d2x0,d2x1,d3x2]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,z0x0,d0x0,d2x0,d2x1,d3x2]
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,cm,hg,ie,ef,gr,her,d0x0,d0x1,d1x2]
    ·exfalso;linarith only[d0x0,d1x0]
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ut,av,cm,ie,gr,her,hw,d0x0,d1x1]
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ut,av,cm,ie,gr,her,hw,z0x0,d0x1]
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ut,av,cm,ie,gr,her,hw,z0x0,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hk,hs,hL,hX,d0x0,d2x0,d2x1]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,uv,hg,ie,hk,hs,hL,hX,d0x0,d3x0,d3x1]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hk,hs,wax1,wax2,d0x0,d2x0,d2x3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,uv,hg,ie,hk,hs,wax1,wax2,d0x0,d3x0,d3x3]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hk,hs,wax1,wax2,d0x0,d2x0,d2x3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,uv,ie,hk,hs,g0x0,wax1,wax2,d0x0,d1x0,d3x3]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hk,hs,rv,lmu,xmu,d0x0,d2x2]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ur,ie,hk,hs,rv,g0x0,wax0,wax1,d2x2]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,ie,hk,hs,hX,lmu2,xmu2,g0x0,y2,d0x0]
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,uv,cm,ie,hk,hs,lmu2,xmu2,g0x0,y2,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[g0x0,d2x0]
     ·linarith only[h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ur,ie,hk,hs,rv,xmu2,g0x0,y2,d1x0,d1x1,d2x1]
     ·linarith only[h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ur,ie,hk,hs,rv,xmu2,y2,d1x0,d1x1,d2x0,d2x1]
     ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ur,cm,ie,hk,hs,rv,xmu2,y2,d1x0,d1x1,d2x1]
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
  ·have both73:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,d0x2]
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,d0x1]
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,wax2,d0x3]
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,la,high.eq,wax0,wax1,d0x2,d1x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,d0x2,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,uv,hg,ie,high.eq,wax0,wax1,d0x2,d2x1,d2x2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (84) with d3x0|d3x0
       ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d3x0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases splitGap53 h.modT (by decide) (87) with d5x0|d5x0
         ·rcases step53 w (341) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,un,av,hg,ie,high.eq,wax0,wax1,d1x1,d2x2,d5x0,d6x0]
          ·rcases step53 e (0) with d7x0|d7x0
           ·rcases step53 T (341) with d8x0|d8x0
            ·rcases splitGap53 h.q.hp (by decide) (85) with d9x0|d9x0
             ·exfalso;linarith only[h.q.hv.1,h.q.ha,ie,lm,high.eq,d6x0,d7x0,d9x0]
             ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d9x0]
            ·rcases splitGap53 h.modT (by decide) (85) with d9x0|d9x0
             ·exfalso;linarith only[d4x0,d8x0,d9x0]
             ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,d2x2,d4x0,d6x0,d7x0,d9x0]
           ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.cz,lm,high.eq,high.w2,high.w5,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d5x0,d7x0]
         ·rcases step53 a (0) with d6x0|d6x0
          ·rcases step53 w (341) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.bi,h.cz,h.pay.floor,un,av,hg,ie,high.eq,wax0,wax1,d1x1,d2x2,d5x0,d7x0]
           ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,d3x0,d6x0,d7x0]
          ·rcases splitGap53 h.modT (by decide) (88) with d7x0|d7x0
           ·rcases step53 e (0) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,d2x2,d4x0,d5x0,d6x0,d8x0]
            ·rcases h.vCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4,d9x5⟩
             ·rcases step53 p (283) with d10x0|d10x0
              ·rcases step53 a (1) with d11x0|d11x0
               ·exfalso;linarith only[un,lm,high.eq,g0x0,wax0,d1x1,d3x0,d7x0,d8x0,d10x0,d11x0]
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d12x0|d12x0
                ·exfalso;linarith only[ay,d11x0,d12x0]
                ·rcases step53 k (212) with d13x0|d13x0
                 ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d13x0]
                 ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d5x0,d8x0,d9x0,d11x0,d13x0]
              ·rcases step53 k (212) with d11x0|d11x0
               ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d11x0]
               ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d6x0,d7x0,d8x0,d9x0,d11x0]
             ·exfalso;linarith only[un,d5x0,d9x4]
           ·rcases step53 k (212) with d8x0|d8x0
            ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d8x0]
            ·rcases h.vCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4,d9x5⟩
             ·rcases step53 p (277) with d10x0|d10x0
              ·rcases step53 T (356) with d11x0|d11x0
               ·rcases step53 a (1) with d12x0|d12x0
                ·exfalso;linarith only[h.q.hv.1,h.pay.floor,un,ie,high.eq,g0x0,wax0,d1x1,d8x0,d10x0,d11x0,d12x0]
                ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d7x0,d8x0,d9x0,d12x0]
               ·rcases splitGap53 h.modT (by decide) (89) with d12x0|d12x0
                ·exfalso;linarith only[d4x0,d11x0,d12x0]
                ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ie,g0x0,wax0,wax1,d2x2,d3x0,d4x0,d6x0,d8x0,d12x0]
              ·rcases step53 e (0) with d11x0|d11x0
               ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,d2x2,d4x0,d6x0,d7x0,d11x0]
               ·rcases step53 b (0) with d12x0|d12x0
                ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d6x0,d7x0,d8x0,d9x0,d11x0,d12x0]
                ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d6x0,d8x0,d9x0,d10x0,d11x0,d12x0]
             ·exfalso;linarith only[un,d7x0,d9x4]
        ·rcases splitGap53 h.q.hp (by decide) (85) with d5x0|d5x0
         ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d4x2,d5x0]
         ·rcases splitGap53 h.modT (by decide) (85) with d6x0|d6x0
          ·rcases step53 p (305) with d7x0|d7x0
           ·rcases step53 k (213) with d8x0|d8x0
            ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,high.w5,g0x0,wax0,d1x1,d4x0,d6x0,d7x0,d8x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,uv,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d6x0,d7x0,d8x0]
           ·rcases step53 k (213) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,um,ie,high.eq,high.w5,g0x0,wax0,wax1,d1x1,d2x2,d5x0,d6x0,d8x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,uv,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d4x2,d6x0,d8x0]
          ·rcases step53 a (3) with d7x0|d7x0
           ·rcases step53 k (213) with d8x0|d8x0
            ·exfalso;linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d5x0,d7x0,d8x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,uv,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d4x2,d8x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
            ·exfalso;linarith only[ay,d7x0,d8x0]
            ·rcases step53 r (172) with d9x0|d9x0
             ·exfalso;linarith only[h.q.hv.1,hg,ie,lm,d5x0,d7x0,d9x0]
             ·rcases splitGap53 h.modT (by decide) (88) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,d1x1,d2x2,d9x0,d10x0]
              ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,d2x2,d9x0,d10x0]
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d2x0]
      ·rcases step53 p (798) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x2,d0x3,d1x2,d3x0]
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases step53 a (0) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x3,d1x2,d2x0,d5x0]
         ·rcases step53 e (0) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2,d4x0,d5x0,d6x0]
          ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x2,d1x2,d2x0,d3x0,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ie,high.eq,high.w2,g0x0,wax0,wax1,d0x3,d1x2,d4x0,d4x1,d4x5]
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exfalso;linarith only[d0x0,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x2,d2x0,d3x1,d3x2,d3x3]
       ·rcases splitGap53 h.q.hp (by decide) (104) with d4x0|d4x0
        ·rcases step53 k (220) with d5x0|d5x0
         ·rcases step53 b (0) with d6x0|d6x0
          ·rcases step53 i (0) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d0x1,d1x2,d2x0,d3x3,d5x0,d6x0,d7x0]
           ·exfalso;linarith only[h.q.he.2,d0x1,d2x0,d7x0]
          ·exfalso;linarith only[h.q.he.2,h.bi,d0x1,d2x0,d6x0]
         ·rcases step53 p (324) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,hg,high.eq,wax0,wax1,d0x0,d1x2,d2x0,d3x3,d4x0,d5x0,d6x0]
          ·rcases step53 a (68) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d1x2,d2x0,d3x3,d5x0,d7x0]
           ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,ut,hg,high.eq,high.w5,wax0,wax1,d0x0,d1x2,d2x0,d4x0,d5x0,d6x0,d7x0]
        ·rcases step53 b (0) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d0x1,d1x2,d2x0,d4x0,d5x0]
         ·exfalso;linarith only[h.q.he.2,h.bi,d0x1,d2x0,d5x0]
      ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d2x0,d2x1]
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2]
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,d1x1,d2x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,d0x0,d0x2,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.floor,ut,ie,high.eq,high.w5,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,ge8,d1x1,d2x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,ge8,d0x0,d0x2,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.floor,ut,ie,high.eq,high.w5,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,un,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,un,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,un,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x289

section ProofsLocalPay71PriceProofG25663x312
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
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x312

section ProofsLocalPay71PriceProofG25663x680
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
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x680

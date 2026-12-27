import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

section
set_option linter.all false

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
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,z0x0,z0x1,d0x3]
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,z0x0,z0x1,d0x3,d0x4]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,h.pay.floor,re,ur,ezr,erz,az,hz.hw,z0x0,d1x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.pay.floor,re,ur,ezr,erz,az,hz.hw,z0x0,d1x1,d2x1,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,re,ez,ezr,erz,az,hz.hw,z0x0,d0x0,d2x1,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,re,ez,ezr,erz,az,hz.hw,z0x0,d0x0,d2x1,d3x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x1,d2x1,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,hz.hw,z0x0,d1x0,d2x1,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x2,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.limit,ut,erz,z0x0,d1x0,d1x3,d2x1,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,ut,erz,hz.hw,z0x0,d1x0,d2x1,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x2,d1x3,d2x1,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d5x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d2x1,d3x0,d4x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0,d5x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x2,d1x3,d2x1,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.b0,h.cz,ut,ezr,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0,d5x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x2,d1x3,d2x1,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d5x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0,d5x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x2,d1x3,d2x1,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d5x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,ut,erz,hz.hw,z0x0,d1x0,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ezr,erz,z0x0,d1x0,d2x1,d3x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.q.ha,h.b0,h.cz,re,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.b0,h.cz,re,ut,ezr,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x2,d2x1,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,d1x3,d2x1,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ez,ezr,erz,z0x0,d1x0,d1x2,d1x3,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,ut,ez,ezr,erz,z0x0,d1x0,d1x2,d1x3,d2x1,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,re,ut,ue,erz,z0x0,d1x0,d2x1,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.b0,h.cz,re,ut,ezr,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,re,ut,ue,erz,z0x0,d1x0,d2x1,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.b0,h.cz,re,ut,ezr,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.b0,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,h.pay.floor,re,ur,ezr,erz,az,hz.hw,z0x0,d1x1,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,re,ez,ezr,erz,az,hz.hw,z0x0,d0x0,d2x1,d3x1]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x1,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ez,ezr,erz,z0x0,d1x0,d1x2,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,h.pay.floor,re,ur,ezr,erz,az,hz.hw,z0x0,d1x1,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,re,ez,ezr,erz,az,hz.hw,z0x0,d0x0,d2x1,d3x1]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x1,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.b0,h.cz,h.limit,ut,erz,z0x0,d1x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.b0,h.cz,ut,ez,ezr,erz,z0x0,d1x0,d1x2,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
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
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,uv,av,uk,cm,hg,ie,d0x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,z0x0,d0x0,d1x2]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hg,z0x0,d0x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,d0x0,d1x2]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,z0x0,d0x0,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,ie,z0x0,d0x0,d1x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,ie,z0x0,d0x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,ie,z0x0,d0x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,d0x0,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,d0x0,d1x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,d0x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,d0x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[z0x0,d0x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x1]
    ·linarith only[h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,um,ut,cm,hg,ie,ef,gr,z0x0,d0x1,d1x2]
    ·linarith only[d0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[d0x0,d1x1]
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.hi,h.b0,h.cz,h.pay.floor,um,ut,av,cm,hg,ie,gr,her,hw,d0x0,d1x1]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x1]
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.hL,h.q.hi,h.b0,h.cz,h.pay.floor,um,ut,av,cm,hg,ie,gr,her,hw,z0x0,d0x1]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x1]
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.hL,h.q.hi,h.b0,h.cz,h.pay.floor,um,ut,uv,av,cm,hg,ie,gr,hw,z0x0,d0x1]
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
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,hL,wax0,d1x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax0,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax0,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax0,d1x0,d2x0,d2x2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,hL,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d2x0,d3x1,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d2x0,d3x1,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d2x0,d3x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,hL,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax0,d2x0,d3x1,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax0,d2x0,d3x1,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax0,d2x0,d3x0,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d1x0,d2x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax0,d1x0,d2x0,d3x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax0,wax1,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax0,wax1,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax0,d1x0,d2x0,d2x2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax1,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax1,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d2x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d2x0,d3x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax1,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax1,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax0,wax1,d2x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax0,d2x0,d3x0,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d1x0,d2x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax0,d1x0,d2x0,d3x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d1x0,d2x0,d2x2]
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,d0x0,d2x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,d0x0,d2x0,d3x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d2x1,d3x0]
       ·linarith only[hg,d2x1,d3x0]
       ·linarith only[hg,d2x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax0,d1x0,d2x0,d3x2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax1,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax1,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d2x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d2x0,d3x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax1,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax1,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,ie,hs,g0x0,wax1,d0x0,d1x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,ie,hs,g0x0,d0x0,d1x0,d3x0,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d1x0,d2x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax0,d1x0,d2x0,d3x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,uk,ie,hs,lmu2,g0x0,d0x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,uk,ie,hs,lmu2,g0x0,d0x0,d2x2]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax0,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax0,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax0,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,uk,ie,hs,lmu,g0x0,d1x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax0,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax0,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hs,wax0,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ue,ie,hs,g0x0,wax0,d2x2]
  ·have y2:=rest2 (by omega)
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
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,hw,high.eq,wax0,wax1,d0x2]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·rcases splitGap53 h.q.hp (by decide) (230) with d1x0|d1x0
     ·rcases step53 r (460) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,d0x1,d1x0,d2x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,d0x1,d1x0,d2x0]
      ·rcases step53 r (462) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d2x2,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,uv,g0x0,wax0,d0x1,d2x0,d2x1,d3x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,d0x3]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·rcases step53 r (358) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (178) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d2x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,d0x2,d1x0,d2x0,d3x0,d4x0]
        ·linarith only[h.q.he.2,hg,high.eq,wax0,d3x0,d4x1,d4x3]
       ·rcases step53 w (666) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,d0x2,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,d0x2,d2x0,d4x0]
      ·rcases step53 k (333) with d3x0|d3x0
       ·rcases step53 e (0) with d4x0|d4x0
        ·linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d2x2,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,d0x2,d2x1,d2x2,d3x0,d4x0]
       ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
        ·linarith only[d2x1,d4x0]
        ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
         ·linarith only[d2x1,d5x0]
         ·rcases step53 r (360) with d6x0|d6x0
          ·linarith only[hg,high.eq,wax0,d2x2,d3x0,d6x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,um,high.eq,g0x0,wax0,d0x2,d3x0,d4x1,d5x1,d6x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[d0x0,d1x0]
     ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
      ·linarith only[wax0,d2x0]
      ·linarith only[wax0,d2x0]
      ·linarith only[wax0,d2x0]
      ·linarith only[wax0,d2x0]
      ·linarith only[wax0,d2x0]
      ·linarith only[wax0,d2x0]
      ·rcases splitGap53 h.q.hp (by decide) (170) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.ha,h.b0,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d1x1,d2x2,d3x0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases splitGap53 h.modT (by decide) (170) with d5x0|d5x0
         ·rcases step53 p (658) with d6x0|d6x0
          ·rcases step53 a (1) with d7x0|d7x0
           ·linarith only[h.q.he.1,h.q.hi,un,high.eq,g0x0,wax0,d1x1,d3x0,d5x0,d6x0,d7x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
            ·linarith only[ay,d7x0,d8x0]
            ·rcases step53 k (426) with d9x0|d9x0
             ·linarith only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,wax0,d1x1,d5x0,d6x0,d9x0]
             ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,ie,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d5x0,d6x0,d9x0]
          ·rcases step53 k (426) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d5x0,d7x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,ie,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d5x0,d7x0]
         ·rcases step53 k (426) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d6x0]
          ·rcases step53 T (686) with d7x0|d7x0
           ·rcases splitGap53 h.modT (by decide) (171) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,ie,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d6x0,d8x0]
            ·linarith only[un,d7x0,d8x0]
           ·rcases splitGap53 h.modT (by decide) (171) with d8x0|d8x0
            ·linarith only[d4x0,d7x0,d8x0]
            ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,d2x2,d3x0,d4x0,d6x0,d8x0]
        ·rcases splitGap53 h.q.hp (by decide) (171) with d5x0|d5x0
         ·linarith only[h.q.hc,h.b0,h.cz,h.pay.floor,um,uv,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x2,d5x0]
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.floor,uv,high.eq,high.w5,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d5x0]
      ·linarith only[wax0,d2x0]
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d0x3,d1x2,d2x0]
      ·rcases step53 p (1679) with d3x0|d3x0
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·linarith only[h.q.hc,h.b0,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hv.2,ie,high.eq,g0x0,wax0,d0x3,d2x0,d3x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x2,d2x0,d3x0]
     ·linarith only[wax0,d1x0]
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.b0,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2,d2x0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d2x0,d2x1]
     ·linarith only[wax0,d1x0]
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2]
     ·linarith only[wax0,d1x0]
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2]
     ·linarith only[wax0,d1x0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[d0x0,d1x0]
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,d1x1,d2x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,ut,high.eq,high.w2,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[d0x0,d1x0]
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,ge8,d1x1,d2x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,ut,high.eq,high.w2,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,ut,ie,lm,high.w2,high.w5,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.cz,ut,ie,lm,high.eq,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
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
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x474taltr5 {P:ℤ} (hp0:2048≤P):Rules53 .g P ⟨40000003000,3000,-39999997000,88934313,40000000200,-40000000000,-6507722432,0,3026760675,120,2697374684,4038209600,-18266398565,10,1307830546,4346084727,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,un,ez,ezr,z0x0,z0x1,z0x2,d0x0]
   ·rcases step53 k (-1) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.cz,h.pay.pos,ut,ez,z0x0,z0x1,z0x2,d0x0,d1x0]
    ·rcases step53 e (0) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,z0x2,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,re,ut,ez,erz,z0x0,z0x1,z0x2,d0x0,d2x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,d0x0,d0x1,d0x2,d0x3]
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,ez,z0x0,z0x1,z0x2,d0x0,d0x1,d0x2,d0x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,un,av,hmin,ez,ezr,hz.hw,z0x0,d1x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,um,hmin,ezr,erz,az,hz.hw,z0x0,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,hmin,ez,z0x0,d0x0,d1x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,re,un,hmin,ezr,z0x0,d1x2,d1x3,d2x0]
     ·rcases splitMultiple53 hwke (by decide) (426) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,hmin,ez,erz,z0x0,d1x0,d2x0,d3x0]
      ·rcases splitMultiple53 h.hd (by decide) (128) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,ez,hz.hw,z0x0,d1x0,d2x0,d3x0,d4x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (344) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ay,ez,erz,z0x0,d1x0,d2x0,d4x0,d5x0]
        ·rcases step53 a (690) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,hz.hw,z0x0,d1x0,d2x0,d4x0,d6x0]
         ·rcases splitMultiple53 hwke (by decide) (430) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x0,d4x0,d6x0,d7x0]
          ·rcases splitGap53 h.q.hp (by decide) (172) with d8x0|d8x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x0,d6x0,d7x0,d8x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.floor,ut,ez,erz,z0x0,d1x0,d2x0,d8x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hmin,z0x0,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,erz,az,z0x0,d1x0,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hmin,erz,z0x0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hmin,hz.hw,z0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,hmin,ez,z0x0,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ez,az,hz.hw,z0x0,d1x0,d1x2,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,hmin,ez,ezr,z0x0,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,hmin,ez,z0x0,d0x0,d1x0,d1x3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,un,av,rb,hmin,ezr,erz,hz.hw,z0x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,un,rb,hmin,ez,ezr,az,hz.hw,z0x0]
  ·rcases h.cash67 with d0x0|⟨d0x0,d0x1⟩
   ·rcases splitMultiple53 hwke (by decide) (-1) with d1x0|d1x0
    ·linarith only[h.q.hv.1,ez,kwz,d1x0]
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·linarith only[d0x0,d4x0]
       ·rcases step53 k (-1) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,ut,hmin,z0x0,d0x0,d1x0,d5x0]
        ·rcases step53 e (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,hmin,z0x0,d0x0,d2x0,d3x0,d5x0,d6x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ay,hmin,z0x0,d0x0,d1x0,d3x0,d4x1,d6x0,d7x0]
          ·rcases step53 w (0) with d8x0|d8x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,hmin,z0x0,d0x0,d1x0,d3x0,d6x0,d8x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,hmin,ez,z0x0,d0x0,d6x0,d8x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.floor,ut,hmin,ez,z0x0,d0x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,ut,hmin,ez,z0x0,d0x0,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.floor,ut,hmin,ez,z0x0,d0x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,ut,hmin,ez,z0x0,d0x0,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,ut,hmin,ez,z0x0,d0x0,d4x1,d4x2,d4x3]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,z0x0,d2x0,d3x0,d3x3,d3x5,ve]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,ut,hmin,z0x0,d0x0,d1x0,d2x0,d3x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,z0x0,d2x0,d2x1,d3x0,d3x5,ve]
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitMultiple53 hwke (by decide) (-1) with d2x0|d2x0
     ·linarith only[h.q.hv.1,ez,kwz,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,hmin,ez,z0x0,d0x0,d1x0,d2x0,d3x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[d0x0,d3x4]
    ·rcases splitMultiple53 hwke (by decide) (-1) with d2x0|d2x0
     ·linarith only[h.q.hv.1,ez,kwz,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,uv,uk,hmin,ez,z0x0,d0x1,d1x0,d1x2,d2x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,hmin,ie,gr,her,z0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,hmin,ie,gr,her,z0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hmin,ie,ef,gr,her,hw]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ut,av,cm,hmin,ie,gr,her,hw,z0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ut,av,cm,hmin,ie,gr,her,hw,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,ie,hk,hX,lmu,wax0,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,hmin,hg,ie,hk,hL,hX,wax0,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,ie,hk,xmu,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hmin,hg,hk,xmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,ie,hk,lmu,xmu,wax2,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,um,ut,hmin,hg,ie,hk,lmu,wax0,wax2,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·rcases step53 w (1) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hr,h.bi,h.cz,h.pay.pos,ut,uk,hmin,ie,hs,g0x0,wax0,wax1,d0x0,d1x0,d3x0]
       ·linarith only[h.q.hc,h.bi,h.so,h.cz,h.pay.pos,re,ut,hmin,hk,g0x0,wax0,wax1,d0x0,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,hmin,hk,g0x0,wax0,wax1,d1x0,d2x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,re,hmin,hk,g0x0,wax0,wax1,d0x0,d1x0,d2x0]
      ·rcases splitGap53 h.modT (by decide) (1) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,uk,hmin,hk,g0x0,wax0,wax1,d0x0,d1x1,d2x0,d2x2,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,uk,ue,hmin,hk,g0x0,wax0,wax1,d2x0,d3x0]
    ·have vr:=hv d0x0
     linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,hk,hs,g0x0,wax0,wax1,d0x0,d0x5,vr]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hmin,hk,hX,lmu,xmu,g0x0,d0x0]
   ·linarith only[h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,re,ut,uk,ue,cm,hmin,ie,hk,lmu,xmu,g0x0,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.so,h.cz,h.pay.pos,ut,av,hmin,hg,ie,la,hw,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,ie,la,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases splitMultiple53 hgre (by decide) (-101) with d0x0|d0x0
    ·rcases splitMultiple53 hkpe (by decide) (334) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,d0x0,d1x0]
     ·rcases splitMultiple53 hgap (by decide) (309) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,d1x0,d2x0]
      ·rcases splitMultiple53 hkpe (by decide) (335) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,ie,d0x0,d2x0,d3x0]
       ·rcases splitMultiple53 hgre (by decide) (-102) with d4x0|d4x0
        ·rcases splitMultiple53 hwke (by decide) (2023) with d5x0|d5x0
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
           ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax1,d4x0,d5x0,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,d2x0,d6x0,d7x0,d7x1]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,d2x0,d6x1,d6x2]
         ·rcases step53 G (2076) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,ie,la,high.eq,wax0,wax1,d5x0,d6x0]
          ·rcases splitMultiple53 hwke (by decide) (2024) with d7x0|d7x0
           ·linarith only[high.eq,g0x0,wax0,d4x0,d6x0,d7x0]
           ·rcases splitGap53 h.q.hp (by decide) (726) with d8x0|d8x0
            ·linarith only[hg,high.eq,wax0,d4x0,d7x0,d8x0]
            ·rcases splitMultiple53 hgap (by decide) (312) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,d8x0,d9x0]
             ·rcases splitMultiple53 hgre (by decide) (-103) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,d10x0]
              ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,d9x0,d10x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,d3x0,d4x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,ie,la,high.eq,wax0,wax1,d0x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[d0x0,d1x0]
     ·rcases splitGap53 h.modT (by decide) (686) with d2x0|d2x0
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,hmin,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d1x1,d2x0,d3x0]
       ·rcases step53 r (1366) with d4x0|d4x0
        ·linarith only[h.q.hv.1,h.q.hv.2,hmin,hg,ie,lm,d3x2,d4x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d2x0,d4x0]
      ·rcases splitMultiple53 h4 (by decide) (768) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,d2x0,d3x0]
       ·rcases splitMultiple53 hgap (by decide) (342) with d4x0|d4x0
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d3x0,d4x0,d5x0]
         ·rcases splitMultiple53 hkpe (by decide) (428) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ie,lm,high.eq,g0x0,wax0,wax1,d2x0,d3x0,d5x2,d6x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,d1x1,d4x0,d6x0]
        ·rcases splitMultiple53 hwke (by decide) (2224) with d5x0|d5x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,d4x0,d5x0]
         ·rcases splitMultiple53 hkpe (by decide) (428) with d6x0|d6x0
          ·linarith only[h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,d4x0,d5x0,d6x0]
          ·rcases splitMultiple53 hgap (by decide) (343) with d7x0|d7x0
           ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,d1x1,d6x0,d7x0,d8x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,d1x1,d4x0,d8x2]
           ·rcases splitMultiple53 hkpe (by decide) (429) with d8x0|d8x0
            ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.eq,g0x0,wax0,d7x0,d8x0]
            ·rcases splitMultiple53 hgap (by decide) (344) with d9x0|d9x0
             ·rcases h.uCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩
              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,d1x1,d8x0,d9x0,d10x0]
              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,d1x1,d7x0,d10x2]
             ·rcases splitMultiple53 hwke (by decide) (2237) with d10x0|d10x0
              ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,d9x0,d10x0]
              ·rcases splitMultiple53 h.hd (by decide) (129) with d11x0|d11x0
               ·linarith only[high.eq,g0x0,wax0,d9x0,d10x0,d11x0]
               ·rcases splitMultiple53 hkpe (by decide) (433) with d12x0|d12x0
                ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,d11x0,d12x0]
                ·rcases splitMultiple53 hgap (by decide) (347) with d13x0|d13x0
                 ·rcases h.uCases with d14x0|⟨d14x0,d14x1,d14x2,d14x3,d14x4⟩
                  ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d11x0,d13x0,d14x0]
                  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,d1x1,d11x0,d14x2]
                 ·rcases splitMultiple53 hkpe (by decide) (434) with d14x0|d14x0
                  ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.eq,g0x0,wax0,d13x0,d14x0]
                  ·rcases splitMultiple53 hrp (by decide) (-349) with d15x0|d15x0
                   ·rcases splitMultiple53 hwke (by decide) (2263) with d16x0|d16x0
                    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,wax0,d15x0,d16x0]
                    ·rcases splitMultiple53 h.hd (by decide) (130) with d17x0|d17x0
                     ·linarith only[g0x0,wax0,d15x0,d16x0,d17x0]
                     ·rcases splitGap53 h.modT (by decide) (702) with d18x0|d18x0
                      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d17x0,d18x0]
                      ·rcases splitMultiple53 h4 (by decide) (786) with d19x0|d19x0
                       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,d18x0,d19x0]
                       ·rcases splitMultiple53 hkpe (by decide) (437) with d20x0|d20x0
                        ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,d19x0,d20x0]
                        ·rcases splitGap53 h.q.hp (by decide) (699) with d21x0|d21x0
                         ·linarith only[h.q.he.2,hg,high.eq,wax0,d19x0,d20x0,d21x0]
                         ·rcases splitMultiple53 hwke (by decide) (2276) with d22x0|d22x0
                          ·rcases h.uCases with d23x0|⟨d23x0,d23x1,d23x2,d23x3,d23x4⟩
                           ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d21x0,d22x0,d23x0]
                           ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,d1x1,d21x0,d23x2]
                          ·rcases splitMultiple53 hkpe (by decide) (438) with d23x0|d23x0
                           ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,yn,ya,ie,high.eq,high.w2,g0x0,wax0,wax1,d18x0,d22x0,d23x0]
                           ·rcases splitMultiple53 hgap (by decide) (351) with d24x0|d24x0
                            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d23x0,d24x0]
                            ·rcases splitMultiple53 hkpe (by decide) (439) with d25x0|d25x0
                             ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,ie,lm,high.eq,g0x0,wax0,d24x0,d25x0]
                             ·rcases splitMultiple53 hgap (by decide) (352) with d26x0|d26x0
                              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d25x0,d26x0]
                              ·rcases splitMultiple53 hwke (by decide) (2289) with d27x0|d27x0
                               ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,d26x0,d27x0]
                               ·rcases splitMultiple53 h.hd (by decide) (132) with d28x0|d28x0
                                ·linarith only[high.eq,g0x0,wax0,d26x0,d27x0,d28x0]
                                ·rcases splitMultiple53 hgap (by decide) (355) with d29x0|d29x0
                                 ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d28x0,d29x0]
                                 ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d1x1,d29x0]
                   ·rcases h.uCases with d16x0|⟨d16x0,d16x1,d16x2,d16x3,d16x4⟩
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d14x0,d15x0,d16x0]
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,d1x1,d13x0,d16x2]
    ·rcases step53 p (6773) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x2,d0x3,d1x0]
     ·rcases splitMultiple53 h.hd (by decide) (128) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,av,ie,lm,g0x0,wax0,wax1,d0x0,d0x2,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x2,d0x3,d2x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·linarith only[d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,hmin,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,hmin,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x1,d2x2,d2x3]
      ·rcases step53 b (0) with d3x0|d3x0
       ·rcases step53 i (0) with d4x0|d4x0
        ·rcases splitMultiple53 hkpe (by decide) (582) with d5x0|d5x0
         ·rcases step53 p (2770) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hX,h.cz,ut,hmin,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d5x0,d6x0]
          ·rcases step53 k (1768) with d7x0|d7x0
           ·rcases splitMultiple53 hkpe (by decide) (580) with d8x0|d8x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (274) with d9x0|d9x0
             ·rcases splitMultiple53 hgap (by decide) (189) with d10x0|d10x0
              ·linarith only[h.q.hi,ay,hmin,wax0,d0x1,d1x0,d7x0,d9x0,d10x0]
              ·rcases step53 p (2848) with d11x0|d11x0
               ·rcases splitMultiple53 hwke (by decide) (2370) with d12x0|d12x0
                ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d10x0,d11x0,d12x0]
                ·linarith only[high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d7x0,d10x0,d11x0,d12x0]
               ·rcases step53 a (546) with d12x0|d12x0
                ·rcases splitMultiple53 htri (by decide) (454) with d13x0|d13x0
                 ·rcases splitMultiple53 hgap (by decide) (190) with d14x0|d14x0
                  ·linarith only[h.q.hi,hmin,hg,high.eq,d0x1,d1x0,d13x0,d14x0]
                  ·rcases step53 p (2874) with d15x0|d15x0
                   ·rcases splitMultiple53 hwke (by decide) (2369) with d16x0|d16x0
                    ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d14x0,d15x0,d16x0]
                    ·rcases splitMultiple53 hgre (by decide) (-452) with d17x0|d17x0
                     ·linarith only[high.eq,high.w5,g0x0,wax0,d0x1,d1x0,d4x0,d7x0,d14x0,d17x0]
                     ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d15x0,d16x0,d17x0]
                   ·rcases splitMultiple53 htri (by decide) (451) with d16x0|d16x0
                    ·rcases splitMultiple53 hrp (by decide) (-192) with d17x0|d17x0
                     ·rcases step53 p (2900) with d18x0|d18x0
                      ·rcases splitMultiple53 hwke (by decide) (2368) with d19x0|d19x0
                       ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d17x0,d18x0,d19x0]
                       ·rcases splitMultiple53 hgre (by decide) (-449) with d20x0|d20x0
                        ·linarith only[high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d7x0,d17x0,d18x0,d20x0]
                        ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d18x0,d19x0,d20x0]
                      ·rcases step53 k (1766) with d19x0|d19x0
                       ·rcases splitMultiple53 hkpe (by decide) (575) with d20x0|d20x0
                        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,hmin,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d20x0]
                        ·linarith only[hmin,high.eq,high.w5,g0x0,wax0,d0x1,d1x0,d4x0,d19x0,d20x0]
                       ·rcases splitMultiple53 hwke (by decide) (2368) with d20x0|d20x0
                        ·rcases splitMultiple53 h4 (by decide) (768) with d21x0|d21x0
                         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,hg,high.eq,wax1,d0x0,d1x0,d2x3,d3x0,d17x0,d19x0,d20x0,d21x0]
                         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d20x0,d21x0]
                        ·rcases splitGap53 h.q.hp (by decide) (832) with d21x0|d21x0
                         ·rcases splitMultiple53 h4 (by decide) (768) with d22x0|d22x0
                          ·linarith only[d20x0,d21x0,d22x0]
                          ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d7x0,d20x0,d22x0]
                         ·linarith only[high.w5,g0x0,wax0,d0x1,d1x0,d4x0,d7x0,d17x0,d21x0]
                     ·linarith only[h.q.hi,hmin,hg,d0x1,d1x0,d16x0,d17x0]
                    ·rcases splitMultiple53 h.hd (by decide) (128) with d17x0|d17x0
                     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d3x0,d15x0,d16x0,d17x0]
                     ·linarith only[ie,high.w5,g0x0,wax0,d0x1,d4x0,d7x0,d16x0,d17x0]
                 ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,hmin,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d12x0,d13x0]
                ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d3x0,d7x0,d11x0,d12x0]
             ·rcases step53 p (2822) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hX,h.cz,ut,hmin,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d8x0,d10x0]
              ·rcases step53 k (1767) with d11x0|d11x0
               ·linarith only[ya,hmin,high.eq,high.w5,g0x0,wax0,d0x1,d1x0,d4x0,d9x0,d11x0]
               ·rcases splitMultiple53 h.hd (by decide) (128) with d12x0|d12x0
                ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d8x0,d11x0,d12x0]
                ·linarith only[ya,ie,high.eq,high.w5,g0x0,wax0,d0x1,d4x0,d7x0,d9x0,d12x0]
            ·linarith only[hmin,high.eq,high.w5,g0x0,wax0,d0x1,d1x0,d4x0,d7x0,d8x0]
           ·rcases splitMultiple53 hwke (by decide) (2373) with d8x0|d8x0
            ·rcases splitMultiple53 h4 (by decide) (768) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,hmin,hg,high.eq,wax1,d0x0,d1x0,d2x3,d3x0,d7x0,d8x0,d9x0]
             ·rcases splitMultiple53 hgre (by decide) (-455) with d10x0|d10x0
              ·linarith only[hg,high.eq,wax0,d8x0,d9x0,d10x0]
              ·rcases splitMultiple53 hkpe (by decide) (579) with d11x0|d11x0
               ·rcases splitMultiple53 htri (by decide) (453) with d12x0|d12x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (271) with d13x0|d13x0
                 ·rcases splitMultiple53 hgap (by decide) (191) with d14x0|d14x0
                  ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ay,hg,high.eq,wax1,d0x0,d0x1,d1x0,d2x3,d3x0,d9x0,d12x0,d13x0,d14x0]
                  ·rcases splitMultiple53 htri (by decide) (450) with d15x0|d15x0
                   ·rcases splitMultiple53 h.hd (by decide) (128) with d16x0|d16x0
                    ·linarith only[wax0,d9x0,d16x0]
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d8x0,d16x0]
                   ·rcases splitMultiple53 hkpe (by decide) (578) with d16x0|d16x0
                    ·linarith only[high.eq,g0x0,wax0,d8x0,d14x0,d15x0,d16x0]
                    ·linarith only[h.q.he.2,hg,high.eq,wax0,d8x0,d14x0,d16x0]
                 ·rcases splitMultiple53 h.hd (by decide) (128) with d14x0|d14x0
                  ·linarith only[wax0,d9x0,d14x0]
                  ·linarith only[h.q.he.2,ya,hg,high.eq,high.w5,wax0,d4x0,d8x0,d13x0,d14x0]
                ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d9x0,d11x0,d12x0]
               ·linarith only[h.q.he.2,hg,high.eq,wax0,d8x0,d10x0,d11x0]
            ·rcases splitMultiple53 hrp (by decide) (-188) with d9x0|d9x0
             ·rcases splitMultiple53 hkpe (by decide) (581) with d10x0|d10x0
              ·rcases splitMultiple53 htri (by decide) (459) with d11x0|d11x0
               ·rcases splitMultiple53 h.hd (by decide) (128) with d12x0|d12x0
                ·linarith only[h.q.hi,g0x0,wax0,d0x1,d1x0,d8x0,d11x0,d12x0]
                ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d10x0,d12x0]
               ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d8x0,d10x0,d11x0]
              ·rcases splitMultiple53 htri (by decide) (462) with d11x0|d11x0
               ·rcases splitGap53 h.q.hp (by decide) (837) with d12x0|d12x0
                ·linarith only[h.q.he.2,hg,high.eq,wax0,d10x0,d11x0,d12x0]
                ·rcases step53 p (2840) with d13x0|d13x0
                 ·rcases splitMultiple53 h.hd (by decide) (128) with d14x0|d14x0
                  ·linarith only[g0x0,d9x0,d12x0,d14x0]
                  ·linarith only[high.eq,high.w5,g0x0,wax0,d0x1,d1x0,d2x3,d4x0,d5x0,d13x0,d14x0]
                 ·rcases splitMultiple53 h.hd (by decide) (128) with d14x0|d14x0
                  ·linarith only[g0x0,d9x0,d12x0,d14x0]
                  ·rcases step53 p (2910) with d15x0|d15x0
                   ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d5x0,d14x0,d15x0]
                   ·rcases splitMultiple53 h.hd (by decide) (129) with d16x0|d16x0
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d3x0,d10x0,d15x0,d16x0]
                    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d5x0,d16x0]
               ·linarith only[h.q.hi,high.eq,g0x0,wax0,d0x1,d1x0,d5x0,d9x0,d11x0]
             ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d5x0,d8x0,d9x0]
         ·rcases splitMultiple53 hgre (by decide) (-465) with d6x0|d6x0
          ·rcases splitMultiple53 hkpe (by decide) (583) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d6x0,d7x0]
           ·rcases splitMultiple53 htri (by decide) (466) with d8x0|d8x0
            ·rcases splitMultiple53 hgap (by decide) (187) with d9x0|d9x0
             ·linarith only[h.q.he.2,hg,high.eq,wax0,d7x0,d8x0,d9x0]
             ·rcases splitMultiple53 hwke (by decide) (2384) with d10x0|d10x0
              ·linarith only[high.eq,g0x0,wax0,d6x0,d9x0,d10x0]
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (279) with d11x0|d11x0
               ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ay,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x3,d3x0,d6x0,d10x0,d11x0]
               ·linarith only[h.q.he.2,ya,high.eq,high.w5,d4x0,d8x0,d11x0]
            ·rcases splitMultiple53 hkpe (by decide) (584) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d8x0,d9x0]
             ·rcases splitMultiple53 hgap (by decide) (187) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d3x0,d4x0,d9x0,d10x0]
              ·rcases splitMultiple53 hkpe (by decide) (585) with d11x0|d11x0
               ·linarith only[h.q.hi,high.eq,g0x0,wax0,d0x1,d1x0,d8x0,d10x0,d11x0]
               ·rcases splitMultiple53 hgre (by decide) (-467) with d12x0|d12x0
                ·rcases splitMultiple53 hwke (by decide) (2389) with d13x0|d13x0
                 ·linarith only[high.eq,g0x0,wax0,d10x0,d12x0,d13x0]
                 ·rcases splitMultiple53 hkpe (by decide) (586) with d14x0|d14x0
                  ·linarith only[h.q.hi,high.eq,g0x0,wax0,d0x1,d1x0,d12x0,d13x0,d14x0]
                  ·rcases splitMultiple53 h.hd (by decide) (129) with d15x0|d15x0
                   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d3x0,d4x0,d14x0,d15x0]
                   ·rcases splitMultiple53 hrp (by decide) (-190) with d16x0|d16x0
                    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (282) with d17x0|d17x0
                     ·rcases splitMultiple53 hgre (by decide) (-470) with d18x0|d18x0
                      ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ay,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x3,d3x0,d15x0,d17x0,d18x0]
                      ·rcases splitMultiple53 hgap (by decide) (190) with d19x0|d19x0
                       ·linarith only[hg,high.eq,d15x0,d18x0,d19x0]
                       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (280) with d20x0|d20x0
                        ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ay,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x3,d3x0,d12x0,d15x0,d20x0]
                        ·rcases step53 p (2842) with d21x0|d21x0
                         ·rcases splitMultiple53 hwke (by decide) (2409) with d22x0|d22x0
                          ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d19x0,d21x0,d22x0]
                          ·rcases splitMultiple53 htri (by decide) (468) with d23x0|d23x0
                           ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d21x0,d22x0,d23x0]
                           ·rcases splitMultiple53 hwke (by decide) (2411) with d24x0|d24x0
                            ·linarith only[h.q.he.2,high.eq,g0x0,wax0,d19x0,d23x0,d24x0]
                            ·rcases splitMultiple53 h.hd (by decide) (130) with d25x0|d25x0
                             ·linarith only[high.eq,g0x0,wax0,d19x0,d24x0,d25x0]
                             ·linarith only[h.q.he.2,ay,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d17x0,d21x0,d25x0]
                         ·rcases splitMultiple53 h.hd (by decide) (130) with d22x0|d22x0
                          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d3x0,d12x0,d21x0,d22x0]
                          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d18x0,d22x0]
                     ·rcases splitMultiple53 hwke (by decide) (2410) with d18x0|d18x0
                      ·linarith only[h.q.he.2,ya,high.eq,high.w5,g0x0,wax0,d4x0,d16x0,d17x0,d18x0]
                      ·rcases splitMultiple53 hgre (by decide) (-471) with d19x0|d19x0
                       ·rcases splitMultiple53 hwke (by decide) (2412) with d20x0|d20x0
                        ·linarith only[high.eq,g0x0,wax0,d16x0,d19x0,d20x0]
                        ·rcases splitMultiple53 h.hd (by decide) (130) with d21x0|d21x0
                         ·linarith only[g0x0,wax0,d16x0,d20x0,d21x0]
                         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (285) with d22x0|d22x0
                          ·rcases splitMultiple53 hgre (by decide) (-475) with d23x0|d23x0
                           ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ay,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x3,d3x0,d21x0,d22x0,d23x0]
                           ·rcases splitMultiple53 hkpe (by decide) (595) with d24x0|d24x0
                            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (283) with d25x0|d25x0
                             ·rcases splitMultiple53 hgap (by decide) (192) with d26x0|d26x0
                              ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ay,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x3,d3x0,d21x0,d25x0,d26x0]
                              ·linarith only[h.q.hi,high.eq,g0x0,wax0,d0x1,d1x0,d19x0,d24x0,d26x0]
                             ·rcases step53 p (2852) with d26x0|d26x0
                              ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d21x0,d24x0,d26x0]
                              ·rcases step53 k (1809) with d27x0|d27x0
                               ·linarith only[ya,high.eq,high.w5,g0x0,wax0,d0x1,d1x0,d4x0,d21x0,d25x0,d27x0]
                               ·rcases splitMultiple53 h.hd (by decide) (131) with d28x0|d28x0
                                ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d24x0,d27x0,d28x0]
                                ·linarith only[h.q.he.1,ya,ie,high.eq,high.w5,g0x0,wax0,d0x1,d24x0,d25x0,d28x0]
                            ·rcases splitMultiple53 hrp (by decide) (-192) with d25x0|d25x0
                             ·rcases splitMultiple53 htri (by decide) (474) with d26x0|d26x0
                              ·rcases splitGap53 h.q.hp (by decide) (857) with d27x0|d27x0
                               ·linarith only[h.q.he.2,hg,high.eq,wax0,d24x0,d26x0,d27x0]
                               ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d26x0,d27x0]
                              ·rcases splitMultiple53 hkpe (by decide) (596) with d27x0|d27x0
                               ·linarith only[high.eq,g0x0,wax0,d23x0,d25x0,d26x0,d27x0]
                               ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d23x0,d27x0]
                             ·linarith only[hg,high.eq,d21x0,d23x0,d25x0]
                          ·rcases splitMultiple53 h.hd (by decide) (131) with d23x0|d23x0
                           ·rcases splitMultiple53 hgre (by decide) (-476) with d24x0|d24x0
                            ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d23x0,d24x0]
                            ·linarith only[h.q.he.2,ya,high.eq,high.w5,d4x0,d22x0,d24x0]
                           ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d23x0]
                       ·linarith only[h.q.he.2,ya,high.eq,high.w5,d4x0,d17x0,d19x0]
                    ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d3x0,d4x0,d15x0,d16x0]
                ·rcases splitMultiple53 hgap (by decide) (188) with d13x0|d13x0
                 ·linarith only[h.q.he.2,hg,high.eq,wax0,d11x0,d12x0,d13x0]
                 ·rcases splitMultiple53 hwke (by decide) (2393) with d14x0|d14x0
                  ·linarith only[h.q.he.2,high.eq,g0x0,wax0,d8x0,d13x0,d14x0]
                  ·rcases splitMultiple53 h.hd (by decide) (129) with d15x0|d15x0
                   ·linarith only[high.eq,g0x0,wax0,d12x0,d14x0,d15x0]
                   ·rcases splitMultiple53 hkpe (by decide) (589) with d16x0|d16x0
                    ·linarith only[high.eq,g0x0,wax0,d8x0,d12x0,d15x0,d16x0]
                    ·rcases splitMultiple53 hgap (by decide) (191) with d17x0|d17x0
                     ·linarith only[hg,high.eq,d12x0,d15x0,d17x0]
                     ·rcases splitMultiple53 hkpe (by decide) (590) with d18x0|d18x0
                      ·linarith only[high.eq,g0x0,wax0,d8x0,d12x0,d17x0,d18x0]
                      ·rcases splitMultiple53 hgap (by decide) (192) with d19x0|d19x0
                       ·linarith only[h.q.he.2,hg,high.eq,wax0,d12x0,d18x0,d19x0]
                       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d8x0,d19x0]
          ·rcases splitGap53 h.q.hp (by decide) (838) with d7x0|d7x0
           ·linarith only[h.q.he.2,hg,high.eq,wax0,d5x0,d6x0,d7x0]
           ·rcases splitMultiple53 hgap (by decide) (187) with d8x0|d8x0
            ·linarith only[d6x0,d7x0,d8x0]
            ·rcases splitMultiple53 hwke (by decide) (2379) with d9x0|d9x0
             ·linarith only[high.eq,g0x0,wax0,d7x0,d8x0,d9x0]
             ·rcases splitMultiple53 hkpe (by decide) (583) with d10x0|d10x0
              ·rcases step53 p (2814) with d11x0|d11x0
               ·rcases splitMultiple53 h.hd (by decide) (128) with d12x0|d12x0
                ·linarith only[high.eq,g0x0,wax0,d8x0,d9x0,d12x0]
                ·linarith only[high.eq,high.w5,g0x0,wax0,d0x1,d1x0,d2x3,d4x0,d10x0,d11x0,d12x0]
               ·rcases splitMultiple53 h.hd (by decide) (128) with d12x0|d12x0
                ·linarith only[high.eq,g0x0,wax0,d8x0,d9x0,d12x0]
                ·rcases step53 p (2884) with d13x0|d13x0
                 ·linarith only[h.q.hc,h.q.hX,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d10x0,d12x0,d13x0]
                 ·rcases splitMultiple53 h.hd (by decide) (129) with d14x0|d14x0
                  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d3x0,d5x0,d13x0,d14x0]
                  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d10x0,d14x0]
              ·rcases step53 p (2788) with d11x0|d11x0
               ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d6x0,d8x0,d11x0]
               ·rcases splitMultiple53 h.hd (by decide) (128) with d12x0|d12x0
                ·linarith only[high.eq,g0x0,wax0,d8x0,d9x0,d12x0]
                ·rcases splitMultiple53 hgap (by decide) (189) with d13x0|d13x0
                 ·linarith only[hg,high.eq,d6x0,d12x0,d13x0]
                 ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (277) with d14x0|d14x0
                  ·rcases splitMultiple53 hgap (by decide) (190) with d15x0|d15x0
                   ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.cz,ut,ay,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x3,d3x0,d12x0,d14x0,d15x0]
                   ·rcases step53 p (2858) with d16x0|d16x0
                    ·rcases splitMultiple53 hwke (by decide) (2389) with d17x0|d17x0
                     ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d15x0,d16x0,d17x0]
                     ·rcases splitMultiple53 hgre (by decide) (-460) with d18x0|d18x0
                      ·rcases splitMultiple53 hwke (by decide) (2391) with d19x0|d19x0
                       ·linarith only[high.eq,g0x0,wax0,d15x0,d18x0,d19x0]
                       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (276) with d20x0|d20x0
                        ·linarith only[ay,high.eq,high.w5,g0x0,wax0,d0x1,d1x0,d2x3,d16x0,d18x0,d19x0,d20x0]
                        ·rcases splitMultiple53 h.hd (by decide) (129) with d21x0|d21x0
                         ·linarith only[high.eq,g0x0,wax0,d15x0,d19x0,d21x0]
                         ·linarith only[h.q.he.2,ay,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d14x0,d16x0,d21x0]
                      ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d16x0,d17x0,d18x0]
                    ·rcases splitMultiple53 h.hd (by decide) (129) with d17x0|d17x0
                     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d3x0,d10x0,d16x0,d17x0]
                     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,ay,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d14x0,d17x0]
                  ·rcases step53 p (2832) with d15x0|d15x0
                   ·rcases splitMultiple53 hwke (by decide) (2390) with d16x0|d16x0
                    ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d13x0,d15x0,d16x0]
                    ·rcases splitMultiple53 hgre (by decide) (-463) with d17x0|d17x0
                     ·rcases splitMultiple53 hwke (by decide) (2392) with d18x0|d18x0
                      ·linarith only[high.eq,g0x0,wax0,d13x0,d17x0,d18x0]
                      ·rcases splitMultiple53 h.hd (by decide) (129) with d19x0|d19x0
                       ·linarith only[high.eq,g0x0,wax0,d13x0,d18x0,d19x0]
                       ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d6x0,d15x0,d19x0]
                     ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d15x0,d16x0,d17x0]
                   ·rcases step53 k (1781) with d16x0|d16x0
                    ·linarith only[ya,high.eq,high.w5,g0x0,wax0,d0x1,d1x0,d4x0,d12x0,d14x0,d16x0]
                    ·rcases splitMultiple53 h.hd (by decide) (129) with d17x0|d17x0
                     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d13x0,d16x0,d17x0]
                     ·rcases step53 p (2868) with d18x0|d18x0
                      ·linarith only[h.q.he.2,high.eq,high.w5,g0x0,wax0,d1x0,d2x3,d4x0,d6x0,d17x0,d18x0]
                      ·rcases step53 a (558) with d19x0|d19x0
                       ·rcases splitMultiple53 htri (by decide) (464) with d20x0|d20x0
                        ·rcases splitMultiple53 hgap (by decide) (192) with d21x0|d21x0
                         ·linarith only[h.q.hi,hg,high.eq,d0x1,d1x0,d17x0,d20x0,d21x0]
                         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,ya,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d4x0,d14x0,d21x0]
                        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x3,d3x0,d17x0,d19x0,d20x0]
                       ·linarith only[h.q.he.2,high.eq,high.w5,d4x0,d6x0,d19x0]
        ·linarith only[h.q.he.2,d0x1,d1x0,d4x0]
       ·linarith only[h.q.he.2,h.bi,d0x1,d1x0,d3x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,hmin,ie,lm,high.eq,high.w2,g0x0,wax0,d0x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,hmin,ie,high.eq,g0x0,wax0,d0x0,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.floor,ut,hmin,ie,high.eq,high.w5,g0x0,wax0,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,ut,av,hmin,ie,lm,high.eq,high.w2,g0x0,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,ie,la,high.eq,g0x0,g0x1,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,ie,la,high.eq,g0x0,g0x1,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,av,hmin,ie,lm,high.eq,high.w2,g0x0,g0x1,d0x0,d2x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,hmin,ie,high.eq,g0x0,g0x1,d0x0,d1x0,d1x2,d1x3]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.floor,ut,hmin,high.eq,high.w5,g0x0,g0x1,d0x0,d1x0,d1x1,d1x3,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d1x2,d2x0,d2x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,g0x1,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,g0x1,d0x0,d1x0,d1x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hmin,ie,la,high.eq,g0x0,d0x0]
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hmin,la,high.eq,g0x0,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,ut,av,cm,hmin,ie,lm,high.eq,high.w2,g0x0,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hmin,ie,la,high.eq,high.w2,g0x1]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x236:MixRules62 .psi 256 ⟨30000003000,30000003000,-29999997000,5415308308,19436078311,-24851370619,-4303867928,0,566291066,5000,581792947,2285275428,-10465281951,100,1055723594,0,23712042⟩ 1004830867:=by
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
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,z0x0,z0x1,z0x3,d0x3]
   ·linarith only[h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,z0x0,z0x1,z0x3,d0x3,d0x4]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,av,ur,erz,z0x0,z0x1,d1x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.pay.floor,av,ur,erz,z0x0,z0x1,d1x1,d2x1,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,av,ur,erz,z0x0,z0x1,d0x0,d2x1,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,av,ur,erz,z0x0,z0x1,d0x0,d2x1,d3x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d2x1,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,z0x0,z0x1,d1x0,d1x2,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,ut,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.cz,ut,erz,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d1x0,d2x1,d3x0,d5x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d5x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·linarith only[d1x0,d5x0]
        ·linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0,d4x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0,d5x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,ut,ezr,erz,hz.hw,z0x0,z0x1,d1x0,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d2x1,d3x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,z0x0,z0x1,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d2x1,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,re,ut,ez,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,re,ut,ez,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,z0x1,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,z0x0,z0x1,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,z0x1,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,z0x1,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,ue,erz,z0x0,z0x1,d1x0,d2x1,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.cz,ut,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·linarith only[d1x0,d3x0]
      ·linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,z0x1,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,z0x1,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,z0x1,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,z0x1,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·linarith only[d1x0,d4x0]
       ·linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,ue,erz,z0x0,z0x1,d1x0,d2x1,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ez,ezr,erz,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,av,ur,erz,z0x0,z0x1,d1x1,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,av,ur,erz,z0x0,z0x1,d0x0,d2x1,d3x1]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,re,ut,ez,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.cz,h.pay.floor,av,ur,erz,z0x0,z0x1,d1x1,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·rcases mix with ⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,av,ur,erz,z0x0,z0x1,d0x0,d2x1,d3x1]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,re,ut,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x1,d0x0,d0x1]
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
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.cz,h.pay.pos,h.pay.floor,ut,uv,av,cm,hg,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,z0x0,z0x1,d0x0,d1x2]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,d1x2]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,z0x0,z0x1,d0x0,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[z0x0,d0x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x1]
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,gr,her,z0x2,d0x0,d0x1,d1x2]
    ·linarith only[d0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[d0x0,d1x1]
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,z0x2,d0x0,d1x1]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x1]
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,z0x0,z0x2,d0x1]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x1]
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,z0x0,z0x1,d0x1]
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
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,wax1,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,hL,wax0,wax1,d1x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax1,d1x0,d2x1,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax1,d1x0,d2x0,d2x2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,hL,wax1,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d2x0,d3x1,d3x3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d2x0,d3x1,d3x3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d2x0,d3x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,hL,wax1,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax1,d2x0,d3x1,d3x3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax1,d2x0,d3x1,d3x3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax1,d2x0,d3x0,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,d1x0,d2x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax1,d1x0,d2x0,d3x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax3,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax3,d1x0,d2x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax1,wax3,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax1,wax3,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax3,d1x0,d2x0,d2x2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax1,wax3,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax1,wax3,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax3,d2x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax3,d2x0,d3x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax1,wax3,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax1,wax3,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax1,wax3,d2x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax3,d2x0,d3x0,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax3,d1x0,d2x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax3,d1x0,d2x0,d3x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax3,d1x0,d2x0,d2x2]
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax3,d0x0,d2x0,d3x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d2x1,d3x0]
       ·linarith only[hg,d2x1,d3x0]
       ·linarith only[hg,d2x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax3,d1x0,d2x0,d3x2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax1,wax3,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax1,wax3,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax3,d2x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax3,d2x0,d3x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax1,wax3,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax1,wax3,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hs,g0x0,wax1,wax3,d0x0,d1x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hs,g0x0,wax3,d0x0,d1x0,d3x0,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax3,d1x0,d2x0,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax3,d1x0,d2x0,d3x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,hs,rv,lmu2,g0x0,wax2,d0x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,hs,rv,lmu2,g0x0,wax2,d0x0,d2x2]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax2,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,hs,rv,lmu,g0x0,wax2,d1x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax2,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax2,d0x0,d2x0,d2x3]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 w (0) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,re,uk,ue,hk,g0x0,wax0,wax2,d2x2,d3x0,d4x0]
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,hs,g0x0,wax0,wax2,d2x2,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,uk,ur,hk,g0x0,wax0,wax2,d2x2,d3x0,d5x0,d5x1]
       ·have vr:=hv d3x0
        rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hs,g0x0,wax0,wax2,d0x0,d2x2,d3x0,d3x5,d4x0]
        ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
         ·linarith only[h.q.he.2,vr,d5x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hs,g0x0,wax0,wax2,d2x2,d3x0,d3x5,d5x0]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,lmu2,g0x0,y2,y,d0x0,d1x0]
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,lmu2,lmu,g0x0,y2,y,d0x0,d1x0]
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hs,lmu,g0x0,y2,y,d0x0,d1x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hs,lmu2,g0x0,y2,y,d0x0,d1x0,d2x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,cm,hs,rv,lmu,g0x0,y2,y,d1x1,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ue,cm,hs,rv,g0x0,y2,y,d1x0,d1x1,d2x0]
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
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2,d0x2]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·rcases step53 r (230) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d2x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,d0x1,d1x0,d2x0,d3x0]
       ·rcases splitGap53 h.q.hp (by decide) (115) with d4x0|d4x0
        ·linarith only[h.q.he.2,hg,high.eq,wax0,d3x1,d3x3,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,d0x1,d2x0,d3x0,d3x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,d0x1,d2x1,d2x2]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax3,d0x3]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·rcases step53 r (179) with d1x0|d1x0
     ·rcases step53 i (0) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0,d2x0]
      ·rcases step53 r (178) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d3x0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
         ·rcases step53 k (165) with d6x0|d6x0
          ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,d3x0,d6x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax2,d0x0,d0x2,d2x0,d3x0,d4x0,d6x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,hg,high.eq,wax0,d1x0,d5x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d1x0,d4x2]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
        ·rcases splitGap53 h.q.hp (by decide) (89) with d5x0|d5x0
         ·linarith only[h.q.he.2,d1x0,d5x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,g0x0,wax0,wax2,d0x2,d2x0,d3x0,d4x0,d5x0]
        ·rcases splitGap53 h.q.hp (by decide) (89) with d5x0|d5x0
         ·linarith only[h.q.he.2,d1x0,d5x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax2,d0x2,d2x0,d3x0,d4x0,d5x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
         ·linarith only[ay,d4x1,d5x0]
         ·rcases step53 r (180) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ya,hg,high.eq,wax0,wax2,d0x2,d3x0,d5x0,d6x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax2,d0x2,d2x0,d3x0,d6x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hg,high.eq,wax0,wax2,d0x2,d3x0,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax2,d0x2,d2x0,d3x1,d3x2]
      ·rcases step53 r (180) with d3x0|d3x0
       ·linarith only[hg,high.eq,wax0,d2x1,d2x3,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax2,d0x2,d2x0,d2x1,d2x5,d3x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·linarith only[d0x0,d1x0]
     ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
      ·linarith only[wax0,d2x0]
      ·linarith only[wax0,d2x0]
      ·linarith only[wax0,d2x0]
      ·linarith only[wax0,d2x0]
      ·linarith only[wax0,d2x0]
      ·linarith only[wax0,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x1,d2x2]
      ·linarith only[wax0,d2x0]
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d2x0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 a (0) with d4x0|d4x0
        ·rcases step53 k (213) with d5x0|d5x0
         ·rcases step53 r (170) with d6x0|d6x0
          ·linarith only[h.q.ha,hg,high.eq,d0x1,d2x0,d6x0]
          ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x2,d3x0,d5x0]
        ·rcases step53 p (798) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x2,d5x0]
         ·rcases step53 i (0) with d6x0|d6x0
          ·linarith only[h.q.hc,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x2,d0x3,d1x2,d3x0,d4x0,d6x0]
          ·linarith only[h.q.hc,h.q.he.2,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x2,d2x0,d3x0,d5x0,d6x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x3,d1x2,d3x0,d3x1,d3x5]
     ·linarith only[wax0,d1x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
      ·linarith only[wax0,d2x0]
      ·linarith only[wax0,d2x0]
      ·linarith only[wax0,d2x0]
      ·linarith only[wax0,d2x0]
      ·linarith only[wax0,d2x0]
      ·linarith only[wax0,d2x0]
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases step53 k (213) with d4x0|d4x0
        ·linarith only[lm,high.eq,g0x0,wax0,d0x1,d1x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d2x2,d4x0]
       ·linarith only[h.q.he.2,d0x1,d1x0,d3x0]
      ·linarith only[wax0,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x2]
     ·linarith only[wax0,d1x0]
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x2]
     ·linarith only[wax0,d1x0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[d0x0,d1x0]
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax0,y7,d1x1,d2x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,ut,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x2,d0x3,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[wax0,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.cz,ut,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x0,d2x1]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[d0x0,d1x0]
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax1,ge8,d1x1,d2x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x2,d0x3,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases extra with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2,_⟩|⟨d2x0,d2x1⟩
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[ge8,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.cz,ut,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x0,d2x1]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,y2,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,y2,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d2x1]
    ·rcases step53 p (373) with d2x0|d2x0
     ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,ut,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x2,d1x3,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 i (0) with d4x0|d4x0
       ·linarith only[h.q.hL,h.q.ha,h.cz,ut,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x2,d1x3,d3x0,d4x0]
       ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.cz,ut,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d1x3,d3x0,d3x1,d3x5]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.cz,ut,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d1x2,d2x0,d2x1]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,y2,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,y2,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

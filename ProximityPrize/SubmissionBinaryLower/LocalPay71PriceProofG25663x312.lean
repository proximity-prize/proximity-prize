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
theorem pay71PriceProofG25663x312:MixRules62 .aux 1024 ⟨30000003000,3000,30000003000,8163169160,30000008000,-30000000000,309,0,4457474023,5000,1761725639,2642593709,-23536517334,3304648615,1781785486,3072142914,0⟩ 479762867:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,uk,ezr,z0x0,z0x1,z0x2,d0x3,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,un,ezr,z0x0,z0x1,z0x2,d0x3,d2x0]
    ·rcases step53 k (-1) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.so,h.cz,h.pay.pos,ut,ez,z0x1,z0x2,d0x0,d0x3,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pos,re,ut,kwz,z0x1,z0x2,d0x3,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ez,az,z0x0,z0x1,z0x2,d0x3,d1x0,d1x1,d1x2]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ez,az,z0x0,z0x1,z0x2,d0x3,d1x0,d1x1,d1x2]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ez,az,z0x0,z0x1,z0x2,d0x3,d1x0,d1x1,d1x2]
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ez,az,z0x0,z0x1,z0x2,d0x3,d1x0,d1x1,d1x2,d1x3]
    ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ut,ez,z0x0,z0x1,z0x2,d0x3,d1x0,d1x1,d1x2,d1x3]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ezr,z0x0,z0x1,z0x2,d0x3,d0x4]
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
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,un,ezr,erz,az,hz.hw,z0x0,d1x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,un,ezr,erz,az,hz.hw,z0x0,d1x1,d2x1,d2x2]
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
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,un,ezr,erz,az,hz.hw,z0x0,d0x0,d2x1,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,un,ezr,erz,az,hz.hw,z0x0,d0x0,d2x1,d3x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,ez,z0x0,d0x0,d1x0,d1x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.limit,re,ut,ez,z0x0,d0x0,d1x0,d1x1,d2x1,d2x2]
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
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,z0x0,d1x0,d1x2,d1x3,d2x1,d3x0]
      ·rcases step53 p (1631) with d4x0|d4x0
       ·rcases splitGap53 h.q.hp (by decide) (85) with d5x0|d5x0
        ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,hz.hw,z0x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,erz,az,z0x0,d1x0,d2x1,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (85) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,erz,z0x0,d1x0,d2x1,d4x0,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,z0x0,d1x0,d2x1,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,erz,az,z0x0,d1x0,d1x2,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.limit,ut,ez,hz.hw,z0x0,d0x0,d1x0,d1x3,d2x1,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,z0x0,d0x0,d1x0,d1x3,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,re,ut,z0x0,d0x0,d1x0,d1x3,d2x1,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,erz,az,z0x0,d1x0,d1x2,d1x3,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,ut,erz,az,z0x0,d1x0,d1x2,d1x3,d2x1,d2x2]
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
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,hz.hw,z0x0,d1x0,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,z0x0,d1x0,d2x1,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,hz.hw,z0x0,d1x0,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,z0x0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,hz.hw,z0x0,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.limit,re,ut,ez,z0x0,d0x0,d1x0,d1x3,d2x1,d2x2]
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
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,hz.hw,z0x0,d1x0,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,hz.hw,z0x0,d1x0,d2x1,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,re,ut,hz.hw,z0x0,d1x0,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,hz.hw,z0x0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,hz.hw,z0x0,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.limit,re,ut,ez,z0x0,d0x0,d1x0,d1x3,d2x1,d2x2]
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
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ezr,erz,z0x0,d1x1,d2x1]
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
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,av,ezr,erz,az,z0x0,d0x0,d2x1,d3x1]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,ez,z0x0,d0x0,d1x0,d1x1,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,z0x0,d0x0,d1x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,z0x0,d0x0,d1x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,erz,az,z0x0,d1x0,d1x2,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,ez,z0x0,d0x0,d1x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,ez,z0x0,d0x0,d1x0,d1x3,d2x1]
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
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ezr,erz,z0x0,d1x1,d2x1]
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
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,av,ezr,erz,az,z0x0,d0x0,d2x1,d3x1]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,ez,z0x0,d0x0,d1x0,d1x1,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,ut,erz,z0x0,d0x0,d1x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,re,ut,z0x0,d0x0,d1x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,erz,az,z0x0,d1x0,d1x2,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,ez,z0x0,d0x0,d1x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases mix with ⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,ez,z0x0,d0x0,d1x0,d1x3,d2x1]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,um,ut,uk,ez,kwz,z0x0,d0x1,d0x2]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with d2x0|d2x0
     ·linarith only[h.q.hv.1,ez,kwz,z0x0,d2x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·linarith only[d1x0,d3x0]
      ·rcases step53 k (-1) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.so,h.pay.pos,ut,d0x0,d0x1,d0x2,d1x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,ut,d0x0,d0x1,d0x2,d1x0,d2x0,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.floor,ut,ez,z0x0,d0x1,d0x2,d1x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.so,ut,ez,z0x0,d0x1,d0x2,d1x0,d3x1,d3x2,d3x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.so,h.pay.floor,ut,ez,z0x0,d0x1,d0x2,d1x0,d3x1,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,ut,ez,z0x0,d0x1,d0x2,d1x0,d3x1,d3x2,d3x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.so,ut,ez,z0x0,d0x1,d0x2,d1x0,d3x1,d3x2,d3x3]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with d3x0|d3x0
      ·linarith only[h.q.hv.1,ez,kwz,z0x0,d3x0]
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·linarith only[d1x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.pay.pos,d0x0,d0x1,d0x2,d2x0,d3x0,d4x0]
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases splitGap53 h.modT (by decide) (2) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pos,uk,ez,z0x0,d0x1,d0x2,d1x1,d2x0,d2x2,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pos,uk,ez,z0x0,d0x1,d0x2,d2x0,d3x0,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (127) with d4x0|d4x0
       ·linarith only[h.q.hv.1,ez,kwz,z0x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.pay.pos,um,d0x0,d0x1,d0x2,d1x1,d2x2,d3x0,d4x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,um,ut,uk,ez,kwz,d0x0,d0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.floor,um,ut,av,uk,cm,hg,d0x0,d1x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,d0x0,d1x0,d1x2]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,cm,hg,z0x0,d0x0,d1x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,cm,hg,z0x0,d0x0,d1x2]
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,z0x0,d0x0,d1x0,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,z0x0,d0x0,d1x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,z0x0,d0x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,z0x0,d0x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·linarith only[z0x0,d2x0]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,cm,hg,z0x0,d0x0,d1x0,d2x2]
     ·linarith only[z0x0,d2x0]
     ·linarith only[z0x0,d2x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,z0x0,d0x0,d1x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,z0x0,d0x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·linarith only[z0x0,d3x0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,z0x0,d0x0,d2x0,d2x1,d3x2]
      ·linarith only[z0x0,d3x0]
      ·linarith only[z0x0,d3x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[z0x0,d0x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d1x0]
    ·linarith only[z0x0,d1x1]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pos,um,ut,cm,ef,gr,her,hw,z0x0,d0x1,d1x2]
    ·linarith only[d0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[d0x0,d1x1]
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ut,av,cm,gr,her,hw,d0x0,d1x1]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x1]
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ut,av,cm,gr,her,hw,z0x0,d0x1]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[z0x0,d0x0]
   ·linarith only[z0x0,d0x1]
   ·linarith only[z0x0,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ut,av,cm,gr,her,hw,z0x0,d0x1]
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
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,hL,hX,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax0,d1x0,d2x1,d2x2,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax0,d1x0,d2x1,d2x2,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax0,d1x0,d2x0,d2x1,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,hL,hX,wax0,d1x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax0,d1x0,d2x1,d2x2,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax0,d1x0,d2x1,d2x2,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax0,d1x0,d2x0,d2x1,d2x2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,hL,hX,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax0,d2x0,d3x1,d3x2,d3x3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax0,d2x0,d3x1,d3x2,d3x3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax0,d2x0,d3x0,d3x1,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,hL,hX,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax0,d2x0,d3x1,d3x2,d3x3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax0,d2x0,d3x1,d3x2,d3x3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax0,d2x0,d3x0,d3x1,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax0,d1x0,d2x0,d3x1,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax0,d1x0,d2x0,d3x1,d3x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax1,wax2,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax1,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax0,wax1,d1x0,d2x2,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax0,d1x0,d2x0,d2x1,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax1,wax2,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax0,wax1,wax2,d1x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax0,wax1,d1x0,d2x2,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax0,d1x0,d2x0,d2x1,d2x2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax1,wax2,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax1,wax2,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax0,wax1,d2x0,d3x2,d3x3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax0,d2x0,d3x0,d3x1,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax1,wax2,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax1,wax2,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax0,wax1,d2x0,d3x2,d3x3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax0,d2x0,d3x0,d3x1,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax0,d1x0,d2x0,d3x1,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax0,d1x0,d2x0,d3x1,d3x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax1,wax2,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax1,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax1,wax2,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax0,d1x0,d2x0,d2x1,d2x2]
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax1,wax2,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax1,wax2,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hk,g0x0,wax1,wax2,d0x0,d2x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hk,g0x0,d0x0,d2x0,d3x0,d3x1,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d2x1,d3x0]
       ·linarith only[hg,d2x1,d3x0]
       ·linarith only[hg,d2x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax0,d1x0,d2x0,d3x1,d3x2]
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax1,wax2,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax1,wax2,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax0,wax1,wax2,d2x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax0,d2x0,d3x0,d3x1,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax1,wax2,d0x0,d3x0,d3x1]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax1,wax2,d0x0,d3x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hk,g0x0,wax1,wax2,d0x0,d1x0,d3x3]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hk,g0x0,d0x0,d1x0,d3x0,d3x1,d3x2]
     ·rcases nu with d2x0|d2x0
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax0,d1x0,d2x0,d3x1,d3x2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[hg,d1x1,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax0,d1x0,d2x0,d3x1,d3x2]
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax0,wax1,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax0,wax1,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax0,wax1,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,re,ut,av,hg,hk,lmu2,xmu2,d0x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax0,wax1,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax0,wax1,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,hg,hk,wax0,wax1,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,re,ut,av,hg,hk,lmu2,xmu2,d0x0,d2x2]
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax0,wax1,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax0,wax1,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax0,wax1,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,re,ut,av,hg,hk,lmu,xmu,d1x0,d2x2]
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax0,wax1,d0x0,d2x0,d2x1]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax0,wax1,d0x0,d2x0,d2x3]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hg,hk,wax0,wax1,d0x0,d2x0,d2x3]
      ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hk,g0x0,wax0,wax1,d0x0,d2x2,d3x0]
       ·rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hk,g0x0,wax0,wax1,d1x0,d2x2,d4x0]
        ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
         ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,re,ut,ie,hk,g0x0,wax0,wax1,d2x2,d5x0]
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,re,ie,hk,g0x0,wax0,wax1,d2x2,d5x0,d6x0]
          ·rcases step53 T (7) with d7x0|d7x0
           ·rcases splitGap53 h.modT (by decide) (1) with d8x0|d8x0
            ·rcases step53 r (1) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,um,hk,g0x0,wax0,wax1,d2x2,d5x1,d6x2,d6x4,d8x0,d9x0]
             ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,uk,hk,g0x0,wax0,wax1,d2x2,d5x1,d6x0,d6x2,d9x0]
            ·linarith only[d6x0,d7x0,d8x0]
           ·rcases splitGap53 h.modT (by decide) (1) with d8x0|d8x0
            ·linarith only[um,d7x0,d8x0]
            ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,uk,ur,hk,g0x0,wax0,wax1,d2x2,d6x0,d8x0]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,av,cm,hk,hX,lmu2,xmu2,g0x0,y2,d0x0]
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hk,lmu2,xmu2,g0x0,y2,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[g0x0,d2x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,re,um,ut,uk,ur,hk,xmu2,g0x0,y2,d1x0,d1x1,d2x1]
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,re,ut,ie,hk,xmu2,y2,d1x0,d1x1,d2x0,d2x1,d3x0]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,re,ie,hk,xmu2,y2,d1x0,d1x1,d2x0,d2x1,d3x0,d4x0]
       ·rcases step53 T (7) with d5x0|d5x0
        ·rcases splitGap53 h.modT (by decide) (1) with d6x0|d6x0
         ·rcases step53 r (1) with d7x0|d7x0
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,um,hk,xmu2,y2,d1x0,d1x1,d2x0,d2x1,d3x1,d4x2,d4x4,d6x0,d7x0]
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,uk,hk,xmu2,y2,d1x0,d1x1,d2x0,d2x1,d3x1,d4x0,d4x2,d7x0]
         ·linarith only[d4x0,d5x0,d6x0]
        ·rcases splitGap53 h.modT (by decide) (1) with d6x0|d6x0
         ·linarith only[um,d5x0,d6x0]
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,uk,ur,hk,xmu2,y2,d1x0,d1x1,d2x0,d2x1,d4x0,d6x0]
     ·linarith only[h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,re,um,ut,uk,ur,cm,hk,xmu2,y2,d1x0,d1x1,d2x1]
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
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,ut,av,hg,la,hw,high.eq,wax0,wax1,d0x2]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·rcases step53 r (921) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,d0x1,d1x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,d0x1,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,d0x1,d2x1,d2x2]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax2,d0x3]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·linarith only[wax0,d0x0]
    ·rcases step53 r (716) with d1x0|d1x0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,d0x2,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,d0x2,d2x1,d2x2]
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
      ·rcases splitGap53 h.q.hp (by decide) (340) with d3x0|d3x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d3x0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0]
        ·rcases splitGap53 h.q.hp (by decide) (341) with d5x0|d5x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d4x2,d5x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,d1x1,d2x2,d5x0]
      ·linarith only[wax0,d2x0]
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d2x0]
      ·rcases step53 p (3358) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3,d1x2,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2,d2x0,d3x0]
     ·linarith only[wax0,d1x0]
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,lm,high.eq,high.w5,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2,d2x0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d2x0,d2x1]
     ·linarith only[wax0,d1x0]
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2]
     ·linarith only[wax0,d1x0]
    ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[wax0,d1x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2]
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
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,d1x1,d2x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w5,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[wax0,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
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
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,ge8,d1x1,d2x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w5,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases extra with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2,_⟩|⟨d1x0,d1x1⟩
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[ge8,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,ut,av,lm,la,high.eq,g0x0,g0x1,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,ut,av,lm,la,high.eq,g0x0,g0x1,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,ut,av,lm,la,high.eq,g0x0,g0x1,y2]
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
theorem pay71PriceProofG25663x354:MixRules62 .skip 256 ⟨30000003000,8682503021,-29999997000,-5026127994,30000008000,-13708636015,-5026135994,0,3873538210,30000005000,1747510708,2230605376,-11277072138,30000000100,0,541523030,1072501005⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ezr,z0x0,z0x2,z0x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,z0x0,z0x1,d1x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,um,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,d2x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d0x0,d1x0,d1x1]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x2,d1x3,d2x0]
     ·rcases step53 p (351) with d3x0|d3x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
       ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,hz.hw,z0x0,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,ut,ez,erz,az,z0x0,z0x1,d1x0,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,ut,ez,erz,az,z0x0,z0x1,d1x0,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,erz,az,z0x0,z0x1,d1x0,d1x2,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hz.hw,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,erz,az,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·linarith only[d1x0,d2x0]
     ·linarith only[d1x1,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d0x0,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hz.hw,z0x0,z0x1,d1x0,d2x1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hz.hw,z0x0,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,hz.hw,z0x0,z0x1,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d0x0,d1x0,d1x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,z0x0,z0x1,d1x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,um,ez,ezr,erz,az,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d0x0,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,erz,z0x0,z0x1,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,erz,az,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d0x0,d1x0,d1x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,ez,ezr,erz,z0x0,z0x1,d1x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,um,ez,ezr,erz,az,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d0x0,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,erz,z0x0,z0x1,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,erz,az,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d0x0,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d0x0,d1x0,d1x3]
  ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pos,um,ut,uv,uk,ez,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases hf with d1x0|d1x0
    ·rcases step53 p (10189) with d2x0|d2x0
     ·rcases step53 w (-2566) with d3x0|d3x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.pay.floor,ie,d2x0,d3x0]
      ·rcases splitMultiple53 hb0 (by decide) (-49) with d4x0|d4x0
       ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.floor,ut,cm,ie,z0x1,d0x0,d1x0,d3x0,d4x0]
       ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.floor,ut,cm,hg,ie,z0x1,d0x0,d1x0,d4x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases step53 w (-2566) with d4x0|d4x0
       ·rcases step53 r (511) with d5x0|d5x0
        ·rcases step53 p (10193) with d6x0|d6x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.hK,uk,lf,d0x0,d4x0,d5x0,d6x0]
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hK,h.bi,h.cz,ut,ie,lf,z0x1,d0x0,d3x0,d5x0,d7x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hg,ie,lf,z0x1,d0x0,d1x0,d4x0,d7x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.floor,ut,ie,lf,z0x1,d0x0,d3x0,d5x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.q.hK,h.bi,h.cz,ut,ie,z0x1,d0x0,d2x0,d3x0,d4x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.q.hK,h.bi,h.cz,ut,hg,ie,z0x1,d0x0,d1x0,d2x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,uk,hg,ie,lf,z0x1,d0x0,d1x0,d5x0,d5x1,d5x5]
      ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.floor,ut,ie,lf,z0x1,d0x0,d1x0,d3x0,d3x1]
      ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.floor,ut,ie,lf,z0x1,d0x0,d1x0,d3x0,d3x1]
      ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.q.hK,h.bi,h.cz,h.pay.floor,ut,ie,lf,z0x1,d0x0,d1x0,d3x0,d3x1]
    ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,ut,cm,hg,ie,z0x0,z0x1,d0x0,d1x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.floor,av,uk,cm,hg,ie,z0x1,d0x2,d1x0]
    ·linarith only[h.q.hX,h.q.he.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,av,cm,hg,ie,z0x0,z0x1,d0x0,d0x1,d1x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,cm,hg,ie,ef,gr,z0x0,z0x2]
  ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ut,av,cm,ie,gr,her,hw,z0x0,z0x2]
  ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ut,av,cm,ie,gr,her,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,hs,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hk,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,hs,wax0,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hk,wax0,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,hs,wax0,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hk,wax0,wax2,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ur,ie,hk,hs,rv,g0x0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,cm,ie,hk,hs,hX,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pos,un,ut,ur,cm,ie,hk,hs,rv,xmu,g0x0,y,d0x0]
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
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,hw,high.eq,wax0,wax2]
   ·rcases step53 r (230) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (114) with d1x0|d1x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d1x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,d0x0,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,d1x0,d2x0,d3x0]
      ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
       ·linarith only[h.q.he.2,hg,high.eq,wax0,d2x1,d2x3,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,d1x0,d2x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,uv,hg,ie,high.eq,wax0,wax1,d1x1,d1x2]
   ·rcases splitGap53 h.q.hp (by decide) (102) with d0x0|d0x0
    ·rcases step53 k (153) with d1x0|d1x0
     ·rcases step53 r (204) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax2,wax3,d0x0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,wax0,wax2,wax3,d0x0,d1x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax2,wax3,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,uv,hg,ie,high.eq,wax0,wax2,wax3,d1x1,d1x2]
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,high.eq,wax0,wax1,wax2,d0x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,um,uv,hg,ie,high.eq,wax0,wax1,wax2,d1x1,d1x2]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[d0x0,d1x0]
      ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d2x0]
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases splitGap53 h.modT (by decide) (215) with d4x0|d4x0
         ·rcases step53 w (341) with d5x0|d5x0
          ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,av,hg,ie,high.eq,wax0,y7,d1x1,d3x0,d4x0,d5x0]
          ·rcases step53 e (0) with d6x0|d6x0
           ·rcases step53 T (853) with d7x0|d7x0
            ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ie,lm,high.eq,g0x0,wax0,y7,d1x1,d3x0,d5x0,d7x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,y7,d3x0,d5x0,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.cz,lm,high.eq,high.w2,g0x0,wax0,y7,d1x1,d2x0,d3x0,d4x0,d6x0]
         ·rcases step53 a (0) with d5x0|d5x0
          ·rcases step53 r (170) with d6x0|d6x0
           ·linarith only[h.q.hv.1,h.q.ha,hg,ie,lm,d2x0,d6x0]
           ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,h.pay.floor,un,av,ie,high.eq,g0x0,wax0,y7,d1x1,d4x0,d5x0,d6x0]
          ·rcases splitGap53 h.modT (by decide) (216) with d6x0|d6x0
           ·rcases step53 e (0) with d7x0|d7x0
            ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,y7,d3x0,d4x0,d5x0,d7x0]
            ·rcases h.vCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4,d8x5⟩
             ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,ie,lm,high.eq,g0x0,wax0,y7,d1x1,d2x0,d3x0,d6x0,d7x0,d8x0]
             ·linarith only[un,d4x0,d8x4]
           ·rcases step53 k (276) with d7x0|d7x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d7x0]
            ·rcases h.vCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4,d8x5⟩
             ·rcases step53 p (789) with d9x0|d9x0
              ·rcases step53 T (868) with d10x0|d10x0
               ·rcases step53 a (1) with d11x0|d11x0
                ·linarith only[h.q.hv.1,h.pay.floor,un,ie,high.eq,g0x0,eq7,d1x1,d7x0,d9x0,d10x0,d11x0]
                ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,h.pay.floor,hg,ie,high.eq,eq7,y7,d1x1,d3x0,d6x0,d7x0,d8x0,d11x0]
               ·rcases splitGap53 h.modT (by decide) (217) with d11x0|d11x0
                ·linarith only[d3x0,d10x0,d11x0]
                ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,hg,ie,high.eq,eq7,y7,d3x0,d5x0,d7x0,d11x0]
              ·rcases step53 e (0) with d10x0|d10x0
               ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,y7,d3x0,d5x0,d6x0,d10x0]
               ·rcases step53 b (0) with d11x0|d11x0
                ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,high.eq,g0x0,eq7,y7,d1x1,d2x0,d3x0,d6x0,d7x0,d8x0,d10x0,d11x0]
                ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,g0x0,eq7,y7,d1x1,d2x0,d3x0,d5x0,d7x0,d8x0,d9x0,d10x0,d11x0]
             ·linarith only[un,d6x0,d8x4]
        ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d3x2,d4x0]
         ·rcases splitGap53 h.modT (by decide) (213) with d5x0|d5x0
          ·rcases step53 p (817) with d6x0|d6x0
           ·rcases step53 k (277) with d7x0|d7x0
            ·linarith only[h.q.hv.1,ie,lm,high.eq,high.w5,g0x0,wax0,d1x1,d3x0,d5x0,d6x0,d7x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,uv,high.eq,g0x0,eq7,y7,d1x1,d3x0,d5x0,d6x0,d7x0]
           ·rcases step53 k (277) with d7x0|d7x0
            ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.cz,um,ie,high.eq,high.w5,g0x0,wax0,y7,d1x1,d4x0,d5x0,d7x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,uv,high.eq,g0x0,eq7,y7,d1x1,d3x0,d3x2,d5x0,d7x0]
          ·rcases step53 a (3) with d6x0|d6x0
           ·rcases step53 k (277) with d7x0|d7x0
            ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d4x0,d6x0,d7x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,uv,ie,high.eq,g0x0,eq7,y7,d1x1,d3x0,d3x2,d7x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
            ·linarith only[ay,d6x0,d7x0]
            ·rcases step53 r (172) with d8x0|d8x0
             ·linarith only[h.q.hv.1,hg,ie,lm,d4x0,d6x0,d8x0]
             ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,y7,d1x1,d8x0]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w5,g0x0,wax0,y7,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·linarith only[d0x0,d1x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d1x1]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w5,g0x0,wax1,ge8,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.he.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x2]
   ·linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,cm,ie,lm,high.eq,high.w2,g0x1,y]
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
theorem pay71PriceProofG25663x478gen71s0r17 {P:ℤ} (hp0:256≤P):Rules53 .g P ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,re,ut,uk,ezr,erz,z0x0,z0x1,z0x3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,hmin,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ue,hmin,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ue,hmin,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uk,hmin,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,uk,hmin,hg,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hmin,hg,z0x0,z0x1,d0x0]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases splitMultiple53 hwke (by decide) (172) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,z0x0,z0x1,d0x0,d2x0]
     ·rcases splitMultiple53 h.hd (by decide) (16) with d3x0|d3x0
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,z0x0,z0x1,d0x0,d2x0,d3x0]
      ·rcases step53 k (122) with d4x0|d4x0
       ·rcases step53 i (0) with d5x0|d5x0
        ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,z0x0,d0x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,z0x0,z0x1,d0x0,d3x0,d5x0]
       ·rcases splitMultiple53 h.hd (by decide) (17) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,av,cm,hg,z0x0,z0x1,d0x0,d4x0,d5x0,d6x0]
         ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,cm,hg,z0x0,z0x1,d0x0,d3x0,d6x0,d6x1,d6x5]
        ·rcases step53 k (129) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,z0x0,z0x1,d0x0,d5x0,d6x0]
         ·rcases splitMultiple53 h.hd (by decide) (18) with d7x0|d7x0
          ·rcases h.vCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4,d8x5⟩
           ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,av,cm,hg,z0x0,z0x1,d0x0,d6x0,d7x0,d8x0]
           ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,cm,hg,z0x0,z0x1,d0x0,d5x0,d8x0,d8x1,d8x5]
          ·rcases splitGap53 h.q.hp (by decide) (166) with d8x0|d8x0
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,z0x0,d0x0,d7x0,d8x0]
           ·rcases splitMultiple53 h.hd (by decide) (19) with d9x0|d9x0
            ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,z0x0,z0x1,d0x0,d8x0,d9x0]
            ·rcases splitMultiple53 hwke (by decide) (215) with d10x0|d10x0
             ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,z0x0,d0x0,d9x0,d10x0]
             ·rcases splitMultiple53 h.hd (by decide) (20) with d11x0|d11x0
              ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,z0x0,z0x1,d0x0,d10x0,d11x0]
              ·rcases splitGap53 h.q.hp (by decide) (184) with d12x0|d12x0
               ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,z0x0,z0x1,d0x0,d11x0,d12x0]
               ·rcases splitMultiple53 h.hd (by decide) (21) with d13x0|d13x0
                ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,z0x0,z0x1,d0x0,d12x0,d13x0]
                ·rcases step53 k (158) with d14x0|d14x0
                 ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,z0x0,z0x1,d0x0,d13x0,d14x0]
                 ·rcases splitMultiple53 h.hd (by decide) (22) with d15x0|d15x0
                  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,z0x0,z0x1,d0x0,d14x0,d15x0]
                  ·rcases step53 k (165) with d16x0|d16x0
                   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,z0x0,z0x1,d0x0,d15x0,d16x0]
                   ·rcases splitMultiple53 h.hd (by decide) (23) with d17x0|d17x0
                    ·rcases h.vCases with d18x0|⟨d18x0,d18x1,d18x2,d18x3,d18x4,d18x5⟩
                     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,av,cm,hg,z0x0,z0x1,d0x0,d16x0,d17x0,d18x0]
                     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,cm,hg,z0x0,z0x1,d0x0,d15x0,d18x0,d18x1,d18x5]
                    ·rcases splitGap53 h.q.hp (by decide) (210) with d18x0|d18x0
                     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,z0x0,d0x0,d17x0,d18x0]
                     ·rcases splitMultiple53 h.hd (by decide) (24) with d19x0|d19x0
                      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,z0x0,z0x1,d0x0,d18x0,d19x0]
                      ·rcases splitMultiple53 hwke (by decide) (269) with d20x0|d20x0
                       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,z0x0,d0x0,d19x0,d20x0]
                       ·rcases splitMultiple53 h.hd (by decide) (25) with d21x0|d21x0
                        ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,z0x0,z0x1,d0x0,d20x0,d21x0]
                        ·rcases splitGap53 h.q.hp (by decide) (228) with d22x0|d22x0
                         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,z0x0,z0x1,d0x0,d21x0,d22x0]
                         ·rcases splitMultiple53 h.hd (by decide) (26) with d23x0|d23x0
                          ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,z0x0,z0x1,d0x0,d22x0,d23x0]
                          ·rcases step53 k (194) with d24x0|d24x0
                           ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,z0x0,z0x1,d0x0,d23x0,d24x0]
                           ·rcases splitMultiple53 h.hd (by decide) (27) with d25x0|d25x0
                            ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,z0x0,z0x1,d0x0,d24x0,d25x0]
                            ·rcases step53 k (201) with d26x0|d26x0
                             ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,z0x0,z0x1,d0x0,d25x0,d26x0]
                             ·rcases splitMultiple53 h.hd (by decide) (28) with d27x0|d27x0
                              ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,z0x0,z0x1,d0x0,d26x0,d27x0]
                              ·rcases splitGap53 h.q.hp (by decide) (254) with d28x0|d28x0
                               ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,z0x0,d0x0,d27x0,d28x0]
                               ·rcases splitMultiple53 h.hd (by decide) (29) with d29x0|d29x0
                                ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,z0x0,z0x1,d0x0,d28x0,d29x0]
                                ·rcases splitMultiple53 hwke (by decide) (323) with d30x0|d30x0
                                 ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,z0x0,d0x0,d29x0,d30x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (30) with d31x0|d31x0
                                  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,z0x0,z0x1,d0x0,d30x0,d31x0]
                                  ·rcases splitGap53 h.q.hp (by decide) (272) with d32x0|d32x0
                                   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,z0x0,z0x1,d0x0,d31x0,d32x0]
                                   ·rcases splitMultiple53 h.hd (by decide) (31) with d33x0|d33x0
                                    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,z0x0,z0x1,d0x0,d32x0,d33x0]
                                    ·rcases step53 k (230) with d34x0|d34x0
                                     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,z0x0,z0x1,d0x0,d33x0,d34x0]
                                     ·rcases splitMultiple53 h.hd (by decide) (32) with d35x0|d35x0
                                      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,cm,hg,z0x0,z0x1,d0x0,d34x0,d35x0]
                                      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,z0x0,z0x1,d0x0,d35x0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,cm,hmin,z0x0,z0x1,d0x0,d1x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[hmin,z0x0,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,hmin,gr,her,z0x0,z0x2,d0x1]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,gr,her,hw,z0x2,d0x0]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,uv,cm,hmin,gr,her,hw,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,ut,uv,cm,hmin,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,hk,hL,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hmin,hg,hk,hL,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,hk,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,hmin,hg,hk,wax0,wax1,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,hk,lmu,wax0,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hmin,hg,hk,lmu,wax0,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,re,ut,ur,ue,hmin,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,cm,hmin,hk,hL,lmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,uv,ue,cm,hmin,hk,rv,lmu,g0x0,y,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,hmin,hg,la,high.eq,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hmin,hg,high.eq,wax0,wax1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax3]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitMultiple53 hgap (by decide) (38) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,uv,hmin,hg,ie,high.eq,wax0,wax2,d0x0,d1x0]
     ·rcases splitMultiple53 h.hd (by decide) (16) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,la,high.eq,g0x0,wax0,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax2,d0x0,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hmin,hg,high.eq,wax0,wax2,d0x1,d0x2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,av,hmin,lm,high.w5,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·linarith only[d0x0,d3x0]
       ·rcases splitMultiple53 hgre (by decide) (1) with d4x0|d4x0
        ·rcases step53 e (0) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,av,hmin,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x0,d2x0,d5x0]
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases step53 p (1682) with d7x0|d7x0
           ·rcases step53 w (341) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,yn,ya,hmin,hg,high.eq,wax0,wax1,wax2,d1x0,d3x1,d6x0,d7x0,d8x0]
            ·rcases splitMultiple53 h.hd (by decide) (16) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d6x0,d8x0,d9x0]
             ·rcases splitMultiple53 hrp (by decide) (-46) with d10x0|d10x0
              ·rcases splitMultiple53 h.hd (by decide) (17) with d11x0|d11x0
               ·linarith only[high.eq,g0x0,d4x0,d10x0,d11x0]
               ·rcases splitMultiple53 hrp (by decide) (-49) with d12x0|d12x0
                ·rcases splitMultiple53 hkpe (by decide) (61) with d13x0|d13x0
                 ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d12x0,d13x0]
                 ·rcases splitMultiple53 h.hd (by decide) (18) with d14x0|d14x0
                  ·linarith only[h.q.he.2,high.eq,wax0,d12x0,d13x0,d14x0]
                  ·rcases step53 k (253) with d15x0|d15x0
                   ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d4x0,d5x0,d6x0,d7x0,d14x0,d15x0]
                   ·rcases splitMultiple53 h.hd (by decide) (19) with d16x0|d16x0
                    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d7x0,d15x0,d16x0]
                    ·rcases splitMultiple53 hkpe (by decide) (67) with d17x0|d17x0
                     ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d16x0,d17x0]
                     ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d7x0,d17x0,d18x0]
                      ·rcases splitMultiple53 hrp (by decide) (-57) with d19x0|d19x0
                       ·rcases splitMultiple53 hkpe (by decide) (71) with d20x0|d20x0
                        ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d19x0,d20x0]
                        ·rcases splitMultiple53 h.hd (by decide) (21) with d21x0|d21x0
                         ·linarith only[h.q.he.2,high.eq,wax0,d19x0,d20x0,d21x0]
                         ·rcases step53 k (293) with d22x0|d22x0
                          ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d4x0,d5x0,d6x0,d7x0,d21x0,d22x0]
                          ·rcases splitMultiple53 h.hd (by decide) (22) with d23x0|d23x0
                           ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d7x0,d22x0,d23x0]
                           ·rcases splitMultiple53 hkpe (by decide) (77) with d24x0|d24x0
                            ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d23x0,d24x0]
                            ·rcases splitMultiple53 h.hd (by decide) (23) with d25x0|d25x0
                             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d7x0,d24x0,d25x0]
                             ·rcases splitMultiple53 hgap (by decide) (64) with d26x0|d26x0
                              ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d5x0,d6x0,d7x0,d25x0,d26x0]
                              ·rcases splitMultiple53 hkpe (by decide) (81) with d27x0|d27x0
                               ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d26x0,d27x0]
                               ·rcases splitMultiple53 h.hd (by decide) (24) with d28x0|d28x0
                                ·linarith only[h.q.he.2,wax0,d26x0,d27x0,d28x0]
                                ·rcases step53 w (533) with d29x0|d29x0
                                 ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hg,high.eq,wax0,wax1,wax2,d1x0,d3x1,d6x0,d7x0,d28x0,d29x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (25) with d30x0|d30x0
                                  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d7x0,d29x0,d30x0]
                                  ·rcases splitMultiple53 hkpe (by decide) (87) with d31x0|d31x0
                                   ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d30x0,d31x0]
                                   ·rcases splitMultiple53 h.hd (by decide) (26) with d32x0|d32x0
                                    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d7x0,d31x0,d32x0]
                                    ·rcases splitMultiple53 hkpe (by decide) (90) with d33x0|d33x0
                                     ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d32x0,d33x0]
                                     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d4x0,d5x0,d6x0,d7x0,d33x0]
                       ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d5x0,d6x0,d7x0,d18x0,d19x0]
                ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d5x0,d6x0,d7x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x0,d3x1,d5x0,d6x0,d7x0,d9x0,d10x0]
           ·rcases step53 w (341) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hmin,hg,high.eq,wax0,wax1,wax2,d1x0,d2x0,d6x0,d8x0]
            ·rcases splitMultiple53 h.hd (by decide) (16) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d6x0,d8x0,d9x0]
             ·rcases splitMultiple53 hrp (by decide) (-46) with d10x0|d10x0
              ·rcases splitMultiple53 h.hd (by decide) (17) with d11x0|d11x0
               ·linarith only[high.eq,g0x0,d4x0,d10x0,d11x0]
               ·rcases splitMultiple53 hrp (by decide) (-49) with d12x0|d12x0
                ·rcases splitMultiple53 hkpe (by decide) (61) with d13x0|d13x0
                 ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d12x0,d13x0]
                 ·rcases splitMultiple53 h.hd (by decide) (18) with d14x0|d14x0
                  ·linarith only[h.q.he.2,high.eq,wax0,d12x0,d13x0,d14x0]
                  ·rcases step53 p (2002) with d15x0|d15x0
                   ·rcases step53 k (253) with d16x0|d16x0
                    ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d4x0,d5x0,d6x0,d14x0,d16x0]
                    ·rcases splitMultiple53 h.hd (by decide) (19) with d17x0|d17x0
                     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d15x0,d16x0,d17x0]
                     ·rcases splitMultiple53 hkpe (by decide) (67) with d18x0|d18x0
                      ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d17x0,d18x0]
                      ·rcases splitMultiple53 h.hd (by decide) (20) with d19x0|d19x0
                       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d15x0,d18x0,d19x0]
                       ·rcases splitMultiple53 hrp (by decide) (-57) with d20x0|d20x0
                        ·rcases splitMultiple53 hkpe (by decide) (71) with d21x0|d21x0
                         ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d20x0,d21x0]
                         ·rcases splitMultiple53 h.hd (by decide) (21) with d22x0|d22x0
                          ·linarith only[h.q.he.2,high.eq,wax0,d20x0,d21x0,d22x0]
                          ·rcases step53 k (293) with d23x0|d23x0
                           ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d4x0,d5x0,d6x0,d15x0,d22x0,d23x0]
                           ·rcases splitMultiple53 h.hd (by decide) (22) with d24x0|d24x0
                            ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d15x0,d23x0,d24x0]
                            ·rcases splitMultiple53 hkpe (by decide) (77) with d25x0|d25x0
                             ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d24x0,d25x0]
                             ·rcases splitMultiple53 h.hd (by decide) (23) with d26x0|d26x0
                              ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d15x0,d25x0,d26x0]
                              ·rcases splitMultiple53 hgap (by decide) (64) with d27x0|d27x0
                               ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d5x0,d6x0,d15x0,d26x0,d27x0]
                               ·rcases splitMultiple53 hkpe (by decide) (81) with d28x0|d28x0
                                ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d27x0,d28x0]
                                ·rcases splitMultiple53 h.hd (by decide) (24) with d29x0|d29x0
                                 ·linarith only[h.q.he.2,wax0,d27x0,d28x0,d29x0]
                                 ·rcases step53 w (533) with d30x0|d30x0
                                  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hg,high.eq,wax0,wax1,wax2,d1x0,d3x1,d6x0,d15x0,d29x0,d30x0]
                                  ·rcases splitMultiple53 h.hd (by decide) (25) with d31x0|d31x0
                                   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d15x0,d30x0,d31x0]
                                   ·rcases splitMultiple53 hkpe (by decide) (87) with d32x0|d32x0
                                    ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d31x0,d32x0]
                                    ·rcases splitMultiple53 h.hd (by decide) (26) with d33x0|d33x0
                                     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d15x0,d32x0,d33x0]
                                     ·rcases splitMultiple53 hkpe (by decide) (90) with d34x0|d34x0
                                      ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d33x0,d34x0]
                                      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d4x0,d5x0,d6x0,d15x0,d34x0]
                        ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d5x0,d6x0,d15x0,d19x0,d20x0]
                   ·rcases step53 k (253) with d16x0|d16x0
                    ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d4x0,d5x0,d6x0,d14x0,d16x0]
                    ·rcases splitMultiple53 h.hd (by decide) (19) with d17x0|d17x0
                     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d6x0,d16x0,d17x0]
                     ·rcases splitMultiple53 hkpe (by decide) (67) with d18x0|d18x0
                      ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d17x0,d18x0]
                      ·rcases splitMultiple53 h.hd (by decide) (20) with d19x0|d19x0
                       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,wax1,wax2,d1x0,d2x0,d6x0,d18x0,d19x0]
                       ·rcases splitMultiple53 hrp (by decide) (-57) with d20x0|d20x0
                        ·rcases splitMultiple53 hkpe (by decide) (71) with d21x0|d21x0
                         ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d20x0,d21x0]
                         ·rcases splitMultiple53 h.hd (by decide) (21) with d22x0|d22x0
                          ·linarith only[h.q.he.2,high.eq,wax0,d20x0,d21x0,d22x0]
                          ·rcases step53 p (2322) with d23x0|d23x0
                           ·rcases step53 k (293) with d24x0|d24x0
                            ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d4x0,d5x0,d6x0,d22x0,d24x0]
                            ·rcases splitMultiple53 h.hd (by decide) (22) with d25x0|d25x0
                             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d23x0,d24x0,d25x0]
                             ·rcases splitMultiple53 hkpe (by decide) (77) with d26x0|d26x0
                              ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d25x0,d26x0]
                              ·rcases splitMultiple53 h.hd (by decide) (23) with d27x0|d27x0
                               ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d23x0,d26x0,d27x0]
                               ·rcases splitMultiple53 hgap (by decide) (64) with d28x0|d28x0
                                ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d5x0,d6x0,d23x0,d27x0,d28x0]
                                ·rcases splitMultiple53 hkpe (by decide) (81) with d29x0|d29x0
                                 ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d28x0,d29x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (24) with d30x0|d30x0
                                  ·linarith only[h.q.he.2,wax0,d28x0,d29x0,d30x0]
                                  ·rcases step53 w (533) with d31x0|d31x0
                                   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hg,high.eq,wax0,wax1,wax2,d1x0,d3x1,d6x0,d23x0,d30x0,d31x0]
                                   ·rcases splitMultiple53 h.hd (by decide) (25) with d32x0|d32x0
                                    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d23x0,d31x0,d32x0]
                                    ·rcases splitMultiple53 hkpe (by decide) (87) with d33x0|d33x0
                                     ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d32x0,d33x0]
                                     ·rcases splitMultiple53 h.hd (by decide) (26) with d34x0|d34x0
                                      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,wax1,wax2,d1x0,d3x1,d6x0,d23x0,d33x0,d34x0]
                                      ·rcases splitMultiple53 hkpe (by decide) (90) with d35x0|d35x0
                                       ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d34x0,d35x0]
                                       ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d3x1,d4x0,d5x0,d6x0,d23x0,d35x0]
                           ·rcases step53 k (293) with d24x0|d24x0
                            ·linarith only[h.q.hc,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d4x0,d5x0,d6x0,d22x0,d24x0]
                            ·rcases splitMultiple53 h.hd (by decide) (22) with d25x0|d25x0
                             ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d6x0,d24x0,d25x0]
                             ·rcases splitMultiple53 hkpe (by decide) (77) with d26x0|d26x0
                              ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d25x0,d26x0]
                              ·rcases splitMultiple53 h.hd (by decide) (23) with d27x0|d27x0
                               ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,wax1,wax2,d1x0,d2x0,d6x0,d26x0,d27x0]
                               ·rcases splitMultiple53 hgap (by decide) (64) with d28x0|d28x0
                                ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d5x0,d6x0,d27x0,d28x0]
                                ·rcases splitMultiple53 hkpe (by decide) (81) with d29x0|d29x0
                                 ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d28x0,d29x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (24) with d30x0|d30x0
                                  ·linarith only[h.q.he.2,wax0,d28x0,d29x0,d30x0]
                                  ·rcases step53 w (533) with d31x0|d31x0
                                   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hg,high.eq,wax0,wax1,wax2,d1x0,d2x0,d6x0,d30x0,d31x0]
                                   ·rcases splitMultiple53 h.hd (by decide) (25) with d32x0|d32x0
                                    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d6x0,d31x0,d32x0]
                                    ·rcases splitMultiple53 hkpe (by decide) (87) with d33x0|d33x0
                                     ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d32x0,d33x0]
                                     ·rcases splitMultiple53 h.hd (by decide) (26) with d34x0|d34x0
                                      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,wax1,wax2,d1x0,d2x0,d6x0,d33x0,d34x0]
                                      ·rcases splitMultiple53 hkpe (by decide) (90) with d35x0|d35x0
                                       ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d34x0,d35x0]
                                       ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d4x0,d5x0,d6x0,d35x0]
                        ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d5x0,d6x0,d19x0,d20x0]
                ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d5x0,d6x0,d11x0,d12x0]
              ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,high.w5,g0x0,wax0,wax1,wax2,d1x0,d2x0,d5x0,d6x0,d9x0,d10x0]
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,um,hmin,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d6x2]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,av,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,d2x0,d4x0]
     ·linarith only[d0x0,d1x4]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 e (0) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d2x0]
      ·linarith only[h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,ut,hmin,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x0,d1x1,d1x5]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitMultiple53 hgre (by decide) (1) with d2x0|d2x0
      ·rcases step53 p (828) with d3x0|d3x0
       ·rcases step53 k (213) with d4x0|d4x0
        ·linarith only[h.q.he.2,hmin,lm,high.eq,g0x0,wax0,d0x1,d1x0,d4x0]
        ·rcases splitMultiple53 h.hd (by decide) (16) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d3x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,ut,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0,d3x0,d5x0]
       ·rcases step53 e (0) with d4x0|d4x0
        ·linarith only[h.q.hi,d0x1,d1x0,d4x0]
        ·rcases step53 w (341) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,hmin,hg,high.eq,wax0,wax1,wax2,d0x0,d1x0,d5x0]
         ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d5x0,d6x0]
          ·rcases splitMultiple53 hrp (by decide) (-46) with d7x0|d7x0
           ·rcases splitMultiple53 h.hd (by decide) (17) with d8x0|d8x0
            ·linarith only[high.eq,g0x0,d2x0,d7x0,d8x0]
            ·rcases splitMultiple53 hrp (by decide) (-49) with d9x0|d9x0
             ·rcases splitMultiple53 hkpe (by decide) (61) with d10x0|d10x0
              ·linarith only[high.eq,g0x0,wax0,d2x0,d4x0,d9x0,d10x0]
              ·rcases splitMultiple53 h.hd (by decide) (18) with d11x0|d11x0
               ·linarith only[h.q.he.2,high.eq,wax0,d9x0,d10x0,d11x0]
               ·rcases step53 k (253) with d12x0|d12x0
                ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d11x0,d12x0]
                ·rcases splitMultiple53 h.hd (by decide) (19) with d13x0|d13x0
                 ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d12x0,d13x0]
                 ·rcases splitMultiple53 hkpe (by decide) (67) with d14x0|d14x0
                  ·linarith only[high.eq,g0x0,wax0,d2x0,d4x0,d13x0,d14x0]
                  ·rcases splitMultiple53 h.hd (by decide) (20) with d15x0|d15x0
                   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.w5,g0x0,wax0,wax1,wax2,d0x0,d1x0,d14x0,d15x0]
                   ·rcases splitMultiple53 hrp (by decide) (-57) with d16x0|d16x0
                    ·rcases splitMultiple53 hkpe (by decide) (71) with d17x0|d17x0
                     ·linarith only[high.eq,g0x0,wax0,d2x0,d4x0,d16x0,d17x0]
                     ·rcases splitMultiple53 h.hd (by decide) (21) with d18x0|d18x0
                      ·linarith only[h.q.he.2,high.eq,wax0,d16x0,d17x0,d18x0]
                      ·rcases step53 k (293) with d19x0|d19x0
                       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d18x0,d19x0]
                       ·rcases splitMultiple53 h.hd (by decide) (22) with d20x0|d20x0
                        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d19x0,d20x0]
                        ·rcases splitMultiple53 hkpe (by decide) (77) with d21x0|d21x0
                         ·linarith only[high.eq,g0x0,wax0,d2x0,d4x0,d20x0,d21x0]
                         ·rcases splitMultiple53 h.hd (by decide) (23) with d22x0|d22x0
                          ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.w5,g0x0,wax0,wax1,wax2,d0x0,d1x0,d21x0,d22x0]
                          ·rcases splitMultiple53 hgap (by decide) (64) with d23x0|d23x0
                           ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d4x0,d22x0,d23x0]
                           ·rcases splitMultiple53 hkpe (by decide) (81) with d24x0|d24x0
                            ·linarith only[high.eq,g0x0,wax0,d2x0,d4x0,d23x0,d24x0]
                            ·rcases splitMultiple53 h.hd (by decide) (24) with d25x0|d25x0
                             ·linarith only[h.q.he.2,wax0,d23x0,d24x0,d25x0]
                             ·rcases step53 w (533) with d26x0|d26x0
                              ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,hg,high.eq,wax0,wax1,wax2,d0x0,d1x0,d25x0,d26x0]
                              ·rcases splitMultiple53 h.hd (by decide) (25) with d27x0|d27x0
                               ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d26x0,d27x0]
                               ·rcases splitMultiple53 hkpe (by decide) (87) with d28x0|d28x0
                                ·linarith only[high.eq,g0x0,wax0,d2x0,d4x0,d27x0,d28x0]
                                ·rcases splitMultiple53 h.hd (by decide) (26) with d29x0|d29x0
                                 ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.w5,g0x0,wax0,wax1,wax2,d0x0,d1x0,d28x0,d29x0]
                                 ·rcases splitMultiple53 hkpe (by decide) (90) with d30x0|d30x0
                                  ·linarith only[high.eq,g0x0,wax0,d2x0,d4x0,d29x0,d30x0]
                                  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d4x0,d30x0]
                    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d4x0,d15x0,d16x0]
             ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d4x0,d8x0,d9x0]
           ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,high.w5,g0x0,wax0,wax1,wax2,d0x0,d1x0,d4x0,d6x0,d7x0]
      ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,d0x1,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x2]
    ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,av,hmin,lm,high.eq,high.w5,g0x0,wax0,y7,d0x0,d1x0,d2x0]
       ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
        ·linarith only[d0x0,d3x0]
        ·rcases splitMultiple53 hgre (by decide) (1) with d4x0|d4x0
         ·rcases step53 e (0) with d5x0|d5x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,av,hmin,lm,high.eq,high.w2,g0x0,wax0,y7,d1x0,d2x0,d5x0]
          ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
           ·rcases step53 w (341) with d7x0|d7x0
            ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hmin,hg,high.eq,wax0,y7,d1x0,d2x0,d6x0,d7x0]
            ·rcases splitMultiple53 h.hd (by decide) (16) with d8x0|d8x0
             ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,d1x0,d2x0,d6x0,d7x0,d8x0]
             ·rcases splitMultiple53 hkpe (by decide) (74) with d9x0|d9x0
              ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d8x0,d9x0]
              ·rcases splitMultiple53 h.hd (by decide) (17) with d10x0|d10x0
               ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,d1x0,d2x0,d6x0,d9x0,d10x0]
               ·rcases splitMultiple53 hrp (by decide) (-49) with d11x0|d11x0
                ·rcases splitMultiple53 h.hd (by decide) (18) with d12x0|d12x0
                 ·linarith only[high.eq,g0x0,d4x0,d11x0,d12x0]
                 ·rcases step53 w (405) with d13x0|d13x0
                  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,hg,high.eq,wax0,y7,d1x0,d2x0,d6x0,d12x0,d13x0]
                  ·rcases splitMultiple53 h.hd (by decide) (19) with d14x0|d14x0
                   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,d1x0,d2x0,d6x0,d13x0,d14x0]
                   ·rcases splitMultiple53 hrp (by decide) (-54) with d15x0|d15x0
                    ·rcases splitMultiple53 h.hd (by decide) (20) with d16x0|d16x0
                     ·linarith only[high.eq,g0x0,d4x0,d15x0,d16x0]
                     ·rcases splitMultiple53 hkpe (by decide) (91) with d17x0|d17x0
                      ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d16x0,d17x0]
                      ·rcases splitMultiple53 hgap (by decide) (56) with d18x0|d18x0
                       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,d1x0,d2x0,d6x0,d17x0,d18x0]
                       ·rcases splitMultiple53 h.hd (by decide) (21) with d19x0|d19x0
                        ·linarith only[high.eq,g0x0,d4x0,d18x0,d19x0]
                        ·rcases step53 k (381) with d20x0|d20x0
                         ·linarith only[h.q.hc,h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,d1x0,d2x0,d4x0,d5x0,d6x0,d19x0,d20x0]
                         ·rcases splitMultiple53 h.hd (by decide) (22) with d21x0|d21x0
                          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,eq7,y7,d1x0,d2x0,d6x0,d20x0,d21x0]
                          ·rcases splitMultiple53 hkpe (by decide) (100) with d22x0|d22x0
                           ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d21x0,d22x0]
                           ·rcases splitMultiple53 h.hd (by decide) (23) with d23x0|d23x0
                            ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,y7,d1x0,d2x0,d6x0,d22x0,d23x0]
                            ·rcases splitMultiple53 hgap (by decide) (64) with d24x0|d24x0
                             ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,d1x0,d2x0,d5x0,d6x0,d23x0,d24x0]
                             ·rcases splitMultiple53 h.hd (by decide) (24) with d25x0|d25x0
                              ·linarith only[high.eq,g0x0,d4x0,d24x0,d25x0]
                              ·rcases step53 k (433) with d26x0|d26x0
                               ·linarith only[h.q.hc,h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,d1x0,d2x0,d4x0,d5x0,d6x0,d25x0,d26x0]
                               ·rcases splitMultiple53 h.hd (by decide) (25) with d27x0|d27x0
                                ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,high.eq,g0x0,eq7,y7,d1x0,d2x0,d6x0,d26x0,d27x0]
                                ·rcases splitMultiple53 hkpe (by decide) (113) with d28x0|d28x0
                                 ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d27x0,d28x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (26) with d29x0|d29x0
                                  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.w5,g0x0,wax0,y7,d1x0,d2x0,d6x0,d28x0,d29x0]
                                  ·rcases splitMultiple53 hgap (by decide) (72) with d30x0|d30x0
                                   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,d1x0,d2x0,d5x0,d6x0,d29x0,d30x0]
                                   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,d1x0,d2x0,d4x0,d5x0,d6x0,d30x0]
                    ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,high.w5,g0x0,wax0,y7,d1x0,d2x0,d5x0,d6x0,d14x0,d15x0]
                ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,wax0,y7,d1x0,d2x0,d5x0,d6x0,d10x0,d11x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,um,hmin,lm,high.eq,g0x0,wax0,y7,d1x0,d2x0,d6x2]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,av,hmin,high.eq,high.w2,g0x0,wax0,y7,d2x0,d4x0]
      ·linarith only[d0x0,d1x4]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 e (0) with d2x0|d2x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,hmin,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x1,d2x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.bi,h.cz,ut,hmin,high.eq,g0x0,wax0,y7,d0x0,d0x2,d1x0,d2x0]
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,cm,hmin,high.eq,high.w2,g0x0,wax0,y7,d1x0,d1x1,d1x5]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitMultiple53 hgre (by decide) (1) with d2x0|d2x0
       ·rcases step53 p (2108) with d3x0|d3x0
        ·rcases step53 k (277) with d4x0|d4x0
         ·linarith only[h.q.he.2,hmin,lm,high.eq,g0x0,wax0,d0x1,d1x0,d4x0]
         ·rcases splitMultiple53 h.hd (by decide) (16) with d5x0|d5x0
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,eq7,y7,d0x0,d0x3,d1x0,d3x0,d4x0,d5x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,ut,high.eq,high.w5,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x0,d3x0,d5x0]
        ·rcases step53 e (0) with d4x0|d4x0
         ·linarith only[h.q.hi,d0x1,d1x0,d4x0]
         ·rcases step53 k (277) with d5x0|d5x0
          ·linarith only[h.q.he.2,hmin,lm,high.eq,g0x0,wax0,d0x1,d1x0,d5x0]
          ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,eq7,y7,d0x0,d1x0,d5x0,d6x0]
           ·rcases splitMultiple53 hkpe (by decide) (74) with d7x0|d7x0
            ·linarith only[high.eq,g0x0,wax0,d2x0,d4x0,d6x0,d7x0]
            ·rcases splitMultiple53 h.hd (by decide) (17) with d8x0|d8x0
             ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,d0x0,d1x0,d7x0,d8x0]
             ·rcases splitMultiple53 hrp (by decide) (-49) with d9x0|d9x0
              ·rcases splitMultiple53 h.hd (by decide) (18) with d10x0|d10x0
               ·linarith only[high.eq,g0x0,d2x0,d9x0,d10x0]
               ·rcases step53 w (405) with d11x0|d11x0
                ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,hg,high.eq,wax0,y7,d0x0,d1x0,d10x0,d11x0]
                ·rcases splitMultiple53 h.hd (by decide) (19) with d12x0|d12x0
                 ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,d0x0,d1x0,d11x0,d12x0]
                 ·rcases splitMultiple53 hrp (by decide) (-54) with d13x0|d13x0
                  ·rcases splitMultiple53 h.hd (by decide) (20) with d14x0|d14x0
                   ·linarith only[high.eq,g0x0,d2x0,d13x0,d14x0]
                   ·rcases splitMultiple53 hkpe (by decide) (91) with d15x0|d15x0
                    ·linarith only[high.eq,g0x0,wax0,d2x0,d4x0,d14x0,d15x0]
                    ·rcases splitMultiple53 hgap (by decide) (56) with d16x0|d16x0
                     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,d0x0,d1x0,d15x0,d16x0]
                     ·rcases splitMultiple53 h.hd (by decide) (21) with d17x0|d17x0
                      ·linarith only[high.eq,g0x0,d2x0,d16x0,d17x0]
                      ·rcases step53 k (381) with d18x0|d18x0
                       ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d17x0,d18x0]
                       ·rcases splitMultiple53 h.hd (by decide) (22) with d19x0|d19x0
                        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,eq7,y7,d0x0,d1x0,d18x0,d19x0]
                        ·rcases splitMultiple53 hkpe (by decide) (100) with d20x0|d20x0
                         ·linarith only[high.eq,g0x0,wax0,d2x0,d4x0,d19x0,d20x0]
                         ·rcases splitMultiple53 h.hd (by decide) (23) with d21x0|d21x0
                          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.w5,g0x0,wax0,y7,d0x0,d1x0,d20x0,d21x0]
                          ·rcases splitMultiple53 hgap (by decide) (64) with d22x0|d22x0
                           ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,d0x0,d1x0,d4x0,d21x0,d22x0]
                           ·rcases splitMultiple53 h.hd (by decide) (24) with d23x0|d23x0
                            ·linarith only[high.eq,g0x0,d2x0,d22x0,d23x0]
                            ·rcases step53 k (433) with d24x0|d24x0
                             ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d23x0,d24x0]
                             ·rcases splitMultiple53 h.hd (by decide) (25) with d25x0|d25x0
                              ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,eq7,y7,d0x0,d1x0,d24x0,d25x0]
                              ·rcases splitMultiple53 hkpe (by decide) (113) with d26x0|d26x0
                               ·linarith only[high.eq,g0x0,wax0,d2x0,d4x0,d25x0,d26x0]
                               ·rcases splitMultiple53 h.hd (by decide) (26) with d27x0|d27x0
                                ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.w5,g0x0,wax0,y7,d0x0,d1x0,d26x0,d27x0]
                                ·rcases splitMultiple53 hgap (by decide) (72) with d28x0|d28x0
                                 ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,d0x0,d1x0,d4x0,d27x0,d28x0]
                                 ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,d0x0,d1x0,d2x0,d4x0,d28x0]
                  ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,high.w5,g0x0,wax0,y7,d0x0,d1x0,d4x0,d12x0,d13x0]
              ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,d0x0,d1x0,d4x0,d8x0,d9x0]
       ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,d0x1,d2x0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x2]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x2]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hmin,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hmin,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
      ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,av,hmin,lm,high.eq,high.w5,g0x0,g0x1,y,d0x0,d1x0,d2x0,d3x0]
      ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[d1x0,d4x0]
       ·rcases step53 r (341) with d5x0|d5x0
        ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,un,av,hmin,lm,high.w2,g0x0,g0x1,y,d0x0,d3x0,d5x0]
        ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d5x0,d6x0,d7x0]
          ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,um,hmin,lm,high.w5,g0x0,g0x1,y,d0x0,d2x0,d3x0,d7x2]
         ·rcases splitMultiple53 hgre (by decide) (1) with d7x0|d7x0
          ·rcases step53 e (0) with d8x0|d8x0
           ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,av,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,d2x0,d3x0,d6x0,d8x0]
           ·rcases h.uCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4⟩
            ·rcases step53 k (385) with d10x0|d10x0
             ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d6x0,d7x0,d8x0,d9x0,d10x0]
             ·rcases splitMultiple53 h.hd (by decide) (17) with d11x0|d11x0
              ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d2x0,d3x0,d7x0,d8x0,d9x0,d10x0,d11x0]
              ·rcases splitMultiple53 hgap (by decide) (96) with d12x0|d12x0
               ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d8x0,d9x0,d11x0,d12x0]
               ·rcases splitMultiple53 h.hd (by decide) (18) with d13x0|d13x0
                ·linarith only[high.eq,g0x0,d7x0,d12x0,d13x0]
                ·rcases splitMultiple53 hgap (by decide) (101) with d14x0|d14x0
                 ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d8x0,d9x0,d13x0,d14x0]
                 ·rcases splitMultiple53 h.hd (by decide) (19) with d15x0|d15x0
                  ·linarith only[high.eq,g0x0,d7x0,d14x0,d15x0]
                  ·rcases step53 p (1042) with d16x0|d16x0
                   ·rcases step53 k (453) with d17x0|d17x0
                    ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d7x0,d8x0,d9x0,d15x0,d17x0]
                    ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                     ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d2x0,d4x1,d7x0,d8x0,d9x0,d16x0,d17x0,d18x0]
                     ·rcases splitMultiple53 hkpe (by decide) (119) with d19x0|d19x0
                      ·linarith only[high.eq,g0x0,d0x0,d7x0,d8x0,d18x0,d19x0]
                      ·rcases splitMultiple53 h.hd (by decide) (21) with d20x0|d20x0
                       ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d4x1,d9x0,d16x0,d19x0,d20x0]
                       ·rcases splitMultiple53 hgap (by decide) (117) with d21x0|d21x0
                        ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d4x1,d8x0,d9x0,d16x0,d20x0,d21x0]
                        ·rcases splitMultiple53 h.hd (by decide) (22) with d22x0|d22x0
                         ·linarith only[high.eq,g0x0,d7x0,d21x0,d22x0]
                         ·rcases step53 k (521) with d23x0|d23x0
                          ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d4x1,d7x0,d8x0,d9x0,d16x0,d22x0,d23x0]
                          ·rcases splitMultiple53 h.hd (by decide) (23) with d24x0|d24x0
                           ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d2x0,d4x1,d7x0,d8x0,d9x0,d16x0,d23x0,d24x0]
                           ·rcases splitMultiple53 hkpe (by decide) (136) with d25x0|d25x0
                            ·linarith only[high.eq,g0x0,d0x0,d7x0,d8x0,d24x0,d25x0]
                            ·rcases splitMultiple53 h.hd (by decide) (24) with d26x0|d26x0
                             ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d4x1,d9x0,d16x0,d25x0,d26x0]
                             ·rcases splitMultiple53 hrp (by decide) (-134) with d27x0|d27x0
                              ·rcases splitMultiple53 h.hd (by decide) (25) with d28x0|d28x0
                               ·linarith only[high.eq,g0x0,d7x0,d27x0,d28x0]
                               ·rcases step53 k (589) with d29x0|d29x0
                                ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d4x1,d7x0,d8x0,d9x0,d16x0,d28x0,d29x0]
                                ·rcases splitMultiple53 h.hd (by decide) (26) with d30x0|d30x0
                                 ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d2x0,d4x1,d7x0,d8x0,d9x0,d16x0,d29x0,d30x0]
                                 ·rcases splitMultiple53 hrp (by decide) (-145) with d31x0|d31x0
                                  ·rcases splitMultiple53 h.hd (by decide) (27) with d32x0|d32x0
                                   ·linarith only[high.eq,g0x0,d7x0,d31x0,d32x0]
                                   ·rcases splitMultiple53 hrp (by decide) (-150) with d33x0|d33x0
                                    ·rcases splitMultiple53 h.hd (by decide) (28) with d34x0|d34x0
                                     ·linarith only[high.eq,g0x0,d7x0,d33x0,d34x0]
                                     ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d4x1,d7x0,d8x0,d9x0,d16x0,d34x0]
                                    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d4x1,d8x0,d9x0,d16x0,d32x0,d33x0]
                                  ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d4x1,d8x0,d9x0,d16x0,d30x0,d31x0]
                              ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d4x1,d8x0,d9x0,d16x0,d26x0,d27x0]
                   ·rcases step53 k (453) with d17x0|d17x0
                    ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d7x0,d8x0,d9x0,d15x0,d17x0]
                    ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                     ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d2x0,d3x0,d7x0,d8x0,d9x0,d17x0,d18x0]
                     ·rcases splitMultiple53 hkpe (by decide) (119) with d19x0|d19x0
                      ·linarith only[high.eq,g0x0,d0x0,d7x0,d8x0,d18x0,d19x0]
                      ·rcases splitMultiple53 h.hd (by decide) (21) with d20x0|d20x0
                       ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d9x0,d19x0,d20x0]
                       ·rcases splitMultiple53 hgap (by decide) (117) with d21x0|d21x0
                        ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d8x0,d9x0,d20x0,d21x0]
                        ·rcases splitMultiple53 h.hd (by decide) (22) with d22x0|d22x0
                         ·linarith only[high.eq,g0x0,d7x0,d21x0,d22x0]
                         ·rcases step53 k (521) with d23x0|d23x0
                          ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d7x0,d8x0,d9x0,d22x0,d23x0]
                          ·rcases splitMultiple53 h.hd (by decide) (23) with d24x0|d24x0
                           ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d2x0,d3x0,d7x0,d8x0,d9x0,d23x0,d24x0]
                           ·rcases splitMultiple53 hkpe (by decide) (136) with d25x0|d25x0
                            ·linarith only[high.eq,g0x0,d0x0,d7x0,d8x0,d24x0,d25x0]
                            ·rcases splitMultiple53 h.hd (by decide) (24) with d26x0|d26x0
                             ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d9x0,d25x0,d26x0]
                             ·rcases splitMultiple53 hrp (by decide) (-134) with d27x0|d27x0
                              ·rcases splitMultiple53 h.hd (by decide) (25) with d28x0|d28x0
                               ·linarith only[high.eq,g0x0,d7x0,d27x0,d28x0]
                               ·rcases step53 p (1362) with d29x0|d29x0
                                ·rcases step53 k (589) with d30x0|d30x0
                                 ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d7x0,d8x0,d9x0,d28x0,d30x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (26) with d31x0|d31x0
                                  ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d2x0,d4x1,d7x0,d8x0,d9x0,d29x0,d30x0,d31x0]
                                  ·rcases splitMultiple53 hrp (by decide) (-145) with d32x0|d32x0
                                   ·rcases splitMultiple53 h.hd (by decide) (27) with d33x0|d33x0
                                    ·linarith only[high.eq,g0x0,d7x0,d32x0,d33x0]
                                    ·rcases splitMultiple53 hrp (by decide) (-150) with d34x0|d34x0
                                     ·rcases splitMultiple53 h.hd (by decide) (28) with d35x0|d35x0
                                      ·linarith only[high.eq,g0x0,d7x0,d34x0,d35x0]
                                      ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d4x1,d7x0,d8x0,d9x0,d29x0,d35x0]
                                     ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d4x1,d8x0,d9x0,d29x0,d33x0,d34x0]
                                   ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d4x1,d8x0,d9x0,d29x0,d31x0,d32x0]
                                ·rcases step53 k (589) with d30x0|d30x0
                                 ·linarith only[h.q.hL,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d7x0,d8x0,d9x0,d28x0,d30x0]
                                 ·rcases splitMultiple53 h.hd (by decide) (26) with d31x0|d31x0
                                  ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d2x0,d3x0,d7x0,d8x0,d9x0,d30x0,d31x0]
                                  ·rcases splitMultiple53 hrp (by decide) (-145) with d32x0|d32x0
                                   ·rcases splitMultiple53 h.hd (by decide) (27) with d33x0|d33x0
                                    ·linarith only[high.eq,g0x0,d7x0,d32x0,d33x0]
                                    ·rcases splitMultiple53 hrp (by decide) (-150) with d34x0|d34x0
                                     ·rcases splitMultiple53 h.hd (by decide) (28) with d35x0|d35x0
                                      ·linarith only[high.eq,g0x0,d7x0,d34x0,d35x0]
                                      ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d7x0,d8x0,d9x0,d35x0]
                                     ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d8x0,d9x0,d33x0,d34x0]
                                   ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d8x0,d9x0,d31x0,d32x0]
                              ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d8x0,d9x0,d26x0,d27x0]
            ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,um,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d6x0,d9x2]
          ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,av,lm,high.eq,g0x0,g0x1,y,d0x0,d2x0,d3x0,d6x0,d7x0]
     ·linarith only[d1x0,d2x4]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitMultiple53 hrp (by decide) (-86) with d3x0|d3x0
      ·rcases splitMultiple53 hkpe (by decide) (91) with d4x0|d4x0
       ·linarith only[h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,lm,high.w2,g0x0,g0x1,y,d0x0,d1x0,d3x0,d4x0]
       ·rcases splitMultiple53 hrp (by decide) (-87) with d5x0|d5x0
        ·rcases splitMultiple53 hkpe (by decide) (92) with d6x0|d6x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d0x0,d1x1,d5x0,d6x0]
         ·rcases splitMultiple53 hrp (by decide) (-88) with d7x0|d7x0
          ·rcases splitMultiple53 h.hd (by decide) (16) with d8x0|d8x0
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d7x0,d8x0]
           ·rcases step53 e (0) with d9x0|d9x0
            ·linarith only[h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x1,d8x0,d9x0]
            ·linarith only[h.q.hL,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x2,d2x0,d8x0,d9x0]
          ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x2,d2x0,d6x0,d7x0]
        ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x2,d2x0,d4x0,d5x0]
      ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,hmin,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x2,d2x0,d3x0]
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,high.eq,high.w2,g0x0,g0x1,y,d0x0,d2x0,d2x1,d2x5]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (341) with d3x0|d3x0
      ·linarith only[h.q.he.2,h.q.ha,hmin,lm,g0x0,d1x1,d2x0,d3x0]
      ·rcases splitMultiple53 h.hd (by decide) (16) with d4x0|d4x0
       ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x0,d3x0,d4x0]
       ·rcases splitMultiple53 hgre (by decide) (1) with d5x0|d5x0
        ·rcases step53 p (428) with d6x0|d6x0
         ·rcases step53 k (385) with d7x0|d7x0
          ·linarith only[h.q.he.2,lm,high.eq,g0x0,d0x0,d1x1,d2x0,d4x0,d7x0]
          ·rcases splitMultiple53 h.hd (by decide) (17) with d8x0|d8x0
           ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d1x0,d1x3,d2x0,d6x0,d7x0,d8x0]
           ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x3,d2x0,d6x0,d8x0]
         ·rcases step53 e (0) with d7x0|d7x0
          ·linarith only[h.q.hi,d1x1,d2x0,d7x0]
          ·rcases step53 k (385) with d8x0|d8x0
           ·linarith only[h.q.he.2,lm,high.eq,g0x0,d0x0,d1x1,d2x0,d4x0,d8x0]
           ·rcases splitMultiple53 h.hd (by decide) (17) with d9x0|d9x0
            ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d1x0,d2x0,d5x0,d7x0,d8x0,d9x0]
            ·rcases splitMultiple53 hgap (by decide) (96) with d10x0|d10x0
             ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x0,d7x0,d9x0,d10x0]
             ·rcases splitMultiple53 h.hd (by decide) (18) with d11x0|d11x0
              ·linarith only[high.eq,g0x0,d5x0,d10x0,d11x0]
              ·rcases splitMultiple53 hgap (by decide) (101) with d12x0|d12x0
               ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x0,d7x0,d11x0,d12x0]
               ·rcases splitMultiple53 h.hd (by decide) (19) with d13x0|d13x0
                ·linarith only[high.eq,g0x0,d5x0,d12x0,d13x0]
                ·rcases step53 k (453) with d14x0|d14x0
                 ·linarith only[h.q.he.2,lm,high.eq,g0x0,d0x0,d1x1,d2x0,d13x0,d14x0]
                 ·rcases splitMultiple53 h.hd (by decide) (20) with d15x0|d15x0
                  ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d1x0,d2x0,d5x0,d7x0,d14x0,d15x0]
                  ·rcases splitMultiple53 hkpe (by decide) (119) with d16x0|d16x0
                   ·linarith only[high.eq,g0x0,d0x0,d5x0,d7x0,d15x0,d16x0]
                   ·rcases splitMultiple53 h.hd (by decide) (21) with d17x0|d17x0
                    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x0,d16x0,d17x0]
                    ·rcases splitMultiple53 hgap (by decide) (117) with d18x0|d18x0
                     ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x0,d7x0,d17x0,d18x0]
                     ·rcases splitMultiple53 h.hd (by decide) (22) with d19x0|d19x0
                      ·linarith only[high.eq,g0x0,d5x0,d18x0,d19x0]
                      ·rcases step53 k (521) with d20x0|d20x0
                       ·linarith only[h.q.he.2,lm,high.eq,g0x0,d0x0,d1x1,d2x0,d19x0,d20x0]
                       ·rcases splitMultiple53 h.hd (by decide) (23) with d21x0|d21x0
                        ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d1x0,d2x0,d5x0,d7x0,d20x0,d21x0]
                        ·rcases splitMultiple53 hkpe (by decide) (136) with d22x0|d22x0
                         ·linarith only[high.eq,g0x0,d0x0,d5x0,d7x0,d21x0,d22x0]
                         ·rcases splitMultiple53 h.hd (by decide) (24) with d23x0|d23x0
                          ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x0,d22x0,d23x0]
                          ·rcases splitMultiple53 hrp (by decide) (-134) with d24x0|d24x0
                           ·rcases splitMultiple53 h.hd (by decide) (25) with d25x0|d25x0
                            ·linarith only[high.eq,g0x0,d5x0,d24x0,d25x0]
                            ·rcases step53 k (589) with d26x0|d26x0
                             ·linarith only[h.q.he.2,lm,high.eq,g0x0,d0x0,d1x1,d2x0,d25x0,d26x0]
                             ·rcases splitMultiple53 h.hd (by decide) (26) with d27x0|d27x0
                              ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d1x0,d2x0,d5x0,d7x0,d26x0,d27x0]
                              ·rcases splitMultiple53 hrp (by decide) (-145) with d28x0|d28x0
                               ·rcases splitMultiple53 h.hd (by decide) (27) with d29x0|d29x0
                                ·linarith only[high.eq,g0x0,d5x0,d28x0,d29x0]
                                ·rcases splitMultiple53 hrp (by decide) (-150) with d30x0|d30x0
                                 ·rcases splitMultiple53 h.hd (by decide) (28) with d31x0|d31x0
                                  ·linarith only[high.eq,g0x0,d5x0,d30x0,d31x0]
                                  ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x0,d5x0,d7x0,d31x0]
                                 ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x0,d7x0,d29x0,d30x0]
                               ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x0,d7x0,d27x0,d28x0]
                           ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d2x0,d7x0,d23x0,d24x0]
        ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,d1x1,d5x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d1x2,d2x0,d2x1]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x2]
    ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,cm,hmin,la,high.eq,g0x0,y,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,cm,hmin,lm,la,high.eq,g0x0,y,d0x0,d0x1,d1x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,cm,hmin,high.eq,g0x0,y,d0x0,d0x1,d2x1,d2x2]
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,cm,hmin,high.eq,high.w2,g0x0,y,d0x0,d0x1,d1x0,d1x1,d1x5]
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uv,av,cm,hmin,lm,high.eq,high.w2,g0x0,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

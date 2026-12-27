import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.LocalBands73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

set_option linter.all false
section ProofsLocalPay72PriceProofG25663x419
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
theorem pay72PriceProofG25663x419:MixRules62 .aux 256 ⟨30000003000,30000003000,3170897401,16907702575,30000008000,-13092305425,-2250475156,0,5688234143,30000005000,1286050621,1894456756,-25935869165,3974721965,2113182254,2960351439,0⟩ 573472789:=by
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
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,ur,ue,ezr,kwz,z0x1,z0x2,d0x3]
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.q.hs,h.pay.pos,h.pay.pole.1,ur,ue,ezr,kwz,z0x1,z0x2,d0x3,d0x4]
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.modT (by decide) (130) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,av,ezr,erz,z0x0,d1x1,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.floor,av,ezr,erz,z0x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.pay.floor,av,ezr,erz,z0x0,d1x1,d2x1,d2x2]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,av,ezr,erz,z0x0,d0x0,d2x1,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,av,ezr,erz,z0x0,d0x0,d2x1,d3x1,d3x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ez,z0x0,d0x0,d1x0,d1x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,ez,z0x0,d0x0,d1x0,d1x1,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,d1x0,d1x2,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d1x0,d1x2,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.limit,ut,ez,erz,z0x0,d1x0,d1x3,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,re,ut,ez,erz,z0x0,d1x0,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,hz.hw,z0x0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,hz.hw,z0x0,d1x0,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,ez,erz,z0x0,d1x0,d1x3,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d1x0,d1x2,d1x3,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,ut,erz,z0x0,d1x0,d1x2,d1x3,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,re,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,ez,z0x0,d0x0,d1x0,d1x3,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,ez,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,re,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,re,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.cz,re,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.limit,ut,ez,z0x0,d0x0,d1x0,d1x3,d2x1,d2x2]
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.floor,av,ezr,erz,z0x0,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,av,ezr,erz,z0x0,d0x0,d2x1,d3x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ez,z0x0,d0x0,d1x0,d1x1,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d1x0,d1x2,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ez,z0x0,d0x0,d1x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ez,z0x0,d0x0,d1x0,d1x3,d2x1]
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.floor,av,ezr,erz,z0x0,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,av,ezr,erz,z0x0,d0x0,d2x1,d3x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ez,z0x0,d0x0,d1x0,d1x1,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,z0x0,d1x0,d1x2,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ez,z0x0,d0x0,d1x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,ez,z0x0,d0x0,d1x0,d1x3,d2x1]
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pos,um,ut,uk,ez,kwz,z0x0,d0x1,d0x2]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with d2x0|d2x0
     ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,kwz,d0x1,d0x2,d1x0,d2x0]
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.1,ez,kwz,z0x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.pay.pos,kwz,d0x1,d0x2,d1x0,d2x0,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.pay.pos,uk,ez,kwz,z0x0,d0x1,d0x2,d1x1,d2x0,d2x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pos,um,ut,uk,ez,kwz,d0x0,d0x1]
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
    ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,uk,cm,hg,ie,d0x0,d1x1]
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,z0x0,d0x0,d1x1]
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hL,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,z0x0,d0x0,d1x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,ie,z0x0,d0x0,d1x0,d2x1,d3x2]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,ie,z0x0,d0x0,d2x0,d2x1,d3x2]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,ie,z0x0,d0x0,d2x0,d2x1,d3x2]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,z0x0,d0x0,d1x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,z0x0,d0x0,d1x0,d2x1,d3x2]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,z0x0,d0x0,d2x0,d2x1,d3x2]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,z0x0,d0x0,d2x0,d2x1,d3x2]
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ut,cm,hg,gr,z0x0,d0x1,d1x2]
    ·exfalso;linarith only[d0x0,d1x0]
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.floor,um,ut,av,cm,hg,ie,gr,hw,d0x0,d1x1]
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.floor,um,ut,av,cm,hg,ie,gr,hw,z0x0,d0x1]
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.floor,um,ut,av,cm,hg,ie,gr,hw,z0x0,d0x1]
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
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,hL,hX,d0x0,d2x0,d2x1]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,hL,hX,d0x0,d3x0,d3x1]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,wax2,d0x0,d2x0,d2x3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,hg,ie,hk,wax1,wax2,d0x0,d3x0,d3x3]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hk,wax1,wax2,d0x0,d2x0,d2x3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      rcases step53 k (41) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hk,d0x0,d1x0,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (63) with d5x0|d5x0
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·linarith only[h.q.hc,h.q.hv.1,h.cz,h.pay.pos,ut,ie,hk,g0x0,wax1,wax2,d0x0,d1x0,d3x3,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.cz,h.pay.pos,um,av,hk,g0x0,wax1,wax2,d0x0,d1x0,d3x3,d4x0,d5x0,d6x1]
       ·rcases step53 k (42) with d6x0|d6x0
        ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ut,ie,hk,g0x0,wax1,wax2,d3x3,d5x0,d6x0]
        ·rcases h.fix with d7x0|⟨d7x0,d7x1,d7x2⟩
         ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,ut,hk,g0x0,wax1,wax2,d3x3,d5x0,d6x0,d7x0]
         ·rcases h.cash67 with d8x0|⟨d8x0,d8x1⟩
          ·exfalso;linarith only[d7x0,d8x0]
          ·rcases splitGap53 h.modT (by decide) (0) with d9x0|d9x0
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,um,av,hk,g0x0,wax1,wax2,d3x3,d5x0,d6x0,d7x2,d9x0]
           ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,um,hk,g0x0,wax1,wax2,d3x3,d5x0,d6x0,d9x0]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,lmu,xmu,d0x0,d2x2]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,ur,ie,hk,g0x0,wax0,wax1,d2x2]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,ie,hk,hL,lmu2,xmu2,g0x0,y2,d0x0]
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ut,cm,ie,hk,lmu2,xmu2,g0x0,y2,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[g0x0,d2x0]
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.hr,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,ur,ie,hk,xmu2,g0x0,y2,d1x0,d1x1,d2x1]
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.hr,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,ur,ie,hk,xmu2,y2,d1x0,d1x1,d2x0,d2x1]
     ·linarith only[h.q.he.1,h.q.hv.1,h.q.hr,h.q.hs,h.cz,h.pay.pos,h.pay.pole.1,ur,cm,ie,hk,xmu2,y2,d0x0,d1x0,d2x1]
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
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,d0x2]
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·rcases step53 r (230) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d2x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,d0x1,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,d0x1,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,ie,high.eq,wax0,d0x1,d2x1,d2x2]
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,high.eq,wax0,wax1,wax2,d0x3]
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with d1x0|d1x0
     ·rcases step53 k (165) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·rcases step53 i (0) with d3x0|d3x0
       ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,d1x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.cz,h.pay.pos,ut,av,hg,ie,high.eq,wax0,wax1,d0x2,d2x0,d3x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
        ·exfalso;linarith only[d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,g0x0,wax0,wax1,d0x2,d1x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,d0x2,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,d0x2,d2x0,d3x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hg,high.eq,wax0,wax1,d0x2,d2x0,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,ie,high.eq,wax0,wax1,d0x2,d2x1,d2x2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
       ·rcases splitGap53 h.modT (by decide) (87) with d4x0|d4x0
        ·rcases step53 r (170) with d5x0|d5x0
         ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d5x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,av,lm,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d5x0]
        ·rcases step53 p (283) with d5x0|d5x0
         ·rcases step53 r (170) with d6x0|d6x0
          ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d6x0]
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·rcases step53 T (355) with d8x0|d8x0
            ·rcases splitGap53 h.modT (by decide) (88) with d9x0|d9x0
             ·exfalso;linarith only[h.q.hv.1,un,ie,lm,high.eq,g0x0,wax0,d1x1,d3x0,d5x0,d6x0,d9x0]
             ·exfalso;linarith only[un,d8x0,d9x0]
            ·rcases step53 k (212) with d9x0|d9x0
             ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d9x0]
             ·rcases step53 i (0) with d10x0|d10x0
              ·exfalso;linarith only[h.pay.floor,high.eq,high.w5,g0x0,wax0,d3x0,d5x0,d9x0,d10x0]
              ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d6x0,d7x0,d9x0,d10x0]
           ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d3x0,d7x2]
         ·rcases step53 r (170) with d6x0|d6x0
          ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d6x0]
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·rcases step53 T (352) with d8x0|d8x0
            ·rcases step53 p (286) with d9x0|d9x0
             ·rcases step53 i (0) with d10x0|d10x0
              ·exfalso;linarith only[h.pay.floor,high.eq,high.w5,g0x0,wax0,d3x0,d6x0,d9x0,d10x0]
              ·rcases step53 k (212) with d11x0|d11x0
               ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d11x0]
               ·exfalso;linarith only[h.q.he.2,un,high.eq,g0x0,wax0,d1x1,d3x0,d8x0,d9x0,d10x0,d11x0]
             ·rcases step53 i (0) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,d2x2,d3x0,d4x0,d6x0,d7x0,d10x0]
              ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,d2x2,d4x0,d6x0,d7x0,d9x0,d10x0]
            ·rcases step53 i (0) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,d2x2,d3x0,d6x0,d7x0,d8x0,d9x0]
             ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,d2x2,d5x0,d6x0,d7x0,d8x0,d9x0]
           ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d3x0,d7x2]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases step53 p (304) with d5x0|d5x0
         ·rcases step53 T (340) with d6x0|d6x0
          ·rcases step53 k (213) with d7x0|d7x0
           ·exfalso;linarith only[h.q.hv.1,un,ie,lm,high.eq,high.w5,g0x0,wax0,d1x1,d5x0,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d5x0,d6x0,d7x0]
          ·rcases step53 k (213) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d7x0]
           ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d5x0,d7x0]
         ·rcases step53 k (213) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d5x0,d6x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d6x0]
        ·rcases step53 k (213) with d5x0|d5x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
          ·exfalso;linarith only[h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d3x0,d5x0,d6x0]
          ·rcases step53 r (172) with d7x0|d7x0
           ·exfalso;linarith only[h.q.hv.1,ya,hg,ie,lm,d3x0,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,d1x1,d2x2,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.floor,um,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x2,d5x0]
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d2x0]
      ·rcases step53 r (170) with d3x0|d3x0
       ·exfalso;linarith only[h.q.ha,hg,high.eq,d0x1,d2x0,d3x0]
       ·rcases step53 p (825) with d4x0|d4x0
        ·rcases splitGap53 h.q.hp (by decide) (85) with d5x0|d5x0
         ·rcases step53 p (798) with d6x0|d6x0
          ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,d0x1,d0x3,d5x0,d6x0]
          ·rcases step53 k (213) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x2,d1x2,d3x0,d5x0,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.cz,ut,g0x0,wax1,d0x0,d0x3,d1x0,d1x2,d3x0,d4x0,d5x0,d7x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2,d5x0]
        ·rcases splitGap53 h.q.hp (by decide) (85) with d5x0|d5x0
         ·linarith only[h.q.hX,h.q.hv.1,h.cz,ut,cm,high.eq,g0x0,wax0,wax1,d0x0,d0x2,d0x3,d1x2,d3x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x2,d4x0,d5x0]
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2,d2x0,d3x0]
       ·exfalso;linarith only[h.q.he.2,d0x1,d2x0,d3x0]
      ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d2x0,d2x1]
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2]
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,d1x1,d2x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,d0x0,d0x2,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,ie,lm,high.eq,high.w2,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,ge8,d1x1,d2x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,high.eq,high.w2,g0x0,ge8,d0x0,d0x2,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,ie,lm,high.eq,high.w2,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,lm,high.eq,g0x0,g0x1,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,lm,high.eq,g0x0,g0x1,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,lm,high.eq,g0x0,g0x1,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x419

section ProofsLocalPay71PriceProofG25663x145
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
theorem pay71PriceProofG25663x145:MixRules62 .psi 256 ⟨29193516806,26897773430,-29999997000,5606015307,18855862764,-24461862071,-4393040352,0,601955569,22025958712,545120589,1217960179,-10176361884,100,1024314306,0,56661004⟩ 928193603:=by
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
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x3,d0x3]
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x3,d0x3,d0x4]
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ur,ezr,erz,az,hz.hw,z0x0,z0x1,d1x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,ur,ezr,erz,az,hz.hw,z0x0,z0x1,d1x1,d2x1,d2x2]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ur,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,d2x1,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,ur,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,d2x1,d3x1,d3x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d2x1,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x2,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d2x2]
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
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x1,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d1x0,d2x1,d3x0,d5x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d5x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d1x0,d5x0]
        ·exfalso;linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d4x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0,d5x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d1x0,d5x0]
        ·exfalso;linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0,d5x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d5x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d1x0,d5x0]
        ·exfalso;linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d5x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d2x1,d3x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x2,d2x1,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,ut,ez,ezr,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d2x1,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,re,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d2x1,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1,d2x2]
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ur,ezr,erz,az,hz.hw,z0x0,z0x1,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ur,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,d2x1,d3x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,ezr,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1]
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ur,ezr,erz,az,hz.hw,z0x0,z0x1,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,ur,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,d2x1,d3x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,re,ut,ez,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1]
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,z0x1,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x1,d0x0,d0x1]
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
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,uk,cm,hg,z0x1,d0x0,d1x1]
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,d1x1]
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x1,d0x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ie,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,ie,ef,gr,her,z0x0,z0x2,d0x1,d1x2]
    ·exfalso;linarith only[d0x0,d1x0]
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,z0x2,d0x0,d1x1]
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,z0x0,z0x2,d0x1]
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,z0x0,z0x1,d0x1]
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
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,wax1,d0x0,d2x0,d2x1]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,hL,wax1,d0x0,d3x0,d3x1]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax1,wax3,d0x0,d3x0,d3x3]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hs,g0x0,wax1,wax3,d0x0,d1x0,d3x3]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,av,ue,hs,rv,lmu,g0x0,wax2,d0x0,d2x2]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uk,ur,ue,hs,rv,g0x0,wax0,wax2,d2x2]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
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
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hs,lmu2,g0x0,y2,y,d0x0,d1x0,d2x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[h.q.hi,h.q.ha,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ue,cm,hs,rv,lmu,g0x0,y2,y,d0x0,d2x0]
     ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ue,cm,ie,hs,rv,g0x0,y2,y,d0x0,d1x0,d1x1,d2x0]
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
    ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2,d0x2]
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·rcases step53 r (230) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d2x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,d0x1,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,d0x1,d2x0,d3x1,d3x2]
      ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
       ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d2x1,d2x3,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,d0x1,d2x0,d2x1,d2x5,d3x0]
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax3,d0x3]
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with d1x0|d1x0
     ·rcases step53 k (165) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·rcases step53 i (0) with d3x0|d3x0
       ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,d1x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pos,ut,av,hg,high.eq,wax0,wax2,d0x2,d2x0,d3x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
         ·exfalso;linarith only[d2x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,g0x0,wax0,wax2,d0x2,d1x0,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax2,d0x2,d1x0,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax2,d0x2,d1x0,d2x0,d3x0,d4x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hg,high.eq,wax0,wax2,d0x2,d2x0,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax2,d0x2,d1x0,d2x0,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax2,d0x2,d2x1,d2x2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x1,d2x2]
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d2x0]
      ·rcases step53 r (170) with d3x0|d3x0
       ·exfalso;linarith only[h.q.ha,hg,high.eq,d0x1,d2x0,d3x0]
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases step53 p (825) with d5x0|d5x0
         ·rcases splitGap53 h.q.hp (by decide) (85) with d6x0|d6x0
          ·rcases step53 p (798) with d7x0|d7x0
           ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,d0x1,d0x3,d6x0,d7x0]
           ·rcases step53 k (213) with d8x0|d8x0
            ·linarith only[h.q.hc,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d1x2,d3x0,d4x0,d6x0,d7x0,d8x0]
            ·linarith only[h.q.hc,h.q.he.2,h.q.ha,h.bi,h.cz,ut,g0x0,wax1,wax2,d0x0,d0x3,d1x0,d1x2,d4x0,d5x0,d6x0,d8x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x2,d4x0,d6x0]
         ·rcases splitGap53 h.q.hp (by decide) (85) with d6x0|d6x0
          ·linarith only[h.q.hc,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d1x2,d3x0,d4x0,d5x0,d6x0]
          ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x2,d4x0,d5x0,d6x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x3,d1x2,d4x0,d4x1,d4x5]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases step53 b (0) with d3x0|d3x0
       ·rcases step53 i (0) with d4x0|d4x0
        ·rcases step53 k (213) with d5x0|d5x0
         ·exfalso;linarith only[lm,high.eq,g0x0,wax0,d0x1,d1x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d2x2,d3x0,d5x0]
        ·exfalso;linarith only[h.q.he.2,d0x1,d1x0,d4x0]
       ·exfalso;linarith only[h.q.he.2,h.bi,d0x1,d1x0,d3x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x2]
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d1x1,d2x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x1,d0x2,d0x3,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x0,d2x1]
      ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d1x1,d2x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x1,d0x2,d0x3,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x0,d2x1]
      ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,y2,d0x0]
   ·linarith only[h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,y2,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·linarith only[h.q.hL,h.q.hi,h.bi,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d2x1]
    ·linarith only[h.q.hL,h.q.hv.1,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x2,d1x3]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hL,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3,d2x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d1x2,d2x0,d2x1]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y,y2,d0x0,d1x0,d1x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,y2,d0x0]
   ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,lm,la,high.w2,g0x0,g0x1,y,y2,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.hv.2,h.q.ha,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,y2,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x145

section ProofsLocalPay72PriceProofG25663x262tr1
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
theorem pay72PriceProofG25663x262tr1:MixRules62 .psi 512 ⟨36480065633,32301767353,-39999997000,6728575764,25641875379,-32370450744,-5376913569,0,698020635,120,794500052,1182670270,-13894460690,10,1403691385,71441665,0⟩ 1344228392:=by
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
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x2,d0x3]
   ·linarith only[h.q.hc,h.q.hi,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x2,d0x3,d0x4]
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.modT (by decide) (258) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ezr,erz,az,hz.hw,z0x0,d1x1,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ez,ezr,erz,hz.hw,z0x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.pay.floor,ez,ezr,erz,az,hz.hw,z0x0,d1x1,d2x1,d2x2]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ez,ezr,erz,az,hz.hw,z0x0,d0x0,d2x1,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,ez,ezr,erz,az,hz.hw,z0x0,d0x0,d2x1,d3x1,d3x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x1,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x2,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x2,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,d1x0,d1x3,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d1x0,d5x0]
        ·exfalso;linarith only[d1x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,d1x0,d1x3,d2x1,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,ut,ezr,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0,d4x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,d1x3,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,d1x3,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,d1x0,d1x2,d1x3,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,ez,erz,z0x0,d1x0,d1x2,d1x3,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,z0x0,d1x0,d2x1,d3x0,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,d1x0,d1x3,d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,hz.hw,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,z0x0,d1x0,d1x3,d2x1,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.bi,h.cz,re,ut,ezr,erz,z0x0,d1x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,ezr,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1,d2x2]
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ez,ezr,erz,az,hz.hw,z0x0,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ez,ezr,erz,az,hz.hw,z0x0,d0x0,d2x1,d3x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x1,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,d1x0,d1x2,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ez,ezr,erz,az,hz.hw,z0x0,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ez,ezr,erz,az,hz.hw,z0x0,d0x0,d2x1,d3x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x1,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,d1x0,d1x2,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,d0x0,d0x1]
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
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,uk,cm,hg,d0x0,d1x1,ef]
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,d0x0,d1x1]
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,z0x0,d0x0,d1x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,z0x0,d0x0,d1x0,d2x1,d3x2]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,z0x0,d0x0,d2x0,d2x1,d3x2]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,z0x0,d0x0,d2x0,d2x1,d3x2]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,d0x0,d1x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,d0x0,d1x0,d2x1,d3x2]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,d0x0,d2x0,d2x1,d3x2]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,d0x0,d2x0,d2x1,d3x2]
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,gr,her,d0x0,d0x1,d1x2]
    ·exfalso;linarith only[d0x0,d1x0]
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,d0x0,d1x1]
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,z0x0,d0x1]
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,z0x0,d0x1]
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
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,hX,d0x0,d2x0,d2x1]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,hL,hX,d0x0,d3x0,d3x1]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax2,d0x0,d2x0,d2x3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax1,wax2,d0x0,d3x0,d3x3]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax2,d0x0,d2x0,d2x3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,ie,hs,g0x0,wax1,wax2,d0x0,d1x0,d3x3]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,hs,rv,lmu,xmu,g0x0,d0x0,d2x2]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,ut,hk,g0x0,wax0,wax1,d0x0,d2x2,d3x0,d4x0]
      ·have d5x0:=d4x0
       have d5x1:=d4x1
       rcases step53 w (0) with d6x0|d6x0
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,uk,ue,hk,g0x0,wax0,wax1,d2x2,d3x0,d6x0]
       ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,hk,hs,g0x0,wax0,wax1,d2x2,d6x0,d7x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,uk,ur,hk,g0x0,wax0,wax1,d2x2,d3x0,d7x0,d7x1]
     ·have vr:=hv d3x0
      rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hs,g0x0,wax0,wax1,d0x0,d2x2,d3x0,d3x5,d4x0]
      ·have d5x0:=d4x0
       have d5x1:=d4x1
       rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
       ·exfalso;linarith only[h.q.he.2,vr,d6x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hs,g0x0,wax0,wax1,d2x2,d3x0,d3x5,d6x0]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,hX,lmu2,g0x0,y2,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,ue,cm,hs,rv,lmu2,xmu2,g0x0,y2,d0x0]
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
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,hw,high.eq,wax0,wax1,d0x2]
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,d0x1,d1x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,d0x1,d1x1,d1x2]
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax2,d0x3]
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 r (358) with d2x0|d2x0
      ·rcases splitGap53 h.q.hp (by decide) (178) with d3x0|d3x0
       ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d3x0]
       ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d2x0,d3x0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,d0x2,d1x0,d2x0,d3x0]
       ·rcases splitGap53 h.q.hp (by decide) (179) with d4x0|d4x0
        ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d3x1,d3x3,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,d0x2,d1x0,d3x0,d3x1,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,d0x2,d1x1,d1x2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases splitGap53 h.modT (by decide) (174) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,d2x2,d4x0]
       ·exfalso;linarith only[d0x0,d3x4]
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases step53 p (1653) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3,d1x2,d2x0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 k (426) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,g0x0,wax0,wax1,d0x0,d0x2,d1x2,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x2,d0x3,d1x2,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,d0x3,d1x2,d3x0,d3x1,d3x5]
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2,d2x0]
      ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d2x0,d2x1]
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2]
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax0,d1x1,d2x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,d0x0,d0x2,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,ut,lm,high.eq,high.w2,high.w5,g0x0,wax0,d0x0,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,ge8,d1x1,d2x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,high.w2,g0x0,ge8,d0x0,d0x2,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,ge8,d0x0,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y2,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y2,d0x0,d0x1]
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (340) with d4x0|d4x0
       ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d4x0]
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 T (355) with d6x0|d6x0
         ·rcases splitGap53 h.modT (by decide) (88) with d7x0|d7x0
          ·rcases step53 p (286) with d8x0|d8x0
           ·rcases step53 b (0) with d9x0|d9x0
            ·rcases step53 i (0) with d10x0|d10x0
             ·exfalso;linarith only[h.q.he.1,h.pay.floor,lm,high.eq,high.w5,g0x0,d0x0,d8x0,d10x0]
             ·linarith only[h.q.hL,h.q.hX,h.cz,ie,lm,high.eq,g0x0,g0x1,y2,d0x0,d2x1,d3x0,d4x0,d5x0,d7x0,d9x0,d10x0]
            ·linarith only[h.q.hL,h.q.hX,h.bi,h.cz,ie,lm,high.eq,g0x0,g0x1,y2,d0x0,d2x1,d3x0,d4x0,d5x0,d7x0,d9x0]
           ·rcases step53 b (0) with d9x0|d9x0
            ·rcases splitGap53 h.modT (by decide) (86) with d10x0|d10x0
             ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.cz,lm,high.eq,g0x0,g0x1,y2,d0x0,d2x1,d3x0,d4x0,d5x0,d9x0,d10x0]
             ·rcases step53 k (725) with d11x0|d11x0
              ·linarith only[h.q.hL,h.q.hX,h.cz,h.pay.floor,lm,high.eq,g0x0,g0x1,y2,d0x0,d2x1,d3x0,d4x0,d5x0,d8x0,d9x0,d11x0]
              ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.floor,lm,high.eq,g0x0,g0x1,y2,d2x1,d3x0,d4x0,d5x0,d9x0,d11x0]
            ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,lm,high.eq,g0x0,g0x1,y2,d0x0,d2x1,d3x0,d4x0,d5x0,d8x0,d9x0]
          ·exfalso;linarith only[un,d6x0,d7x0]
         ·rcases step53 k (724) with d7x0|d7x0
          ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,d0x0,d7x0]
          ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.floor,lm,high.eq,g0x0,g0x1,y2,d2x1,d3x0,d4x0,d5x0,d6x0,d7x0]
        ·rcases splitGap53 h.q.hp (by decide) (341) with d6x0|d6x0
         ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,g0x0,d5x2,d6x0]
         ·linarith only[h.q.hL,h.q.hX,h.bi,h.cz,h.pay.floor,um,ie,lm,high.eq,high.w5,g0x0,g0x1,y2,d0x0,d2x1,d3x0,d6x0]
      ·exfalso;linarith only[d1x0,d3x4]
    ·rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
     ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d2x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 a (0) with d4x0|d4x0
       ·linarith only[h.q.hL,h.q.hX,h.bi,h.cz,ut,lm,high.eq,high.w2,g0x0,g0x1,y2,d0x0,d1x0,d1x3,d2x0,d3x0,d4x0]
       ·rcases step53 p (798) with d5x0|d5x0
        ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y2,d0x0,d1x0,d1x1,d1x3,d5x0]
        ·rcases step53 k (725) with d6x0|d6x0
         ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y2,d0x0,d1x0,d1x2,d3x0,d4x0,d5x0,d6x0]
         ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,high.eq,g0x0,g0x1,y2,d0x0,d1x0,d1x2,d1x3,d3x0,d4x0,d6x0]
      ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y2,d0x0,d1x3,d3x0,d3x1,d3x5]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·rcases step53 i (0) with d4x0|d4x0
       ·rcases step53 k (725) with d5x0|d5x0
        ·exfalso;linarith only[lm,high.eq,g0x0,d0x0,d1x1,d2x0,d4x0,d5x0]
        ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,ut,lm,high.eq,g0x0,g0x1,y2,d1x0,d1x3,d2x0,d3x0,d5x0]
       ·exfalso;linarith only[h.q.he.2,d1x1,d2x0,d4x0]
      ·exfalso;linarith only[h.q.he.2,h.bi,d1x1,d2x0,d3x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d1x2,d2x0,d2x1]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y2,d0x0,d1x0,d1x1,d1x3]
    ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,g0x1,y2,d0x0,d1x0,d1x1,d1x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y2,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,lm,la,high.eq,g0x0,g0x1,y2,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,av,lm,high.eq,high.w2,g0x0,g0x1,y2,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x262tr1

section ProofsLocalPay72PriceProofG25663x236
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
theorem pay72PriceProofG25663x236:MixRules62 .psi 256 ⟨30000003000,30000003000,-29999997000,5415308308,19436078311,-24851370619,-4303867928,0,566291066,5000,581792947,2285275428,-10465281951,100,1055723594,0,23712042⟩ 1004830867:=by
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
   ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,z0x0,z0x1,z0x3,d0x3]
   ·linarith only[h.q.hc,h.q.hi,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,z0x0,z0x1,z0x3,d0x3,d0x4]
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,av,ur,erz,z0x0,z0x1,d1x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.pay.floor,av,ur,erz,z0x0,z0x1,d1x1,d2x1,d2x2]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,av,ur,erz,z0x0,z0x1,d0x0,d2x1,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,av,ur,erz,z0x0,z0x1,d0x0,d2x1,d3x1,d3x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d2x1,d3x0,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,ut,erz,hz.hw,z0x0,z0x1,d1x0,d1x2,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.limit,ut,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x1,d2x2]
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
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.cz,ut,erz,hz.hw,z0x0,z0x1,d1x0,d2x1,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,hz.hw,z0x0,z0x1,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hr,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d1x0,d2x1,d3x0,d5x0,d5x1]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d2x1,d5x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d1x0,d5x0]
        ·exfalso;linarith only[d1x1,d5x0]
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
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,ut,ezr,erz,hz.hw,z0x0,z0x1,d1x0,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d2x1,d3x0,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,z0x0,z0x1,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,re,ut,ez,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,re,ut,ez,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,z0x1,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,un,ezr,erz,hz.hw,z0x0,z0x1,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,z0x1,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,z0x1,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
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
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,ut,erz,z0x0,z0x1,d1x0,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,z0x1,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,z0x1,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,z0x1,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,hz.hw,z0x0,z0x1,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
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
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,h.pay.floor,av,ur,erz,z0x0,z0x1,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,av,ur,erz,z0x0,z0x1,d0x0,d2x1,d3x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,re,ut,ez,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1]
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.cz,h.pay.floor,av,ur,erz,z0x0,z0x1,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.cz,av,ur,erz,z0x0,z0x1,d0x0,d2x1,d3x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.limit,ut,ezr,erz,z0x0,z0x1,d1x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,re,ut,erz,z0x0,z0x1,d1x0,d1x2,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x3,d2x1]
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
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
  ·have fee73:=LocalBands73.low mix z0x0
   rcases hf with d0x0|d0x0
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hK,h.cz,h.pay.pos,h.pay.floor,ut,uv,av,cm,hg,z0x1,d0x0,d1x1]
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,z0x0,z0x1,d0x0,d1x1]
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,z0x0,z0x1,d0x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d0x0,d1x0,d2x1,d3x2]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,d0x0,d2x0,d2x1,d3x2]
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,gr,her,z0x2,d0x0,d0x1,d1x2]
    ·exfalso;linarith only[d0x0,d1x0]
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,z0x2,d0x0,d1x1]
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,z0x0,z0x2,d0x1]
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,z0x0,z0x1,d0x1]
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
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,wax1,d0x0,d2x0,d2x1]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,hL,wax1,d0x0,d3x0,d3x1]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax1,wax3,d0x0,d3x0,d3x3]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax1,wax3,d0x0,d2x0,d2x3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hs,g0x0,wax1,wax3,d0x0,d1x0,d3x3]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,hs,rv,lmu,g0x0,wax2,d0x0,d2x2]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 w (0) with d4x0|d4x0
      ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,re,uk,ue,hk,g0x0,wax0,wax2,d2x2,d3x0,d4x0]
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,hs,g0x0,wax0,wax2,d2x2,d4x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,uk,ur,hk,g0x0,wax0,wax2,d2x2,d3x0,d5x0,d5x1]
     ·have vr:=hv d3x0
      rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hs,g0x0,wax0,wax2,d0x0,d2x2,d3x0,d3x5,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exfalso;linarith only[h.q.he.2,vr,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hs,g0x0,wax0,wax2,d2x2,d3x0,d3x5,d5x0]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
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
  ·have both73:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2,d0x2]
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·rcases step53 r (230) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d2x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,d0x1,d1x0,d2x0,d3x0]
       ·rcases splitGap53 h.q.hp (by decide) (115) with d4x0|d4x0
        ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d3x1,d3x3,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,d0x1,d2x0,d3x0,d3x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,d0x1,d2x1,d2x2]
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax3,d0x3]
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases step53 r (179) with d1x0|d1x0
     ·rcases step53 i (0) with d2x0|d2x0
      ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0,d2x0]
      ·rcases step53 r (178) with d3x0|d3x0
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d3x0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
         ·rcases step53 k (165) with d6x0|d6x0
          ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,d3x0,d6x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax2,d0x0,d0x2,d2x0,d3x0,d4x0,d6x0]
         ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,hg,high.eq,wax0,d1x0,d5x0]
        ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d1x0,d4x2]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
        ·rcases splitGap53 h.q.hp (by decide) (89) with d5x0|d5x0
         ·exfalso;linarith only[h.q.he.2,d1x0,d5x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,g0x0,wax0,wax2,d0x2,d2x0,d3x0,d4x0,d5x0]
        ·rcases splitGap53 h.q.hp (by decide) (89) with d5x0|d5x0
         ·exfalso;linarith only[h.q.he.2,d1x0,d5x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax2,d0x2,d2x0,d3x0,d4x0,d5x0]
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
         ·exfalso;linarith only[ay,d4x1,d5x0]
         ·rcases step53 r (180) with d6x0|d6x0
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ya,hg,high.eq,wax0,wax2,d0x2,d3x0,d5x0,d6x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax2,d0x2,d2x0,d3x0,d6x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hg,high.eq,wax0,wax2,d0x2,d3x0,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax2,d0x2,d2x0,d3x1,d3x2]
      ·rcases step53 r (180) with d3x0|d3x0
       ·exfalso;linarith only[hg,high.eq,wax0,d2x1,d2x3,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax2,d0x2,d2x0,d2x1,d2x5,d3x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x1,d2x2]
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d2x0]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 a (0) with d4x0|d4x0
        ·rcases step53 k (213) with d5x0|d5x0
         ·rcases step53 r (170) with d6x0|d6x0
          ·exfalso;linarith only[h.q.ha,hg,high.eq,d0x1,d2x0,d6x0]
          ·exfalso;linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d6x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x2,d3x0,d5x0]
        ·rcases step53 p (798) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x2,d5x0]
         ·rcases step53 i (0) with d6x0|d6x0
          ·linarith only[h.q.hc,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x2,d0x3,d1x2,d3x0,d4x0,d6x0]
          ·linarith only[h.q.hc,h.q.he.2,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x2,d2x0,d3x0,d5x0,d6x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x3,d1x2,d3x0,d3x1,d3x5]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases step53 k (213) with d4x0|d4x0
        ·exfalso;linarith only[lm,high.eq,g0x0,wax0,d0x1,d1x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d2x2,d4x0]
       ·exfalso;linarith only[h.q.he.2,d0x1,d1x0,d3x0]
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x2]
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·linarith only[h.q.hc,h.q.hv.1,h.q.hv.2,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax0,y7,d1x1,d2x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,ut,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x2,d0x3,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.cz,ut,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x0,d2x1]
      ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x3,d1x1]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax1,ge8,d1x1,d2x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x2,d0x3,d1x1]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.ha,h.cz,ut,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x0,d2x1]
      ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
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
     ·exfalso;linarith only[d1x0,d2x0]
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
     ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d1x2,d2x0,d2x1]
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
end ProofsLocalPay72PriceProofG25663x236

section ProofsLocalPay72PriceProofG25663x257tr12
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
theorem pay72PriceProofG25663x257tr12:MixRules62 .psi 512 ⟨21968531141,3000,-39999997000,3835223824,16164776576,-20000000000,-3200028652,0,40000000000,40000000120,540378508,804392200,-8804659230,40000000010,900545850,134144495,0⟩ 800007090:=by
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
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,ez,ezr,erz,z0x0,z0x1,z0x2,d0x3,d1x0,d2x0]
     ·rcases step53 r (0) with d3x0|d3x0
      ·rcases step53 k (-1) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.cz,h.pay.pos,ez,ezr,z0x1,z0x2,d0x0,d0x3,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,re,un,ezr,z0x0,z0x1,z0x2,d0x3,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.bi,h.so,h.cz,h.pay.pos,un,ez,ezr,erz,z0x0,z0x1,z0x2,d0x3,d2x0,d3x0]
    ·rcases step53 r (0) with d2x0|d2x0
     ·rcases step53 k (-1) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.hr,h.so,h.cz,h.pay.pos,ut,ez,z0x1,z0x2,d0x0,d0x3,d1x0,d3x0]
      ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,un,ezr,z0x0,z0x1,z0x2,d0x3,d2x0,d3x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,h.pay.pos,ut,ez,erz,z0x0,z0x1,z0x2,d0x3,d1x0,d2x0,d3x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,z0x2,d0x3,d1x1,d3x0,d3x1,d3x5,ve,vr]
    ·linarith only[h.q.hc,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uv,av,ez,erz,z0x0,z0x1,z0x2,d0x3,d1x1,d1x2]
    ·linarith only[h.q.hc,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,z0x2,d0x3,d1x1,d1x2]
    ·linarith only[h.q.hc,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,z0x2,d0x3,d1x1,d1x2]
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,ut,ez,erz,z0x0,z0x1,z0x2,d0x3,d1x0,d1x1,d1x2,d1x3]
    ·linarith only[h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,ez,z0x0,z0x1,z0x2,d0x3,d1x0,d1x1,d1x2,d1x3]
   ·linarith only[h.q.hc,h.bi,h.so,h.pay.pos,h.pay.pole.1,re,un,ez,ezr,erz,z0x0,z0x1,z0x2,d0x3,d0x4]
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.modT (by decide) (258) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ezr,erz,az,hz.hw,z0x0,d1x1,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,un,ezr,erz,z0x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.pay.floor,ez,ezr,erz,az,hz.hw,z0x0,d1x1,d2x1,d2x2]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,h.cz,ezr,erz,az,hz.hw,z0x0,d0x0,d2x1,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.ha,h.bi,ezr,erz,az,hz.hw,z0x0,d0x0,d2x1,d3x1,d3x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x1,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x1,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,d1x0,d1x2,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,d1x0,d2x1,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x2,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.limit,ut,erz,z0x0,d1x0,d1x3,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ezr,erz,z0x0,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,d1x0,d2x1,d3x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,ut,ez,erz,hz.hw,z0x0,d1x0,d1x3,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,hz.hw,z0x0,d1x0,d2x1,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,z0x0,d1x0,d2x1,d3x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,d1x3,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,d1x0,d1x2,d1x3,d2x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,ut,ez,erz,z0x0,d1x0,d1x2,d1x3,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,d1x3,d2x1,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1,d2x2]
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d1x0,d3x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,d1x3,d2x1,d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.limit,ut,ez,erz,hz.hw,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d3x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d1x0,d4x0]
       ·exfalso;linarith only[d1x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,d1x3,d2x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x1]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,erz,z0x0,d1x0,d1x3,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d2x1,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1,d2x2]
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,ez,ezr,erz,hz.hw,z0x0,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ez,ezr,erz,az,hz.hw,z0x0,d0x0,d2x1,d3x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x1,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ez,erz,z0x0,d1x0,d1x2,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.floor,ez,ezr,erz,az,hz.hw,z0x0,d1x1,d2x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,ez,ezr,erz,az,hz.hw,z0x0,d0x0,d2x1,d3x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x1,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,d1x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,re,ut,erz,z0x0,d1x0,d1x2,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,d0x0,d1x3,d2x1]
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,ez,kz,kwz,z0x0,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.bi,h.cz,h.pay.pos,ut,uv,uk,ez,kz,kwz,d0x0,d0x1]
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
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,ie,d0x0,d1x1]
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,z0x0,d0x0,d1x1]
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,z0x0,d0x0,d1x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,ie,z0x0,d0x0,d1x0,d2x1,d3x2]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,ie,z0x0,d0x0,d2x0,d2x1,d3x2]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,ie,z0x0,d0x0,d2x0,d2x1,d3x2]
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hL,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,ie,z0x0,d0x0,d1x0,d2x2]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,z0x0,d0x0,d1x0,d2x1,d3x2]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,z0x0,d0x0,d2x0,d2x1,d3x2]
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,z0x0,d0x0,d2x0,d2x1,d3x2]
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,um,ut,cm,hg,ie,gr,her,d0x0,d0x1,d1x2]
    ·exfalso;linarith only[d0x0,d1x0]
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.floor,um,ut,uv,av,cm,hg,ie,her,hw,d0x0,d1x1]
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.floor,um,ut,uv,av,cm,hg,ie,her,hw,z0x0,d0x1]
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,gr,her,hw,z0x0,d0x1]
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
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,hL,hX,d0x0,d2x0,d2x1]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      linarith only[h.q.hc,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hk,hs,hL,hX,d0x0,d3x0,d3x1]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax1,wax2,d0x0,d2x0,d2x3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[h.q.hc,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,hg,ie,hk,hs,wax1,wax2,d0x0,d3x0,d3x3]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hs,wax1,wax2,d0x0,d2x0,d2x3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      linarith only[h.q.hc,h.bi,h.so,h.cz,h.pay.pos,um,ut,uv,ie,hk,hs,g0x0,wax1,wax2,d0x0,d1x0,d3x3]
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exfalso;linarith only[hg,d1x1,d3x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ue,ie,hs,lmu,xmu,g0x0,d0x0,d2x2]
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     linarith only[h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ie,hs,g0x0,wax0,wax1,d2x2]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,ie,hs,hL,hX,lmu2,g0x0,y2,d0x0]
   ·linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uv,ur,cm,ie,hk,rv,lmu2,xmu2,g0x0,y2,d0x0]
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
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,hw,high.eq,wax0,wax1,d0x2]
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (230) with d1x0|d1x0
     ·rcases step53 k (281) with d2x0|d2x0
      ·rcases step53 r (460) with d3x0|d3x0
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d3x0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,d0x1,d1x0,d2x0,d3x0,d4x0]
        ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d1x0,d4x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,la,high.eq,wax0,d0x1,d1x0,d2x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,d0x1,d1x0,d2x0]
      ·rcases step53 r (462) with d3x0|d3x0
       ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d2x2,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.so,h.cz,h.pay.pos,uv,ie,g0x0,wax0,d0x1,d2x0,d2x1,d3x0]
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,high.eq,wax0,wax1,wax2,d0x3]
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases step53 r (358) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (178) with d2x0|d2x0
      ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d1x0,d2x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (179) with d4x0|d4x0
        ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
         ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
          ·exfalso;linarith only[d3x0,d5x0,d6x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ay,high.eq,g0x0,wax0,wax1,d0x2,d1x0,d2x0,d3x0,d4x0,d6x0,d7x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,ya,hg,high.eq,wax0,wax1,d0x2,d3x0,d4x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,d0x2,d1x0,d2x0,d3x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,d0x2,d3x0,d4x0,d5x1]
         ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,hg,high.eq,wax0,d4x0,d5x2]
        ·rcases step53 w (666) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,d0x2,d2x0,d3x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,d0x2,d3x0,d5x0]
       ·rcases step53 k (333) with d4x0|d4x0
        ·rcases step53 e (0) with d5x0|d5x0
         ·exfalso;linarith only[h.q.hv.1,h.b0,h.so,hg,ie,high.eq,wax0,d3x2,d4x0,d5x0]
         ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
          ·exfalso;linarith only[d3x1,d6x0]
          ·rcases step53 T (2) with d7x0|d7x0
           ·rcases splitGap53 h.q.hp (by decide) (179) with d8x0|d8x0
            ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d3x2,d8x0]
            ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.so,h.cz,um,high.eq,g0x0,wax0,wax1,d0x2,d4x0,d5x0,d6x1,d7x0,d8x0]
           ·rcases splitGap53 h.q.hp (by decide) (179) with d8x0|d8x0
            ·exfalso;linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d3x2,d8x0]
            ·linarith only[h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,um,high.eq,g0x0,wax0,wax1,d0x2,d2x0,d5x0,d6x1,d8x0]
        ·rcases h.fix with d5x0|⟨d5x0,d5x1,d5x2⟩
         ·exfalso;linarith only[d3x1,d5x0]
         ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
          ·exfalso;linarith only[d3x1,d6x0]
          ·rcases step53 r (360) with d7x0|d7x0
           ·exfalso;linarith only[hg,high.eq,wax0,d3x2,d4x0,d7x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,um,high.eq,g0x0,wax0,wax1,d0x2,d2x0,d4x0,d6x1,d7x0]
      ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
       ·exfalso;linarith only[h.q.he.2,hg,high.eq,wax0,d2x1,d2x3,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,d0x2,d2x0,d2x1,d2x5,d3x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (170) with d3x0|d3x0
       ·rcases splitGap53 h.modT (by decide) (174) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.bi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,un,av,hg,high.eq,high.w2,wax0,wax1,d2x2,d3x0,d4x0]
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d3x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.floor,um,ie,lm,high.eq,g0x0,wax0,wax1,d1x1,d2x2,d4x0,d5x2]
        ·exfalso;linarith only[d0x0,d4x4]
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases step53 p (1653) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x2,d0x3,d1x2,d2x0]
      ·rcases step53 e (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d1x2,d2x0,d3x0]
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2,d2x0]
      ·exfalso;linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d2x0,d2x1]
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2]
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,d1x1,d2x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,wax0,d0x0,d0x2,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax0,d0x0,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,d0x0,d0x1,d0x3,d1x1]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.ha,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,ge8,d1x1,d2x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,high.eq,high.w2,g0x0,ge8,d0x0,d0x2,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,ge8,d0x0,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,ge8,d0x0,d0x1,d0x3,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,high.eq,high.w2,g0x0,g0x1,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,high.eq,high.w2,g0x0,g0x1,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,high.eq,high.w2,g0x0,g0x1,y2]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x257tr12

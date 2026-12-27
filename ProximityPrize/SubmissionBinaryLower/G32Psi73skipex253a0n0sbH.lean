import ProximityPrize.SubmissionBinaryLower.Narrow73
import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.BandChoice73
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
theorem G32Psi73skipex253a0n0sbH:JRulesB72 .e .skip 32 ⟨82243511110730871489925480376874974592,74352864479665750494591258726472098368,-89851683621163432849059317724548610688,17244397258189797572638291359372800172,50087481088505711557713136359972239188,-67331878346695509130351427719345039360,-20187040780313488505643651303360706388,0,6425257005846968656590867086453965725,61359687876995339423324960062838139776,1495022015409611152603474252830576640,-14950220154096111526034742528305766400,-20187040780313488505643651303360706388,0,447849976397462366504674710030972895,1252060312467378481427610491274409162,1577870025491729496479760331938758246⟩ 0 109657426973984531756069500491190777:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz _
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[z0x0,h.q.hi,erz,h.q.hv.1,h.q.hc,h.bi,ezr,h.pay.pos,d1x0,z0x1,z0x2,z0x3,d0x3,bzero]
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,z0x1,z0x2,z0x3,d0x3,d1x0]
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[z0x0,h.q.hi,erz,h.q.hv.1,h.q.hc,h.bi,ezr,h.pay.pos,d1x0,z0x1,z0x2,z0x3,d0x4,bzero]
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.bi,h.q.hi,h.pay.pos,bone,un,d1x0,z0x1,z0x2,z0x3,d0x4]
  ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·linarith only[h.q.hv.1,h.so,h.limit,h.q.hv.2,h.q.hc,h.b0,d3x1,h.pay.pos,d1x0,ut,h.q.hL,h.q.hX,z0x1,d2x0,d0x1,bzero,z0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d4x0,d3x1]
       ·linarith only[d3x3,ezr,h.q.hv.1,erz,h.q.hc,h.bi,hz.hw,d3x2,d1x0,un,h.q.hL,h.q.hX,z0x1,d4x0,d0x1,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.q.he.1,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,d0x1,bzero,z0x0]
       ·linarith only[h.limit,h.q.hv.2,h.q.hv.1,h.q.hc,h.bi,ezr,erz,d4x1,d1x0,h.q.hL,h.q.hX,z0x1,h.q.he.1,d0x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.q.hv.1,ezr,erz,h.q.hc,h.bi,h.q.he.1,d3x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.1,ezr,h.limit,h.q.hc,h.bi,h.q.he.1,erz,d1x0,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.1,ezr,h.limit,h.q.hc,h.bi,h.q.he.1,erz,d1x0,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x1,bzero,z0x0]
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d3x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d1x0]
        ·exfalso;linarith only[d3x1,d5x0]
        ·linarith only[d3x3,h.q.hr,d1x0,h.q.hc,h.bi,ezr,erz,un,d2x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d5x0,d0x1,bzero,z0x0]
        ·linarith only[d5x0,hz.hw,h.limit,ut,h.q.hc,h.bi,h.q.hv.2,erz,d1x0,h.q.hL,h.q.hX,z0x1,h.q.he.1,d0x1,bzero,z0x0]
        ·linarith only[h.limit,d5x1,h.q.hv.2,h.q.he.1,h.q.hc,h.bi,erz,h.q.hv.1,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,d3x3,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.1,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,h.q.hv.1,h.q.hr,h.q.hc,h.bi,erz,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,h.limit,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.1,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x1,bzero,z0x0]
       ·linarith only[d3x3,d4x0,ez,d2x0,h.q.hc,h.bi,h.q.hv.2,d3x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,erz,d0x1,bzero,z0x0]
      ·linarith only[d3x3,h.q.hv.2,ez,h.q.hv.1,h.q.hc,h.bi,erz,d3x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero66 with d5x0|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d1x0]
        ·exfalso;linarith only[d3x1,d5x0]
        ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d6x0,alignedPay⟩|⟨⟨d6x0,d6x1⟩,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d3x3,erz,re,d7x0,h.q.hc,h.bi,ezr,d4x0,d2x0,d1x0,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.he.1,h.q.hv.1,h.limit,h.q.hc,h.bi,d1x0,erz,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|⟨d7x0,d7x1⟩
          ·linarith only[d3x3,d7x0,d2x0,erz,h.q.hv.1,h.q.hc,h.bi,ezr,d1x0,un,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
          ·linarith only[erz,h.q.hv.2,h.limit,h.q.he.1,h.q.hc,h.bi,ezr,d7x1,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
         ·linarith only[d3x3,d6x0,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d3x3,erz,h.q.hv.1,h.q.hr,h.q.hc,h.bi,ezr,d2x0,d1x0,un,h.q.hL,h.q.hX,z0x1,d7x0,d0x1,bzero,z0x0]
          ·linarith only[d7x0,hz.hw,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,erz,h.limit,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d3x3,erz,d1x0,un,h.q.hc,h.bi,h.q.hv.1,d2x0,ezr,h.q.hr,h.q.hL,h.q.hX,z0x1,d7x0,d0x1,bzero,z0x0]
          ·linarith only[d7x0,hz.hw,h.q.hv.2,h.q.hc,h.bi,erz,h.limit,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,d0x1,bzero,z0x0]
        ·linarith only[d3x3,ez,d3x2,d2x0,h.q.hc,h.bi,d4x0,d5x0,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exfalso;linarith only[vw,h.q.he.1,d2x0,d4x0,vr,d3x2,h.q.hv.2,z0x0]
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d3x1,d4x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d6x0,alignedPay⟩|⟨⟨d6x0,d6x1⟩,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d3x3,erz,d7x0,d5x0,h.q.hc,h.bi,d1x0,re,d2x0,ezr,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
          ·linarith only[d7x0,ut,h.limit,h.q.hc,h.bi,d1x0,erz,h.q.hv.1,h.q.he.1,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|⟨d7x0,d7x1⟩
          ·linarith only[d3x3,erz,h.q.hr,re,h.q.hc,h.bi,ezr,d2x0,d1x0,un,h.q.hL,h.q.hX,z0x1,d7x0,d0x1,bzero,z0x0]
          ·linarith only[d7x1,h.limit,h.q.he.1,h.q.hc,h.bi,ezr,h.q.hv.2,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,erz,d0x1,bzero,z0x0]
         ·linarith only[d3x3,d6x0,h.q.hv.1,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,hz.hw,d0x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d3x3,erz,h.q.hv.1,h.q.hr,h.q.hc,h.bi,ezr,d2x0,d1x0,un,h.q.hL,h.q.hX,z0x1,d7x0,d0x1,bzero,z0x0]
          ·linarith only[h.limit,d7x0,h.q.hv.1,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,hz.hw,d0x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d3x3,erz,h.q.hv.1,h.q.hr,h.q.hc,h.bi,ezr,d2x0,d1x0,un,h.q.hL,h.q.hX,z0x1,d7x0,d0x1,bzero,z0x0]
          ·linarith only[h.limit,d7x0,h.q.hv.1,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,hz.hw,d0x1,bzero,z0x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exfalso;linarith only[h.q.he.1,d2x0,d5x0,vr,vw,d3x2,h.q.hv.2,z0x0]
       ·linarith only[d3x3,ez,h.q.hv.2,d2x0,h.q.hc,h.bi,erz,d4x0,d3x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·linarith only[d2x0,h.limit,ez,ezr,d1x0,h.q.hc,h.bi,d3x1,h.q.he.1,h.q.hL,h.q.hX,z0x1,h.q.hi,d0x1,bzero,z0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d3x1,d4x0]
       ·linarith only[d3x3,ezr,h.q.hv.1,erz,h.q.hc,h.bi,hz.hw,d3x2,d1x0,un,h.q.hL,h.q.hX,z0x1,d4x0,d0x1,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.q.he.1,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,d0x1,bzero,z0x0]
       ·linarith only[d4x0,un,erz,h.q.hc,h.bi,ezr,h.limit,h.q.hv.2,d1x0,h.q.hr,h.q.hL,h.q.hX,z0x1,h.q.hv.1,d0x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.q.hv.1,ezr,erz,h.q.hc,h.bi,h.q.he.1,d3x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.q.hc,h.bi,h.q.he.1,erz,h.q.hv.1,ezr,d1x0,h.q.hL,h.q.hX,z0x1,h.limit,d0x1,bzero,z0x0]
       ·linarith only[d4x0,d1x0,ezr,h.limit,h.q.hv.2,h.q.hc,h.bi,h.q.he.1,erz,h.q.hL,h.q.hX,z0x1,h.q.hv.1,d0x1,bzero,z0x0]
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d3x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d1x0]
        ·exfalso;linarith only[d3x1,d5x0]
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d1x0]
         ·exfalso;linarith only[d6x0,d3x1]
         ·linarith only[d3x3,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d6x0,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d5x0,d0x1,bzero,z0x0]
         ·linarith only[d3x3,d6x1,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d5x0,d0x1,bzero,z0x0]
         ·linarith only[d3x3,d6x0,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d5x0,d0x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.q.he.1,erz,h.q.hc,h.bi,ezr,d3x3,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d5x0,d0x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,d3x3,h.q.hr,h.q.hc,h.bi,ezr,erz,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d5x0,d0x1,bzero,z0x0]
        ·linarith only[d5x0,erz,ez,h.q.hc,h.bi,h.q.he.1,h.q.hv.1,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,d0x1,bzero,z0x0]
        ·linarith only[h.limit,d5x1,erz,ez,h.q.hc,h.bi,h.q.he.1,h.q.hr,h.q.hv.1,d1x0,h.q.hL,h.q.hX,z0x1,ut,d0x1,bzero,z0x0]
        ·linarith only[d5x0,erz,h.q.he.1,d3x3,h.q.hc,h.bi,h.q.hv.1,h.q.hv.2,ezr,d1x0,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
        ·linarith only[d5x0,erz,h.q.he.1,h.q.hv.2,h.q.hc,h.bi,ut,h.limit,h.q.hv.1,d1x0,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,h.limit,erz,h.q.hc,h.bi,ut,h.q.hv.2,h.q.hv.1,d1x0,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
       ·linarith only[d3x3,d4x0,h.q.hv.1,erz,h.q.hc,h.bi,h.q.hi,d1x0,un,h.q.he.2,h.q.hL,h.q.hX,z0x1,ezr,d0x1,bzero,z0x0]
      ·linarith only[d3x3,h.q.hv.2,ez,h.q.hv.1,h.q.hc,h.bi,erz,d3x2,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
      ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,hz.hw,ut,h.q.he.1,h.q.hc,h.bi,d4x0,h.q.hr,d1x0,erz,h.q.hL,h.q.hX,z0x1,d5x0,d0x1,bzero,z0x0]
        ·linarith only[d5x0,h.limit,h.q.hv.1,h.q.he.1,h.q.hc,h.bi,h.q.hv.2,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d5x0,d4x1,h.q.hr,d4x0,erz,h.q.hc,h.bi,ezr,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.he.1,d0x1,bzero,z0x0]
        ·linarith only[h.q.hv.2,d5x1,h.limit,erz,h.q.hc,h.bi,ezr,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.he.1,d0x1,bzero,z0x0]
       ·linarith only[d3x3,d4x0,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,d4x0,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d5x0,d0x1,bzero,z0x0]
        ·linarith only[d5x0,hz.hw,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,erz,h.limit,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,d4x0,d1x0,h.q.hv.1,h.q.hc,h.bi,h.q.he.1,erz,ezr,h.q.hr,h.q.hL,h.q.hX,z0x1,d5x0,d0x1,bzero,z0x0]
        ·linarith only[d5x0,hz.hw,h.q.hv.2,h.q.hc,h.bi,erz,h.limit,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,d0x1,bzero,z0x0]
      ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,hz.hw,ut,h.q.he.1,h.q.hc,h.bi,d4x0,h.q.hr,d1x0,erz,h.q.hL,h.q.hX,z0x1,d5x0,d0x1,bzero,z0x0]
        ·linarith only[d5x0,h.limit,h.q.hv.1,h.q.he.1,h.q.hc,h.bi,h.q.hv.2,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d3x3,d4x1,h.q.hr,h.q.he.1,h.q.hc,h.bi,ezr,erz,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d5x0,d0x1,bzero,z0x0]
        ·linarith only[d5x1,h.limit,h.q.he.1,h.q.hc,h.bi,ezr,erz,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x1,bzero,z0x0]
       ·linarith only[d3x3,d4x0,h.q.hv.1,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,hz.hw,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,d4x0,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d5x0,d0x1,bzero,z0x0]
        ·linarith only[h.limit,d5x0,h.q.hv.1,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,hz.hw,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d3x3,d4x0,h.q.he.1,h.q.hr,h.q.hc,h.bi,ezr,erz,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d5x0,d0x1,bzero,z0x0]
        ·linarith only[h.limit,d5x0,h.q.hv.1,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,hz.hw,d0x1,bzero,z0x0]
    ·linarith only[d1x2,hz.hw,h.q.he.1,az,ez,h.q.hc,h.bi,bone,ezr,h.pay.pos,erz,un,h.q.hL,h.q.hX,z0x1,d0x1,z0x0]
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·linarith only[h.q.hv.1,h.so,h.limit,h.q.hv.2,h.q.hc,h.b0,d3x1,h.pay.pos,d1x0,ut,h.q.hL,h.q.hX,z0x1,d2x0,d0x2,bzero,z0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d4x0,d3x1]
       ·linarith only[ezr,h.q.hv.1,erz,h.q.hc,h.bi,hz.hw,d3x2,d1x0,un,d3x3,h.q.hL,h.q.hX,z0x1,d4x0,d0x2,bzero,z0x0]
       ·linarith only[erz,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.q.he.1,d1x0,ut,d4x0,h.q.hL,h.q.hX,z0x1,h.limit,d0x2,bzero,z0x0]
       ·linarith only[h.q.hv.2,h.q.hv.1,h.q.hc,h.bi,ezr,erz,d4x1,d1x0,h.limit,h.q.hL,h.q.hX,z0x1,h.q.he.1,d0x2,bzero,z0x0]
       ·linarith only[h.q.hv.2,h.q.hv.1,ezr,erz,h.q.hc,h.bi,h.q.he.1,d3x2,d1x0,ut,d4x0,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
       ·linarith only[h.q.hv.1,ezr,h.limit,h.q.hc,h.bi,h.q.he.1,erz,d1x0,d4x0,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x2,bzero,z0x0]
       ·linarith only[h.q.hv.1,ezr,h.limit,h.q.hc,h.bi,h.q.he.1,erz,d1x0,d4x0,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x2,bzero,z0x0]
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d3x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d1x0]
        ·exfalso;linarith only[d3x1,d5x0]
        ·linarith only[h.q.hr,d1x0,h.q.hc,h.bi,ezr,erz,un,d2x0,h.q.hv.1,d3x3,h.q.hL,h.q.hX,z0x1,d5x0,d0x2,bzero,z0x0]
        ·linarith only[hz.hw,h.limit,ut,h.q.hc,h.bi,h.q.hv.2,erz,d1x0,d5x0,h.q.hL,h.q.hX,z0x1,h.q.he.1,d0x2,bzero,z0x0]
        ·linarith only[d5x1,h.q.hv.2,h.q.he.1,h.q.hc,h.bi,erz,h.q.hv.1,d1x0,ut,h.limit,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x2,bzero,z0x0]
        ·linarith only[h.q.he.1,d3x3,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.1,d1x0,ut,d5x0,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x2,bzero,z0x0]
        ·linarith only[h.q.he.1,h.q.hv.1,h.q.hr,h.q.hc,h.bi,erz,h.limit,d1x0,ut,d5x0,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x2,bzero,z0x0]
        ·linarith only[h.q.he.1,h.limit,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.1,d1x0,ut,d5x0,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x2,bzero,z0x0]
       ·linarith only[d4x0,ez,d2x0,h.q.hc,h.bi,h.q.hv.2,d3x2,d1x0,ut,d3x3,h.q.hL,h.q.hX,z0x1,erz,d0x2,bzero,z0x0]
      ·linarith only[h.q.hv.2,ez,h.q.hv.1,h.q.hc,h.bi,erz,d3x2,d1x0,ut,d3x3,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x2,bzero,z0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero66 with d5x0|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d1x0]
        ·exfalso;linarith only[d3x1,d5x0]
        ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d6x0,alignedPay⟩|⟨⟨d6x0,d6x1⟩,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[erz,re,d7x0,h.q.hc,h.bi,ezr,d4x0,d2x0,d1x0,d3x3,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x2,bzero,z0x0]
          ·linarith only[d7x0,h.q.he.1,h.q.hv.1,h.limit,h.q.hc,h.bi,d1x0,erz,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x2,bzero,z0x0]
         ·rcases alignedPay with d7x0|⟨d7x0,d7x1⟩
          ·linarith only[d7x0,d2x0,erz,h.q.hv.1,h.q.hc,h.bi,ezr,d1x0,un,d3x3,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x2,bzero,z0x0]
          ·linarith only[erz,h.q.hv.2,h.limit,h.q.he.1,h.q.hc,h.bi,ezr,d7x1,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,d1x0,ut,d3x3,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.limit,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
         ·linarith only[d6x0,d1x0,h.q.hv.1,h.q.hc,h.bi,h.q.hv.2,h.q.hr,erz,hz.hw,h.limit,h.q.hL,h.q.hX,z0x1,ut,d0x2,bzero,z0x0]
        ·linarith only[ez,d3x2,d2x0,h.q.hc,h.bi,d4x0,d5x0,erz,d1x0,ut,d3x3,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exfalso;linarith only[vw,h.q.he.1,d2x0,d4x0,vr,d3x2,h.q.hv.2,z0x0]
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d3x1,d4x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d6x0,alignedPay⟩|⟨⟨d6x0,d6x1⟩,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[erz,d7x0,d5x0,h.q.hc,h.bi,d1x0,re,d2x0,ezr,d3x3,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x2,bzero,z0x0]
          ·linarith only[d7x0,ut,h.limit,h.q.hc,h.bi,d1x0,erz,h.q.hv.1,h.q.he.1,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x2,bzero,z0x0]
         ·rcases alignedPay with d7x0|⟨d7x0,d7x1⟩
          ·linarith only[erz,h.q.hr,re,h.q.hc,h.bi,ezr,d2x0,d1x0,un,d3x3,h.q.hL,h.q.hX,z0x1,d7x0,d0x2,bzero,z0x0]
          ·linarith only[h.limit,h.q.he.1,h.q.hc,h.bi,ezr,h.q.hv.2,d1x0,h.q.hv.1,d7x1,h.q.hL,h.q.hX,z0x1,erz,d0x2,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.1,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,d1x0,ut,d3x3,h.q.hL,h.q.hX,z0x1,hz.hw,d0x2,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.1,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.limit,h.q.hL,h.q.hX,z0x1,hz.hw,d0x2,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.1,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.limit,h.q.hL,h.q.hX,z0x1,hz.hw,d0x2,bzero,z0x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exfalso;linarith only[h.q.he.1,d2x0,d5x0,vr,vw,d3x2,h.q.hv.2,z0x0]
       ·linarith only[ez,h.q.hv.2,d2x0,h.q.hc,h.bi,erz,d4x0,d3x2,d1x0,ut,d3x3,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
     ·exfalso;linarith only[d1x0,d2x0]
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d1x0,d3x0]
      ·linarith only[h.limit,ez,ezr,d1x0,h.q.hc,h.bi,d3x1,h.q.he.1,d2x0,h.q.hL,h.q.hX,z0x1,h.q.hi,d0x2,bzero,z0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d3x1,d4x0]
       ·linarith only[ezr,h.q.hv.1,erz,h.q.hc,h.bi,hz.hw,d3x2,d1x0,un,d3x3,h.q.hL,h.q.hX,z0x1,d4x0,d0x2,bzero,z0x0]
       ·linarith only[erz,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.q.he.1,d1x0,ut,d4x0,h.q.hL,h.q.hX,z0x1,h.limit,d0x2,bzero,z0x0]
       ·linarith only[un,erz,h.q.hc,h.bi,ezr,h.limit,h.q.hv.2,d1x0,h.q.hr,d4x0,h.q.hL,h.q.hX,z0x1,h.q.hv.1,d0x2,bzero,z0x0]
       ·linarith only[h.q.hv.2,h.q.hv.1,ezr,erz,h.q.hc,h.bi,h.q.he.1,d3x2,d1x0,ut,d4x0,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
       ·linarith only[h.q.hv.2,h.q.hc,h.bi,h.q.he.1,erz,h.q.hv.1,ezr,d1x0,d4x0,h.q.hL,h.q.hX,z0x1,h.limit,d0x2,bzero,z0x0]
       ·linarith only[d1x0,ezr,h.limit,h.q.hv.2,h.q.hc,h.bi,h.q.he.1,erz,d4x0,h.q.hL,h.q.hX,z0x1,h.q.hv.1,d0x2,bzero,z0x0]
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d4x0,d3x1]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d1x0]
        ·exfalso;linarith only[d3x1,d5x0]
        ·linarith only[h.q.hr,h.q.hv.1,erz,h.q.hc,h.bi,ezr,h.q.hi,d1x0,un,d3x3,h.q.hL,h.q.hX,z0x1,d5x0,d0x2,bzero,z0x0]
        ·linarith only[erz,ez,h.q.hc,h.bi,h.q.he.1,h.q.hv.1,d1x0,ut,d5x0,h.q.hL,h.q.hX,z0x1,h.limit,d0x2,bzero,z0x0]
        ·linarith only[d5x1,erz,ez,h.q.hc,h.bi,h.q.he.1,h.q.hr,h.q.hv.1,d1x0,h.limit,h.q.hL,h.q.hX,z0x1,ut,d0x2,bzero,z0x0]
        ·linarith only[erz,h.q.he.1,d3x3,h.q.hc,h.bi,h.q.hv.1,h.q.hv.2,ezr,d1x0,d5x0,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x2,bzero,z0x0]
        ·linarith only[erz,h.q.he.1,h.q.hv.2,h.q.hc,h.bi,ut,h.limit,h.q.hv.1,d1x0,d5x0,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x2,bzero,z0x0]
        ·linarith only[h.q.he.1,h.limit,erz,h.q.hc,h.bi,ut,h.q.hv.2,h.q.hv.1,d1x0,d5x0,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x2,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.1,erz,h.q.hc,h.bi,h.q.hi,d1x0,un,h.q.he.2,d3x3,h.q.hL,h.q.hX,z0x1,ezr,d0x2,bzero,z0x0]
      ·linarith only[h.q.hv.2,ez,h.q.hv.1,h.q.hc,h.bi,erz,d3x2,d1x0,ut,d3x3,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x2,bzero,z0x0]
      ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[hz.hw,ut,h.q.he.1,h.q.hc,h.bi,d4x0,h.q.hr,d1x0,erz,d3x3,h.q.hL,h.q.hX,z0x1,d5x0,d0x2,bzero,z0x0]
        ·linarith only[d5x0,h.limit,h.q.hv.1,h.q.he.1,h.q.hc,h.bi,h.q.hv.2,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d4x1,h.q.hr,d4x0,erz,h.q.hc,h.bi,ezr,d1x0,h.q.hv.1,d5x0,h.q.hL,h.q.hX,z0x1,h.q.he.1,d0x2,bzero,z0x0]
        ·linarith only[d5x1,h.limit,erz,h.q.hc,h.bi,ezr,d1x0,h.q.hv.1,h.q.hv.2,h.q.hL,h.q.hX,z0x1,h.q.he.1,d0x2,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,d1x0,ut,d3x3,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.1,hz.hw,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.limit,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
       ·linarith only[d4x0,d1x0,h.q.hv.1,h.q.hc,h.bi,h.q.hv.2,h.q.hr,erz,hz.hw,h.limit,h.q.hL,h.q.hX,z0x1,ut,d0x2,bzero,z0x0]
      ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[hz.hw,ut,h.q.he.1,h.q.hc,h.bi,d4x0,h.q.hr,d1x0,erz,d3x3,h.q.hL,h.q.hX,z0x1,d5x0,d0x2,bzero,z0x0]
        ·linarith only[d5x0,h.limit,h.q.hv.1,h.q.he.1,h.q.hc,h.bi,h.q.hv.2,erz,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d4x1,h.q.hr,h.q.he.1,h.q.hc,h.bi,ezr,erz,d1x0,h.q.hv.1,d3x3,h.q.hL,h.q.hX,z0x1,d5x0,d0x2,bzero,z0x0]
        ·linarith only[d5x1,h.limit,h.q.he.1,h.q.hc,h.bi,ezr,erz,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x2,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.1,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,d1x0,ut,d3x3,h.q.hL,h.q.hX,z0x1,hz.hw,d0x2,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.1,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.limit,h.q.hL,h.q.hX,z0x1,hz.hw,d0x2,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.1,h.q.hc,h.bi,erz,h.q.hv.2,h.q.hr,d1x0,ut,h.limit,h.q.hL,h.q.hX,z0x1,hz.hw,d0x2,bzero,z0x0]
    ·linarith only[hz.hw,h.q.he.1,az,ez,h.q.hc,h.bi,bone,ezr,h.pay.pos,erz,un,d1x2,h.q.hL,h.q.hX,z0x1,d0x2,z0x0]
  ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨d0x0,d0x1⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hv.1,ez,az,hz.hw,h.q.hc,h.bi,d1x0,h.q.hv.2,h.pay.pos,um,bone,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
    ·linarith only[d1x1,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,bone,ezr,h.q.hL,h.q.hX,z0x1,d0x1,h.pay.floor,z0x0]
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d3x0,d2x0]
      ·linarith only[d1x0,h.limit,ez,ezr,d2x0,h.q.hc,h.bi,d3x1,h.q.he.1,h.q.hL,h.q.hX,z0x1,h.q.hi,d0x1,bzero,z0x0]
      ·linarith only[d3x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,h.bi,hz.hw,h.limit,d2x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
      ·linarith only[d3x3,ezr,ez,erz,h.q.hc,h.bi,h.q.hv.1,d2x0,un,h.q.he.2,h.q.hL,h.q.hX,z0x1,h.limit,d0x1,bzero,z0x0]
      ·linarith only[d3x3,h.q.hv.2,h.q.hv.1,erz,h.q.hc,h.bi,d3x2,ez,d2x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
      ·linarith only[d3x3,d1x0,ez,erz,h.q.hc,h.bi,ezr,h.q.hi,d2x0,h.q.hL,h.q.hX,z0x1,h.limit,d0x1,bzero,z0x0]
      ·linarith only[d3x3,erz,ez,h.q.hi,h.q.hc,h.bi,ezr,d2x0,h.q.he.1,h.q.hL,h.q.hX,z0x1,h.limit,d0x1,bzero,z0x0]
     ·linarith only[d2x2,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,bone,h.q.hL,h.q.hX,z0x1,ezr,d0x1,d1x0,z0x0]
  ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨d0x0,d0x1⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[az,h.q.he.1,d1x0,hz.hw,h.b0,h.q.hv.1,h.q.hv.2,h.so,z0x0]
    ·linarith only[d1x1,hz.hw,ez,az,h.q.hr,h.q.hc,h.bi,erz,h.q.hv.2,bone,ezr,h.q.hL,h.q.hX,z0x1,d0x1,h.pay.floor,z0x0]
    ·linarith only[d1x0,ez,az,hz.hw,h.q.hc,h.bi,erz,h.q.hv.1,bone,h.q.hL,h.q.hX,z0x1,ezr,d0x1,bzero,z0x0]
  ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
   try simp only[JSpec72,eSpec] at jetCostZ
   rcases jetCostZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[kz,kwz,h.q.hi,h.q.hc,h.bi,ez,uk,h.pay.pos,bone,h.q.hL,d0x1,z0x1,uv,d0x2,bzero,z0x0]
   ·linarith only[kz,kwz,h.q.hi,h.q.hc,h.bi,ez,uk,h.pay.pos,bone,h.q.hL,h.q.hX,z0x1,uv,d0x2,bzero,z0x0]
   ·linarith only[ez,kwz,h.q.hc,h.bi,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,h.q.hX,z0x1,kz,d0x1,bzero,d0x0]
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
   ·linarith only[h.q.hi,d0x0,h.q.he.2,h.q.hK,h.so,h.q.hc,h.bi,h.q.hv.2,h.pay.pos,bone,h.q.hL,h.q.hX,z0x1,uv,jetCost,bzero,hg]
   ·linarith only[z0x0,d0x0,h.q.he.2,h.so,h.q.ha,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,h.q.hL,h.q.hX,z0x1,jetCost,bzero,hg]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,d1x0,h.pay.pos,uv,bone,h.q.hL,d0x0,z0x1,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.q.hL,d0x0,z0x1,jetCost,bzero,hg]
   ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,gr,h.q.he.2,h.b0,cm,h.pay.pos,uv,bone,h.q.hL,h.q.hX,z0x1,jetCost,bzero,d0x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,z0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.pay.pos,h.so,d1x0,h.q.he.2,h.q.hi,h.q.hc,h.b0,hg,h.q.hv.2,uv,bone,d0x1,h.q.hX,z0x2,jetCost,bzero,z0x0]
    ·linarith only[h.pay.pos,h.so,d1x0,h.q.he.1,her,h.q.hi,h.q.hc,h.b0,av,hg,un,bone,d0x1,h.q.hX,z0x2,jetCost,bzero,d0x0]
   ·linarith only[hw,h.pay.floor,ie,h.q.he.2,her,gr,h.bi,av,cm,h.q.hi,uv,bone,h.q.hL,h.q.hX,z0x2,jetCost,bzero,d0x0]
  ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,h.bi,bone,cm,uv,h.q.hi,h.q.hL,h.q.hX,z0x2,jetCost,bzero,z0x0]
  ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,h.bi,uv,cm,h.q.hi,bone,h.q.hL,h.q.hX,z0x1,jetCost,bzero,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost cost jetCost (by decide) (by decide) (by decide)
   simp only[JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨d0x0,d0x1⟩:=jetCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.2,h.so,h.q.ha,d1x0,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,d0x0,hX,wax1,d0x1,lmu,bzero,hg]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,bone,d0x0,hX,wax1,d0x1,lmu,bzero,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=jetCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.2,h.so,h.q.ha,d1x0,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,wax3,d0x0,hg,d0x3,xmu,bzero,wax1]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,bone,wax3,d0x0,hg,d0x3,xmu,bzero,wax1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=jetCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.2,h.so,h.q.ha,d0x0,h.q.hc,h.b0,h.q.hi,h.q.hv.1,h.pay.pos,av,bone,hg,d1x0,xmu,d0x3,lmu,bzero,wax3]
    ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,h.pay.pos,uv,bone,hg,d1x0,xmu,d0x3,lmu,bzero,wax3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=jetCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,ur,h.so,ie,d1x0,g0x0,h.b0,h.q.hi,ue,h.pay.pos,av,bone,d0x2,cm,xmu,re,lmu,bzero,wax2]
    ·have d2x0:=d1x0
     rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·linarith only[h.q.hK,hk,ue,d4x0,g0x0,h.bi,h.q.hs,h.q.hi,h.pay.pos,d3x0,d0x2,cm,wax0,ur,wax1,bzero,wax2]
      ·have vr:=hv d4x0
       linarith only[h.so,hk,g0x0,h.b0,h.q.hi,h.q.he.2,h.pay.pos,uv,d3x0,d0x2,cm,wax0,rv,d4x0,wax1,bzero,wax2]
     ·linarith only[h.so,hk,re,d3x0,h.q.hi,g0x0,h.q.hK,h.q.he.1,h.pay.pos,bone,un,d0x2,cm,wax0,rv,wax1,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.2,h.so,h.q.ha,d0x0,h.q.hv.1,h.b0,h.q.hi,cm,h.pay.pos,av,bone,y,hX,xmu3,lmu3,y3,d1x0,bzero,g0x0]
    ·linarith only[cm,hk,d1x0,rv,d0x0,h.so,h.b0,ue,h.q.he.1,xmu3,bone,y,h.q.hi,re,h.pay.pos,av,y3,lmu3,bzero,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,d0x0,h.q.hv.1,d1x0,h.so,h.b0,un,h.q.he.2,xmu,bone,xmu3,h.q.hi,lmu,y,av,y3,h.pay.pos,bzero,g0x0]
    ·linarith only[h.so,hk,h.q.hi,d0x0,ur,h.b0,cm,h.pay.pos,ue,bone,y,rv,xmu3,lmu3,uv,y3,d1x0,bzero,g0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog _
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
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,hw,h.q.hv.2,h.q.ha,h.so,h.b0,wax0,high.eq,hg]
   ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·linarith only[hw,high.eq,bone,h.q.hv.1,h.so,h.q.ha,h.q.hc,h.b0,av,hg,la,h.pay.pos,wax1,h.q.hX,wax2,d0x2,bzero,wax0]
   ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨d0x0,d0x1⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (14) with d3x0|d3x0
       ·rcases step53 r (28) with d4x0|d4x0
        ·exfalso;linarith only[h.so,high.eq,h.q.hv.1,h.q.ha,d4x0,h.b0,h.q.hv.2,hg,wax0]
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·linarith only[hg,d4x0,av,h.pay.pos,la,h.q.hc,h.b0,d5x0,d2x0,wax0,high.eq,d1x0,h.q.hL,h.q.hX,wax1,d0x1,bzero,d3x0]
         ·exfalso;linarith only[hg,d3x0,d5x3,wax0,d5x1,high.eq,h.q.he.2]
       ·linarith only[d3x0,g0x0,h.so,h.q.hi,cm,h.b0,wax0,h.pay.pos,uv,d1x0,h.q.hL,h.q.hX,wax1,d2x0,d0x1,bzero,ie]
      ·rcases step53 r (30) with d3x0|d3x0
       ·linarith only[h.q.hv.1,high.eq,h.q.he.2,h.so,d2x2,h.pay.pos,h.q.hc,d3x0,wax0,hg,h.b0,um,d1x0,h.q.hL,h.q.hX,wax1,d0x1,bzero]
       ·linarith only[h.q.he.2,d3x0,d1x0,cm,uv,g0x0,h.b0,wax0,h.so,h.q.hi,h.q.hv.1,h.q.hL,h.q.hX,wax1,h.pay.pos,d0x1,bzero]
     ·rcases splitGap53 h.q.hp (by decide) (14) with d2x0|d2x0
      ·linarith only[d1x0,high.eq,d2x0,h.q.hv.1,bone,h.q.hc,h.b0,un,hg,h.pay.pos,la,h.so,h.q.hL,h.q.hX,wax1,d0x1,av,wax0]
      ·linarith only[d1x0,g0x0,h.q.he.2,h.q.hi,bone,h.b0,wax0,h.pay.pos,un,d2x0,h.q.hL,h.q.hX,wax1,h.so,d0x1,cm,ie]
   ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 r (25) with d3x0|d3x0
       ·linarith only[d3x0,high.eq,h.b0,h.q.hv.1,h.q.ha,h.q.hc,h.so,h.pay.pos,hg,la,av,d1x0,wax1,wax2,wax3,d0x3,bzero,wax0]
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases splitGap53 h.q.hp (by decide) (12) with d5x0|d5x0
         ·exfalso;linarith only[d3x0,h.q.he.2,d5x0]
         ·linarith only[d5x0,h.q.hi,h.so,d2x0,cm,g0x0,h.b0,d4x0,h.q.he.1,h.pay.pos,d1x0,wax1,wax2,wax3,d0x3,bzero,wax0]
        ·linarith only[h.q.he.2,h.so,h.q.hi,d2x0,d4x1,h.pay.pos,h.q.hc,av,h.b0,hg,high.eq,d1x0,wax1,wax2,wax3,d0x3,bzero,wax0]
      ·rcases step53 r (27) with d3x0|d3x0
       ·linarith only[h.q.hv.1,high.eq,h.so,d2x2,h.q.hc,h.q.he.2,d3x0,hg,h.pay.pos,um,d1x0,wax1,wax2,wax3,h.b0,d0x3,bzero,wax0]
       ·linarith only[d3x0,h.q.he.2,h.q.hv.1,h.pay.pos,h.q.hi,g0x0,h.b0,uv,h.so,cm,d1x0,wax1,wax2,wax3,d0x3,bzero,wax0]
     ·linarith only[bone,high.eq,h.b0,h.so,la,d1x0,h.q.hc,h.q.he.1,h.pay.pos,hg,un,wax1,wax2,wax3,d0x3,av,wax0]
   ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 r (22) with d3x0|d3x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d4x0|d4x0
        ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,d4x0,h.q.ha,high.eq,h.q.he.2,h.b0,hg,h.so,wax0]
        ·exfalso;linarith only[ie,high.eq,h.q.hv.1,d3x0,h.q.ha,h.so,h.b0,hg,d4x0,wax0]
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·linarith only[h.q.he.2,h.q.hi,d3x0,d2x0,g0x0,h.b0,d4x0,cm,h.pay.pos,h.so,d1x0,h.q.hL,wax1,wax2,d0x2,bzero,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
         ·exfalso;linarith only[high.eq,d4x1,h.q.he.2,d4x3,hg,d5x0,wax0]
         ·linarith only[high.eq,h.pay.floor,d4x0,uv,cm,h.q.hi,g0x0,h.bi,d5x0,ie,d1x0,h.q.hL,wax1,wax2,d4x1,d0x2,bzero,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (11) with d3x0|d3x0
       ·exfalso;linarith only[h.so,h.b0,h.q.hv.1,d2x2,high.eq,d3x0,h.q.he.2,hg,h.q.hv.2,wax0]
       ·rcases step53 k (21) with d4x0|d4x0
        ·linarith only[h.q.hv.1,h.pay.pos,h.so,g0x0,h.b0,d4x0,ie,d3x0,um,d1x0,h.q.hL,wax1,wax2,cm,d0x2,bzero,wax0]
        ·linarith only[d4x0,d3x0,high.eq,d2x2,h.q.hc,h.bi,uv,hg,h.q.hi,d2x1,d1x0,h.q.hL,wax1,wax2,h.pay.pos,d0x2,bzero,wax0]
     ·rcases step53 r (22) with d2x0|d2x0
      ·linarith only[d1x0,h.q.hv.1,bone,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,h.so,un,la,h.q.hL,wax1,wax2,d0x2,d2x0,wax0]
      ·linarith only[d1x0,high.eq,bone,h.so,h.pay.pos,la,h.q.hc,h.b0,hg,h.q.hi,un,d2x0,h.q.hL,wax1,wax2,d0x2,av,wax0]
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
      ·linarith only[d1x1,high.w2,h.q.hv.2,h.pay.floor,ie,g0x0,h.bi,lm,cm,bone,av,h.q.hL,h.q.hX,y7,uv,d0x1,high.eq,wax0]
      ·rcases step53 p (213) with d2x0|d2x0
       ·linarith only[d1x3,h.q.hv.1,high.eq,h.q.he.2,d1x1,g0x0,h.bi,cm,ie,d1x0,ut,h.q.hL,h.q.hX,y7,d2x0,d0x1,bzero,wax0]
       ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
        ·rcases step53 e (0) with d4x0|d4x0
         ·linarith only[h.q.hi,d1x1,d4x0,h.q.ha,high.eq,g0x0,h.bi,cm,ie,d1x3,d1x0,ut,h.q.hL,h.q.hX,y7,d0x1,bzero,wax0]
         ·rcases step53 k (34) with d5x0|d5x0
          ·linarith only[d2x0,d5x0,lm,high.w2,high.eq,d4x0,g0x0,h.bi,av,cm,d1x0,h.q.hv.2,h.q.hL,h.q.hX,y7,d0x1,bzero,wax0]
          ·linarith only[d3x0,d4x0,d5x0,h.q.ha,high.eq,g0x0,h.bi,cm,d1x2,d1x3,d1x0,ut,h.q.hL,h.q.hX,y7,d0x1,bzero,wax0]
        ·linarith only[h.q.he.2,d3x0,cm,high.eq,high.w2,h.q.hv.2,g0x0,h.bi,d1x3,uv,d1x0,h.q.hL,h.q.hX,y7,d3x1,d0x1,bzero,wax0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·linarith only[d1x3,cm,lm,g0x0,h.bi,h.q.he.2,d1x1,d2x0,d1x0,ut,h.q.hL,h.q.hX,y7,high.eq,d0x1,bzero,wax0]
       ·exfalso;linarith only[h.q.hi,d1x2,high.w2,h.q.he.2,d2x0,d2x1]
      ·linarith only[d1x3,h.q.hv.1,cm,high.eq,ie,d1x1,g0x0,h.bi,h.q.he.1,lm,d1x0,ut,h.q.hL,h.q.hX,y7,d0x1,bzero,wax0]
      ·linarith only[d1x3,cm,h.q.he.1,d1x1,high.eq,g0x0,h.bi,h.q.hv.1,lm,d1x0,ut,h.q.hL,h.q.hX,y7,ie,d0x1,bzero,wax0]
    ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d0x0,d0x1⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·linarith only[d1x1,av,h.q.hv.2,high.w2,ie,g0x0,h.bi,cm,high.eq,lm,bone,h.q.hL,h.q.hX,wax1,uv,d0x1,h.pay.floor,ge8]
      ·linarith only[d1x3,high.eq,d1x1,lm,h.q.hv.1,g0x0,h.bi,cm,h.q.he.2,high.w2,d1x0,ut,h.q.hL,h.q.hX,wax1,d0x1,bzero,ge8]
      ·linarith only[d1x3,h.q.he.2,cm,high.w5,h.q.hv.2,g0x0,h.bi,high.w2,ut,uv,d1x0,h.q.hL,h.q.hX,wax1,high.eq,d0x1,bzero,ge8]
      ·linarith only[d1x3,lm,h.q.he.1,high.eq,ie,d1x1,g0x0,h.bi,h.q.hv.1,cm,d1x0,ut,h.q.hL,h.q.hX,wax1,d0x1,bzero,ge8]
      ·linarith only[d1x3,h.q.hv.1,cm,d1x1,h.q.he.1,g0x0,h.bi,high.eq,lm,d1x0,ut,h.q.hL,h.q.hX,wax1,ie,d0x1,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hv.1,high.eq,la,g0x1,h.q.hi,d0x0,h.b0,h.q.he.1,h.so,h.pay.pos,av,bone,h.q.hL,h.q.hX,y,y3,bzero,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,la,h.b0,h.pay.pos,g0x0,h.q.he.1,bone,h.q.hv.1,d0x1,h.q.hX,y,y3,bzero,d0x0]
   ·linarith only[h.pay.pos,d0x0,h.q.hi,lm,g0x1,high.eq,ie,h.bi,g0x0,high.w2,av,bone,h.q.hL,h.q.hX,y,uv,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hv.1,g0x1,la,d0x0,h.q.hi,high.eq,h.b0,h.q.he.1,h.so,h.pay.pos,av,bone,h.q.hL,h.q.hX,y,y3,bzero,g0x0]
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[h.pay.pos,g0x1,h.q.hi,av,la,high.eq,lm,h.b0,h.q.he.1,g0x0,d1x0,h.so,d0x1,d0x2,y,y3,bzero,d0x0]
    ·linarith only[d1x0,g0x1,av,la,high.eq,high.w2,h.b0,bone,g0x0,un,h.pay.pos,d0x1,d0x2,y,y3,h.q.he.1,d0x0]
   ·linarith only[d0x0,g0x0,uv,lm,high.eq,ie,h.pay.floor,h.bi,cm,high.w2,av,bone,h.q.hL,h.q.hX,y,h.q.he.2,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   linarith only[av,h.q.hv.1,la,high.w2,g0x1,lm,h.b0,h.q.hi,h.so,h.pay.pos,bone,un,h.q.hL,h.q.hX,y,y3,bzero,cm]

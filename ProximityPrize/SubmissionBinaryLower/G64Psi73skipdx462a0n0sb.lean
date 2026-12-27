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
theorem G64Psi73skipdx462a0n0sb:JRulesB72 .d .skip 64 ⟨1108312669789998179634845080704,1108312669789998179634845080704,-1382480868568020701821019136000,151111291792849768681108352608,727760199977201447250839832992,-878871491770051215931948185600,-224150823179231961361768882592,0,93774593136737018897008210334,1382480868568020701821019136000,25180468839898474294453547520,-251804688398984742944535475200,-317747665602119595768476780608,0,10298807947809655852720047352,15135076718606197896448245104,25139400013896456609882196886⟩ 0 2446301764997134589656041957:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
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
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d1x0,h.q.hv.1,z0x1,z0x2,z0x3,d0x3,bzero]
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,z0x1,z0x2,z0x3,d0x3,d1x0]
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d1x0,h.q.hv.1,z0x1,z0x2,z0x3,d0x4,bzero]
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d1x0,z0x1,z0x2,z0x3,d0x4]
  ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hv.1,ez,az,hz.hw,h.q.hc,d1x0,h.q.hv.2,h.pay.pos,um,bone,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
    ·linarith only[d1x1,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.q.hL,h.q.hX,z0x1,d0x1,h.pay.floor,z0x0]
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d3x0,d2x0]
      ·linarith only[d1x0,h.limit,ez,ezr,d2x0,h.q.hc,d3x1,h.q.he.1,h.q.hL,h.q.hX,z0x1,h.q.hi,d0x1,bzero,z0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d4x0,d3x1]
       ·linarith only[d3x3,ezr,h.q.he.1,erz,h.q.hc,hz.hw,d3x2,d2x0,un,h.q.hL,h.q.hX,z0x1,d4x0,d0x1,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.he.1,d2x0,ut,h.q.hL,h.q.hX,z0x1,h.limit,d0x1,bzero,z0x0]
       ·linarith only[d4x0,un,h.q.hv.1,h.q.hc,ezr,h.limit,d4x1,d2x0,erz,h.q.hL,h.q.hX,z0x1,h.q.he.1,d0x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.q.hv.1,ezr,d2x0,h.q.hc,erz,h.q.he.1,d3x2,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.q.hc,h.q.he.1,erz,h.q.hv.1,ezr,d2x0,h.q.hL,h.q.hX,z0x1,h.limit,d0x1,bzero,z0x0]
       ·linarith only[d4x0,d2x0,h.limit,erz,h.q.hv.1,h.q.hc,h.q.he.1,h.q.hv.2,h.q.hL,h.q.hX,z0x1,ezr,d0x1,bzero,z0x0]
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d3x1,d4x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d6x0,alignedPay⟩|⟨⟨d6x0,d6x1⟩,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d3x3,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d6x0,d2x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d7x0,d0x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.hv.1,h.q.he.1,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|⟨d7x0,d7x1⟩
          ·linarith only[d3x3,d6x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d7x0,d0x1,bzero,z0x0]
          ·linarith only[h.limit,d7x1,h.q.hr,h.q.hv.2,h.q.hc,h.q.hv.1,erz,d2x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,d0x1,bzero,z0x0]
         ·linarith only[d3x3,d6x0,h.q.he.1,h.q.hc,ezr,h.q.hr,erz,d2x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d6x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d3x3,d2x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d7x0,d0x1,bzero,z0x0]
          ·linarith only[d7x0,erz,h.q.hv.2,h.q.hc,h.q.hv.1,h.limit,h.q.he.1,d2x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d6x0,h.q.hr,d3x3,h.q.he.1,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d7x0,d0x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.he.1,h.limit,erz,h.q.hc,h.q.hv.1,h.q.hv.2,d2x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         linarith only[d3x3,vr,ez,erz,h.q.hc,h.q.hi,ut,uv,d2x0,h.q.hL,h.q.hX,z0x1,d5x1,d0x1,bzero,z0x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d3x1,d5x0]
        ·linarith only[d3x3,erz,h.q.hv.1,h.q.hr,h.q.hc,d4x0,d5x0,d2x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,d0x1,bzero,z0x0]
        ·linarith only[d3x3,d5x1,d4x0,h.q.hv.1,h.q.hr,h.q.hc,h.q.he.1,ezr,d2x0,h.q.hL,h.q.hX,z0x1,erz,d0x1,bzero,z0x0]
        ·linarith only[d3x3,d5x0,d4x0,h.q.hr,h.q.hc,h.q.hv.1,h.q.he.1,ezr,d2x0,h.q.hL,h.q.hX,z0x1,erz,d0x1,bzero,z0x0]
        ·linarith only[d5x0,d4x0,h.q.he.1,ezr,h.q.hr,h.q.hc,d3x3,d2x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,erz,d0x1,bzero,z0x0]
        ·linarith only[d5x0,d4x0,h.q.hi,h.q.he.1,d3x2,h.q.hc,ut,ezr,d2x0,h.q.hL,h.q.hX,z0x1,erz,d0x1,bzero,z0x0]
      ·linarith only[d3x3,h.q.hv.2,h.q.hv.1,erz,h.q.hc,d3x2,ez,d2x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.neg hz with d5x0|⟨d5x0,d5x1⟩
        ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d6x0,alignedPay⟩|⟨⟨d6x0,d6x1⟩,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d3x3,hz.hw,ut,h.q.he.1,h.q.hc,d6x0,h.q.hr,d2x0,erz,h.q.hL,h.q.hX,z0x1,d7x0,d0x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.hv.1,h.q.hv.2,h.q.hc,h.q.he.1,h.limit,d2x0,ut,h.q.hL,h.q.hX,z0x1,erz,d0x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|⟨d7x0,d7x1⟩
          ·linarith only[d6x1,h.q.hr,d6x0,h.q.he.1,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d7x0,d0x1,bzero,z0x0]
          ·linarith only[d7x1,h.limit,h.q.he.1,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x1,bzero,z0x0]
         ·linarith only[d3x3,d6x0,h.q.he.1,hz.hw,h.q.hc,erz,h.q.hr,d2x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d6x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d3x3,d2x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d7x0,d0x1,bzero,z0x0]
          ·linarith only[d7x0,hz.hw,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d6x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d3x3,d2x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d7x0,d0x1,bzero,z0x0]
          ·linarith only[d7x0,hz.hw,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d2x0,d6x0]
         ·exfalso;linarith only[d6x0,d3x1]
         ·linarith only[h.limit,d2x0,h.q.hi,re,ut,h.q.hc,d4x0,d6x0,h.q.hr,d5x0,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
         ·linarith only[re,d6x1,h.q.he.1,h.limit,h.q.hc,d5x0,h.q.hi,d4x0,d2x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
         ·linarith only[h.q.hr,d6x0,re,d5x0,h.q.hc,av,h.q.hi,d4x0,d2x0,un,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
         ·linarith only[d6x0,re,h.q.hi,d5x0,h.q.hc,h.limit,h.q.hr,d4x0,d2x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
         ·linarith only[d6x0,re,h.q.hi,d5x0,h.q.hc,h.limit,h.q.hr,d4x0,d2x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[d3x3,d1x0,ez,h.q.he.1,h.q.hc,h.q.hi,vr,uv,d2x0,h.q.hL,h.q.hX,z0x1,d4x1,d0x1,bzero,z0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d3x3,erz,ut,h.q.hr,h.q.hc,d5x0,hz.hw,d2x0,h.q.he.1,h.q.hL,h.q.hX,z0x1,d6x0,d0x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.1,ez,h.q.hc,h.q.he.1,h.limit,d2x0,ut,h.q.hL,h.q.hX,z0x1,erz,d0x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d3x3,d5x1,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d6x0,d0x1,bzero,z0x0]
         ·linarith only[d6x1,h.limit,h.q.he.1,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x1,bzero,z0x0]
        ·linarith only[d3x3,d5x0,h.q.he.1,hz.hw,h.q.hc,erz,h.q.hv.2,d2x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d3x3,d2x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d6x0,d0x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.2,h.q.he.1,hz.hw,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d3x3,d2x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d6x0,d0x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.2,h.q.hr,hz.hw,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,h.q.hX,z0x1,h.q.he.1,d0x1,bzero,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[d3x3,d1x0,ez,h.q.he.1,h.q.hc,h.q.hi,vr,uv,d2x0,h.q.hL,h.q.hX,z0x1,d4x1,d0x1,bzero,z0x0]
     ·linarith only[d2x2,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,h.q.hL,h.q.hX,z0x1,ezr,d0x1,d1x0,z0x0]
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hv.1,ez,az,hz.hw,h.q.hc,d1x0,h.q.hv.2,h.pay.pos,um,bone,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
    ·linarith only[hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,d1x1,h.q.hL,h.q.hX,z0x1,d0x2,h.pay.floor,z0x0]
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d3x0,d2x0]
      ·linarith only[h.limit,ez,ezr,d2x0,h.q.hc,d3x1,h.q.he.1,d1x0,h.q.hL,h.q.hX,z0x1,h.q.hi,d0x2,bzero,z0x0]
      ·linarith only[erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d2x0,ut,d3x3,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d4x0,d3x1]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·linarith only[h.q.hr,h.q.hi,erz,h.q.hc,d5x0,d4x0,d2x0,ut,d3x3,h.q.hL,h.q.hX,z0x1,h.limit,d0x2,bzero,z0x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         linarith only[vr,ez,erz,h.q.hc,h.q.hi,ut,uv,d2x0,d3x3,h.q.hL,h.q.hX,z0x1,d5x1,d0x2,bzero,z0x0]
       ·linarith only[d4x0,ez,erz,h.q.hc,h.q.hi,d2x0,un,h.q.he.2,d3x3,h.q.hL,h.q.hX,z0x1,ezr,d0x2,bzero,z0x0]
      ·linarith only[h.q.hv.2,h.q.hv.1,erz,h.q.hc,d3x2,ez,d2x0,ut,d3x3,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x2,bzero,z0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.neg hz with d5x0|⟨d5x0,d5x1⟩
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d2x0,d6x0]
         ·exfalso;linarith only[d6x0,d3x1]
         ·linarith only[h.q.he.1,erz,h.q.hc,h.limit,d6x0,h.q.hv.2,d2x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,d0x2,bzero,z0x0]
         ·linarith only[d6x1,h.limit,h.q.he.1,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x2,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,hz.hw,h.q.hc,erz,h.q.hr,d2x0,ut,d3x3,h.q.hL,h.q.hX,z0x1,h.q.hv.2,d0x2,bzero,z0x0]
         ·linarith only[hz.hw,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.limit,d2x0,ut,d6x0,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x2,bzero,z0x0]
         ·linarith only[hz.hw,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.limit,d2x0,ut,d6x0,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x2,bzero,z0x0]
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d2x0,d6x0]
         ·exfalso;linarith only[d6x0,d3x1]
         ·linarith only[d2x0,h.q.hi,re,ut,h.q.hc,d4x0,d6x0,h.q.hr,d5x0,h.limit,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
         ·linarith only[d6x1,h.q.he.1,h.limit,h.q.hc,d5x0,h.q.hi,d4x0,d2x0,ut,re,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
         ·linarith only[d6x0,re,d5x0,h.q.hc,av,h.q.hi,d4x0,d2x0,un,h.q.hr,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
         ·linarith only[re,h.q.hi,d5x0,h.q.hc,h.limit,h.q.hr,d4x0,d2x0,ut,d6x0,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
         ·linarith only[re,h.q.hi,d5x0,h.q.hc,h.limit,h.q.hr,d4x0,d2x0,ut,d6x0,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[d1x0,ez,h.q.he.1,h.q.hc,h.q.hi,vr,uv,d2x0,d3x3,h.q.hL,h.q.hX,z0x1,d4x1,d0x2,bzero,z0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d5x0,d3x1]
        ·linarith only[h.q.he.1,erz,h.q.hc,h.limit,d5x0,ez,d2x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hv.1,d0x2,bzero,z0x0]
        ·linarith only[d5x1,h.limit,h.q.he.1,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hv.2,h.q.hL,h.q.hX,z0x1,d0x2,bzero,z0x0]
        ·linarith only[d5x0,h.q.he.1,hz.hw,h.q.hc,erz,h.q.hv.2,d2x0,ut,d3x3,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x2,bzero,z0x0]
        ·linarith only[h.q.hv.2,h.q.he.1,hz.hw,h.q.hc,erz,h.limit,d2x0,ut,d5x0,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x2,bzero,z0x0]
        ·linarith only[h.q.hv.2,h.q.hr,hz.hw,h.q.hc,erz,h.limit,d2x0,ut,d5x0,h.q.hL,h.q.hX,z0x1,h.q.he.1,d0x2,bzero,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[d1x0,ez,h.q.he.1,h.q.hc,h.q.hi,vr,uv,d2x0,d3x3,h.q.hL,h.q.hX,z0x1,d4x1,d0x2,bzero,z0x0]
     ·linarith only[hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,d2x2,h.q.hL,h.q.hX,z0x1,ezr,d0x2,d1x0,z0x0]
  ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨d0x0,d0x1⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[hz.hw,h.q.he.1,az,d1x0,h.b0,h.q.hv.1,h.q.hv.2,h.so,z0x0]
    ·linarith only[d1x1,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.q.hL,h.q.hX,z0x1,d0x1,h.pay.floor,z0x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d2x1,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,h.q.hL,h.q.hX,z0x1,ezr,d0x1,d1x0,z0x0]
     ·linarith only[d1x0,h.limit,ez,ezr,d2x0,h.q.hc,d2x1,h.q.he.1,h.q.hL,h.q.hX,z0x1,h.q.hi,d0x1,bzero,z0x0]
     ·linarith only[d2x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d2x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
     ·linarith only[d2x3,ezr,ez,erz,h.q.hc,h.q.hi,d2x0,un,h.q.he.2,h.q.hL,h.q.hX,z0x1,h.limit,d0x1,bzero,z0x0]
     ·linarith only[d2x3,h.q.hv.2,h.q.hv.1,erz,h.q.hc,d2x2,ez,d2x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
     ·linarith only[d2x3,d1x0,ez,h.q.hi,h.q.hc,ezr,d2x0,h.q.he.1,h.q.hL,h.q.hX,z0x1,h.limit,d0x1,bzero,z0x0]
     ·linarith only[d2x3,d1x0,ez,h.q.hi,h.q.hc,ezr,d2x0,h.q.he.1,h.q.hL,h.q.hX,z0x1,h.limit,d0x1,bzero,z0x0]
  ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨d0x0,d0x1⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,az,d1x0,h.b0,h.q.hv.1,h.q.hv.2,z0x0]
    ·linarith only[d1x1,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.q.hL,h.q.hX,z0x1,d0x1,h.pay.floor,z0x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d2x1,hz.hw,ez,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,h.q.hL,h.q.hX,z0x1,ezr,d0x1,d1x0,z0x0]
     ·linarith only[d1x0,h.limit,ez,ezr,d2x0,h.q.hc,d2x1,h.q.he.1,h.q.hL,h.q.hX,z0x1,h.q.hi,d0x1,bzero,z0x0]
     ·linarith only[d2x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d2x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
     ·linarith only[d2x3,ezr,ez,erz,h.q.hc,h.q.hi,d2x0,un,h.q.he.2,h.q.hL,h.q.hX,z0x1,h.limit,d0x1,bzero,z0x0]
     ·linarith only[d2x3,h.q.hv.2,h.q.hv.1,erz,h.q.hc,d2x2,ez,d2x0,ut,h.q.hL,h.q.hX,z0x1,h.q.hr,d0x1,bzero,z0x0]
     ·linarith only[d2x3,d1x0,ez,h.q.hi,h.q.hc,ezr,d2x0,h.q.he.1,h.q.hL,h.q.hX,z0x1,h.limit,d0x1,bzero,z0x0]
     ·linarith only[d2x3,d1x0,ez,h.q.hi,h.q.hc,ezr,d2x0,h.q.he.1,h.q.hL,h.q.hX,z0x1,h.limit,d0x1,bzero,z0x0]
  ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
   try simp only[JSpec72,dSpec] at jetCostZ
   rcases jetCostZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,d0x1,z0x1,kz,d0x2,bzero,z0x0]
   ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,h.q.hX,z0x1,kz,d0x2,bzero,z0x0]
   ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,h.q.hX,z0x1,kz,d0x1,bzero,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hi,d0x0,ie,h.q.he.2,h.pay.floor,h.q.hc,av,uk,h.pay.pos,bone,h.q.hL,h.q.hX,z0x1,h.q.hK,jetCost,bzero,hg]
   ·linarith only[z0x0,d0x0,ie,h.so,h.q.hi,h.q.hc,h.b0,h.q.he.1,av,h.pay.pos,bone,un,h.q.hL,h.q.hX,z0x1,jetCost,bzero,hg]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.hi,h.q.hc,h.b0,ie,d1x0,h.pay.pos,uv,bone,h.q.hL,d0x0,z0x1,h.q.he.1,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.q.hL,d0x0,z0x1,jetCost,bzero,hg]
   ·linarith only[h.so,z0x0,h.q.hi,gr,ie,h.b0,cm,h.pay.pos,uv,bone,h.q.hL,h.q.hX,z0x1,h.q.he.1,jetCost,bzero,d0x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,z0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.pay.pos,h.so,d1x0,ie,h.q.hi,h.q.hc,h.b0,hg,uv,bone,d0x1,h.q.hX,z0x2,h.q.he.1,jetCost,bzero,z0x0]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[h.pay.pos,h.so,d1x0,ie,h.q.ha,h.q.hi,h.q.hc,h.b0,av,hg,d2x0,h.q.he.1,d0x1,h.q.hX,z0x2,jetCost,bzero,d0x0]
     ·linarith only[d2x0,h.so,d1x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,bone,hg,un,h.pay.pos,d0x1,h.q.hX,z0x2,jetCost,av,d0x0]
   ·linarith only[hw,h.pay.floor,ie,her,gr,av,cm,h.q.hi,uv,bone,h.q.hL,h.q.hX,z0x2,h.q.he.2,jetCost,bzero,d0x0]
  ·linarith only[hw,h.pay.floor,ie,av,her,gr,bone,cm,uv,h.q.hi,h.q.hL,h.q.hX,z0x2,h.q.he.2,jetCost,bzero,z0x0]
  ·linarith only[hw,h.pay.floor,ie,av,her,gr,uv,cm,h.q.hi,bone,h.q.hL,h.q.hX,z0x1,h.q.he.2,jetCost,bzero,z0x0]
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
   simp only[JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨d0x0,d0x1⟩:=jetCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,d0x0,hX,wax1,hg,lmu,bzero,d0x1]
    ·linarith only[h.so,hk,h.q.hi,d1x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,d0x0,hX,wax1,h.q.he.1,hg,lmu,bzero,d0x1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=jetCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,wax3,d0x0,d0x3,hg,xmu,bzero,wax1]
    ·linarith only[h.so,hk,h.q.hi,d1x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,wax3,d0x0,d0x3,h.q.he.1,hg,xmu,bzero,wax1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=jetCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,d0x3,d1x0,xmu,hg,lmu,bzero,wax3]
    ·linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,d0x3,d1x0,xmu,h.q.he.1,hg,lmu,bzero,wax3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=jetCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,re,h.so,uk,d1x0,g0x0,h.b0,ie,h.q.hi,h.pay.pos,av,bone,ur,d0x2,xmu,cm,lmu,bzero,wax2]
    ·have d2x0:=d1x0
     rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·linarith only[h.q.hK,hk,h.q.he.1,d4x0,g0x0,h.q.hi,h.pay.pos,d3x0,wax1,d0x2,wax0,ur,cm,bzero,wax2]
      ·have vr:=hv d4x0
       linarith only[h.so,hk,uv,g0x0,h.b0,h.q.hi,ie,h.pay.pos,d4x0,d3x0,wax1,d0x2,wax0,rv,cm,bzero,wax2]
     ·linarith only[h.q.hK,hk,h.q.he.1,d3x0,h.q.hi,g0x0,ie,h.pay.pos,bone,un,wax1,d0x2,wax0,rv,cm,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,ie,cm,h.pay.pos,av,bone,y,hX,xmu3,lmu3,y3,d1x0,bzero,g0x0]
    ·linarith only[cm,hk,h.q.hi,d1x0,h.q.he.1,d0x0,h.so,h.b0,ie,rv,bone,y,ur,h.pay.pos,xmu3,av,y3,lmu3,bzero,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,h.q.hi,d0x0,h.q.ha,d1x0,h.so,h.b0,h.q.he.1,ie,xmu3,bone,h.pay.pos,lmu,y,av,y3,xmu,bzero,g0x0]
    ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.b0,cm,h.pay.pos,uv,bone,y,rv,xmu3,lmu3,ur,y3,d1x0,bzero,g0x0]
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
   simp only[Main,JSpec72,dSpec] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·linarith only[hw,h.q.hv.1,bone,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,wax1,h.q.hX,wax2,d0x2,bzero,wax0]
   ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨d0x0,d0x1⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
     ·rcases step53 r (57) with d2x0|d2x0
      ·linarith only[ie,high.eq,h.q.hv.1,h.q.ha,h.so,h.q.hc,h.b0,d2x0,hg,h.pay.pos,av,d1x0,h.q.hL,h.q.hX,wax1,wax0,bzero,d0x1]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases step53 k (35) with d5x0|d5x0
         ·linarith only[h.pay.pos,h.q.hv.1,h.so,d3x0,d5x0,d2x0,g0x0,h.b0,ie,cm,d1x0,h.q.hL,h.q.hX,wax1,wax0,bzero,d0x1]
         ·linarith only[cm,d2x0,h.q.hi,d1x0,h.pay.pos,g0x0,d5x0,d4x0,wax0,d3x0,h.q.hL,h.q.hX,wax1,ie,bzero,d0x1]
        ·linarith only[d4x0,h.so,hg,d3x0,h.q.hi,h.pay.pos,h.q.hc,h.b0,d4x1,wax0,high.eq,d1x0,h.q.hL,h.q.hX,wax1,ie,bzero,d0x1]
       ·rcases step53 r (59) with d4x0|d4x0
        ·linarith only[h.pay.pos,h.so,d4x0,um,ie,h.q.hc,h.b0,wax0,d3x2,hg,high.eq,d1x0,h.q.hL,h.q.hX,wax1,h.q.hv.1,bzero,d0x1]
        ·linarith only[h.q.he.1,d4x0,d1x0,cm,uv,g0x0,h.b0,wax0,h.so,h.q.hi,h.q.hv.1,h.q.hL,h.q.hX,wax1,h.pay.pos,bzero,d0x1]
     ·rcases step53 r (57) with d2x0|d2x0
      ·linarith only[d1x0,high.eq,bone,h.q.ha,h.so,h.q.hc,h.b0,un,hg,h.pay.pos,h.q.hv.1,ie,h.q.hL,h.q.hX,wax1,wax0,d2x0,d0x1]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith only[cm,d2x0,h.q.hi,h.so,h.pay.pos,d1x0,g0x0,h.b0,un,d3x0,wax0,bone,h.q.hL,h.q.hX,wax1,ie,d0x1]
       ·exfalso;linarith only[d1x0,un,d3x4]
   ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
     ·linarith only[ie,high.eq,h.b0,h.so,h.q.ha,h.q.hi,h.q.hc,av,h.pay.pos,d0x3,d1x0,h.q.he.1,wax1,wax2,wax3,hg,bzero,wax0]
     ·linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,d1x0,h.pay.pos,d0x3,bone,un,ie,wax1,wax2,wax3,hg,av,wax0]
   ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (22) with d2x0|d2x0
      ·rcases step53 r (44) with d3x0|d3x0
       ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,d3x0,h.q.ha,high.eq,h.b0,hg,wax0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·linarith only[d3x0,high.eq,h.pay.pos,d4x0,la,h.q.hc,h.b0,d5x0,d2x0,hg,av,d1x0,h.q.hL,wax1,wax2,d0x2,bzero,wax0]
         ·exfalso;linarith only[h.q.he.2,high.eq,d5x1,d5x3,hg,d2x0,wax0]
        ·exfalso;linarith only[h.so,high.eq,h.q.he.2,h.q.hv.1,d4x2,h.b0,hg,h.q.hv.2,d2x0,wax0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·linarith only[d2x0,d3x0,ie,g0x0,h.b0,h.pay.pos,h.q.he.1,h.q.hi,h.so,d1x0,h.q.hL,wax1,wax2,cm,d0x2,bzero,wax0]
       ·rcases step53 r (46) with d4x0|d4x0
        ·exfalso;linarith only[h.b0,high.eq,h.so,d3x2,ie,d4x0,d2x0,h.q.hv.1,hg,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (23) with d5x0|d5x0
         ·linarith only[h.pay.pos,h.q.hv.1,h.so,d4x0,g0x0,uv,cm,h.q.hi,h.b0,d1x0,h.q.hL,wax1,wax2,d5x0,d0x2,bzero,wax0]
         ·linarith only[d5x0,h.q.hv.1,uv,cm,g0x0,h.q.hi,h.q.he.1,h.so,h.b0,d1x0,h.q.hL,wax1,wax2,h.pay.pos,d0x2,bzero,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (22) with d2x0|d2x0
      ·rcases step53 r (44) with d3x0|d3x0
       ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,h.q.ha,high.eq,hg,h.b0,d3x0,wax0]
       ·linarith only[la,high.eq,d3x0,bone,av,h.q.hc,h.b0,d1x0,hg,h.pay.pos,un,h.q.hv.2,h.q.hL,wax1,wax2,d0x2,d2x0,wax0]
      ·linarith only[d2x0,d1x0,g0x0,bone,h.b0,h.pay.pos,un,h.q.hi,h.q.he.1,ie,h.q.hL,wax1,wax2,h.so,d0x2,cm,wax0]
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
      ·linarith only[d1x1,av,h.q.he.1,high.w2,ie,g0x0,lm,cm,high.eq,bone,h.q.hi,h.q.hL,h.q.hX,y7,d0x1,h.pay.floor,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
       ·rcases step53 r (42) with d3x0|d3x0
        ·exfalso;linarith only[lm,h.q.hv.2,d1x1,d3x0,h.q.hv.1,hg,high.eq,h.q.ha]
        ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
         ·rcases step53 p (478) with d5x0|d5x0
          ·exfalso;linarith only[d1x3,d1x1,h.q.hv.2,high.eq,h.q.hv.1,g0x0,h.q.he.2,d5x0,d2x0,wax0]
          ·rcases step53 k (69) with d6x0|d6x0
           ·linarith only[high.eq,d2x0,d6x0,h.q.hv.2,d3x0,g0x0,cm,d1x2,wax0,d1x0,ut,h.q.hL,h.q.hX,y7,d0x1,bzero,d5x0]
           ·linarith only[d1x3,d2x0,h.q.hi,av,h.q.he.2,hg,h.q.hc,d6x0,high.eq,eq7,d1x0,un,h.q.hL,h.q.hX,y7,d0x1,bzero]
         ·exfalso;linarith only[h.q.hv.2,high.eq,d4x1,d4x0,hg,high.w2,d2x0,h.q.he.2]
       ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
        ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
         ·exfalso;linarith only[d4x0,d1x0]
         ·linarith only[d1x3,h.q.he.1,ie,h.q.hi,g0x0,cm,high.eq,d2x0,d1x0,ut,h.q.hL,h.q.hX,y7,d4x0,d0x1,bzero,wax0]
         ·linarith only[d4x3,d1x1,d3x0,h.q.hi,h.q.he.1,g0x0,cm,high.eq,d1x0,ut,h.q.hL,h.q.hX,y7,d2x0,d0x1,bzero,wax0]
         ·linarith only[d4x3,d3x0,d1x1,h.q.hi,high.eq,g0x0,cm,d1x0,ut,h.q.hL,h.q.hX,y7,d2x0,d0x1,bzero,wax0]
        ·linarith only[d1x3,h.q.hi,ie,d3x0,g0x0,cm,high.eq,d2x0,uv,d1x0,h.q.hL,h.q.hX,y7,d3x1,d0x1,bzero,wax0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
        ·exfalso;linarith only[d3x0,d1x0]
        ·rcases step53 k (69) with d4x0|d4x0
         ·exfalso;linarith only[high.eq,d2x0,lm,g0x0,h.q.he.2,d1x1,d4x0,wax0]
         ·linarith only[d1x3,d4x0,h.q.hi,d2x0,h.q.hc,high.eq,eq7,d1x0,ut,h.q.hL,h.q.hX,y7,d0x1,bzero,cm]
        ·linarith only[d2x0,cm,high.eq,d3x3,d1x1,g0x0,h.q.hi,d3x2,d1x0,ut,h.q.hL,h.q.hX,y7,d3x1,d0x1,bzero,wax0]
        ·rcases step53 k (69) with d4x0|d4x0
         ·exfalso;linarith only[lm,d2x0,g0x0,h.q.he.2,d1x1,d4x0,high.eq,wax0]
         ·linarith only[d3x3,high.eq,cm,h.q.hc,d4x0,d2x0,d1x0,ut,h.q.hL,h.q.hX,y7,h.q.hi,d0x1,bzero,eq7]
       ·exfalso;linarith only[h.q.hi,d1x2,high.w2,h.q.he.2,d2x0,d2x1]
      ·linarith only[d1x3,h.q.hv.1,cm,high.eq,d1x1,g0x0,h.q.he.1,lm,d1x0,ut,h.q.hL,h.q.hX,y7,ie,d0x1,bzero,wax0]
      ·linarith only[d1x3,h.q.he.1,cm,d1x1,high.eq,g0x0,h.q.hv.1,lm,d1x0,ut,h.q.hL,h.q.hX,y7,ie,d0x1,bzero,wax0]
    ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d0x0,d0x1⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·linarith only[d1x1,av,h.q.he.1,high.w2,ie,g0x0,cm,high.eq,lm,bone,h.q.hi,h.q.hL,h.q.hX,wax1,d0x1,h.pay.floor,ge8]
      ·linarith only[d1x3,high.eq,h.q.hv.1,d1x1,h.q.he.1,g0x0,cm,h.q.hi,high.w2,d1x0,ut,h.q.hL,h.q.hX,wax1,d0x1,bzero,ge8]
      ·linarith only[d1x3,ie,cm,high.w5,h.q.hi,g0x0,high.w2,h.q.he.2,d1x0,ut,h.q.hL,h.q.hX,wax1,high.eq,d0x1,bzero,ge8]
      ·linarith only[d1x3,lm,h.q.he.1,high.eq,d1x1,g0x0,h.q.hv.1,cm,d1x0,ut,h.q.hL,h.q.hX,wax1,ie,d0x1,bzero,ge8]
      ·linarith only[d1x3,h.q.hv.1,cm,d1x1,h.q.he.1,g0x0,high.eq,lm,d1x0,ut,h.q.hL,h.q.hX,wax1,ie,d0x1,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,h.q.he.1,g0x1,h.q.hi,d0x0,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,h.q.hX,y,y3,bzero,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,h.q.he.1,h.b0,h.pay.pos,g0x0,ie,bone,un,d0x1,h.q.hX,y,y3,bzero,d0x0]
   ·linarith only[d0x0,h.pay.floor,h.q.hi,lm,g0x1,high.eq,ie,h.q.he.1,g0x0,high.w2,av,bone,h.q.hL,h.q.hX,y,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,h.q.he.1,d0x0,h.q.hi,high.eq,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,h.q.hX,y,y3,bzero,g0x0]
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[h.pay.pos,g0x1,h.q.hi,av,h.q.ha,high.eq,h.q.he.1,h.b0,ie,g0x0,d1x0,h.so,d0x1,d0x2,y,y3,bzero,d0x0]
    ·linarith only[d1x0,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,bone,h.so,un,h.pay.pos,d0x1,d0x2,y,y3,h.q.hv.1,g0x0]
   ·linarith only[d0x0,g0x0,h.q.hi,lm,ie,high.eq,h.pay.floor,h.q.he.1,cm,high.w2,av,bone,h.q.hL,h.q.hX,y,y3,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   linarith only[av,high.eq,h.q.he.1,high.w2,g0x1,lm,h.b0,h.q.hi,h.so,h.pay.pos,bone,un,h.q.hL,h.q.hX,y,y3,bzero,cm]

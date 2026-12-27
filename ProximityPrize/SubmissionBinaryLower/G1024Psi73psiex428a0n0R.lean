import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

set_option linter.all false
section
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
theorem G1024Psi73psiex428a0n0R:JRulesB72 .e .psi 1024 ⟨1945148785525930519743920128,1945148785525930519743920128,-4274683545412152406372714496,488866521438179927699030496,1774750265561499110545915424,-2263616786999679038244945920,-368434622060549853027155488,0,1973227699079318184479861410,4274683545412152406372714496,54599959901249188697636864,-682499498765614858720460800,-986613849539659092239930705,0,96492476013399295443028743,0,8962735809921695888550647⟩ 65220448085372375591136931 32164158671133098481009581:=by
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
  ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d2x0,h.q.hv.1,z0x1,z0x3,d0x3,d1x3,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,z0x1,z0x3,d0x3,d1x3,d2x0]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d2x0,h.q.hv.1,z0x1,z0x3,d0x3,d1x4,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x3,d1x4]
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d2x0,h.q.hv.1,z0x1,z0x3,d0x4,d1x3,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x4,d1x3]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d2x0,h.q.hv.1,z0x1,z0x3,d0x4,d1x4,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x4,d1x4]
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d2x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.q.hL,z0x1,d0x1,d1x1,h.pay.floor,z0x0]
     ·linarith only[rb,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d2x1,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hi,d1x1,bzero,z0x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·linarith only[d2x3,ezr,h.q.he.1,erz,h.q.hc,hz.hw,d2x2,d2x0,un,h.q.hL,z0x1,d0x1,d3x0,d1x1,bzero,z0x0]
      ·linarith only[d3x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,h.q.he.1,d2x0,ut,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
      ·linarith only[d3x0,un,h.q.hv.2,h.q.hc,ezr,h.limit,d3x1,d2x0,erz,h.q.hL,z0x1,d0x1,h.q.he.1,d1x1,bzero,z0x0]
      ·linarith only[d3x0,ut,h.q.hv.1,ezr,d2x0,h.q.hc,erz,h.q.he.1,d2x2,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
      ·linarith only[d3x0,h.q.hv.2,h.q.hv.1,un,h.q.hc,h.q.he.1,erz,ezr,d2x0,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
      ·linarith only[d3x0,h.q.hv.2,h.limit,erz,h.q.hv.1,h.q.hc,h.q.he.1,un,d2x0,h.q.hL,z0x1,d0x1,ezr,d1x1,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[d2x3,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,h.q.hi,d2x0,un,h.q.hL,z0x1,d0x1,d5x0,d1x1,bzero,z0x0]
        ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,ut,h.limit,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[h.limit,d5x1,erz,h.q.hc,ezr,h.q.hv.2,h.q.he.1,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
        ·linarith only[d5x0,erz,d2x3,h.q.hc,ezr,h.q.hr,h.q.he.1,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[d5x0,erz,h.q.he.1,h.q.hv.2,h.q.hc,ezr,h.limit,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
        ·linarith only[d5x0,erz,h.limit,h.q.he.1,h.q.hc,ezr,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
       ·linarith only[d2x3,d4x0,erz,re,h.q.hc,d3x0,h.q.he.2,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hi,d1x1,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[d2x3,vr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
     ·linarith only[d2x3,h.q.hv.2,ezr,d2x2,h.q.hc,erz,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.noGPay with d4x0|⟨d4x0,d4x1⟩|d4x0
       ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,d4x0,h.q.hv.2,h.b0,az,h.q.hv.1,z0x0]
       ·exfalso;linarith only[d4x0,d2x0]
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d2x3,d2x0,h.q.he.1,ezr,h.q.hc,un,d5x0,erz,h.q.hr,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,ez,h.q.hv.1,h.q.hc,h.q.he.1,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,erz,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d5x1,erz,d5x0,h.q.he.1,h.q.hc,h.q.hr,ezr,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x1,erz,h.q.hr,h.q.he.1,h.q.hc,h.limit,ezr,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,h.q.he.1,h.q.hr,h.q.hc,erz,h.q.hv.2,d3x0,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.limit,ezr,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,d2x3,h.q.he.1,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.limit,h.q.he.1,h.q.hc,erz,h.q.hv.2,ezr,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases h.noGPay with d4x0|⟨d4x0,d4x1⟩|d4x0
       ·exfalso;linarith only[vw,h.q.he.1,vr,h.q.hv.2,d2x2,d3x0,d4x0,z0x0]
       ·exfalso;linarith only[d4x0,d2x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d5x0,d2x1]
        ·linarith only[d2x3,h.q.hi,ezr,d3x0,h.q.hc,vr,d5x0,un,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x1,h.q.he.1,ez,h.q.hc,vr,h.q.hi,uv,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,ez,vr,h.q.hc,h.q.hi,h.q.hv.2,uv,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,vr,ez,h.q.hv.2,h.q.hc,h.q.hi,d2x3,uv,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,d2x3,ez,h.q.hc,h.q.hi,h.q.hv.2,d3x1,uv,d2x0,h.q.hL,z0x1,d0x1,vr,d1x1,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.noGPay with d4x0|⟨d4x0,d4x1⟩|d4x0
       ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,d4x0,h.q.hv.2,h.b0,az,h.q.hv.1,z0x0]
       ·exfalso;linarith only[d4x0,d2x0]
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d2x3,d2x0,h.q.he.1,ezr,h.q.hc,d5x0,erz,h.q.hr,un,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,ez,h.q.hv.1,h.q.hc,h.q.he.1,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,erz,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d2x3,d5x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,ezr,h.q.hr,h.q.hc,erz,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.he.1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d2x3,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.2,d3x0,h.q.hr,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.he.1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.he.1,d2x3,h.q.hr,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,ezr,h.limit,h.q.hr,h.q.hc,erz,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.he.1,d1x1,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases h.noGPay with d4x0|⟨d4x0,d4x1⟩|d4x0
       ·exfalso;linarith only[vw,h.q.he.1,vr,h.q.hv.2,d2x2,d3x0,d4x0,z0x0]
       ·exfalso;linarith only[d4x0,d2x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d5x0,d2x1]
        ·linarith only[d2x3,h.q.hi,un,h.q.he.1,h.q.hc,d3x1,d5x0,vr,d2x0,ezr,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x1,ez,vr,h.q.hc,h.q.hi,h.q.he.1,uv,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,ez,vr,h.q.hc,h.q.hi,h.q.hv.2,uv,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,ez,vr,h.q.hc,h.q.hi,d2x3,uv,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,ez,d2x3,vr,h.q.hc,h.q.hi,h.q.hv.2,uv,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,d2x1,h.q.hL,z0x1,d0x1,d1x2,h.pay.floor,z0x0]
     ·linarith only[h.limit,ez,ezr,h.q.hv.2,h.q.hc,d2x1,d2x0,ut,rb,h.q.hL,z0x1,d0x1,h.q.hi,d1x2,bzero,z0x0]
     ·linarith only[erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,d2x0,ut,d2x3,h.q.hL,z0x1,d0x1,h.limit,d1x2,bzero,z0x0]
     ·linarith only[ezr,ez,erz,h.q.hc,h.q.hi,d2x0,un,h.q.he.1,d2x3,h.q.hL,z0x1,d0x1,h.limit,d1x2,bzero,z0x0]
     ·linarith only[h.q.hv.2,ezr,d2x2,h.q.hc,erz,d2x0,ut,d2x3,h.q.hL,z0x1,d0x1,h.q.hv.1,d1x2,bzero,z0x0]
     ·linarith only[rb,ez,ezr,h.q.hv.2,h.q.hc,h.limit,uv,h.q.hi,d2x3,h.q.hL,z0x1,d0x1,d2x0,d1x2,bzero,z0x0]
     ·linarith only[rb,ez,ezr,h.q.hv.2,h.q.hc,h.limit,un,h.q.hi,d2x3,h.q.hL,z0x1,d0x1,d2x0,d1x2,bzero,z0x0]
   ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[hz.hw,ezr,h.q.hc,uv,h.q.hv.2,um,bone,rb,h.q.hL,z0x1,d0x2,ez,d1x1,bzero,z0x0]
    ·linarith only[hz.hw,ezr,h.q.hc,uv,h.q.hv.2,um,bone,rb,h.q.hL,z0x1,d0x2,ez,d1x2,bzero,z0x0]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d2x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.q.hL,z0x1,d0x1,d1x1,h.pay.floor,z0x0]
     ·linarith only[rb,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d2x1,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hi,d1x1,bzero,z0x0]
     ·linarith only[d2x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
     ·linarith only[d2x3,ezr,ez,erz,h.q.hc,h.q.hi,d2x0,un,h.q.he.1,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
     ·linarith only[d2x3,h.q.hv.2,ezr,d2x2,h.q.hc,erz,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.1,d1x1,bzero,z0x0]
     ·linarith only[d2x3,rb,ez,ezr,h.q.hv.2,h.q.hc,h.limit,uv,h.q.hi,h.q.hL,z0x1,d0x1,d2x0,d1x1,bzero,z0x0]
     ·linarith only[d2x3,rb,ez,ezr,h.q.hv.2,h.q.hc,h.limit,un,h.q.hi,h.q.hL,z0x1,d0x1,d2x0,d1x1,bzero,z0x0]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩
    ·linarith only[rb,hz.hw,ezr,h.q.hc,uv,h.q.hv.2,um,bone,h.q.hL,z0x1,d0x1,ez,d1x1,bzero,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[uk,ez,kwz,h.q.hc,h.q.hi,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,kz,d1x2,bzero,z0x0]
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,h.pay.pos,uv,bone,uk,h.q.hL,z0x1,d0x2,kz,d1x2,bzero,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,h.pay.pos,uv,bone,uk,h.q.hL,z0x1,d0x2,kz,d1x2,bzero,z0x0]
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,h.pay.pos,uv,bone,uk,h.q.hL,z0x1,d0x2,kz,d1x2,bzero,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[uk,ez,kwz,h.q.hc,h.q.hi,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x1,kz,d1x1,bzero,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hi,d1x0,ie,h.q.he.2,h.q.hc,uk,h.pay.pos,bone,h.q.hL,z0x1,d0x1,uv,jetCost,bzero,hg]
    ·linarith only[z0x0,d1x0,ie,h.so,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hi,h.pay.pos,av,bone,h.q.hL,z0x1,d0x1,jetCost,bzero,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d0x0,ie,h.q.hi,h.q.hc,h.b0,d1x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,h.q.he.1,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.q.hL,z0x1,d0x2,jetCost,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.hi,h.q.hc,h.b0,ie,d1x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,h.q.he.1,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.q.hL,z0x1,d0x2,jetCost,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·linarith only[h.pay.pos,h.so,ie,her,h.q.hc,h.b0,h.q.he.1,cm,h.q.hi,bone,d0x1,z0x2,d0x2,um,jetCost,bzero,z0x0]
   ·linarith only[hw,h.pay.floor,ie,her,h.q.hc,uv,cm,h.q.hi,av,bone,h.q.hL,z0x2,d0x1,um,jetCost,bzero,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,uv,her,h.q.hc,bone,cm,av,h.q.hi,h.q.hL,z0x2,d0x1,um,jetCost,bzero,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,uv,her,h.q.hc,av,cm,h.q.hi,bone,h.q.hL,z0x1,d0x1,um,jetCost,bzero,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    obtain ⟨d1x0,d1x1⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d2x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,d1x0,wax1,d0x1,d1x1,lmu,bzero,hg]
    ·linarith only[h.so,hk,h.q.hi,d2x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,d1x0,wax1,d0x1,h.q.he.1,d1x1,lmu,bzero,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d2x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,wax3,d1x0,hg,d0x3,d1x3,bzero,wax1]
    ·linarith only[h.so,hk,h.q.hi,d2x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,wax3,d1x0,hg,d0x3,h.q.he.1,d1x3,bzero,wax1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,hg,d2x0,d0x3,d1x3,lmu,bzero,wax3]
    ·linarith only[h.so,hk,h.q.hi,d1x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,hg,d2x0,d0x3,h.q.he.1,d1x3,lmu,bzero,wax3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,re,h.so,uk,d2x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,d1x2,cm,d0x2,h.q.hr,lmu,bzero,wax2]
    ·have d3x0:=d2x0
     have d4x0:=d2x0
     rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
     ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
      ·linarith only[h.q.hK,hk,h.q.he.1,d6x0,h.q.hc,h.q.hr,uk,h.pay.pos,d5x0,d1x2,cm,d0x2,wax0,ur,bzero,wax2]
      ·have vr:=hv d6x0
       linarith only[h.so,hk,uv,h.q.hc,h.b0,h.q.hi,ie,h.pay.pos,d6x0,d5x0,d1x2,cm,d0x2,wax0,rv,bzero,wax2]
     ·linarith only[h.q.hK,hk,h.q.he.1,d5x0,h.q.hi,h.q.hc,ie,h.pay.pos,bone,ur,d1x2,cm,d0x2,wax0,rv,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,ie,cm,h.pay.pos,av,bone,y2,hL,y,lmu2,d1x0,y3,bzero,g0x0]
    ·linarith only[cm,hk,d1x0,h.q.ha,d0x0,h.so,h.b0,h.q.he.1,ie,h.q.hi,bone,y,h.pay.pos,h.q.hr,lmu2,y2,av,y3,bzero,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,d0x0,h.q.ha,d1x0,h.so,h.b0,h.q.he.1,ie,h.q.hi,bone,y2,h.pay.pos,lmu,h.q.hr,y,av,y3,bzero,g0x0]
    ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.b0,cm,h.pay.pos,uv,bone,y2,rv,y,lmu2,d1x0,ur,y3,bzero,g0x0]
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
  ·have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    linarith only[hw,h.q.hv.1,bone,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,wax1,wax2,d0x2,d1x2,bzero,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    obtain ⟨d1x0,d1x1⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases step53 r (921) with d3x0|d3x0
     ·linarith only[ie,high.eq,d3x0,h.q.ha,h.so,h.q.hc,h.b0,h.pay.pos,hg,h.q.hv.1,av,d2x0,h.q.hL,wax1,d0x1,d1x1,bzero,wax0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 k (563) with d6x0|d6x0
        ·linarith only[h.pay.pos,h.q.hv.1,h.so,d4x0,d6x0,d3x0,h.q.hc,h.b0,ie,cm,d2x0,h.q.hL,wax1,d0x1,d1x1,bzero,wax0]
        ·linarith only[h.pay.pos,d3x0,h.q.hi,d2x0,wax0,h.q.hc,d6x0,d5x0,cm,d4x0,h.q.hL,wax1,d0x1,d1x1,bzero,ie]
       ·linarith only[d5x0,h.so,h.pay.pos,d4x0,h.q.hi,wax0,h.q.hc,h.b0,d5x1,hg,high.eq,d2x0,h.q.hL,wax1,d0x1,d1x1,bzero,ie]
      ·rcases step53 r (923) with d5x0|d5x0
       ·linarith only[h.pay.pos,h.so,d5x0,um,ie,h.q.hc,h.b0,wax0,d4x2,hg,high.eq,d2x0,h.q.hL,wax1,d0x1,h.q.hv.1,d1x1,bzero]
       ·linarith only[cm,d5x0,uv,d4x1,h.q.hi,h.q.hc,h.b0,wax0,h.so,h.q.he.1,d2x0,h.q.hL,wax1,d0x1,h.pay.pos,d1x1,bzero]
    ·rcases step53 r (921) with d3x0|d3x0
     ·linarith only[d2x0,high.eq,bone,h.q.ha,h.so,h.q.hc,h.b0,h.pay.pos,hg,h.q.hv.1,av,ie,h.q.hL,wax1,d0x1,d1x1,d3x0,wax0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases step53 k (563) with d6x0|d6x0
        ·linarith only[d2x0,bone,h.so,d5x0,d6x0,d3x0,h.q.hc,h.b0,ie,cm,h.pay.pos,h.q.hL,wax1,d0x1,d1x1,h.q.hv.1,wax0]
        ·linarith only[d2x0,d3x0,h.q.hi,d5x0,wax0,h.q.hc,d6x0,d4x0,cm,bone,h.q.hL,wax1,d0x1,d1x1,h.pay.pos,ie]
       ·linarith only[h.q.hi,h.so,um,d4x0,wax0,h.q.hc,h.b0,d2x0,d5x2,hg,high.eq,h.pay.pos,h.q.hL,wax1,d0x1,bone,d1x1,h.q.he.1]
      ·exfalso;linarith only[d2x0,un,d4x4]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (409) with d3x0|d3x0
     ·rcases step53 k (613) with d4x0|d4x0
      ·exfalso;linarith only[h.b0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,d4x0,hg,wax0]
      ·linarith only[h.q.he.2,high.eq,la,h.b0,d4x0,h.q.hc,av,h.pay.pos,hg,d3x0,d2x0,un,wax1,wax3,d0x3,d1x3,bzero,wax0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exfalso;linarith only[d5x0,d4x0,d2x0]
       ·linarith only[d3x0,high.eq,d5x0,ie,g0x0,h.pay.pos,d2x0,h.q.hi,cm,h.q.he.1,wax1,wax3,d0x3,d4x0,d1x3,bzero,wax0]
       ·linarith only[d2x0,ie,h.q.hi,h.so,wax0,h.q.hc,h.b0,high.eq,hg,h.pay.pos,d4x0,d5x1,wax1,wax3,d0x3,h.q.he.1,d1x3,bzero]
       ·linarith only[h.pay.floor,h.q.he.2,d5x2,h.so,h.q.hv.2,h.q.hc,h.b0,high.eq,hg,d4x0,d2x0,wax1,wax3,d0x3,h.q.hv.1,d1x3,bzero,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (410) with d5x0|d5x0
       ·rcases step53 r (820) with d6x0|d6x0
        ·exfalso;linarith only[d3x0,h.q.hv.1,high.eq,ie,d4x2,hg,d6x0,h.so,h.b0,wax0]
        ·linarith only[d5x0,d6x0,h.q.hv.1,d4x2,uv,h.q.hc,h.pay.pos,h.so,hg,high.eq,d2x0,wax1,wax3,d0x3,h.b0,d1x3,bzero,wax0]
       ·linarith only[h.q.he.1,d5x0,cm,h.so,h.q.hi,h.q.hc,d4x1,uv,h.b0,d2x0,wax1,wax3,d0x3,h.pay.pos,d1x3,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (409) with d3x0|d3x0
     ·rcases step53 k (613) with d4x0|d4x0
      ·exfalso;linarith only[h.b0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,hg,d4x0,h.so,wax0]
      ·linarith only[h.q.he.2,high.eq,la,h.b0,d4x0,d2x0,h.q.hc,av,h.pay.pos,hg,bone,un,wax1,wax3,d0x3,d1x3,d3x0,wax0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases step53 k (614) with d5x0|d5x0
       ·linarith only[d3x0,bone,h.b0,h.so,h.q.hc,d5x0,d2x0,d4x0,h.q.hv.1,cm,h.pay.pos,wax1,wax3,d0x3,ie,d1x3,wax0]
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·linarith only[d3x0,h.q.he.1,bone,h.q.hc,d6x0,h.pay.pos,d4x0,d2x0,h.q.hi,cm,wax1,wax3,d0x3,d5x0,d1x3,wax0]
        ·exfalso;linarith only[un,d2x0,d6x4]
      ·linarith only[h.so,high.eq,d2x0,d4x2,h.pay.pos,h.q.hc,uv,h.q.he.1,d4x0,hg,h.q.hi,wax1,wax3,d0x3,bone,d1x3,h.b0,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (358) with d3x0|d3x0
     ·rcases step53 r (716) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.1,d4x0,h.q.hv.2,h.q.ha,high.eq,h.b0,hg,h.so,wax0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[d4x0,high.eq,h.pay.pos,h.so,la,h.q.hc,h.b0,d5x0,d3x0,hg,av,d2x0,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
       ·exfalso;linarith only[h.q.he.2,high.eq,d5x1,d3x0,d5x3,hg,wax0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith only[d4x0,h.q.hc,ie,h.b0,d3x0,h.pay.pos,h.q.he.1,h.q.hi,h.so,d2x0,h.q.hL,wax2,d0x2,cm,d1x2,bzero,wax0]
      ·rcases step53 r (718) with d5x0|d5x0
       ·exfalso;linarith only[high.eq,h.so,hg,d4x2,h.b0,d3x0,d5x0,h.q.hv.1,ie,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (359) with d6x0|d6x0
        ·linarith only[h.q.hi,h.so,d5x0,h.q.hc,h.b0,h.pay.pos,cm,uv,d4x1,d2x0,h.q.hL,wax2,d0x2,d6x0,d1x2,bzero,wax0]
        ·linarith only[d6x0,d4x1,h.q.he.1,h.q.hc,h.b0,cm,h.so,h.q.hi,uv,d2x0,h.q.hL,wax2,d0x2,h.pay.pos,d1x2,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (358) with d3x0|d3x0
     ·rcases step53 r (716) with d4x0|d4x0
      ·exfalso;linarith only[d4x0,h.q.hv.2,h.q.ha,high.eq,h.b0,hg,h.so,h.q.hv.1,wax0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[d4x0,high.eq,h.pay.pos,h.q.ha,la,h.q.hc,h.b0,d5x0,d3x0,d2x0,av,bone,h.q.hL,wax2,d0x2,d1x2,hg,wax0]
       ·exfalso;linarith only[d5x4,d2x0,un]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith only[bone,h.q.hc,ie,h.b0,d3x0,h.pay.pos,d4x0,d2x0,h.q.he.1,h.q.hi,h.q.hL,wax2,d0x2,h.so,d1x2,cm,wax0]
      ·linarith only[high.eq,h.so,hg,d4x2,d2x0,h.q.hc,h.q.he.1,d4x0,uv,h.q.hi,h.b0,h.q.hL,wax2,d0x2,bone,d1x2,h.pay.pos,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,_⟩:=jetCell
    rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·linarith only[d2x1,av,h.q.he.1,high.w2,lm,g0x0,ie,cm,high.eq,bone,h.q.hi,wax1,wax2,d0x2,d1x2,h.pay.floor,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (341) with d3x0|d3x0
     ·rcases step53 r (682) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,d2x1,d4x0,lm,hg,high.eq,h.q.ha]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 p (3358) with d6x0|d6x0
        ·exfalso;linarith only[d2x3,high.eq,h.q.hv.2,h.q.hv.1,g0x0,d2x1,h.q.he.2,d6x0,d3x0,wax0]
        ·rcases step53 k (853) with d7x0|d7x0
         ·linarith only[high.eq,d3x0,d7x0,h.q.hv.2,d4x0,g0x0,cm,d6x0,d2x2,d2x0,ut,wax1,wax2,d0x2,d1x2,bzero,wax0]
         ·linarith only[d2x3,d3x0,h.q.hi,av,h.q.he.2,hg,h.q.hc,d7x0,high.eq,d2x0,un,wax1,wax2,d0x2,d1x2,bzero,wax0]
       ·exfalso;linarith only[high.eq,d5x0,d5x1,high.w2,hg,h.q.hv.2,d3x0,h.q.he.2]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exfalso;linarith only[d2x0,d5x0]
       ·linarith only[d2x3,ie,h.q.he.1,h.q.hi,high.eq,g0x0,cm,d3x0,d2x0,ut,wax1,wax2,d0x2,d5x0,d1x2,bzero,wax0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·exfalso;linarith only[d5x1,ay,d6x0]
        ·rcases step53 p (3389) with d7x0|d7x0
         ·linarith only[d5x3,ie,d4x0,d7x0,d3x0,high.eq,g0x0,d2x1,cm,d2x0,ut,wax1,wax2,d0x2,d1x2,bzero,wax0]
         ·linarith only[d2x1,high.eq,d4x0,h.q.he.1,h.q.hc,d5x1,d7x0,h.q.hi,d2x0,ut,wax1,wax2,d0x2,cm,d1x2,bzero,wax0]
       ·linarith only[d5x3,d4x0,d2x1,high.eq,cm,g0x0,h.q.hi,d5x2,d2x0,ut,wax1,wax2,d0x2,d3x0,d1x2,bzero,wax0]
      ·linarith only[d2x3,ie,d4x0,high.eq,g0x0,h.q.hi,cm,d3x0,uv,d2x0,wax1,wax2,d0x2,d4x1,d1x2,bzero,wax0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 k (853) with d4x0|d4x0
      ·exfalso;linarith only[lm,d3x0,g0x0,h.q.he.2,d2x1,d4x0,high.eq,wax0]
      ·linarith only[d2x3,high.eq,d2x2,hg,h.q.hc,d4x0,d2x1,d3x0,d2x0,ut,wax1,wax2,d0x2,h.q.hi,d1x2,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,d2x2,high.w2,h.q.he.2,d3x0,d3x1]
    ·linarith only[d2x3,h.q.hv.1,h.q.he.1,high.eq,lm,g0x0,d2x1,cm,d2x0,ut,wax1,wax2,d0x2,ie,d1x2,bzero,wax0]
    ·linarith only[d2x3,h.q.he.1,cm,d2x1,high.eq,g0x0,h.q.hv.1,lm,d2x0,ut,wax1,wax2,d0x2,ie,d1x2,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     obtain ⟨d1x0,d1x1⟩:=jetCell
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[d2x1,av,h.q.he.1,high.w2,ie,g0x0,lm,cm,high.eq,bone,h.q.hi,h.q.hL,y7,d0x1,d1x1,h.pay.floor,wax0]
     ·linarith only[d2x3,high.eq,h.q.hv.1,d2x1,h.q.he.1,g0x0,cm,ie,d2x0,ut,h.q.hL,y7,d0x1,high.w2,d1x1,bzero,wax0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[d2x3,cm,h.q.ha,lm,g0x0,h.q.hi,d2x1,d3x0,d2x0,ut,h.q.hL,y7,d0x1,high.eq,d1x1,bzero,wax0]
      ·exfalso;linarith only[h.q.hi,d2x2,high.w2,h.q.he.2,d3x0,d3x1]
     ·linarith only[d2x3,h.q.hv.1,h.q.he.1,high.eq,lm,g0x0,d2x1,cm,d2x0,ut,h.q.hL,y7,d0x1,ie,d1x1,bzero,wax0]
     ·linarith only[d2x3,h.q.hv.1,cm,d2x1,h.q.he.1,g0x0,high.eq,lm,d2x0,ut,h.q.hL,y7,d0x1,ie,d1x1,bzero,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     obtain ⟨d1x0,d1x1⟩:=jetCell
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[d2x1,av,h.q.he.1,high.w2,ie,g0x0,cm,high.eq,lm,bone,h.q.hi,h.q.hL,wax1,d0x1,d1x1,h.pay.floor,ge8]
     ·linarith only[d2x3,high.eq,ie,d2x1,h.q.he.1,g0x0,cm,h.q.hv.1,high.w2,d2x0,ut,h.q.hL,wax1,d0x1,d1x1,bzero,ge8]
     ·linarith only[d2x3,ie,cm,high.w5,h.q.hi,g0x0,high.w2,h.q.he.2,d2x0,ut,h.q.hL,wax1,d0x1,high.eq,d1x1,bzero,ge8]
     ·linarith only[d2x3,lm,h.q.he.1,high.eq,d2x1,g0x0,h.q.hv.1,cm,d2x0,ut,h.q.hL,wax1,d0x1,ie,d1x1,bzero,ge8]
     ·linarith only[d2x3,h.q.hv.1,cm,d2x1,h.q.he.1,g0x0,high.eq,lm,d2x0,ut,h.q.hL,wax1,d0x1,ie,d1x1,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,g0x1,high.w2,ie,h.b0,h.q.hi,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,y3,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,g0x1,h.q.he.1,high.w2,ie,high.eq,h.b0,h.q.hi,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,y3,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,high.w2,g0x1,ie,h.b0,h.q.hi,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,y3,bzero,g0x0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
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
theorem G512Psi73psiex1153a0n0R:JRulesB72 .e .psi 512 ⟨207937536,207937536,-406123520,55389724,147672036,-203061760,-38094820,0,164545550,406123520,3692032,-46150400,-82272775,0,8139238,0,1999263⟩ 3525916 2641740:=by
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
  ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d2x0,un,z0x1,z0x3,d0x3,d1x3,bzero]
     ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,z0x1,z0x3,d0x3,d1x3,d2x0]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d2x0,un,z0x1,z0x3,d0x3,d1x4,bzero]
     ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x3,d1x4]
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d2x0,un,z0x1,z0x3,d0x4,d1x3,bzero]
     ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x4,d1x3]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d2x0,un,z0x1,z0x3,d0x4,d1x4,bzero]
     ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x4,d1x4]
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d2x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.q.hL,z0x1,d0x1,d1x1,h.pay.floor,z0x0]
     ·linarith only[rb,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d2x1,uv,h.q.hi,h.q.hL,z0x1,d0x1,d2x0,d1x1,bzero,z0x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·linarith only[d2x3,ezr,h.q.he.1,erz,h.q.hc,hz.hw,d2x0,un,h.q.hL,z0x1,d0x1,d3x0,d1x1,bzero,z0x0]
      ·linarith only[d3x0,erz,h.q.hv.2,h.q.hc,ezr,h.q.hr,h.q.he.1,d2x0,ut,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
      ·linarith only[h.q.hr,erz,h.q.hv.2,h.q.hc,h.limit,un,d3x1,ezr,d2x0,h.q.hL,z0x1,d0x1,h.q.he.1,d1x1,bzero,z0x0]
      ·linarith only[d3x0,ut,ezr,d2x2,h.q.hc,erz,h.q.he.1,d2x0,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
      ·linarith only[d3x0,h.q.hv.2,erz,un,h.q.hc,h.q.he.1,h.q.hv.1,ezr,d2x0,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
      ·linarith only[d3x0,h.q.hv.2,erz,h.limit,h.q.hc,h.q.he.1,h.q.hv.1,un,d2x0,h.q.hL,z0x1,d0x1,ezr,d1x1,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d2x1,d4x0]
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d5x0,d2x0,h.q.hv.1,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,erz,h.q.he.1,h.q.hr,h.q.hc,h.limit,ezr,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d5x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[h.limit,d6x1,erz,h.q.hc,ezr,h.q.hv.2,h.q.he.1,d2x0,un,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,erz,h.q.hc,ezr,h.q.hr,h.q.he.1,d2x0,un,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,erz,h.q.he.1,h.q.hv.2,h.q.hc,ezr,h.limit,d2x0,un,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,d2x3,h.q.he.1,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,erz,h.limit,h.q.he.1,h.q.hc,ezr,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.hr,d1x1,bzero,z0x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·linarith only[av,erz,h.q.he.1,ezr,h.q.hc,d4x0,d5x0,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·linarith only[re,h.q.he.1,d5x0,d4x0,erz,h.q.hc,d3x0,h.q.hi,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,erz,h.q.he.1,h.q.hc,un,ezr,d2x0,h.q.hr,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,d4x0,erz,h.q.hr,re,h.q.hc,d3x0,d2x3,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,d4x0,re,erz,h.q.hr,h.q.hc,d3x0,d2x2,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[d2x3,vr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
     ·linarith only[d2x3,ut,ez,ezr,erz,h.q.hc,d2x2,h.q.he.1,d2x0,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.noGPay with d4x0|⟨d4x0,d4x1⟩|d4x0
       ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,d4x0,h.q.hv.2,h.b0,az,h.q.hv.1,z0x0]
       ·exfalso;linarith only[d4x0,d2x0]
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d2x0,h.q.he.1,ezr,h.q.hc,hz.hw,d5x0,erz,h.q.hr,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,h.q.hr,ezr,h.q.hc,h.q.he.1,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d0x1,erz,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d5x1,erz,h.q.he.1,h.q.hc,h.q.hr,ezr,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x1,erz,h.limit,h.q.he.1,h.q.hc,h.q.hr,ezr,d2x0,un,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.q.hr,d3x0,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.2,re,h.q.hr,h.q.hc,erz,h.limit,d3x0,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,d2x3,h.q.he.1,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.2,h.limit,h.q.he.1,h.q.hc,erz,h.q.hr,d3x0,d2x0,ut,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases h.noGPay with d4x0|⟨d4x0,d4x1⟩|d4x0
       ·exfalso;linarith only[vw,vr,h.q.hv.2,d2x2,d3x0,h.q.he.1,d4x0,z0x0]
       ·exfalso;linarith only[d4x0,d2x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d5x0,d2x1]
        ·linarith only[d2x3,h.q.hi,d3x0,ezr,h.q.hc,vr,d5x0,un,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x1,h.q.he.1,ez,h.q.hc,vr,h.q.hi,uv,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,ez,vr,h.q.hc,h.q.hi,h.q.hv.2,uv,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,vr,ez,h.q.hv.2,h.q.hc,h.q.hi,d2x3,uv,d2x0,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,d2x3,ez,h.q.hc,h.q.hi,h.q.hv.2,d3x1,uv,d2x0,h.q.hL,z0x1,d0x1,vr,d1x1,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.he.1,erz,ezr,h.q.hc,d2x0,hz.hw,h.q.hr,h.q.hL,z0x1,d0x1,d5x0,d1x1,bzero,z0x0]
        ·linarith only[h.limit,d5x0,h.q.he.1,h.q.hc,h.q.hr,h.q.hv.2,ezr,d2x0,ut,h.q.hL,z0x1,d0x1,erz,d1x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d4x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d0x1,d5x0,d1x1,bzero,z0x0]
        ·linarith only[d5x1,h.q.he.1,h.limit,h.q.hr,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
       ·linarith only[d2x3,d4x0,d3x0,h.q.hv.2,h.q.hc,erz,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.he.1,d1x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d2x3,d2x0,un,h.q.hL,z0x1,d0x1,d5x0,d1x1,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,d3x0,h.q.hv.2,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d0x1,re,d1x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.he.1,d2x3,h.q.hr,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d0x1,d5x0,d1x1,bzero,z0x0]
        ·linarith only[d5x0,d3x0,h.limit,h.q.hv.2,h.q.hc,erz,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,h.q.he.1,d1x1,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[d2x3,erz,ut,vr,h.q.hv.2,h.q.hc,h.q.hi,d2x0,ez,h.q.hL,z0x1,d0x1,d3x1,d1x1,bzero,z0x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,d2x1,h.q.hL,z0x1,d0x1,d1x2,h.pay.floor,z0x0]
     ·linarith only[h.limit,ez,ezr,h.q.hv.2,h.q.hc,d2x1,uv,h.q.hi,rb,h.q.hL,z0x1,d0x1,d2x0,d1x2,bzero,z0x0]
     ·linarith only[erz,h.q.he.1,h.q.hv.2,h.q.hc,ezr,h.q.hr,d2x0,ut,d2x3,h.q.hL,z0x1,d0x1,h.limit,d1x2,bzero,z0x0]
     ·linarith only[ezr,ez,erz,h.q.hc,h.q.hi,d2x0,un,h.q.he.1,d2x3,h.q.hL,z0x1,d0x1,h.limit,d1x2,bzero,z0x0]
     ·linarith only[ut,ez,ezr,erz,h.q.hc,d2x2,h.q.he.1,d2x0,d2x3,h.q.hL,z0x1,d0x1,d1x2,bzero,z0x0]
     ·linarith only[rb,ez,ezr,h.q.hv.2,h.q.hc,h.limit,un,d2x0,d2x3,h.q.hL,z0x1,d0x1,h.q.hi,d1x2,bzero,z0x0]
     ·linarith only[erz,ez,ezr,h.q.hv.2,h.q.hc,h.limit,un,d2x0,d2x3,h.q.hL,z0x1,d0x1,h.q.hi,d1x2,bzero,z0x0]
   ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[hz.hw,ezr,h.q.hc,erz,h.q.hv.2,um,bone,rb,h.q.hL,z0x1,d0x2,ez,d1x1,bzero,z0x0]
    ·linarith only[hz.hw,ezr,h.q.hc,erz,h.q.hv.2,um,bone,rb,h.q.hL,z0x1,d0x2,ez,d1x2,bzero,z0x0]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d2x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.q.hL,z0x1,d0x1,d1x1,h.pay.floor,z0x0]
     ·linarith only[rb,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d2x1,uv,h.q.hi,h.q.hL,z0x1,d0x1,d2x0,d1x1,bzero,z0x0]
     ·linarith only[d2x3,erz,h.q.he.1,h.q.hv.2,h.q.hc,ezr,h.q.hr,d2x0,ut,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
     ·linarith only[d2x3,ezr,ez,erz,h.q.hc,h.q.hi,d2x0,un,h.q.he.1,h.q.hL,z0x1,d0x1,h.limit,d1x1,bzero,z0x0]
     ·linarith only[d2x3,ut,ez,ezr,erz,h.q.hc,d2x2,h.q.he.1,d2x0,h.q.hL,z0x1,d0x1,d1x1,bzero,z0x0]
     ·linarith only[d2x3,rb,ez,ezr,h.q.hv.2,h.q.hc,h.limit,un,d2x0,h.q.hL,z0x1,d0x1,h.q.hi,d1x1,bzero,z0x0]
     ·linarith only[d2x3,erz,ez,ezr,h.q.hv.2,h.q.hc,h.limit,un,d2x0,h.q.hL,z0x1,d0x1,h.q.hi,d1x1,bzero,z0x0]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩
    ·linarith only[rb,hz.hw,ezr,h.q.hc,erz,h.q.hv.2,um,bone,h.q.hL,z0x1,d0x1,ez,d1x1,bzero,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,uk,d1x2,bzero,z0x0]
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,uk,d1x2,bzero,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,uk,d1x2,bzero,z0x0]
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,uk,d1x2,bzero,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x1,uk,d1x1,bzero,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hi,d1x0,ie,h.q.he.2,h.q.hc,uk,h.pay.pos,bone,h.q.hL,z0x1,d0x1,uv,jetCost,bzero,hg]
    ·linarith only[z0x0,d1x0,ie,h.so,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hi,h.pay.pos,av,bone,h.q.hL,z0x1,d0x1,jetCost,bzero,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d0x0,ie,h.q.hi,h.q.hc,h.b0,d1x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,h.q.he.1,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.q.hL,z0x1,d0x2,jetCost,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.hi,h.q.hc,h.b0,ie,d1x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,h.q.he.1,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.q.hL,z0x1,d0x2,jetCost,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·linarith only[h.pay.pos,h.so,ie,her,h.q.hc,h.b0,h.q.he.1,cm,h.q.hi,bone,d0x1,z0x2,d0x2,um,jetCost,bzero,z0x0]
   ·linarith only[hw,h.pay.floor,ie,her,h.q.hc,av,cm,h.q.hi,uv,bone,h.q.hL,z0x2,d0x1,h.q.he.2,jetCost,bzero,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,her,h.q.hc,bone,cm,uv,h.q.hi,h.q.hL,z0x2,d0x1,h.q.he.2,jetCost,bzero,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,her,h.q.hc,uv,cm,h.q.hi,bone,h.q.hL,z0x1,d0x1,h.q.he.2,jetCost,bzero,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,eSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    obtain ⟨d1x0,d1x1⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d2x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,d1x0,wax1,d0x1,d1x1,lmu,bzero,hg]
    ·linarith only[h.so,hk,h.q.hi,d2x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,d1x0,wax1,d0x1,h.q.he.1,d1x1,lmu,bzero,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d2x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,wax3,d1x0,hg,d0x3,d1x3,bzero,wax1]
    ·linarith only[h.so,hk,h.q.hi,d2x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,wax3,d1x0,hg,d0x3,h.q.he.1,d1x3,bzero,wax1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,hg,d2x0,d0x3,d1x3,lmu,bzero,wax3]
    ·linarith only[h.so,hk,h.q.hi,d1x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,hg,d2x0,d0x3,h.q.he.1,d1x3,lmu,bzero,wax3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,re,h.so,uk,d2x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,d1x2,cm,d0x2,h.q.hr,lmu,bzero,wax2]
    ·have d3x0:=d2x0
     have d4x0:=d2x0
     rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
     ·linarith only[h.so,hk,h.q.hi,h.q.hc,h.b0,h.q.he.1,ie,h.pay.pos,ur,d5x0,d1x2,cm,d0x2,wax0,rv,bzero,wax2]
     ·linarith only[hk,h.q.hs,h.q.he.1,d5x0,h.q.hi,h.q.hc,ie,h.pay.pos,bone,ur,d1x2,cm,d0x2,wax0,rv,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,ie,cm,h.pay.pos,av,bone,y2,hL,y,lmu2,d1x0,y3,bzero,g0x0]
    ·linarith only[cm,hk,d1x0,h.q.ha,d0x0,h.so,h.b0,h.q.he.1,ie,h.q.hi,bone,y,h.pay.pos,h.q.hr,lmu2,y2,av,y3,bzero,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,d0x0,h.q.ha,d1x0,h.so,h.b0,h.q.he.1,ie,h.q.hi,bone,y2,h.pay.pos,lmu,h.q.hr,y,av,y3,bzero,g0x0]
    ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.b0,h.q.he.1,cm,h.pay.pos,bone,y2,rv,y,lmu2,d1x0,ur,y3,bzero,g0x0]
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
  ·have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,eSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    linarith only[hw,h.q.hv.1,bone,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,wax1,wax2,d0x2,d1x2,bzero,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    obtain ⟨d1x0,d1x1⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (230) with d3x0|d3x0
     ·rcases step53 r (460) with d4x0|d4x0
      ·exfalso;linarith only[h.so,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,d4x0,h.b0,hg,wax0]
      ·linarith only[d3x0,h.pay.pos,d2x0,av,h.q.hv.2,h.q.hc,h.b0,wax0,la,hg,high.eq,h.so,h.q.hL,wax1,d0x1,d1x1,bzero,d4x0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith only[d3x0,d4x0,h.so,h.q.hi,cm,h.q.hc,h.b0,wax0,h.pay.pos,h.q.he.1,d2x0,h.q.hL,wax1,d0x1,d1x1,bzero,ie]
      ·rcases step53 r (462) with d5x0|d5x0
       ·exfalso;linarith only[d5x0,h.so,high.eq,d3x0,d4x2,h.q.hv.1,h.b0,wax0,hg,ie]
       ·rcases splitGap53 h.q.hp (by decide) (231) with d6x0|d6x0
        ·linarith only[cm,uv,d4x1,d5x0,h.pay.pos,h.q.hc,h.b0,wax0,h.so,h.q.hi,d2x0,h.q.hL,wax1,d0x1,d6x0,d1x1,bzero]
        ·linarith only[h.q.he.1,d6x0,cm,d4x1,h.q.hi,h.q.hc,h.b0,wax0,uv,h.so,d2x0,h.q.hL,wax1,d0x1,h.pay.pos,d1x1,bzero]
    ·rcases splitGap53 h.q.hp (by decide) (230) with d3x0|d3x0
     ·rcases step53 r (460) with d4x0|d4x0
      ·exfalso;linarith only[high.eq,h.q.hv.2,h.q.ha,d4x0,h.b0,hg,h.so,h.q.hv.1,wax0]
      ·linarith only[d2x0,h.pay.pos,un,bone,h.q.hv.2,h.q.hc,h.b0,wax0,la,hg,high.eq,d3x0,h.q.hL,wax1,d0x1,d1x1,av,d4x0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith only[d2x0,h.so,h.q.hi,bone,h.q.hc,h.b0,wax0,h.pay.pos,h.q.he.1,d3x0,h.q.hL,wax1,d0x1,d4x0,d1x1,cm,ie]
      ·linarith only[h.q.he.1,h.so,high.eq,d4x2,d2x0,h.q.hc,h.b0,wax0,hg,d4x0,uv,h.q.hL,wax1,d0x1,bone,d1x1,h.pay.pos,h.q.hi]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases step53 r (409) with d3x0|d3x0
     ·linarith only[h.b0,high.eq,h.q.hv.1,h.q.ha,h.so,h.q.hc,ie,h.pay.pos,hg,d3x0,av,d2x0,wax1,wax3,d0x3,d1x3,bzero,wax0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 k (307) with d6x0|d6x0
        ·linarith only[h.b0,h.q.hv.1,d4x0,d6x0,d3x0,h.q.hc,ie,cm,h.so,h.pay.pos,d2x0,wax1,wax3,d0x3,d1x3,bzero,wax0]
        ·linarith only[h.q.he.1,d3x0,h.q.hi,d6x0,d4x0,h.q.hc,d5x0,cm,h.pay.pos,d2x0,wax1,wax3,d0x3,d1x3,bzero,wax0]
       ·linarith only[ie,h.so,h.q.hi,d4x0,d5x1,h.pay.pos,h.q.hc,h.b0,d5x0,hg,high.eq,d2x0,wax1,wax3,d0x3,d1x3,bzero,wax0]
      ·rcases step53 r (411) with d5x0|d5x0
       ·linarith only[ie,h.so,um,d4x2,h.q.hv.1,h.q.hc,h.b0,h.pay.pos,hg,d5x0,high.eq,d2x0,wax1,wax3,d0x3,d1x3,bzero,wax0]
       ·linarith only[d5x0,h.q.he.1,d4x1,h.so,h.q.hc,h.b0,h.q.hi,cm,uv,d2x0,wax1,wax3,d0x3,h.pay.pos,d1x3,bzero,wax0]
    ·rcases step53 r (409) with d3x0|d3x0
     ·linarith only[h.b0,high.eq,h.q.hv.1,h.q.ha,h.so,h.q.hc,d2x0,h.pay.pos,hg,bone,av,ie,wax1,wax3,d0x3,d1x3,d3x0,wax0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases step53 k (307) with d6x0|d6x0
        ·linarith only[h.b0,bone,d5x0,d6x0,d3x0,h.q.hc,ie,cm,h.so,d2x0,h.pay.pos,wax1,wax3,d0x3,d1x3,h.q.hv.1,wax0]
        ·linarith only[bone,d3x0,h.q.hi,d6x0,d5x0,h.q.hc,d4x0,cm,d2x0,h.pay.pos,wax1,wax3,d0x3,d1x3,h.q.he.1,wax0]
       ·linarith only[h.so,d2x0,um,d5x2,h.q.hc,h.b0,d4x0,h.q.hi,hg,high.eq,h.pay.pos,wax1,wax3,d0x3,bone,d1x3,h.q.he.1,wax0]
      ·exfalso;linarith only[un,d2x0,d4x4]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases step53 r (358) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (178) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,h.q.he.2,h.q.ha,high.eq,h.b0,hg,d4x0,wax0]
      ·exfalso;linarith only[h.q.hv.1,high.eq,d4x0,hg,h.q.ha,h.so,d3x0,ie,h.b0,wax0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (179) with d6x0|d6x0
        ·linarith only[h.q.hi,h.pay.pos,d4x0,cm,h.q.hc,h.b0,d5x0,d6x0,d3x0,h.so,d2x0,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
        ·rcases step53 k (333) with d7x0|d7x0
         ·linarith only[d7x0,cm,d4x0,h.pay.pos,h.q.hc,h.b0,d6x0,h.so,ie,d2x0,h.q.hL,wax2,d0x2,h.q.hv.1,d1x2,bzero,wax0]
         ·linarith only[cm,d6x0,h.pay.pos,h.q.hi,h.q.hc,d5x0,h.q.he.1,d4x0,d2x0,h.q.hL,wax2,d0x2,d7x0,d1x2,bzero,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (179) with d6x0|d6x0
        ·exfalso;linarith only[h.q.he.2,high.eq,d5x1,d6x0,d5x3,hg,wax0]
        ·linarith only[high.eq,h.pay.floor,uv,d6x0,h.q.hi,g0x0,d5x0,ie,cm,d2x0,h.q.hL,wax2,d0x2,d5x1,d1x2,bzero,wax0]
      ·rcases step53 k (333) with d5x0|d5x0
       ·rcases step53 e (0) with d6x0|d6x0
        ·exfalso;linarith only[high.eq,d6x0,h.q.hv.1,d5x0,h.so,h.b0,d4x2,ie,hg,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (179) with d7x0|d7x0
         ·exfalso;linarith only[high.eq,h.q.he.2,h.b0,d7x0,h.q.hv.1,h.so,d4x2,h.q.hv.2,hg,wax0]
         ·linarith only[d5x0,cm,h.q.hv.1,d6x0,h.q.hc,h.so,h.b0,d7x0,uv,h.pay.pos,d2x0,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
       ·rcases h.fix with d6x0|⟨d6x0,d6x1,d6x2⟩
        ·exfalso;linarith only[d4x1,d6x0]
        ·rcases step53 r (360) with d7x0|d7x0
         ·exfalso;linarith only[d4x2,d7x0,high.eq,d5x0,hg,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (180) with d8x0|d8x0
          ·linarith only[d6x2,d7x0,d5x0,high.eq,h.q.hi,cm,h.q.hc,d8x0,d6x1,uv,wax0,h.q.hL,wax2,d0x2,bone,d1x2,d2x0]
          ·linarith only[d6x2,h.q.hi,high.eq,d8x0,ie,h.q.hc,h.q.he.1,cm,uv,bone,h.q.hL,wax2,d0x2,d5x0,d1x2,d2x0,wax0]
    ·rcases step53 r (358) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (178) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.2,h.so,h.q.he.2,h.q.ha,high.eq,h.b0,hg,d4x0,h.q.hv.1,wax0]
      ·exfalso;linarith only[h.q.hv.1,high.eq,d4x0,hg,h.q.ha,d3x0,ie,h.b0,h.so,wax0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (179) with d6x0|d6x0
        ·linarith only[h.q.hi,h.pay.pos,h.so,bone,h.q.hc,h.b0,d4x0,d6x0,d2x0,d5x0,d3x0,h.q.hL,wax2,d0x2,d1x2,cm,wax0]
        ·rcases step53 k (333) with d7x0|d7x0
         ·linarith only[d7x0,bone,d5x0,h.pay.pos,h.q.hc,h.b0,d6x0,h.so,d2x0,ie,h.q.hL,wax2,d0x2,h.q.hv.1,d1x2,cm,wax0]
         ·linarith only[cm,d6x0,h.pay.pos,h.q.hi,h.q.hc,d4x0,bone,d2x0,d5x0,h.q.he.1,h.q.hL,wax2,d0x2,d7x0,d1x2,wax0]
       ·rcases step53 k (333) with d6x0|d6x0
        ·linarith only[high.eq,ie,d2x0,h.b0,h.q.hv.1,d6x0,h.q.hc,h.so,d5x2,um,h.pay.pos,h.q.hL,wax2,d0x2,bone,d1x2,hg,wax0]
        ·linarith only[high.eq,d2x0,d6x0,d5x2,h.q.hc,d4x0,h.q.hi,hg,um,h.pay.pos,h.q.hL,wax2,d0x2,bone,d1x2,h.q.he.1,wax0]
      ·exfalso;linarith only[d2x0,un,d4x4]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,_⟩:=jetCell
    rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·linarith only[d2x1,av,h.q.he.1,high.w2,lm,g0x0,ie,cm,high.eq,bone,h.q.hi,wax1,wax2,d0x2,d1x2,h.pay.floor,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (170) with d3x0|d3x0
     ·linarith only[d2x3,av,h.q.hv.2,d2x1,lm,h.q.hc,hg,h.q.he.2,d2x0,un,wax1,wax2,d0x2,d3x0,d1x2,bzero,wax0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases step53 p (1679) with d5x0|d5x0
       ·linarith only[d2x3,ie,d4x0,d5x0,high.eq,g0x0,d2x1,cm,d2x0,ut,wax1,wax2,d0x2,d3x0,d1x2,bzero,wax0]
       ·linarith only[high.eq,h.q.he.1,d4x0,d3x0,g0x0,cm,d5x0,h.q.hi,d2x0,ut,wax1,wax2,d0x2,d2x1,d1x2,bzero,wax0]
      ·linarith only[d2x3,h.q.hi,high.w2,d4x0,high.eq,g0x0,ie,cm,uv,d2x0,wax1,wax2,d0x2,d4x1,d1x2,bzero,wax0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·linarith only[d2x3,cm,h.q.ha,lm,g0x0,h.q.hi,d2x1,d3x0,d2x0,ut,wax1,wax2,d0x2,high.eq,d1x2,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,d2x2,high.w2,h.q.he.2,d3x0,d3x1]
    ·linarith only[d2x3,h.q.hi,h.q.he.1,high.eq,lm,g0x0,d2x1,cm,d2x0,ut,wax1,wax2,d0x2,ie,d1x2,bzero,wax0]
    ·linarith only[d2x3,h.q.he.1,cm,d2x1,high.eq,g0x0,h.q.hi,lm,d2x0,ut,wax1,wax2,d0x2,ie,d1x2,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     obtain ⟨d1x0,d1x1⟩:=jetCell
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[d2x1,av,h.q.he.1,high.w2,ie,g0x0,lm,cm,high.eq,bone,h.q.hi,h.q.hL,y7,d0x1,d1x1,h.pay.floor,wax0]
     ·linarith only[d2x3,high.eq,h.q.hi,d2x1,h.q.he.1,g0x0,cm,ie,d2x0,ut,h.q.hL,y7,d0x1,high.w2,d1x1,bzero,wax0]
     ·linarith only[d2x3,h.q.hi,cm,high.w5,high.w2,g0x0,ie,lm,d2x0,ut,h.q.hL,y7,d0x1,high.eq,d1x1,bzero,wax0]
     ·linarith only[d2x3,h.q.hi,h.q.he.1,high.eq,lm,g0x0,d2x1,cm,d2x0,ut,h.q.hL,y7,d0x1,ie,d1x1,bzero,wax0]
     ·linarith only[d2x3,h.q.hi,cm,d2x1,h.q.he.1,g0x0,high.eq,lm,d2x0,ut,h.q.hL,y7,d0x1,ie,d1x1,bzero,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     obtain ⟨d1x0,d1x1⟩:=jetCell
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[d2x1,av,h.q.he.1,high.w2,ie,g0x0,cm,high.eq,lm,bone,h.q.hi,h.q.hL,wax1,d0x1,d1x1,h.pay.floor,ge8]
     ·linarith only[d2x3,high.eq,ie,d2x1,h.q.he.1,g0x0,cm,h.q.hi,high.w2,d2x0,ut,h.q.hL,wax1,d0x1,d1x1,bzero,ge8]
     ·linarith only[d2x3,ie,cm,high.w5,h.q.hi,g0x0,high.w2,lm,d2x0,ut,h.q.hL,wax1,d0x1,high.eq,d1x1,bzero,ge8]
     ·linarith only[d2x3,lm,h.q.he.1,high.eq,d2x1,g0x0,h.q.hi,cm,d2x0,ut,h.q.hL,wax1,d0x1,ie,d1x1,bzero,ge8]
     ·linarith only[d2x3,h.q.hi,cm,d2x1,h.q.he.1,g0x0,high.eq,lm,d2x0,ut,h.q.hL,wax1,d0x1,ie,d1x1,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,g0x1,h.q.hi,lm,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,y3,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,g0x1,h.q.he.1,h.q.hi,lm,high.eq,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,y3,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,h.q.hi,g0x1,lm,h.b0,ie,h.so,h.pay.pos,bone,un,h.q.hL,y,y2,y3,bzero,g0x0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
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
theorem G1024Psi73psidx428a0n0R:JRulesB72 .d .psi 1024 ⟨26443577954621139968,26443577954621139968,-41688030879039714304,7205135687916216824,17833965222114262536,-25039100910030479360,-3814939807791378952,0,22302713175530368532,41688030879039714304,582367968180641792,-6296826438808934912,-11151356587765184266,544445247684809674,1077068777129468216,372844808731503672,0⟩ 953734951947844738 1068670682865979:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 1024≤z ∨ 4*(k-r+w)≤ -3*1024 ∨ (4*(k-r+w)= -2*1024 ∧ 4*1024≤yJ ∧ -4*1024≤yW) ∨ (4*(k-r+w)= -1024 ∧ 2*1024≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d2x0,h.q.hv.1,h.cz,z0x1,z0x2,d0x3,d1x3,bzero]
     ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,h.cz,z0x1,z0x2,d0x3,d1x3,d2x0]
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,z0x1,z0x2,d0x3,d1x4,bzero,d1x3]
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,z0x1,z0x2,d0x4,d1x3,bzero,d0x3]
    ·linarith only[z0x0,re,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,z0x1,z0x2,d0x4,d1x4,bzero,d0x3]
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d2x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.cz,h.q.hL,h.q.hX,d0x1,d1x1,h.pay.floor,z0x0]
     ·linarith only[rb,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d2x1,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hi,d1x1,bzero,z0x0]
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·linarith only[d2x3,ezr,h.q.he.1,erz,h.q.hc,hz.hw,d2x2,d2x0,un,h.cz,h.q.hL,h.q.hX,d0x1,d3x0,d1x1,bzero,z0x0]
      ·linarith only[d3x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,h.q.he.1,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.limit,d1x1,bzero,z0x0]
      ·linarith only[d3x0,un,h.q.hv.2,h.q.hc,ezr,h.limit,d3x1,d2x0,erz,h.cz,h.q.hL,h.q.hX,d0x1,h.q.he.1,d1x1,bzero,z0x0]
      ·linarith only[d3x0,ut,h.q.hv.1,ezr,d2x0,h.q.hc,erz,h.q.he.1,d2x2,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
      ·linarith only[d3x0,h.q.hv.2,h.q.hv.1,un,h.q.hc,h.q.he.1,erz,ezr,d2x0,h.cz,h.q.hL,h.q.hX,d0x1,h.limit,d1x1,bzero,z0x0]
      ·linarith only[d3x0,h.q.hv.2,h.limit,erz,h.q.hv.1,h.q.hc,h.q.he.1,un,d2x0,h.cz,h.q.hL,h.q.hX,d0x1,ezr,d1x1,bzero,z0x0]
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d2x0]
      ·exfalso;linarith only[d2x1,d3x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d2x3,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d5x0,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,erz,h.q.he.1,h.q.hr,h.q.hc,h.limit,h.q.hv.1,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d2x3,d5x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[h.limit,d6x1,erz,h.q.hc,ezr,h.q.hv.2,h.q.he.1,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hr,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,erz,h.q.hc,ezr,h.q.hr,h.q.he.1,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,d2x0,un,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,erz,h.q.he.1,h.q.hv.2,h.q.hc,ezr,h.limit,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hr,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,d2x3,h.q.he.1,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,erz,h.limit,h.q.he.1,h.q.hc,h.q.hv.1,h.q.hv.2,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hr,d1x1,bzero,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[d2x3,vr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,d4x1,d1x1,bzero,z0x0]
      ·linarith only[d2x3,d3x0,erz,ezr,h.q.hc,h.q.hi,d2x0,un,h.q.he.2,h.cz,h.q.hL,h.q.hX,d0x1,ez,d1x1,bzero,z0x0]
     ·linarith only[d2x3,h.q.hv.2,h.q.hv.1,erz,h.q.hc,d2x2,ez,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hr,d1x1,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.noGPay with d4x0|⟨d4x0,d4x1⟩|d4x0
       ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,d4x0,h.q.hv.2,h.b0,az,h.q.hv.1,z0x0]
       ·exfalso;linarith only[d4x0,d2x0]
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d2x3,d2x0,h.q.he.1,ezr,h.q.hc,hz.hw,d5x0,erz,h.q.hr,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,ez,h.q.hv.1,h.q.hc,h.q.he.1,h.q.hr,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,erz,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d5x1,erz,d5x0,h.q.he.1,h.q.hc,h.q.hr,ezr,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x1,erz,h.q.hr,h.q.he.1,h.q.hc,h.limit,ezr,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.q.hr,h.q.hv.1,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,d2x0,un,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.limit,ezr,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,d2x3,h.q.he.1,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.limit,h.q.he.1,h.q.hc,erz,h.q.hv.2,hz.hw,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,d1x1,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases h.noGPay with d4x0|⟨d4x0,d4x1⟩|d4x0
       ·exfalso;linarith only[vw,h.q.he.1,vr,h.q.hv.2,d2x2,d3x0,d4x0,z0x0]
       ·exfalso;linarith only[d4x0,d2x0]
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d5x0,d2x1]
        ·linarith only[d2x3,h.q.hi,ezr,d3x0,h.q.hc,vr,d5x0,un,d2x0,h.cz,h.q.hL,h.q.hX,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x1,h.q.he.1,ez,h.q.hc,vr,h.q.hi,uv,d2x0,h.cz,h.q.hL,h.q.hX,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,ez,vr,h.q.hc,h.q.hi,h.q.hv.2,uv,d2x0,h.cz,h.q.hL,h.q.hX,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,vr,ez,h.q.hv.2,h.q.hc,h.q.hi,d2x3,uv,d2x0,h.cz,h.q.hL,h.q.hX,d0x1,d3x1,d1x1,bzero,z0x0]
        ·linarith only[d5x0,d2x3,ez,h.q.hc,h.q.hi,h.q.he.1,d3x1,uv,d2x0,h.cz,h.q.hL,h.q.hX,d0x1,vr,d1x1,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.noGPay with d4x0|⟨d4x0,d4x1⟩|d4x0
       ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,d4x0,h.q.hv.2,h.b0,az,h.q.hv.1,z0x0]
       ·exfalso;linarith only[d4x0,d2x0]
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d2x3,d2x0,h.q.he.1,ezr,h.q.hc,d5x0,erz,h.q.hr,hz.hw,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,ez,h.q.hv.1,h.q.hc,h.q.he.1,h.q.hr,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,erz,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d2x3,d5x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.2,d1x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,hz.hw,h.q.hr,h.q.hc,erz,h.q.hv.2,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.he.1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d2x3,d2x0,un,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.2,ezr,h.q.hr,h.q.hc,erz,h.limit,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.he.1,d1x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.he.1,d2x3,h.q.hr,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d6x0,d1x1,bzero,z0x0]
         ·linarith only[d6x0,hz.hw,h.limit,h.q.hr,h.q.hc,erz,h.q.hv.2,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.he.1,d1x1,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[d2x3,rb,ez,vr,h.q.hv.2,h.q.hc,h.q.hi,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,d3x1,d1x1,bzero,z0x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d1x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,d2x1,h.q.hL,h.q.hX,d0x1,d1x2,h.pay.floor,z0x0]
     ·linarith only[d1x1,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d2x1,d2x0,ut,rb,h.q.hL,h.q.hX,d0x1,h.q.hi,d1x2,bzero,z0x0]
     ·linarith only[d1x1,erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,d2x0,ut,d2x3,h.q.hL,h.q.hX,d0x1,h.limit,d1x2,bzero,z0x0]
     ·linarith only[d1x1,ezr,ez,erz,h.q.hc,h.q.hi,d2x0,un,h.q.he.2,d2x3,h.q.hL,h.q.hX,d0x1,h.limit,d1x2,bzero,z0x0]
     ·linarith only[d1x1,h.q.hv.2,h.q.hv.1,erz,h.q.hc,d2x2,ez,d2x0,ut,d2x3,h.q.hL,h.q.hX,d0x1,h.q.hr,d1x2,bzero,z0x0]
     ·linarith only[d1x1,rb,ez,ezr,d2x0,h.q.hc,h.limit,uv,h.q.he.1,d2x3,h.q.hL,h.q.hX,d0x1,h.q.hi,d1x2,bzero,z0x0]
     ·linarith only[d1x1,rb,ez,ezr,d2x0,h.q.hc,h.limit,un,h.q.he.1,d2x3,h.q.hL,h.q.hX,d0x1,h.q.hi,d1x2,bzero,z0x0]
   ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[d0x1,hz.hw,ezr,h.q.hc,uv,h.q.hv.2,um,bone,rb,h.q.hL,h.q.hX,d0x2,ez,d1x1,bzero,z0x0]
    ·linarith only[d0x1,hz.hw,ezr,h.q.hc,uv,h.q.hv.2,um,bone,rb,h.q.hL,h.q.hX,d0x2,ez,d1x2,bzero,z0x0]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d2x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.cz,h.q.hL,h.q.hX,d0x1,d1x1,h.pay.floor,z0x0]
     ·linarith only[rb,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d2x1,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hi,d1x1,bzero,z0x0]
     ·linarith only[d2x3,erz,h.q.hv.1,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.limit,d1x1,bzero,z0x0]
     ·linarith only[d2x3,ezr,ez,erz,h.q.hc,h.q.hi,d2x0,un,h.q.he.2,h.cz,h.q.hL,h.q.hX,d0x1,h.limit,d1x1,bzero,z0x0]
     ·linarith only[d2x3,h.q.hv.2,h.q.hv.1,erz,h.q.hc,d2x2,ez,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hr,d1x1,bzero,z0x0]
     ·linarith only[d2x3,rb,ez,ezr,d2x0,h.q.hc,h.limit,uv,h.q.he.1,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hi,d1x1,bzero,z0x0]
     ·linarith only[d2x3,rb,ez,ezr,d2x0,h.q.hc,h.limit,un,h.q.he.1,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hi,d1x1,bzero,z0x0]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1⟩
    ·linarith only[rb,hz.hw,ezr,h.q.hc,uv,h.q.hv.2,um,bone,h.cz,h.q.hL,h.q.hX,d0x1,ez,d1x1,bzero,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.cz,h.q.hL,d0x1,d0x2,kz,d1x2,bzero,z0x0]
    ·linarith only[d1x1,ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,d0x1,d0x2,kz,d1x2,bzero,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[d0x1,ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,d1x1,d0x2,kz,d1x2,bzero,z0x0]
    ·linarith only[d0x1,ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.q.hL,h.q.hX,d0x2,kz,d1x2,bzero,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·have jetCostZ:=pickZero73_4 (by decide) z0x0 jetCost
    try simp only[JSpec72,dSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·rcases cashZ with d2x0|d2x0|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·rcases splitGap53 h.q.hp (by decide) (255) with d5x0|d5x0
        ·exfalso;linarith only[kwz,d5x0,h.q.hv.1,ez,d0x0]
        ·rcases splitMultiple53 hb0 (by decide) (-3) with d6x0|d6x0
         ·linarith only[h.q.he.2,d2x0,ut,h.q.hc,h.q.hi,h.q.hK,h.pay.pos,d4x0,d3x0,kwz,h.q.hL,h.q.hX,d0x1,d1x1,bzero,d6x0]
         ·rcases h.zeros60 with ⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩
          ·exfalso;linarith only[d7x0,d4x0]
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
           ·linarith only[d4x0,ay,d2x0,d3x0,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,d7x1,ut,d5x0,h.q.hL,h.q.hX,d0x1,d8x0,d1x1,bzero,d6x0]
           ·rcases step53 k (0) with d9x0|d9x0
            ·linarith only[h.so,d9x0,d2x0,d3x0,h.q.hc,h.b0,d5x0,ez,h.pay.pos,d4x0,ut,h.q.hL,h.q.hX,d0x1,d1x1,bzero,d6x0]
            ·linarith only[d3x0,ez,d2x0,h.q.hi,h.q.hc,d9x0,h.pay.pos,d4x0,ut,d5x0,h.q.hL,h.q.hX,d0x1,d1x1,bzero]
          ·linarith only[ez,h.q.hi,h.so,d2x0,h.q.hc,h.b0,d7x2,h.pay.floor,d4x0,ut,d7x1,h.q.hL,h.q.hX,d0x1,h.q.he.2,d1x1,bzero,d0x0]
          ·linarith only[d7x3,ez,h.so,d2x0,h.q.hc,h.b0,d7x2,h.q.hi,d4x0,ut,d7x1,h.q.hL,h.q.hX,d0x1,h.q.he.2,d1x1,bzero,d0x0]
          ·linarith only[ez,h.q.hi,h.so,d2x0,h.q.hc,h.b0,d7x2,h.pay.floor,d4x0,ut,d7x1,h.q.hL,h.q.hX,d0x1,h.q.he.2,d1x1,bzero,d0x0]
          ·linarith only[h.q.he.2,d3x0,h.so,d2x0,h.q.hc,h.b0,d7x3,d7x2,d4x0,ut,d7x1,h.q.hL,h.q.hX,d0x1,ez,d1x1,bzero,d0x0]
          ·linarith only[h.q.he.2,h.q.hi,h.so,d2x0,h.q.hc,h.b0,d7x3,d7x2,d4x0,ut,d7x1,h.q.hL,h.q.hX,d0x1,ez,d1x1,bzero,d0x0]
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.q.hp (by decide) (255) with d6x0|d6x0
         ·exfalso;linarith only[kwz,h.q.hv.1,d6x0,ez,d0x0]
         ·rcases splitGap53 h.modT (by decide) (0) with d7x0|d7x0
          ·exfalso;linarith only[d4x0,d5x0,d7x0]
          ·rcases splitMultiple53 hb0 (by decide) (-3) with d8x0|d8x0
           ·linarith only[d3x0,h.q.he.2,d2x0,h.q.hc,h.q.hi,d7x0,h.pay.pos,bone,kwz,h.q.hL,h.q.hX,d0x1,h.q.hK,d1x1,un,d8x0]
           ·linarith only[d7x0,un,d2x0,d3x0,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,bone,d6x0,h.q.hL,h.q.hX,d0x1,h.q.he.2,d1x1,d8x0]
        ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
         ·exfalso;linarith only[d4x0,d6x0]
         ·rcases splitGap53 h.q.hp (by decide) (255) with d7x0|d7x0
          ·exfalso;linarith only[kwz,h.q.hv.1,ez,d7x0,d0x0]
          ·linarith only[h.q.he.2,d6x1,d7x0,d2x0,h.q.hi,h.q.hc,d5x4,bone,av,d3x0,h.q.hL,h.q.hX,d0x1,d5x0,d1x1,bzero,d0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[d4x0,ez,d2x0,h.q.hi,h.q.hc,h.b0,h.so,h.pay.pos,uv,d3x4,h.q.hL,h.q.hX,d0x1,d3x0,d1x1,bzero,d0x0]
       ·linarith only[uv,ez,d2x0,h.q.hi,h.q.hc,kz,d4x1,h.pay.pos,d3x0,d3x4,h.q.hL,h.q.hX,d0x1,d1x1,bzero,d0x0]
     ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d0x1,kz,d1x1,bzero,d2x0]
     ·linarith only[ez,kwz,h.q.hc,h.q.hi,uk,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d2x2,kz,d0x0,bzero,d2x1]
     ·exfalso;linarith only[d2x0,d0x0]
     ·exfalso;linarith only[d2x0,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hi,d1x0,ie,h.q.he.2,h.q.hc,uk,h.pay.pos,bone,h.cz,h.q.hL,h.q.hX,d0x1,uv,jetCost,bzero,hg]
    ·linarith only[z0x0,d1x0,ie,h.so,h.q.hi,h.q.hc,h.b0,h.q.he.1,av,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,d0x1,jetCost,bzero,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,ie,h.q.hi,h.q.hc,h.b0,d1x0,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d0x2,h.q.he.1,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,d0x2,jetCost,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.hi,h.q.hc,h.b0,ie,d1x0,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d0x2,h.q.he.1,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,d0x2,jetCost,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.pay.pos,h.so,d1x0,ie,h.q.hi,h.q.hc,h.b0,hg,uv,bone,h.cz,d0x1,h.q.hX,d0x2,h.q.he.1,jetCost,bzero,d0x0]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[h.pay.pos,h.so,d1x0,av,ie,h.q.hi,h.q.hc,h.b0,h.q.he.1,hg,d2x0,un,h.cz,d0x1,h.q.hX,d0x2,jetCost,bzero,d0x0]
     ·linarith only[d2x0,h.so,d1x0,bone,ie,h.q.hi,h.q.hc,h.b0,h.q.he.1,hg,un,h.pay.pos,h.cz,d0x1,h.q.hX,d0x2,jetCost,av,d0x0]
   ·linarith only[hw,h.pay.floor,ie,her,h.q.hc,uv,cm,h.q.hi,av,bone,h.cz,h.q.hL,h.q.hX,d0x1,um,jetCost,bzero,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,uv,her,h.q.hc,bone,cm,av,h.q.hi,h.cz,h.q.hL,h.q.hX,d0x1,um,jetCost,bzero,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,uv,her,h.q.hc,av,cm,h.q.hi,bone,h.cz,h.q.hL,h.q.hX,d0x1,um,jetCost,bzero,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    obtain ⟨d1x0,d1x1⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d2x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,h.cz,d1x0,hX,d0x1,hg,lmu,bzero,d1x1]
    ·linarith only[h.so,hk,h.q.hi,d2x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.cz,d1x0,hX,d0x1,h.q.he.1,hg,lmu,bzero,d1x1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d2x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,h.cz,d1x0,d1x3,d0x3,hg,xmu,bzero,wax1]
    ·linarith only[h.so,hk,h.q.hi,d2x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.cz,d1x0,d1x3,d0x3,h.q.he.1,hg,xmu,bzero,wax1]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,h.cz,d1x3,d2x0,xmu,d0x3,hg,lmu,bzero]
    ·linarith only[h.so,hk,h.q.hi,d1x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.cz,d1x3,d2x0,xmu,d0x3,h.q.he.1,hg,lmu,bzero]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases nu with d2x0|d2x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d2x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,h.cz,h.q.hr,d1x2,d0x2,xmu,hg,lmu,bzero]
    ·have d3x0:=d2x0
     have d4x0:=d2x0
     rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
     ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
      ·linarith only[hk,h.q.hs,h.q.he.1,d6x0,h.q.hc,h.q.hr,h.q.hi,h.pay.pos,d5x0,h.cz,wax1,d1x2,d0x2,wax0,ur,cm,bzero]
      ·have vr:=hv d6x0
       linarith only[h.so,hk,uv,h.q.hc,h.b0,h.q.hi,ie,h.pay.pos,d6x0,d5x0,h.cz,wax1,d1x2,d0x2,wax0,rv,cm,bzero]
     ·linarith only[hk,h.q.hs,h.q.he.1,d5x0,h.q.hi,h.q.hc,ie,h.pay.pos,bone,un,h.cz,wax1,d1x2,d0x2,wax0,rv,cm]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,ie,cm,h.pay.pos,av,bone,h.cz,y2,hX,hL,lmu2,y3,bzero,g0x0]
   ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.b0,cm,h.pay.pos,uv,bone,h.cz,y2,rv,xmu2,lmu2,ur,y3,bzero,g0x0]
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
  ·have fresh73:4*(k-r+w)≤2*1024 ∨ 4*(k-r+w)=3*1024 ∧ -3*1024≤yW ∨ 4*1024≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl g0x0
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    linarith only[hw,h.q.hv.1,bone,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,h.cz,wax1,h.q.hX,d0x2,d1x2,bzero,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    obtain ⟨d1x0,d1x1⟩:=jetCell
    rcases fresh73 with d2x0|⟨d2x0,d2x1⟩|d2x0
    ·exfalso;linarith only[d2x0,wax0]
    ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·rcases step53 r (921) with d4x0|d4x0
      ·linarith only[ie,high.eq,d4x0,h.q.ha,h.so,h.q.hc,h.b0,h.pay.pos,hg,h.q.hv.1,av,d3x0,h.cz,h.q.hL,h.q.hX,d2x1,wax0,bzero,d1x1]
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·rcases step53 k (563) with d7x0|d7x0
         ·linarith only[h.pay.pos,h.q.hv.1,h.so,d5x0,d7x0,d4x0,h.q.hc,h.b0,ie,cm,d3x0,h.cz,h.q.hL,h.q.hX,d2x1,wax0,bzero,d1x1]
         ·linarith only[h.pay.pos,d4x0,h.q.hi,d3x0,wax0,h.q.hc,d7x0,d6x0,cm,d5x0,h.cz,h.q.hL,h.q.hX,d2x1,ie,bzero,d1x1]
        ·linarith only[d6x0,h.so,h.pay.pos,d5x0,h.q.hi,wax0,h.q.hc,h.b0,d6x1,hg,high.eq,d3x0,h.cz,h.q.hL,h.q.hX,d2x1,ie,bzero,d1x1]
       ·rcases step53 r (923) with d6x0|d6x0
        ·linarith only[h.pay.pos,h.so,d6x0,um,ie,h.q.hc,h.b0,wax0,d5x2,hg,high.eq,d3x0,h.cz,h.q.hL,h.q.hX,d2x1,h.q.hv.1,bzero,d1x1]
        ·linarith only[cm,d6x0,uv,d5x1,h.q.hi,h.q.hc,h.b0,wax0,h.so,h.q.he.1,d3x0,h.cz,h.q.hL,h.q.hX,d2x1,h.pay.pos,bzero,d1x1]
     ·rcases step53 r (921) with d4x0|d4x0
      ·linarith only[d3x0,high.eq,bone,h.q.ha,h.so,h.q.hc,h.b0,h.pay.pos,hg,h.q.hv.1,un,ie,h.cz,h.q.hL,h.q.hX,d2x1,wax0,d4x0,d1x1]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 k (563) with d6x0|d6x0
        ·linarith only[d3x0,bone,h.so,un,d6x0,d4x0,h.q.hc,h.b0,ie,cm,h.pay.pos,h.cz,h.q.hL,h.q.hX,d2x1,wax0,h.q.hv.1,d1x1]
        ·linarith only[d3x0,d4x0,h.q.hi,d6x0,wax0,h.q.hc,un,d5x0,cm,bone,h.cz,h.q.hL,h.q.hX,d2x1,ie,h.pay.pos,d1x1]
       ·exfalso;linarith only[d3x0,un,d5x4]
    ·exfalso;linarith only[wax0,d2x0]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,ie,h.pay.pos,d1x3,av,bone,un,h.cz,wax1,wax2,d0x3,hg,bzero,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (358) with d3x0|d3x0
     ·rcases step53 r (716) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.1,d4x0,h.q.hv.2,h.q.ha,high.eq,h.b0,hg,h.so,wax0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·linarith only[d4x0,high.eq,h.pay.pos,d6x0,la,h.q.hc,h.b0,d5x0,d3x0,hg,av,d2x0,h.cz,h.q.hL,wax1,d0x2,d1x2,bzero,wax0]
        ·exfalso;linarith only[high.eq,h.so,d6x2,d3x0,h.b0,h.q.hv.1,h.q.hv.2,hg,h.q.he.2,wax0]
       ·exfalso;linarith only[h.q.he.2,high.eq,d5x1,d3x0,d5x3,hg,wax0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·linarith only[cm,h.q.hc,ie,h.b0,d3x0,h.pay.pos,h.q.he.1,h.q.hi,h.so,d2x0,h.cz,h.q.hL,wax1,d0x2,d4x0,d1x2,bzero,wax0]
      ·rcases step53 r (718) with d5x0|d5x0
       ·exfalso;linarith only[high.eq,h.so,hg,d4x2,h.b0,d3x0,d5x0,h.q.hv.1,ie,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (359) with d6x0|d6x0
        ·linarith only[h.q.hi,h.so,d5x0,h.q.hc,h.b0,h.pay.pos,cm,uv,d4x1,d2x0,h.cz,h.q.hL,wax1,d0x2,d6x0,d1x2,bzero,wax0]
        ·linarith only[d6x0,d4x1,h.q.he.1,h.q.hc,h.b0,cm,h.so,h.q.hi,uv,d2x0,h.cz,h.q.hL,wax1,d0x2,h.pay.pos,d1x2,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (358) with d3x0|d3x0
     ·rcases step53 r (716) with d4x0|d4x0
      ·exfalso;linarith only[d4x0,h.q.hv.2,h.q.ha,high.eq,h.b0,hg,h.so,h.q.hv.1,wax0]
      ·linarith only[la,high.eq,d4x0,bone,av,h.q.hc,h.b0,h.q.hv.2,hg,d2x0,un,h.pay.pos,h.cz,h.q.hL,wax1,d0x2,d1x2,d3x0,wax0]
     ·linarith only[bone,h.q.hc,ie,h.b0,d3x0,h.pay.pos,un,d2x0,h.q.he.1,h.q.hi,h.cz,h.q.hL,wax1,d0x2,h.so,d1x2,cm,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,_⟩:=jetCell
    rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·linarith only[d2x1,av,h.q.he.1,high.w2,lm,g0x0,ie,cm,high.eq,bone,h.q.hi,h.cz,wax1,h.q.hX,d0x2,d1x2,h.pay.floor,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (341) with d3x0|d3x0
     ·rcases step53 r (682) with d4x0|d4x0
      ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,d2x1,d4x0,lm,hg,high.eq,h.q.ha]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 p (3358) with d6x0|d6x0
        ·exfalso;linarith only[d2x3,high.eq,h.q.hv.2,h.q.hv.1,g0x0,d2x1,h.q.he.2,d6x0,d3x0,wax0]
        ·rcases step53 k (853) with d7x0|d7x0
         ·linarith only[high.eq,d3x0,d7x0,h.q.hv.2,d4x0,g0x0,cm,d6x0,d2x2,d2x0,ut,h.cz,wax1,h.q.hX,d0x2,d1x2,bzero,wax0]
         ·linarith only[d2x3,d3x0,h.q.hi,av,h.q.he.2,hg,h.q.hc,d7x0,high.eq,d2x0,un,h.cz,wax1,h.q.hX,d0x2,d1x2,bzero,wax0]
       ·exfalso;linarith only[high.eq,d5x0,d5x1,high.w2,hg,h.q.hv.2,d3x0,h.q.he.2]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exfalso;linarith only[d2x0,d5x0]
       ·linarith only[d2x3,ie,h.q.he.1,h.q.hi,high.eq,g0x0,cm,d3x0,d2x0,ut,h.cz,wax1,h.q.hX,d0x2,d5x0,d1x2,bzero,wax0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·exfalso;linarith only[d5x1,ay,d6x0]
        ·rcases step53 p (3389) with d7x0|d7x0
         ·linarith only[d5x3,ie,d4x0,d7x0,d3x0,high.eq,g0x0,d2x1,cm,d2x0,ut,h.cz,wax1,h.q.hX,d0x2,d1x2,bzero,wax0]
         ·linarith only[d2x1,high.eq,d4x0,h.q.he.1,h.q.hc,d5x1,d7x0,h.q.hi,d2x0,ut,h.cz,wax1,h.q.hX,d0x2,cm,d1x2,bzero,wax0]
       ·linarith only[d5x3,d4x0,d2x1,high.eq,cm,g0x0,h.q.hi,d5x2,d2x0,ut,h.cz,wax1,h.q.hX,d0x2,d3x0,d1x2,bzero,wax0]
      ·linarith only[d2x3,ie,d4x0,high.eq,g0x0,h.q.hi,cm,d3x0,uv,d2x0,h.cz,wax1,h.q.hX,d0x2,d4x1,d1x2,bzero,wax0]
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 k (853) with d4x0|d4x0
      ·exfalso;linarith only[lm,d3x0,g0x0,h.q.he.2,d2x1,d4x0,high.eq,wax0]
      ·linarith only[d2x3,high.eq,d2x2,cm,h.q.hc,d4x0,d2x1,d3x0,d2x0,ut,h.cz,wax1,h.q.hX,d0x2,h.q.hi,d1x2,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,d2x2,high.w2,h.q.he.2,d3x0,d3x1]
    ·linarith only[d2x3,h.q.hv.1,h.q.he.1,high.eq,lm,g0x0,d2x1,cm,d2x0,ut,h.cz,wax1,h.q.hX,d0x2,ie,d1x2,bzero,wax0]
    ·linarith only[d2x3,h.q.he.1,cm,d2x1,high.eq,g0x0,h.q.hv.1,lm,d2x0,ut,h.cz,wax1,h.q.hX,d0x2,ie,d1x2,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     obtain ⟨d1x0,d1x1⟩:=jetCell
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[d2x1,av,h.q.he.1,high.w2,ie,g0x0,lm,cm,high.eq,bone,h.q.hi,h.cz,h.q.hL,h.q.hX,d0x1,d1x1,h.pay.floor,wax0]
     ·linarith only[d2x3,high.eq,h.q.hi,d2x1,h.q.he.1,g0x0,cm,h.q.hv.1,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,high.w2,d1x1,bzero,wax0]
     ·linarith only[d2x3,h.q.hi,cm,high.w5,high.w2,g0x0,ie,h.q.he.2,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,high.eq,d1x1,bzero,wax0]
     ·linarith only[d2x3,h.q.hv.1,h.q.he.1,high.eq,lm,g0x0,d2x1,cm,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,ie,d1x1,bzero,wax0]
     ·linarith only[d2x3,h.q.hv.1,cm,d2x1,h.q.he.1,g0x0,high.eq,lm,d2x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,ie,d1x1,bzero,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     obtain ⟨d1x0,d1x1⟩:=jetCell
     linarith only[ge8,h.pay.floor,lm,bone,h.q.hi,av,h.q.hc,ie,cm,high.w2,h.q.he.1,high.eq,h.cz,h.q.hL,h.q.hX,d0x1,d1x1,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,g0x1,h.q.hi,lm,h.b0,ie,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,g0x1,h.q.he.1,h.q.hi,lm,high.eq,h.b0,ie,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,h.q.hi,g0x1,lm,h.b0,ie,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,y2,y3,bzero,g0x0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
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
theorem G512Psi73psidx379a0n0R:JRulesB72 .d .psi 512 ⟨4279889914084550028414976,4279889914084550028414976,-8131472760951527726947840,1173013299619163034768860,2892723080856600828705060,-4065736380475763863473920,-618781055201823494767140,0,3631879165400346510547960,8131472760951527726947840,94867431400450510445824,-1136971012827388666968960,-1815939582700173255273980,88436309346890356900007,178315433738815620569195,58168754980725176948830,0⟩ 154695263800455873691785 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 512≤z ∨ 4*(k-r+w)≤ -3*512 ∨ (4*(k-r+w)= -2*512 ∧ 4*512≤yJ ∧ -4*512≤yW) ∨ (4*(k-r+w)= -512 ∧ 2*512≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d1x0,h.cz,z0x1,z0x2,d0x3,bzero]
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,h.cz,z0x1,z0x2,d0x3,d1x0]
   ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,z0x1,z0x2,d0x4,bzero,d0x3]
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[d1x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.cz,h.q.hL,h.q.hX,d0x1,h.pay.floor,z0x0]
    ·linarith only[rb,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d1x1,uv,h.q.hi,h.cz,h.q.hL,h.q.hX,d0x1,d1x0,bzero,z0x0]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[d1x3,ezr,h.q.he.1,erz,h.q.hc,hz.hw,d1x2,d1x0,un,h.cz,h.q.hL,h.q.hX,d0x1,d2x0,bzero,z0x0]
     ·linarith only[d2x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,h.q.he.1,d1x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.limit,bzero,z0x0]
     ·linarith only[d2x0,erz,h.q.hv.2,h.q.hc,d1x0,h.limit,d2x1,ezr,un,h.cz,h.q.hL,h.q.hX,d0x1,h.q.he.1,bzero,z0x0]
     ·linarith only[d2x0,ut,h.q.hv.1,ezr,d1x2,h.q.hc,erz,h.q.he.1,d1x0,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.2,bzero,z0x0]
     ·linarith only[d2x0,h.q.hv.2,erz,un,h.q.hc,h.q.he.1,h.q.hv.1,ezr,d1x0,h.cz,h.q.hL,h.q.hX,d0x1,h.limit,bzero,z0x0]
     ·linarith only[d2x0,h.q.hv.2,h.limit,erz,h.q.hc,h.q.he.1,h.q.hv.1,un,d1x0,h.cz,h.q.hL,h.q.hX,d0x1,ezr,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d1x3,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d4x0,d1x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,h.limit,h.q.hv.1,d1x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.2,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d1x3,d4x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d1x0,un,h.cz,h.q.hL,h.q.hX,d0x1,d5x0,bzero,z0x0]
        ·linarith only[h.limit,d5x1,erz,h.q.hc,ezr,h.q.hv.2,h.q.he.1,d1x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hr,bzero,z0x0]
       ·linarith only[d1x3,d4x0,erz,h.q.hc,ezr,h.q.hr,h.q.he.1,d1x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.2,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d1x3,d1x0,un,h.cz,h.q.hL,h.q.hX,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,erz,h.q.he.1,h.q.hv.2,h.q.hc,ezr,h.limit,d1x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hr,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.hr,d1x3,h.q.he.1,h.q.hc,ezr,erz,d1x0,un,h.cz,h.q.hL,h.q.hX,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,erz,h.limit,h.q.he.1,h.q.hc,ezr,h.q.hv.2,d1x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hr,bzero,z0x0]
      ·linarith only[d1x3,d3x0,erz,re,h.q.hc,d2x0,h.q.he.2,d1x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hi,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[d1x3,vr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,d1x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,d2x1,bzero,z0x0]
    ·linarith only[d1x3,h.q.hv.2,ezr,erz,h.q.hc,d1x2,d1x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,d3x0,h.q.hv.2,h.b0,az,h.q.hv.1,z0x0]
      ·exfalso;linarith only[d3x0,d1x0]
      ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d1x3,d1x0,h.q.he.1,ezr,h.q.hc,hz.hw,d4x0,erz,h.q.hr,h.cz,h.q.hL,h.q.hX,d0x1,d5x0,bzero,z0x0]
        ·linarith only[h.limit,d5x0,ez,h.q.hv.1,h.q.hc,h.q.he.1,h.q.hr,d1x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,erz,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d4x1,erz,d4x0,h.q.he.1,h.q.hc,h.q.hr,ezr,d1x0,un,h.cz,h.q.hL,h.q.hX,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x1,erz,h.q.hr,h.q.he.1,h.q.hc,h.limit,ezr,d1x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.2,bzero,z0x0]
       ·linarith only[d1x3,d4x0,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.q.hr,d2x0,d1x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d1x3,d1x0,un,h.cz,h.q.hL,h.q.hX,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.limit,d2x0,d1x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.hr,d1x3,h.q.he.1,h.q.hc,ezr,erz,d1x0,un,h.cz,h.q.hL,h.q.hX,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,h.limit,h.q.he.1,h.q.hc,erz,h.q.hv.2,ezr,d1x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exfalso;linarith only[vw,vr,h.q.hv.2,d1x2,d2x0,h.q.he.1,d3x0,z0x0]
      ·exfalso;linarith only[d3x0,d1x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d4x0,d1x1]
       ·linarith only[d1x3,h.q.hi,d2x0,ezr,h.q.hc,vr,d4x0,un,d1x0,h.cz,h.q.hL,h.q.hX,d0x1,d2x1,bzero,z0x0]
       ·linarith only[d1x3,d4x1,h.q.he.1,ez,h.q.hc,vr,h.q.hi,uv,d1x0,h.cz,h.q.hL,h.q.hX,d0x1,d2x1,bzero,z0x0]
       ·linarith only[d1x3,d4x0,ez,vr,h.q.hc,h.q.hi,h.q.hv.2,uv,d1x0,h.cz,h.q.hL,h.q.hX,d0x1,d2x1,bzero,z0x0]
       ·linarith only[d4x0,vr,ez,h.q.hv.2,h.q.hc,h.q.hi,d1x3,uv,d1x0,h.cz,h.q.hL,h.q.hX,d0x1,d2x1,bzero,z0x0]
       ·linarith only[d4x0,d1x3,ez,h.q.hc,h.q.hi,h.q.hv.2,d2x1,uv,d1x0,h.cz,h.q.hL,h.q.hX,d0x1,vr,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,d3x0,h.q.hv.2,h.b0,az,h.q.hv.1,z0x0]
      ·exfalso;linarith only[d3x0,d1x0]
      ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d1x3,d1x0,h.q.he.1,ezr,h.q.hc,d4x0,erz,h.q.hr,hz.hw,h.cz,h.q.hL,h.q.hX,d0x1,d5x0,bzero,z0x0]
        ·linarith only[h.limit,d5x0,ez,h.q.hv.1,h.q.hc,h.q.he.1,h.q.hr,d1x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,erz,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d1x3,d4x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d1x0,un,h.cz,h.q.hL,h.q.hX,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,ezr,erz,d1x0,h.q.hv.1,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.2,bzero,z0x0]
       ·linarith only[d1x3,d4x0,d2x0,h.q.hr,h.q.hc,erz,h.q.hv.2,d1x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.he.1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d1x3,d1x0,un,h.cz,h.q.hL,h.q.hX,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,d2x0,h.q.hr,h.q.hc,erz,h.limit,d1x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.he.1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.he.1,d1x3,h.q.hr,h.q.hc,ezr,erz,d1x0,un,h.cz,h.q.hL,h.q.hX,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,d2x0,h.limit,h.q.hr,h.q.hc,erz,h.q.hv.2,d1x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.he.1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[d1x3,rb,ut,vr,h.q.hv.2,h.q.hc,h.q.hi,d1x0,ez,h.cz,h.q.hL,h.q.hX,d0x1,d2x1,bzero,z0x0]
   ·linarith only[d0x1,hz.hw,ezr,h.q.hc,erz,h.q.hv.2,um,bone,rb,h.q.hL,h.q.hX,d0x2,ez,bzero,z0x0]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[d1x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.cz,h.q.hL,h.q.hX,d0x1,h.pay.floor,z0x0]
    ·linarith only[rb,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d1x1,uv,h.q.hi,h.cz,h.q.hL,h.q.hX,d0x1,d1x0,bzero,z0x0]
    ·linarith only[d1x3,erz,h.q.he.1,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,d1x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.limit,bzero,z0x0]
    ·linarith only[d1x3,ezr,ez,erz,h.q.hc,h.q.hi,d1x0,un,h.q.he.1,h.cz,h.q.hL,h.q.hX,d0x1,h.limit,bzero,z0x0]
    ·linarith only[d1x3,h.q.hv.2,ezr,erz,h.q.hc,d1x2,d1x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hv.1,bzero,z0x0]
    ·linarith only[d1x3,rb,ez,ezr,d1x0,h.q.hc,h.limit,uv,h.q.he.1,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hi,bzero,z0x0]
    ·linarith only[d1x3,rb,ez,ezr,h.q.hv.2,h.q.hc,h.limit,un,d1x0,h.cz,h.q.hL,h.q.hX,d0x1,h.q.hi,bzero,z0x0]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[rb,hz.hw,ezr,h.q.hc,erz,h.q.hv.2,um,bone,h.cz,h.q.hL,h.q.hX,d0x1,ez,bzero,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.cz,h.q.hL,d0x1,d0x2,uk,bzero,z0x0]
   ·linarith only[d0x1,ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.q.hL,h.q.hX,d0x2,uk,bzero,z0x0]
   ·rcases cashZ with d1x0|d1x0|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·rcases splitGap53 h.q.hp (by decide) (127) with d4x0|d4x0
       ·exfalso;linarith only[kwz,d4x0,h.q.hv.1,ez,d0x0]
       ·rcases splitMultiple53 hb0 (by decide) (-3) with d5x0|d5x0
        ·linarith only[h.q.he.2,d1x0,ut,h.q.hc,h.q.hi,h.q.hK,h.pay.pos,d3x0,d2x0,kwz,h.q.hL,h.q.hX,d0x1,bzero,d5x0]
        ·linarith only[d3x0,d1x0,d2x0,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,ut,d4x0,h.q.hL,h.q.hX,d0x1,h.q.he.2,bzero,d5x0]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (127) with d5x0|d5x0
        ·exfalso;linarith only[kwz,h.q.hv.1,d5x0,ez,d0x0]
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exfalso;linarith only[d3x0,d4x0,d6x0]
         ·rcases splitMultiple53 hb0 (by decide) (-3) with d7x0|d7x0
          ·linarith only[d2x0,h.q.he.2,d1x0,h.q.hc,h.q.hi,d6x0,h.pay.pos,bone,kwz,h.q.hL,h.q.hX,d0x1,h.q.hK,un,d7x0]
          ·linarith only[d6x0,un,d1x0,d2x0,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,bone,d5x0,h.q.hL,h.q.hX,d0x1,h.q.he.2,d7x0]
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exfalso;linarith only[d3x0,d5x0]
        ·rcases splitGap53 h.q.hp (by decide) (127) with d6x0|d6x0
         ·exfalso;linarith only[kwz,h.q.hv.1,ez,d6x0,d0x0]
         ·linarith only[h.q.he.2,d5x1,d6x0,d1x0,h.q.hi,h.q.hc,d4x4,bone,av,d2x0,h.q.hL,h.q.hX,d0x1,d4x0,bzero,d0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,ut,ez,d1x0,h.q.hi,h.q.hc,h.b0,h.so,h.pay.pos,d2x0,d2x4,h.q.hL,h.q.hX,d0x1,bzero,d0x0]
      ·rcases splitGap53 h.q.hp (by decide) (128) with d4x0|d4x0
       ·exfalso;linarith only[d2x0,d3x1,ve,d4x0,d0x0]
       ·linarith only[ez,ut,d1x0,h.q.hi,h.q.hc,d2x0,h.pay.pos,d2x4,d4x0,h.q.hL,h.q.hX,d0x1,bzero,kz]
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d0x1,uk,bzero,d1x0]
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d1x2,uk,d0x0,bzero]
    ·exfalso;linarith only[d1x0,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hi,d1x0,ie,h.q.he.2,h.q.hc,uk,h.pay.pos,bone,h.cz,h.q.hL,h.q.hX,d0x1,uv,bzero,hg]
    ·linarith only[z0x0,d1x0,ie,h.so,h.q.hi,h.q.hc,h.b0,h.q.he.1,av,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,d0x1,bzero,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,ie,h.q.hi,h.q.hc,h.b0,d1x0,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d0x2,h.q.he.1,bzero,hg]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,d0x2,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.hi,h.q.hc,h.b0,ie,d1x0,h.pay.pos,uv,bone,h.cz,h.q.hL,h.q.hX,d0x2,h.q.he.1,bzero,hg]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,d0x2,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.pay.pos,h.so,d1x0,ie,h.q.hi,h.q.hc,h.b0,hg,uv,bone,h.cz,d0x1,h.q.hX,d0x2,h.q.he.1,bzero,d0x0]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[h.pay.pos,h.so,d1x0,av,ie,h.q.hi,h.q.hc,h.b0,h.q.he.1,hg,d2x0,un,h.cz,d0x1,h.q.hX,d0x2,bzero,d0x0]
     ·linarith only[d2x0,h.so,d1x0,bone,ie,h.q.hi,h.q.hc,h.b0,h.q.he.1,hg,un,h.pay.pos,h.cz,d0x1,h.q.hX,d0x2,av,d0x0]
   ·linarith only[hw,h.pay.floor,ie,her,h.q.hc,uv,cm,h.q.hi,av,bone,h.cz,h.q.hL,h.q.hX,d0x1,um,bzero,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,uv,her,h.q.hc,bone,cm,av,h.q.hi,h.cz,h.q.hL,h.q.hX,d0x1,um,bzero,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,uv,her,h.q.hc,av,cm,h.q.hi,bone,h.cz,h.q.hL,h.q.hX,d0x1,um,bzero,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,h.cz,d0x0,hX,d0x1,lmu,bzero,hg]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·have d3x0:=d1x0
      linarith only[h.so,hk,h.q.hi,d1x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.cz,d0x0,hX,d0x1,lmu,h.q.he.1,bzero,hg]
     ·have d3x0:=d1x0
      exfalso;linarith only[d2x1,d0x0,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,h.cz,d0x0,hg,d0x3,xmu,bzero,wax1]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.so,hk,h.q.hi,d1x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.cz,lmu,cm,d0x3,h.q.he.1,xmu,bzero,d2x0]
     ·have d3x0:=d1x0
      exfalso;linarith only[d2x1,d0x0,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,h.cz,hg,d1x0,xmu,d0x3,lmu,bzero]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.so,hk,h.q.hi,d2x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.cz,cm,d1x0,xmu,d0x3,h.q.he.1,lmu,bzero]
     ·have d3x0:=d1x0
      exfalso;linarith only[d2x1,d0x0,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,h.cz,h.q.hr,hg,d0x2,xmu,lmu,bzero]
    ·have d2x0:=d1x0
     have d3x0:=d1x0
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
     ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
      ·linarith only[hk,h.q.hs,h.q.he.1,d6x0,h.q.hc,h.q.hr,h.q.hi,h.pay.pos,d5x0,h.cz,wax1,d0x2,wax0,ur,cm,bzero]
      ·have vr:=hv d6x0
       linarith only[h.so,hk,uv,h.q.hc,h.b0,h.q.hi,ie,h.pay.pos,d6x0,d5x0,h.cz,wax1,d0x2,wax0,rv,cm,bzero]
     ·linarith only[hk,h.q.hs,h.q.he.1,d5x0,h.q.hi,h.q.hc,un,ie,h.pay.pos,bone,h.cz,wax1,d0x2,wax0,rv,cm]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,ie,cm,h.pay.pos,av,bone,h.cz,y2,hX,hL,lmu2,bzero,g0x0]
   ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.b0,cm,h.pay.pos,uv,bone,h.cz,y2,rv,xmu2,lmu2,ur,bzero,g0x0]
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
  ·have fresh73:4*(k-r+w)≤2*512 ∨ 4*(k-r+w)=3*512 ∧ -3*512≤yW ∨ 4*512≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl g0x0
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[hw,h.q.hv.1,bone,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,h.cz,wax1,h.q.hX,d0x2,bzero,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases fresh73 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[d1x0,wax0]
    ·obtain ⟨d2x0,d2x1⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (230) with d4x0|d4x0
      ·rcases step53 r (460) with d5x0|d5x0
       ·exfalso;linarith only[h.so,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,d5x0,h.b0,hg,wax0]
       ·linarith only[d4x0,h.pay.pos,d3x0,av,h.q.hv.2,h.q.hc,h.b0,wax0,la,hg,high.eq,h.so,h.cz,h.q.hL,h.q.hX,d1x1,d5x0,bzero]
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·linarith only[d4x0,d5x0,h.so,h.q.hi,cm,h.q.hc,h.b0,wax0,h.pay.pos,h.q.he.1,d3x0,h.cz,h.q.hL,h.q.hX,d1x1,ie,bzero]
       ·rcases step53 r (462) with d6x0|d6x0
        ·exfalso;linarith only[d6x0,h.so,high.eq,d4x0,d5x2,h.q.hv.1,h.b0,wax0,hg,ie]
        ·rcases splitGap53 h.q.hp (by decide) (231) with d7x0|d7x0
         ·linarith only[cm,uv,d5x1,d6x0,h.pay.pos,h.q.hc,h.b0,wax0,h.so,h.q.hi,d3x0,h.cz,h.q.hL,h.q.hX,d1x1,d7x0,bzero]
         ·linarith only[h.q.he.1,d7x0,cm,d5x1,h.q.hi,h.q.hc,h.b0,wax0,uv,h.so,d3x0,h.cz,h.q.hL,h.q.hX,d1x1,h.pay.pos,bzero]
     ·rcases splitGap53 h.q.hp (by decide) (230) with d4x0|d4x0
      ·rcases step53 r (460) with d5x0|d5x0
       ·exfalso;linarith only[high.eq,h.q.hv.2,h.q.ha,d5x0,h.b0,hg,h.so,wax0,h.q.hv.1]
       ·linarith only[d3x0,h.pay.pos,un,bone,h.q.hv.2,h.q.hc,h.b0,wax0,la,hg,high.eq,d4x0,h.cz,h.q.hL,h.q.hX,d1x1,d5x0,av]
      ·linarith only[d3x0,un,h.q.hi,bone,h.q.hc,h.b0,wax0,h.pay.pos,h.q.he.1,d4x0,h.cz,h.q.hL,h.q.hX,d1x1,h.so,ie,cm]
    ·exfalso;linarith only[wax0,d1x0]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,ie,h.pay.pos,hg,av,bone,un,h.cz,wax1,wax2,d0x3,bzero,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·rcases step53 r (358) with d2x0|d2x0
     ·rcases splitGap53 h.q.hp (by decide) (178) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,h.q.he.2,h.q.ha,high.eq,h.b0,hg,d3x0,wax0]
      ·exfalso;linarith only[h.q.hv.1,high.eq,d3x0,hg,h.q.ha,h.so,d2x0,ie,h.b0,wax0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (179) with d5x0|d5x0
        ·linarith only[h.q.hi,h.pay.pos,d3x0,cm,h.q.hc,h.b0,d4x0,d5x0,d2x0,h.so,d1x0,h.cz,h.q.hL,wax1,d0x2,bzero,wax0]
        ·rcases step53 k (333) with d6x0|d6x0
         ·linarith only[d6x0,cm,d3x0,h.pay.pos,h.q.hc,h.b0,d5x0,h.so,ie,d1x0,h.cz,h.q.hL,wax1,d0x2,h.q.hv.1,bzero,wax0]
         ·linarith only[cm,d5x0,h.pay.pos,h.q.hi,h.q.hc,d4x0,h.q.he.1,d3x0,d1x0,h.cz,h.q.hL,wax1,d0x2,d6x0,bzero,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (179) with d5x0|d5x0
        ·exfalso;linarith only[h.q.he.2,high.eq,d4x1,d5x0,d4x3,hg,wax0]
        ·linarith only[high.eq,h.pay.floor,uv,d5x0,h.q.hi,g0x0,d4x0,ie,cm,d1x0,h.cz,h.q.hL,wax1,d0x2,d4x1,bzero,wax0]
      ·rcases step53 k (333) with d4x0|d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exfalso;linarith only[high.eq,d5x0,h.q.hv.1,d4x0,h.so,h.b0,d3x2,ie,hg,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (179) with d6x0|d6x0
         ·exfalso;linarith only[high.eq,h.q.he.2,h.b0,d6x0,h.q.hv.1,h.so,d3x2,h.q.hv.2,hg,wax0]
         ·linarith only[d4x0,cm,h.q.hv.1,d5x0,h.q.hc,h.so,h.b0,d6x0,uv,h.pay.pos,d1x0,h.cz,h.q.hL,wax1,d0x2,bzero,wax0]
       ·rcases h.fix with d5x0|⟨d5x0,d5x1,d5x2⟩
        ·exfalso;linarith only[d3x1,d5x0]
        ·rcases step53 r (360) with d6x0|d6x0
         ·exfalso;linarith only[d3x2,d6x0,high.eq,d4x0,hg,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (180) with d7x0|d7x0
          ·linarith only[d5x2,d6x0,d4x0,high.eq,h.q.hi,cm,h.q.hc,d7x0,d5x1,uv,wax0,h.cz,h.q.hL,wax1,d0x2,bone,d1x0]
          ·linarith only[d5x2,h.q.hi,high.eq,d7x0,ie,h.q.hc,h.q.he.1,cm,uv,bone,h.cz,h.q.hL,wax1,d0x2,d4x0,d1x0,wax0]
    ·rcases step53 r (358) with d2x0|d2x0
     ·rcases splitGap53 h.q.hp (by decide) (178) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.2,h.so,h.q.he.2,h.q.ha,high.eq,h.b0,hg,d3x0,h.q.hv.1,wax0]
      ·exfalso;linarith only[h.q.hv.1,high.eq,d3x0,hg,h.q.ha,d2x0,ie,h.b0,h.so,wax0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (179) with d4x0|d4x0
       ·linarith only[h.q.hi,h.pay.pos,h.so,bone,h.q.hc,h.b0,d3x0,d4x0,d1x0,un,d2x0,h.cz,h.q.hL,wax1,d0x2,cm,wax0]
       ·rcases step53 k (333) with d5x0|d5x0
        ·linarith only[d5x0,bone,un,h.pay.pos,h.q.hc,h.b0,d4x0,h.so,d1x0,ie,h.cz,h.q.hL,wax1,d0x2,h.q.hv.1,cm,wax0]
        ·linarith only[cm,d4x0,un,h.pay.pos,h.q.hi,h.q.hc,d3x0,bone,d1x0,h.q.he.1,h.cz,h.q.hL,wax1,d0x2,d5x0,wax0]
      ·exfalso;linarith only[d1x0,un,d3x4]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[d1x1,av,h.q.he.1,high.w2,lm,g0x0,ie,cm,high.eq,bone,h.q.hi,h.cz,wax1,h.q.hX,d0x2,h.pay.floor,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
     ·linarith only[d1x3,av,h.q.hv.2,d1x1,lm,h.q.hc,hg,h.q.he.2,d1x0,un,h.cz,wax1,h.q.hX,d0x2,d2x0,bzero,wax0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 p (1679) with d4x0|d4x0
       ·linarith only[d1x3,ie,d3x0,d4x0,high.eq,g0x0,d1x1,cm,d1x0,ut,h.cz,wax1,h.q.hX,d0x2,d2x0,bzero,wax0]
       ·linarith only[high.eq,h.q.he.1,d3x0,d2x0,h.q.hc,cm,d4x0,h.q.hi,d1x0,ut,h.cz,wax1,h.q.hX,d0x2,d1x1,bzero,wax0]
      ·linarith only[d1x3,h.q.hi,high.w2,d3x0,high.eq,g0x0,ie,cm,uv,d1x0,h.cz,wax1,h.q.hX,d0x2,d3x1,bzero,wax0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[d1x3,cm,h.q.ha,lm,g0x0,h.q.hi,d1x1,d2x0,d1x0,ut,h.cz,wax1,h.q.hX,d0x2,high.eq,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,d1x2,high.w2,h.q.he.2,d2x0,d2x1]
    ·linarith only[d1x3,h.q.hi,h.q.he.1,high.eq,lm,g0x0,d1x1,cm,d1x0,ut,h.cz,wax1,h.q.hX,d0x2,ie,bzero,wax0]
    ·linarith only[d1x3,h.q.he.1,cm,d1x1,high.eq,g0x0,h.q.hi,lm,d1x0,ut,h.cz,wax1,h.q.hX,d0x2,ie,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[d1x1,av,h.q.he.1,high.w2,ie,g0x0,lm,cm,high.eq,bone,h.q.hi,h.cz,h.q.hL,h.q.hX,d0x1,h.pay.floor,wax0]
     ·linarith only[d1x3,high.eq,h.q.hi,d1x1,h.q.he.1,g0x0,cm,ie,d1x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,high.w2,bzero,wax0]
     ·linarith only[d1x3,h.q.hi,cm,high.w5,high.w2,g0x0,ie,h.q.he.2,d1x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,high.eq,bzero,wax0]
     ·linarith only[d1x3,h.q.hi,h.q.he.1,high.eq,lm,g0x0,d1x1,cm,d1x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,ie,bzero,wax0]
     ·linarith only[d1x3,h.q.hi,cm,d1x1,h.q.he.1,g0x0,high.eq,lm,d1x0,ut,h.cz,h.q.hL,h.q.hX,d0x1,ie,bzero,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     linarith only[ge8,h.pay.floor,lm,bone,h.q.hi,av,h.q.hc,ie,cm,high.w2,h.q.he.1,high.eq,h.cz,h.q.hL,h.q.hX,d0x1,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,g0x1,h.q.hi,lm,h.b0,ie,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,y2,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,g0x1,h.q.he.1,h.q.hi,lm,high.eq,h.b0,ie,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,y2,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,h.q.hi,g0x1,lm,h.b0,ie,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,h.q.hX,y2,bzero,g0x0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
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
theorem G64Psi73psidx324a0n0sb:JRulesB72 .d .psi 64 ⟨14210304514094272,14210304514094272,-26900121659765760,3679290976020772,9770769853862108,-13450060829882880,-2550133327802076,0,587182646959143,20670697355942912,312696972289536,-3610318263030016,-5570197364169601,124203848546260,520028178567196,0,37235037978033⟩ 525828218016420 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 64≤z ∨ 4*(k-r+w)≤ -3*64 ∨ (4*(k-r+w)= -2*64 ∧ 4*64≤yJ ∧ -4*64≤yW) ∨ (4*(k-r+w)= -64 ∧ 2*64≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d1x0,h.cz,z0x1,z0x3,d0x3,bzero]
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,h.cz,z0x1,z0x3,d0x3,d1x0]
   ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,z0x1,z0x3,d0x4,bzero,d0x3]
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hv.1,ez,az,hz.hw,h.q.hc,d1x0,h.q.hv.2,h.pay.pos,um,bone,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
    ·linarith only[d1x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.cz,h.q.hL,z0x1,d0x1,h.pay.floor,z0x0]
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exfalso;linarith only[d3x0,d2x0]
      ·linarith only[d1x0,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d3x1,un,d2x0,h.cz,h.q.hL,z0x1,d0x1,h.q.hi,bzero,z0x0]
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d4x0,d3x1]
       ·linarith only[d3x3,ezr,h.q.he.1,erz,h.q.hc,hz.hw,d3x2,d2x0,un,h.cz,h.q.hL,z0x1,d0x1,d4x0,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,h.q.he.1,d2x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,un,h.limit,d4x1,ezr,d2x0,h.cz,h.q.hL,z0x1,d0x1,h.q.he.1,bzero,z0x0]
       ·linarith only[d4x0,ut,h.q.hv.1,ezr,d3x2,h.q.hc,erz,h.q.he.1,d2x0,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,un,h.q.hc,h.q.he.1,h.q.hv.1,erz,ezr,d2x0,h.cz,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.limit,erz,h.q.hc,h.q.he.1,h.q.hv.1,un,d2x0,h.cz,h.q.hL,z0x1,d0x1,ezr,bzero,z0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero66 with d5x0|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d3x1,d5x0]
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d6x0,d2x0]
         ·exfalso;linarith only[d3x1,d6x0]
         ·rcases h.zero67 with d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exfalso;linarith only[d7x0,d2x0]
          ·exfalso;linarith only[d7x0,d3x1]
          ·linarith only[d3x3,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d7x0,d2x0,h.q.hv.1,h.cz,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
          ·linarith only[d3x3,d7x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,un,h.cz,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
          ·linarith only[d3x3,d7x0,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,un,h.cz,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
          ·linarith only[d7x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d3x3,d2x0,un,h.cz,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
          ·linarith only[d7x0,h.q.hr,d3x3,h.q.he.1,h.q.hc,ezr,erz,d2x0,un,h.cz,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.1,h.q.hr,h.q.he.1,h.q.hc,erz,h.limit,d2x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
         ·linarith only[h.limit,d6x1,h.q.hr,h.q.hv.2,h.q.hc,ezr,erz,d2x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.he.1,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,d3x3,h.q.hc,ezr,h.q.hr,erz,d2x0,h.q.hv.1,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
         ·linarith only[d6x0,erz,h.q.hv.2,h.q.hc,ezr,h.limit,h.q.he.1,d2x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,h.limit,erz,h.q.hc,ezr,h.q.hv.2,d2x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
        ·linarith only[d3x3,d5x0,h.q.he.2,erz,h.q.hc,d4x0,h.q.hi,d2x0,ut,h.cz,h.q.hL,z0x1,d0x1,re,bzero,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[d3x3,vr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,uv,d2x0,h.cz,h.q.hL,z0x1,d0x1,d4x1,bzero,z0x0]
      ·linarith only[d3x3,h.q.hv.2,ezr,erz,h.q.hc,d3x2,d2x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.1,bzero,z0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.neg hz with d5x0|⟨d5x0,d5x1⟩
        ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d6x0,alignedPay⟩|⟨⟨d6x0,d6x1⟩,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d3x3,ezr,ut,h.q.he.1,h.q.hc,d6x0,h.q.hr,d2x0,erz,h.cz,h.q.hL,z0x1,d0x1,d7x0,bzero,z0x0]
          ·linarith only[h.limit,d7x0,h.q.hv.1,ez,h.q.hc,h.q.he.1,h.q.hr,d2x0,ut,h.cz,h.q.hL,z0x1,d0x1,erz,bzero,z0x0]
         ·rcases alignedPay with d7x0|⟨d7x0,d7x1⟩
          ·linarith only[d6x1,h.q.hr,d6x0,h.q.he.1,h.q.hc,ezr,erz,d2x0,un,h.cz,h.q.hL,z0x1,d0x1,d7x0,bzero,z0x0]
          ·linarith only[d7x1,h.limit,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
         ·linarith only[d3x3,d6x0,h.q.he.1,d4x0,h.q.hc,erz,h.q.hr,d2x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d6x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d3x3,d2x0,un,h.cz,h.q.hL,z0x1,d0x1,d7x0,bzero,z0x0]
          ·linarith only[d7x0,d4x0,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.limit,d2x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d6x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d3x3,d2x0,un,h.cz,h.q.hL,z0x1,d0x1,d7x0,bzero,z0x0]
          ·linarith only[d7x0,ezr,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.limit,d2x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exfalso;linarith only[d2x0,d6x0]
         ·exfalso;linarith only[d6x0,d3x1]
         ·linarith only[h.limit,d2x0,h.q.hi,re,ut,h.q.hc,d4x0,d6x0,h.q.hr,d5x0,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
         ·linarith only[re,d6x1,h.q.he.1,h.limit,h.q.hc,d5x0,h.q.hi,d4x0,d2x0,ut,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
         ·linarith only[re,d6x0,h.q.he.1,d5x0,h.q.hc,av,h.q.hi,d4x0,d2x0,un,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,h.q.hi,d5x0,h.q.hc,h.limit,re,d4x0,d2x0,ut,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.he.1,h.q.hi,d5x0,h.q.hc,h.limit,re,d4x0,d2x0,ut,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[d3x3,d1x0,ez,h.q.hv.2,h.q.hc,h.q.hi,vr,uv,d2x0,h.cz,h.q.hL,z0x1,d0x1,d4x1,bzero,z0x0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.alignedZero73 d3x0 d3x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d3x3,erz,ut,h.q.hr,h.q.hc,d5x0,ezr,d2x0,h.q.he.1,h.cz,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
         ·linarith only[h.limit,d6x0,h.q.hv.1,ez,h.q.hc,h.q.he.1,h.q.hr,d2x0,ut,h.cz,h.q.hL,z0x1,d0x1,erz,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d3x3,d5x1,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d2x0,un,h.cz,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
         ·linarith only[d6x1,h.limit,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
        ·linarith only[d3x3,d5x0,h.q.he.1,ezr,h.q.hc,erz,h.q.hv.2,d2x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d3x3,d2x0,un,h.cz,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.2,h.q.he.1,d4x0,h.q.hc,erz,h.limit,d2x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d3x3,d2x0,un,h.cz,h.q.hL,z0x1,d0x1,d6x0,bzero,z0x0]
         ·linarith only[d6x0,h.q.hv.2,h.q.hr,ezr,h.q.hc,erz,h.limit,d2x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.he.1,bzero,z0x0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        linarith only[d3x3,d1x0,ez,h.q.hv.2,h.q.hc,h.q.hi,vr,uv,d2x0,h.cz,h.q.hL,z0x1,d0x1,d4x1,bzero,z0x0]
     ·linarith only[d2x2,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,h.cz,h.q.hL,z0x1,d0x1,ezr,d1x0,z0x0]
   ·linarith only[d0x1,hz.hw,ez,az,h.pay.floor,h.q.hc,erz,h.q.hv.2,ezr,bone,rb,h.q.hL,z0x1,d0x2,bzero,z0x0]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[hz.hw,h.q.he.1,az,d1x0,h.b0,h.q.hv.1,h.q.hv.2,h.so,z0x0]
    ·linarith only[d1x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.cz,h.q.hL,z0x1,d0x1,h.pay.floor,z0x0]
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·linarith only[d2x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,h.cz,h.q.hL,z0x1,d0x1,ezr,d1x0,z0x0]
     ·linarith only[d1x0,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d2x1,un,d2x0,h.cz,h.q.hL,z0x1,d0x1,h.q.hi,bzero,z0x0]
     ·linarith only[d2x3,erz,h.q.he.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d2x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hr,bzero,z0x0]
     ·linarith only[d2x3,ezr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,un,d2x0,h.cz,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
     ·linarith only[d2x3,h.q.hv.2,ezr,erz,h.q.hc,d2x2,d2x0,ut,h.cz,h.q.hL,z0x1,d0x1,h.q.hv.1,bzero,z0x0]
     ·linarith only[d2x3,d1x0,ez,h.q.hi,h.q.hc,ezr,h.q.hv.2,un,d2x0,h.cz,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
     ·linarith only[d2x3,d1x0,ez,h.q.hi,h.q.hc,ezr,h.q.hv.2,un,d2x0,h.cz,h.q.hL,z0x1,d0x1,h.limit,bzero,z0x0]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[rb,hz.hw,ez,ezr,h.q.hc,erz,h.q.hv.2,um,bone,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.cz,h.q.hL,z0x1,d0x2,uk,bzero,z0x0]
   ·linarith only[d0x1,ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.q.hL,z0x1,d0x2,uk,bzero,z0x0]
   ·rcases cashZ with d1x0|d1x0|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
       ·exfalso;linarith only[kwz,d4x0,h.q.hv.1,ez,d0x0]
       ·rcases splitMultiple53 hb0 (by decide) (-3) with d5x0|d5x0
        ·linarith only[h.q.he.2,d1x0,ut,h.q.hc,h.q.hi,h.q.hK,h.pay.pos,d3x0,d2x0,kwz,h.q.hL,z0x1,d0x1,bzero,d5x0]
        ·rcases h.zeros60 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
         ·exfalso;linarith only[d6x0,d3x0]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
          ·linarith only[d3x0,ay,d1x0,d2x0,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,d6x1,ut,d4x0,h.q.hL,z0x1,d0x1,d7x0,bzero,d5x0]
          ·rcases step53 k (0) with d8x0|d8x0
           ·linarith only[h.so,d8x0,d1x0,d2x0,h.q.hc,h.b0,d4x0,ez,h.pay.pos,d3x0,ut,h.q.hL,z0x1,d0x1,bzero,d5x0]
           ·linarith only[d2x0,ez,d1x0,h.q.hi,h.q.hc,d8x0,h.pay.pos,d3x0,ut,d4x0,h.q.hL,z0x1,d0x1,bzero]
         ·linarith only[ez,h.q.hi,h.so,d1x0,h.q.hc,h.b0,d6x2,h.pay.floor,d2x0,d3x0,ut,d6x1,h.q.hL,z0x1,d0x1,bzero,d0x0]
         ·linarith only[d6x3,ez,h.so,d1x0,h.q.hc,h.b0,d6x2,h.q.he.2,d3x0,ut,d6x1,h.q.hL,z0x1,d0x1,d2x0,bzero,d0x0]
         ·linarith only[ez,h.q.hi,h.so,d1x0,h.q.hc,h.b0,d6x2,h.pay.floor,d2x0,d3x0,ut,d6x1,h.q.hL,z0x1,d0x1,bzero,d0x0]
         ·linarith only[h.q.he.2,d2x0,h.so,d1x0,h.q.hc,h.b0,d6x3,d6x2,d3x0,ut,d6x1,h.q.hL,z0x1,d0x1,ez,bzero,d0x0]
         ·linarith only[h.q.he.2,h.q.hi,h.so,d1x0,h.q.hc,h.b0,d6x3,d6x2,d3x0,ut,d6x1,h.q.hL,z0x1,d0x1,ez,bzero,d0x0]
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (15) with d5x0|d5x0
        ·exfalso;linarith only[kwz,h.q.hv.1,d5x0,ez,d0x0]
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exfalso;linarith only[d3x0,d4x0,d6x0]
         ·rcases splitMultiple53 hb0 (by decide) (-3) with d7x0|d7x0
          ·linarith only[d2x0,h.q.he.2,d1x0,h.q.hc,h.q.hi,d6x0,h.pay.pos,bone,kwz,h.q.hL,z0x1,d0x1,h.q.hK,un,d7x0]
          ·linarith only[d6x0,un,d1x0,d2x0,h.q.hc,h.b0,h.so,h.q.hi,h.pay.pos,bone,d5x0,h.q.hL,z0x1,d0x1,h.q.he.2,d7x0]
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exfalso;linarith only[d3x0,d5x0]
        ·rcases splitGap53 h.q.hp (by decide) (15) with d6x0|d6x0
         ·exfalso;linarith only[kwz,h.q.hv.1,ez,d6x0,d0x0]
         ·linarith only[h.q.he.2,d5x1,d6x0,d1x0,h.q.hi,h.q.hc,d4x4,bone,av,d2x0,h.q.hL,z0x1,d0x1,d4x0,bzero,d0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[d3x0,ut,ez,d1x0,h.q.hi,h.q.hc,h.b0,h.so,h.pay.pos,d2x0,d2x4,h.q.hL,z0x1,d0x1,bzero,d0x0]
      ·rcases splitGap53 h.q.hp (by decide) (16) with d4x0|d4x0
       ·exfalso;linarith only[d2x0,d3x1,ve,d4x0,d0x0]
       ·linarith only[ez,ut,d1x0,h.q.hi,h.q.hc,d2x0,h.pay.pos,d2x4,d4x0,h.q.hL,z0x1,d0x1,bzero,kz]
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.cz,h.q.hL,z0x1,d0x1,uk,bzero,d1x0]
    ·linarith only[ez,kwz,h.q.hc,h.q.hi,kz,h.pay.pos,uv,bone,h.cz,h.q.hL,z0x1,d1x2,uk,d0x0,bzero]
    ·exfalso;linarith only[d1x0,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hi,d1x0,ie,h.q.hK,h.q.hc,h.q.he.2,h.pay.pos,bone,h.cz,h.q.hL,z0x1,d0x1,uv,bzero,hg]
    ·linarith only[z0x0,d1x0,ie,h.so,h.q.hi,h.q.hc,h.b0,h.q.he.1,av,h.pay.pos,bone,un,h.cz,h.q.hL,z0x1,d0x1,bzero,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,ie,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d1x0,h.pay.pos,uv,bone,h.cz,h.q.hL,z0x1,d0x2,bzero,hg]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.cz,h.q.hL,z0x1,d0x2,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,d1x0,h.pay.pos,uv,bone,h.cz,h.q.hL,z0x1,d0x2,bzero,hg]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d1x0,h.pay.pos,bone,un,h.cz,h.q.hL,z0x1,d0x2,bzero,hg]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.pay.pos,h.so,d1x0,ie,h.q.hi,h.q.hc,h.b0,hg,h.q.hv.2,uv,bone,h.cz,d0x1,z0x2,d0x2,bzero,d0x0]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[h.pay.pos,h.so,d1x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,hg,d2x0,un,h.cz,d0x1,z0x2,d0x2,bzero,d0x0]
     ·linarith only[d2x0,h.so,d1x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,bone,hg,un,h.pay.pos,h.cz,d0x1,z0x2,d0x2,av,d0x0]
   ·linarith only[hw,h.pay.floor,ie,h.q.he.2,her,gr,av,cm,h.q.hi,uv,bone,h.cz,h.q.hL,z0x2,d0x1,bzero,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,bone,cm,uv,h.q.hi,h.cz,h.q.hL,z0x2,d0x1,bzero,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,av,h.q.he.2,her,gr,uv,cm,h.q.hi,bone,h.cz,h.q.hL,z0x1,d0x1,bzero,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.he.1,h.so,h.q.hi,d1x0,h.q.hc,h.b0,ie,av,h.pay.pos,bone,un,h.cz,d0x0,wax1,d0x1,lmu,bzero,hg]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·have d3x0:=d1x0
      linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.cz,d0x0,wax1,d0x1,lmu,bzero,hg]
     ·have d3x0:=d1x0
      linarith only[h.so,d2x0,h.q.hv.2,h.q.hi,hk,h.q.hc,h.b0,h.pay.pos,uv,bone,h.cz,ie,wax1,d0x1,d0x0,d3x0,bzero,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.he.1,h.so,h.q.hi,h.q.hc,h.b0,ie,av,h.pay.pos,bone,un,h.cz,wax3,d0x0,hg,d0x3,d2x0,bzero,wax1]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·have d3x0:=d1x0
      linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.cz,wax3,d0x0,hg,d0x3,d3x0,bzero,wax1]
     ·have d3x0:=d1x0
      linarith only[h.so,h.q.hv.2,h.q.hi,hk,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.cz,wax3,d0x0,hg,d0x3,d2x0,d3x0,bzero]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.he.1,h.so,h.q.hi,d0x0,h.q.hc,h.b0,ie,av,h.pay.pos,bone,un,h.cz,hg,d1x0,d0x3,lmu,bzero,wax3]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,g0x0,h.b0,ie,h.pay.pos,uv,bone,h.cz,cm,d1x0,d0x3,lmu,bzero,wax3]
     ·have d3x0:=d1x0
      linarith only[h.so,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,h.cz,hg,hk,d0x3,d2x0,d3x0,bzero,wax3]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,re,h.so,h.q.hi,d1x0,g0x0,h.b0,ie,av,h.pay.pos,bone,ue,h.cz,rv,cm,d0x2,lmu,bzero,wax2]
    ·have d2x0:=d1x0
     have d3x0:=d1x0
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
      ·linarith only[hk,h.q.hs,h.q.he.1,d5x0,g0x0,h.q.hr,h.q.hi,h.pay.pos,d6x0,h.cz,d0x2,wax0,ur,cm,bzero,wax2]
      ·linarith only[hk,h.q.hs,h.q.he.1,d6x0,d5x0,g0x0,h.q.hi,h.pay.pos,bone,un,h.cz,d0x2,wax0,h.q.hr,cm,wax2]
     ·have vr:=hv d5x0
      linarith only[h.so,hk,g0x0,h.b0,h.q.hi,ie,h.pay.pos,uv,d5x4,h.cz,d0x2,wax0,rv,d5x0,cm,bzero,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[hk,h.q.he.1,h.so,h.q.hi,d0x0,av,h.b0,ie,cm,h.pay.pos,bone,un,h.cz,y2,y,hL,lmu3,d2x0,d1x0,bzero,g0x0]
     ·linarith only[cm,hk,d2x0,h.q.he.1,d0x0,h.so,h.b0,un,ie,bone,h.cz,y,h.q.hi,h.pay.pos,lmu3,lmu,y2,av,d1x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,d1x0,h.q.he.1,d0x0,h.so,h.b0,h.q.ha,ie,rv,bone,h.cz,y2,h.q.hi,lmu3,h.pay.pos,y,av,d2x0,bzero,g0x0]
     ·linarith only[cm,hk,ur,d1x0,d0x0,h.so,h.b0,uv,ie,rv,bone,h.cz,y2,h.q.hi,h.pay.pos,y,d2x0,av,lmu3,bzero,g0x0]
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,d0x0,h.q.he.1,d1x0,h.so,h.b0,un,ie,bone,h.cz,h.pay.pos,h.q.hi,lmu2,y,y2,d2x0,av,lmu3,bzero,g0x0]
     ·linarith only[cm,hk,d0x0,h.q.he.1,d1x0,h.so,h.b0,un,ie,bone,h.cz,y,h.q.hi,h.pay.pos,lmu2,lmu3,y2,av,d2x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,h.q.he.1,d2x0,h.so,h.b0,h.q.ha,ie,rv,bone,h.cz,y2,h.q.hi,lmu,h.pay.pos,y,av,d1x0,bzero,g0x0]
     ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.b0,cm,h.pay.pos,ur,bone,h.cz,y2,rv,y,lmu3,d2x0,uv,d1x0,bzero,g0x0]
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
  ·have fresh73:4*(k-r+w)≤2*64 ∨ 4*(k-r+w)=3*64 ∧ -3*64≤yW ∨ 4*64≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl g0x0
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[hw,av,un,bone,ie,h.so,h.q.hc,h.b0,h.q.hv.1,hg,high.eq,h.pay.pos,h.cz,wax1,wax2,d0x2,bzero,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases fresh73 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exfalso;linarith only[d1x0,wax0]
    ·linarith only[ie,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,hg,h.pay.pos,bone,un,h.cz,h.q.hL,wax1,d1x1,bzero,wax0]
    ·exfalso;linarith only[wax0,d1x0]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[ie,high.eq,h.b0,h.so,h.q.he.1,h.q.hi,h.q.hc,av,h.pay.pos,hg,bone,un,h.cz,wax1,wax3,d0x3,bzero,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (22) with d2x0|d2x0
     ·rcases step53 r (44) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,d3x0,h.q.ha,high.eq,h.b0,hg,wax0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·linarith only[d3x0,high.eq,h.pay.pos,d5x0,la,h.q.hc,h.b0,d4x0,d2x0,hg,av,d1x0,h.cz,h.q.hL,wax2,d0x2,bzero,wax0]
        ·exfalso;linarith only[h.q.he.2,high.eq,h.so,d5x2,h.q.hv.1,h.b0,hg,d2x0,h.q.hv.2,wax0]
       ·exfalso;linarith only[h.q.he.2,high.eq,d4x1,d4x3,hg,d2x0,wax0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[h.q.he.1,d2x0,cm,d3x0,d4x0,g0x0,h.b0,h.pay.pos,h.q.hi,d1x0,h.cz,h.q.hL,wax2,d0x2,h.so,bzero,wax0]
       ·linarith only[high.eq,d2x0,d4x1,h.q.hi,g0x0,ie,cm,h.pay.pos,d1x0,h.cz,h.q.hL,wax2,d0x2,d3x0,bzero,wax0]
      ·rcases step53 r (46) with d4x0|d4x0
       ·exfalso;linarith only[h.b0,high.eq,h.so,d3x2,ie,d4x0,d2x0,h.q.hv.1,hg,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (23) with d5x0|d5x0
        ·linarith only[h.pay.pos,d3x1,h.so,d4x0,g0x0,uv,cm,h.q.hi,h.b0,d1x0,h.cz,h.q.hL,wax2,d0x2,d5x0,bzero,wax0]
        ·linarith only[d5x0,d3x1,uv,cm,g0x0,h.q.hi,h.q.he.1,h.so,h.b0,d1x0,h.cz,h.q.hL,wax2,d0x2,h.pay.pos,bzero,wax0]
    ·rcases splitGap53 h.q.hp (by decide) (22) with d2x0|d2x0
     ·rcases step53 r (44) with d3x0|d3x0
      ·exfalso;linarith only[h.q.hv.2,h.q.hv.1,h.so,h.q.ha,high.eq,hg,h.b0,d3x0,wax0]
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[d3x0,high.eq,h.pay.pos,h.q.ha,la,h.q.hc,h.b0,d4x0,d2x0,d1x0,un,bone,h.cz,h.q.hL,wax2,d0x2,hg,wax0]
       ·exfalso;linarith only[d1x0,d4x4,un]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[h.q.he.1,d2x0,d1x0,d3x0,g0x0,h.b0,bone,un,h.pay.pos,h.q.hi,cm,h.cz,h.q.hL,wax2,d0x2,h.so,wax0]
      ·exfalso;linarith only[d1x0,d3x4,un]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[d2x1,d1x0,h.q.he.1,h.pay.floor,h.q.ha,lm,g0x0,ie,cm,bone,av,h.cz,wax1,wax2,d0x2,high.eq,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
      ·rcases step53 r (42) with d4x0|d4x0
       ·exfalso;linarith only[h.q.hv.1,h.q.hv.2,d2x1,d4x0,lm,hg,high.eq,h.q.ha]
       ·rcases step53 p (158) with d5x0|d5x0
        ·exfalso;linarith only[d2x3,high.eq,h.q.hv.2,h.q.hv.1,g0x0,d2x1,h.q.he.2,d5x0,d3x0,wax0]
        ·rcases step53 k (53) with d6x0|d6x0
         ·linarith only[high.eq,d3x0,d6x0,h.q.hv.2,d4x0,g0x0,cm,d5x0,d2x2,d2x0,ut,h.cz,wax1,wax2,d0x2,bzero,wax0]
         ·linarith only[d2x3,d3x0,h.q.hi,av,h.q.he.2,hg,h.q.hc,d6x0,high.eq,d2x0,un,h.cz,wax1,wax2,d0x2,bzero,wax0]
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exfalso;linarith only[d4x0,d2x0]
       ·linarith only[d2x3,h.q.he.1,h.q.hi,d3x0,g0x0,cm,high.eq,ie,d2x0,ut,h.cz,wax1,wax2,d0x2,d4x0,bzero,wax0]
       ·linarith only[d4x3,d2x1,h.q.he.1,d1x0,high.eq,d3x0,g0x0,cm,d2x0,ut,h.cz,wax1,wax2,d0x2,h.q.hi,bzero,wax0]
       ·linarith only[d4x3,cm,d2x1,high.eq,d3x0,g0x0,d1x0,d4x2,d2x0,ut,h.cz,wax1,wax2,d0x2,h.q.hi,bzero,wax0]
     ·rcases step53 k (53) with d3x0|d3x0
      ·exfalso;linarith only[lm,d3x0,g0x0,h.q.he.2,d2x1,d1x0,high.eq,wax0]
      ·linarith only[d2x3,cm,d2x2,h.q.he.2,h.q.hi,h.q.hc,d3x0,d1x0,d2x0,ut,h.cz,wax1,wax2,d0x2,high.eq,bzero,wax0]
     ·linarith only[d2x3,lm,h.q.hi,high.eq,d2x1,g0x0,cm,ie,h.q.he.1,d2x0,ut,h.cz,wax1,wax2,d0x2,bzero,wax0]
     ·linarith only[d2x3,cm,h.q.he.1,d2x1,ie,high.eq,g0x0,h.q.hi,lm,d2x0,ut,h.cz,wax1,wax2,d0x2,bzero,wax0]
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exfalso;linarith only[d2x0,d1x4]
     ·rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
      ·exfalso;linarith only[d1x0,h.q.hv.2,d3x0,high.eq,hg,high.w2,d1x1,h.q.he.2]
      ·linarith only[d2x3,high.eq,d1x0,d3x0,g0x0,h.q.hi,cm,ie,uv,d1x4,h.cz,wax1,wax2,d0x2,d1x1,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,d1x0,d2x2,h.q.he.2,high.w2,d1x1]
     ·exfalso;linarith only[d1x0,high.w2,ie,d2x1,d1x1]
     ·exfalso;linarith only[d2x1,ie,d1x0,high.w2,d1x1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[d1x1,av,high.w2,ie,g0x0,lm,cm,high.eq,bone,h.q.hi,h.cz,h.q.hL,y7,d0x1,uv,h.pay.floor,wax0]
     ·linarith only[d1x3,high.eq,h.q.hi,d1x1,h.q.he.1,g0x0,cm,ie,d1x0,ut,h.cz,h.q.hL,y7,d0x1,high.w2,bzero,wax0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[d1x3,cm,h.q.ha,lm,g0x0,h.q.hi,d1x1,d2x0,d1x0,ut,h.cz,h.q.hL,y7,d0x1,high.eq,bzero,wax0]
      ·exfalso;linarith only[h.q.hi,d1x2,high.w2,h.q.he.2,d2x0,d2x1]
     ·linarith only[d1x3,h.q.hi,cm,high.eq,d1x1,g0x0,h.q.he.1,lm,d1x0,ut,h.cz,h.q.hL,y7,d0x1,ie,bzero,wax0]
     ·linarith only[d1x3,h.q.he.1,cm,d1x1,high.eq,g0x0,h.q.hi,lm,d1x0,ut,h.cz,h.q.hL,y7,d0x1,ie,bzero,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[d1x1,av,high.w2,ie,g0x0,cm,high.eq,lm,bone,h.q.hi,h.cz,h.q.hL,wax1,d0x1,uv,h.pay.floor,ge8]
     ·linarith only[d1x3,high.eq,ie,d1x1,h.q.he.1,g0x0,cm,h.q.hi,high.w2,d1x0,ut,h.cz,h.q.hL,wax1,d0x1,bzero,ge8]
     ·linarith only[d1x3,ie,cm,high.w5,h.q.hi,g0x0,high.w2,h.q.he.2,uv,d1x0,h.cz,h.q.hL,wax1,d0x1,high.eq,bzero,ge8]
     ·linarith only[d1x3,lm,h.q.he.1,high.eq,d1x1,g0x0,h.q.hi,cm,d1x0,ut,h.cz,h.q.hL,wax1,d0x1,ie,bzero,ge8]
     ·linarith only[d1x3,h.q.hi,cm,d1x1,h.q.he.1,g0x0,high.eq,lm,d1x0,ut,h.cz,h.q.hL,wax1,d0x1,ie,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,h.q.he.1,g0x1,h.q.hi,d0x0,h.b0,ie,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,y,y2,bzero,g0x0]
   ·linarith only[h.so,h.q.hi,av,g0x1,high.eq,h.q.he.1,h.b0,h.pay.pos,g0x0,ie,bone,un,h.cz,d0x1,y,y2,bzero,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·linarith only[d2x1,g0x1,h.pay.floor,d1x0,lm,high.w2,ie,bone,h.q.he.1,g0x0,av,h.cz,h.q.hL,y,y2,high.eq,d0x0]
     ·linarith only[d2x3,d1x0,h.q.he.1,g0x1,lm,high.eq,d2x1,g0x0,h.q.ha,d2x0,ut,h.cz,h.q.hL,y,y2,bzero,d0x0]
     ·linarith only[d2x3,g0x1,g0x0,h.q.ha,high.eq,h.q.hi,d2x1,lm,d2x0,ut,h.cz,h.q.hL,y,y2,d1x0,bzero,d0x0]
     ·linarith only[d2x3,lm,h.q.hi,high.eq,ie,d2x1,g0x1,g0x0,h.q.he.1,d2x0,ut,h.cz,h.q.hL,y,y2,bzero,d0x0]
     ·linarith only[d2x3,g0x1,g0x0,h.q.he.1,high.eq,h.q.hi,ie,d2x1,lm,d2x0,ut,h.cz,h.q.hL,y,y2,bzero,d0x0]
    ·linarith only[d0x0,h.pay.floor,h.q.hi,g0x1,high.eq,ie,g0x0,high.w2,uv,d1x4,h.cz,h.q.hL,y,y2,d1x1,bzero,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,h.q.he.1,d0x0,h.q.hi,high.eq,h.b0,ie,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,y,y2,bzero,g0x0]
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[h.pay.pos,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,ie,g0x0,d1x0,h.so,h.cz,d0x1,y,y2,bzero,d0x0]
    ·linarith only[d1x0,g0x1,h.q.hi,av,h.q.he.1,high.eq,high.w2,h.b0,bone,h.so,un,h.pay.pos,h.cz,d0x1,y,y2,ie,g0x0]
   ·linarith only[d0x0,g0x0,h.q.hi,lm,ie,high.eq,h.pay.floor,cm,high.w2,av,bone,h.cz,h.q.hL,y,y2,uv,bzero]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.he.1,high.w2,g0x1,ie,h.b0,h.q.hi,h.so,h.pay.pos,bone,un,h.cz,h.q.hL,y,y2,bzero,cm]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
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
theorem G512Psi73psizx379a0n0R:JRulesB72 .z .psi 512 ⟨5200994122425154944085507023901258240,5200994122425154944085507023901258240,-10108509226925574585243183551449415680,988950844122776266030191171612382736,4065303769340011026591400604112325104,-5054254613462787292621591775724707840,-783139398436300437897103576447594992,0,4630670890665853800246366489703766496,16898118162586118513346225327629696256,120569146191193486130820006187040768,-1507114327389918576635250077338009600,-2315335445332926900123183244851883248,0,169524124082766753758686065470137468,41624840699967878626108203827382811,154768768669768350323680458053609⟩ 195320543303065804423304852737737921 0:=by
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
  ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d1x0,un,z0x1,z0x2,z0x3,d0x3,bzero]
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,z0x1,z0x2,z0x3,d0x3,d1x0]
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d1x0,un,z0x1,z0x2,z0x3,d0x4,bzero]
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d1x0,z0x1,z0x2,z0x3,d0x4]
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[d1x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.q.hL,h.q.hX,z0x1,d0x1,h.pay.floor,z0x0]
    ·linarith only[rb,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d1x1,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hi,bzero,z0x0]
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exfalso;linarith only[d2x0,d1x0]
     ·exfalso;linarith only[d1x1,d2x0]
     ·linarith only[d1x3,ezr,h.q.he.1,erz,h.q.hc,hz.hw,d1x2,d1x0,un,h.q.hL,h.q.hX,z0x1,d0x1,d2x0,bzero,z0x0]
     ·linarith only[d2x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,h.q.he.1,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.limit,bzero,z0x0]
     ·linarith only[d2x0,erz,h.q.hv.2,h.q.hc,d1x0,h.limit,d2x1,ezr,un,h.q.hL,h.q.hX,z0x1,d0x1,h.q.he.1,bzero,z0x0]
     ·linarith only[d2x0,ut,h.q.hv.1,ezr,d1x2,h.q.hc,erz,h.q.he.1,d1x0,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
     ·linarith only[d2x0,h.q.hv.2,erz,un,h.q.hc,h.q.he.1,h.q.hv.1,ezr,d1x0,h.q.hL,h.q.hX,z0x1,d0x1,h.limit,bzero,z0x0]
     ·linarith only[d2x0,h.q.hv.2,h.limit,erz,h.q.hv.1,h.q.hc,h.q.he.1,un,d1x0,h.q.hL,h.q.hX,z0x1,d0x1,ezr,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exfalso;linarith only[d3x0,d1x0]
      ·exfalso;linarith only[d1x1,d3x0]
      ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d1x3,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d4x0,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,h.limit,h.q.hv.1,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d1x3,d4x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d1x0,un,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[h.limit,d5x1,erz,h.q.hc,ezr,h.q.hv.2,h.q.he.1,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hr,bzero,z0x0]
       ·linarith only[d1x3,d4x0,erz,h.q.hc,ezr,h.q.hr,h.q.he.1,d1x0,un,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d1x3,d1x0,un,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,erz,h.q.he.1,h.q.hv.2,h.q.hc,ezr,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hr,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.hr,d1x3,h.q.he.1,h.q.hc,ezr,erz,d1x0,un,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,erz,h.limit,h.q.he.1,h.q.hc,ezr,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hr,bzero,z0x0]
      ·linarith only[d1x3,d3x0,erz,re,h.q.hc,d2x0,h.q.he.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hi,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[d1x3,vr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,d2x1,bzero,z0x0]
    ·linarith only[d1x3,ut,ez,ezr,d1x2,h.q.hc,erz,h.q.he.1,d1x0,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,d3x0,h.q.hv.2,h.b0,az,h.q.hv.1,z0x0]
      ·exfalso;linarith only[d3x0,d1x0]
      ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d1x3,d1x0,h.q.he.1,ezr,h.q.hc,hz.hw,d4x0,erz,h.q.hr,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[h.limit,d5x0,h.q.hr,h.q.hv.1,h.q.hc,h.q.he.1,h.q.hv.2,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,erz,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d4x1,erz,d4x0,h.q.he.1,h.q.hc,h.q.hr,ezr,d1x0,un,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x1,erz,h.q.hr,h.q.he.1,h.q.hc,h.limit,ezr,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
       ·linarith only[d1x3,d4x0,h.q.he.1,h.q.hv.2,h.q.hc,erz,h.q.hr,d2x0,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d1x3,d1x0,un,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,re,h.q.hr,h.q.hc,erz,h.limit,d2x0,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.hr,d1x3,h.q.he.1,h.q.hc,ezr,erz,d1x0,un,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,h.q.hv.2,h.limit,h.q.he.1,h.q.hc,erz,h.q.hr,d2x0,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exfalso;linarith only[vw,vr,h.q.hv.2,d1x2,d2x0,h.q.he.1,d3x0,z0x0]
      ·exfalso;linarith only[d3x0,d1x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d4x0,d1x1]
       ·linarith only[d1x3,h.q.hi,d2x0,ezr,h.q.hc,vr,d4x0,un,d1x0,h.q.hL,h.q.hX,z0x1,d0x1,d2x1,bzero,z0x0]
       ·linarith only[d1x3,d4x1,h.q.he.1,ez,h.q.hc,vr,h.q.hi,uv,d1x0,h.q.hL,h.q.hX,z0x1,d0x1,d2x1,bzero,z0x0]
       ·linarith only[d1x3,d4x0,ez,vr,h.q.hc,h.q.hi,h.q.hv.2,uv,d1x0,h.q.hL,h.q.hX,z0x1,d0x1,d2x1,bzero,z0x0]
       ·linarith only[d4x0,vr,ez,h.q.hv.2,h.q.hc,h.q.hi,d1x3,uv,d1x0,h.q.hL,h.q.hX,z0x1,d0x1,d2x1,bzero,z0x0]
       ·linarith only[d4x0,d1x3,ez,h.q.hc,h.q.hi,h.q.hv.2,d2x1,uv,d1x0,h.q.hL,h.q.hX,z0x1,d0x1,vr,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,d3x0,h.q.hv.2,h.b0,az,h.q.hv.1,z0x0]
      ·exfalso;linarith only[d3x0,d1x0]
      ·rcases h.alignedZero73 d1x0 d1x1 with ⟨d4x0,alignedPay⟩|⟨⟨d4x0,d4x1⟩,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩|⟨d4x0,alignedPay⟩
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d1x3,d1x0,h.q.he.1,ezr,h.q.hc,d4x0,erz,h.q.hr,hz.hw,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[h.limit,d5x0,ez,h.q.hv.1,h.q.hc,h.q.he.1,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,erz,bzero,z0x0]
       ·rcases alignedPay with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[d1x3,d4x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d1x0,un,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,ezr,erz,d1x0,h.q.hv.1,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.2,bzero,z0x0]
       ·linarith only[d1x3,d4x0,d2x0,h.q.hv.2,h.q.hc,erz,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.he.1,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d1x3,d1x0,un,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,h.q.hr,d2x0,h.q.hv.2,h.q.hc,erz,h.limit,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,re,bzero,z0x0]
       ·rcases alignedPay with d5x0|d5x0
        ·linarith only[d4x0,h.q.he.1,d1x3,h.q.hr,h.q.hc,ezr,erz,d1x0,un,h.q.hL,h.q.hX,z0x1,d0x1,d5x0,bzero,z0x0]
        ·linarith only[d5x0,d2x0,h.limit,h.q.hv.2,h.q.hc,erz,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.he.1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exfalso;linarith only[vw,vr,h.q.hv.2,d1x2,d2x0,h.q.he.1,d3x0,z0x0]
      ·exfalso;linarith only[d3x0,d1x0]
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d1x0]
       ·exfalso;linarith only[d4x0,d1x1]
       ·linarith only[d1x3,h.q.hi,h.q.he.1,ezr,h.q.hc,d1x0,d4x0,vr,un,h.q.hL,h.q.hX,z0x1,d0x1,d2x1,bzero,z0x0]
       ·linarith only[d1x3,d4x1,ez,vr,h.q.hc,h.q.hi,h.q.he.1,uv,d1x0,h.q.hL,h.q.hX,z0x1,d0x1,d2x1,bzero,z0x0]
       ·linarith only[d1x3,d4x0,ez,vr,h.q.hc,h.q.hi,h.q.hv.2,uv,d1x0,h.q.hL,h.q.hX,z0x1,d0x1,d2x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,ez,vr,h.q.hc,h.q.hi,d1x3,uv,d1x0,h.q.hL,h.q.hX,z0x1,d0x1,d2x1,bzero,z0x0]
       ·linarith only[d4x0,ez,d1x3,vr,h.q.hc,h.q.hi,h.q.hv.2,uv,d1x0,h.q.hL,h.q.hX,z0x1,d0x1,d2x1,bzero,z0x0]
   ·linarith only[hz.hw,ezr,h.q.hc,uv,h.q.hv.2,erz,bone,rb,h.q.hL,h.q.hX,z0x1,d0x2,ez,bzero,z0x0]
  ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[d1x1,hz.hw,h.q.hv.1,az,h.q.hr,h.q.hc,erz,h.q.hv.2,bone,ezr,h.q.hL,h.q.hX,z0x1,d0x1,h.pay.floor,z0x0]
    ·linarith only[rb,h.limit,ez,ezr,h.q.hv.2,h.q.hc,d1x1,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hi,bzero,z0x0]
    ·linarith only[d1x3,erz,h.q.he.1,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,d1x0,ut,h.q.hL,h.q.hX,z0x1,d0x1,h.limit,bzero,z0x0]
    ·linarith only[d1x3,ezr,ez,erz,h.q.hc,h.q.hi,d1x0,un,h.q.he.1,h.q.hL,h.q.hX,z0x1,d0x1,h.limit,bzero,z0x0]
    ·linarith only[d1x3,ut,ez,ezr,d1x2,h.q.hc,erz,h.q.he.1,d1x0,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hv.1,bzero,z0x0]
    ·linarith only[d1x3,rb,ez,ezr,d1x0,h.q.hc,h.limit,uv,h.q.he.1,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hi,bzero,z0x0]
    ·linarith only[d1x3,rb,ez,ezr,d1x0,h.q.hc,h.limit,un,h.q.he.1,h.q.hL,h.q.hX,z0x1,d0x1,h.q.hi,bzero,z0x0]
  ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩
   ·linarith only[rb,hz.hw,ezr,h.q.hc,uv,h.q.hv.2,erz,bone,h.q.hL,h.q.hX,z0x1,d0x1,ez,bzero,z0x0]
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·linarith only[uk,ez,kwz,h.q.hc,h.q.hi,h.pay.pos,uv,bone,h.q.hL,d0x1,z0x1,d0x2,kz,bzero,z0x0]
   ·linarith only[ez,kwz,h.q.hc,h.q.hi,h.pay.pos,uv,bone,uk,h.q.hL,h.q.hX,z0x1,d0x2,kz,bzero,z0x0]
   ·linarith only[uk,ez,kwz,h.q.hc,h.q.hi,h.pay.pos,uv,bone,h.q.hL,h.q.hX,z0x1,d0x1,kz,bzero,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,zSpec72] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·linarith only[d1x0,ie,uk,h.q.hc,h.q.hi,h.q.he.1,h.pay.pos,bone,h.q.hL,h.q.hX,z0x1,d0x1,um,bzero,hg]
    ·linarith only[z0x0,d1x0,ie,h.so,h.q.ha,h.q.hc,h.b0,h.q.he.1,h.q.hi,h.pay.pos,av,bone,h.q.hL,h.q.hX,z0x1,d0x1,bzero,hg]
   ·linarith only[h.so,z0x0,h.q.he.1,her,h.q.hc,h.b0,h.q.hi,ie,h.pay.pos,bone,h.q.hL,h.q.hX,z0x1,d0x2,um,bzero,cm]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[z0x0,d0x0]
   ·linarith only[h.so,z0x0,h.q.he.1,her,h.q.hc,h.b0,h.q.hi,ie,h.pay.pos,bone,h.q.hL,h.q.hX,z0x1,d0x2,um,bzero,cm]
   ·exfalso;linarith only[z0x0,d0x0]
   ·exfalso;linarith only[z0x0,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·linarith only[h.pay.pos,h.so,ie,her,h.q.hc,h.b0,h.q.he.1,cm,h.q.hi,bone,d0x1,h.q.hX,z0x2,d0x2,um,bzero,ef]
   ·linarith only[hw,h.pay.floor,ie,her,h.q.hc,h.q.he.1,cm,h.q.hi,av,bone,h.q.hL,h.q.hX,z0x2,d0x1,um,bzero,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,h.q.he.1,her,h.q.hc,bone,cm,av,h.q.hi,h.q.hL,h.q.hX,z0x2,d0x1,um,bzero,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exfalso;linarith only[d0x0,z0x0]
   ·exfalso;linarith only[d0x1,z0x0]
   ·exfalso;linarith only[d0x0,z0x0]
   ·linarith only[hw,h.pay.floor,ie,h.q.he.1,her,h.q.hc,av,cm,h.q.hi,bone,h.q.hL,h.q.hX,z0x1,d0x1,um,bzero,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   have jlz : L<0 ∨ (2*512≤L ∧ L<4*512) ∨ 6*512≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   simp only[TSpec62,psiSpec,JSpec72,zSpec72,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,d0x0,hX,wax1,d0x1,lmu,bzero,hg]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·have d3x0:=d1x0
      linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pos,bone,d0x0,hX,wax1,d0x1,lmu,um,bzero,hg]
     ·have d3x0:=d1x0
      exfalso;linarith only[d2x1,d0x0,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.he.1,h.so,h.q.ha,d1x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,wax3,d0x0,hg,d0x3,xmu,bzero,wax1]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·have d3x0:=d1x0
      linarith only[h.so,hk,h.q.he.1,d1x0,h.q.hc,h.b0,h.q.hi,ie,h.pay.pos,bone,wax3,d0x0,hg,d0x3,xmu,um,bzero,wax1]
     ·have d3x0:=d1x0
      exfalso;linarith only[d2x1,d0x0,hg]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·have d2x0:=d1x0
     linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,hg,d1x0,xmu,d0x3,lmu,bzero,wax3]
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·have d3x0:=d1x0
      have d4x0:=d1x0
      rcases step53 k (85) with d5x0|d5x0
      ·rcases h.fix with d6x0|⟨d6x0,d6x1,d6x2⟩
       ·linarith only[hk,ie,h.so,wax2,h.q.hc,h.b0,d2x0,d5x0,h.pay.pos,d6x0,ut,cm,d1x0,wax1,d0x3,h.q.hv.1,bzero,wax3]
       ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
        ·exfalso;linarith only[d6x0,d7x0]
        ·rcases step53 a (5) with d8x0|d8x0
         ·rcases splitGap53 h.q.hp (by decide) (127) with d9x0|d9x0
          ·linarith only[um,hk,h.q.hv.2,d2x0,wax2,h.q.hc,h.b0,h.q.hv.1,h.so,h.pay.pos,cm,d1x0,wax1,d0x3,bone,d9x0,bzero,wax3]
          ·linarith only[ie,hk,d5x0,wax2,h.q.hc,h.b0,h.pay.pos,bone,d9x0,cm,uv,wax1,d0x3,h.so,h.q.hv.1,bzero,wax3]
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d9x0|d9x0
          ·exfalso;linarith only[ay,d8x0,d9x0]
          ·rcases splitGap53 h.q.hp (by decide) (127) with d10x0|d10x0
           ·linarith only[hk,h.q.hv.2,d10x0,wax2,h.q.hc,h.b0,h.q.hv.1,h.pay.pos,d2x0,um,cm,d1x0,wax1,d0x3,h.so,bone,bzero,wax3]
           ·linarith only[d9x0,hk,d5x0,h.q.hv.1,wax2,h.q.hc,h.b0,d10x0,d7x1,um,bone,cm,ie,wax1,d0x3,ya,h.so,bzero,wax3]
      ·rcases h.fix with d6x0|⟨d6x0,d6x1,d6x2⟩
       ·linarith only[d5x0,hk,h.q.he.1,d6x0,wax0,h.q.hc,h.q.hi,ie,h.pay.pos,ut,hg,d1x0,xmu,d0x3,lmu,bzero,wax3]
       ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
        ·exfalso;linarith only[d6x0,d7x0]
        ·linarith only[bone,hk,h.q.he.1,d7x1,ie,wax0,h.q.hc,av,h.q.hi,lmu,cm,d1x0,xmu,d0x3,d5x0,um,bzero,wax3]
     ·have d3x0:=d1x0
      exfalso;linarith only[d2x1,d0x0,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,uk,d1x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,h.q.hr,cm,d0x2,xmu,lmu,bzero,wax2]
    ·have d2x0:=d1x0
     have d3x0:=d1x0
     rcases jlz with d4x0|⟨d4x0,d4x1⟩|d4x0
     ·exfalso;linarith only[d4x0,wax0]
     ·exfalso;linarith only[d4x1,wax0]
     ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
      ·linarith only[h.q.hK,hk,h.q.he.1,h.q.hc,h.q.hi,ie,h.pay.pos,h.q.hr,d5x0,wax1,cm,d0x2,d4x0,ur,bzero,wax2]
      ·linarith only[h.q.hK,hk,h.q.he.1,d5x0,ur,h.q.hc,h.q.hi,ie,h.pay.pos,bone,wax1,cm,d0x2,d4x0,h.q.hr,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,ie,cm,h.pay.pos,av,bone,y2,hX,y,xmu2,lmu2,d1x0,bzero,g0x0]
    ·linarith only[cm,hk,h.q.he.1,d1x0,h.q.ha,d0x0,h.so,h.b0,h.q.hi,ie,bone,y,h.pay.pos,xmu,lmu2,xmu2,y2,av,bzero,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,d0x0,uk,d1x0,h.so,h.b0,h.q.hi,ie,h.q.he.1,bone,y2,h.pay.pos,lmu,h.q.hr,y,xmu,av,bzero,g0x0]
    ·linarith only[h.q.hK,hk,h.q.he.1,d0x0,ie,h.q.hi,cm,h.pay.pos,h.q.hr,bone,y2,ur,xmu2,y,lmu2,d1x0,bzero,g0x0]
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
  ·have jlz : L<0 ∨ (2*512≤L ∧ L<4*512) ∨ 6*512≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,zSpec72,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exfalso;linarith only[hw,high.eq,h.b0,h.q.hv.2,h.q.hv.1,h.so,h.q.ha,wax0,hg]
   ·exfalso;linarith only[h.q.hv.1,h.q.ha,h.q.hv.2,wax0,h.b0,hw,h.so,high.eq,hg]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    linarith only[hw,h.q.hv.1,bone,av,ie,h.so,h.q.hc,h.b0,h.q.ha,hg,high.eq,h.pay.pos,wax1,h.q.hX,wax2,d0x2,bzero,wax0]
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (230) with d2x0|d2x0
     ·linarith only[h.so,high.eq,d2x0,ie,av,h.q.hc,h.b0,h.pay.pos,hg,h.q.ha,d1x0,h.q.hv.1,h.q.hL,h.q.hX,wax1,d0x1,bzero,wax0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·linarith only[ie,d2x0,h.q.hi,h.q.he.1,cm,h.q.hc,h.b0,wax0,h.pay.pos,d1x0,d3x0,h.q.hL,h.q.hX,wax1,d0x1,h.so,bzero]
      ·rcases step53 r (462) with d4x0|d4x0
       ·exfalso;linarith only[d4x0,h.so,high.eq,d2x0,d3x2,h.q.hv.1,h.b0,wax0,hg,ie]
       ·rcases splitGap53 h.q.hp (by decide) (231) with d5x0|d5x0
        ·linarith only[cm,uv,d3x1,d4x0,h.pay.pos,h.q.hc,h.b0,wax0,h.so,h.q.hi,d1x0,h.q.hL,h.q.hX,wax1,d0x1,d5x0,bzero]
        ·linarith only[h.q.he.1,d5x0,cm,d3x1,h.q.hi,h.q.hc,h.b0,wax0,uv,h.so,d1x0,h.q.hL,h.q.hX,wax1,d0x1,h.pay.pos,bzero]
    ·rcases splitGap53 h.q.hp (by decide) (230) with d2x0|d2x0
     ·linarith only[d1x0,high.eq,d2x0,ie,bone,h.q.hc,h.b0,h.pay.pos,hg,h.q.ha,h.q.hv.1,h.so,h.q.hL,h.q.hX,wax1,d0x1,av,wax0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·linarith only[d1x0,d2x0,h.q.hi,h.q.he.1,bone,h.q.hc,h.b0,wax0,h.pay.pos,d3x0,ie,h.q.hL,h.q.hX,wax1,d0x1,h.so,cm]
      ·linarith only[h.q.he.1,h.so,high.eq,d3x2,d1x0,h.q.hc,h.b0,wax0,hg,d3x0,uv,h.q.hL,h.q.hX,wax1,d0x1,bone,h.pay.pos,h.q.hi]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    linarith only[h.b0,high.eq,h.so,h.q.he.1,h.q.hi,h.q.hc,ie,h.pay.pos,hg,av,bone,un,wax1,wax2,wax3,d0x3,bzero,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·rcases step53 r (358) with d2x0|d2x0
     ·linarith only[h.q.hv.1,h.so,d2x0,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,ie,av,d1x0,h.q.hL,wax1,wax2,d0x2,bzero,wax0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (179) with d4x0|d4x0
       ·linarith only[d2x0,high.eq,h.q.hv.2,d4x0,av,h.q.hc,h.b0,la,hg,h.pay.pos,d1x0,h.so,h.q.hL,wax1,wax2,d0x2,bzero,wax0]
       ·rcases step53 k (333) with d5x0|d5x0
        ·linarith only[d5x0,d3x0,h.pay.pos,ie,h.q.hc,h.b0,d4x0,h.so,cm,d1x0,h.q.hL,wax1,wax2,d0x2,h.q.hv.1,bzero,wax0]
        ·linarith only[ie,d4x0,d1x0,h.pay.pos,h.q.he.1,h.q.hc,cm,h.q.hi,d3x0,h.q.hL,wax1,wax2,d0x2,d5x0,bzero,wax0]
      ·rcases step53 k (333) with d4x0|d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exfalso;linarith only[high.eq,d5x0,h.q.hv.1,d4x0,h.so,h.b0,d3x2,ie,hg,wax0]
        ·linarith only[high.eq,d5x0,h.pay.pos,h.b0,uv,d4x0,h.q.hc,h.so,d3x2,um,d1x0,h.q.hL,wax1,wax2,d0x2,hg,bzero,wax0]
       ·rcases h.fix with d5x0|⟨d5x0,d5x1,d5x2⟩
        ·exfalso;linarith only[d3x1,d5x0]
        ·rcases step53 r (360) with d6x0|d6x0
         ·exfalso;linarith only[d3x2,d6x0,high.eq,d4x0,hg,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (180) with d7x0|d7x0
          ·linarith only[d5x2,d6x0,d4x0,high.eq,h.q.hi,cm,h.q.hc,d7x0,d5x1,uv,wax0,h.q.hL,wax1,wax2,d0x2,bone,d1x0]
          ·linarith only[d5x2,h.q.hi,high.eq,d7x0,ie,h.q.hc,h.q.he.1,cm,uv,bone,h.q.hL,wax1,wax2,d0x2,d4x0,d1x0,wax0]
    ·rcases step53 r (358) with d2x0|d2x0
     ·linarith only[h.q.hv.1,h.so,bone,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,d1x0,av,ie,h.q.hL,wax1,wax2,d0x2,d2x0,wax0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (179) with d4x0|d4x0
       ·linarith only[d2x0,high.eq,h.q.hv.2,bone,av,h.q.hc,h.b0,la,hg,d1x0,un,h.pay.pos,h.q.hL,wax1,wax2,d0x2,d4x0,wax0]
       ·rcases step53 k (333) with d5x0|d5x0
        ·linarith only[d5x0,d3x0,h.pay.pos,ie,h.q.hc,h.b0,d4x0,h.so,d1x0,bone,h.q.hL,wax1,wax2,d0x2,h.q.hv.1,cm,wax0]
        ·linarith only[ie,bone,d4x0,d3x0,h.pay.pos,h.q.he.1,h.q.hc,d1x0,h.q.hi,cm,h.q.hL,wax1,wax2,d0x2,d5x0,wax0]
      ·rcases step53 k (333) with d4x0|d4x0
       ·linarith only[high.eq,ie,d1x0,h.b0,h.q.hv.1,d4x0,h.q.hc,h.so,d3x2,um,h.pay.pos,h.q.hL,wax1,wax2,d0x2,bone,hg,wax0]
       ·linarith only[d1x0,high.eq,d4x0,d3x2,uv,h.q.hc,h.pay.pos,hg,d3x0,h.q.he.1,h.q.hL,wax1,wax2,d0x2,bone,h.q.hi,wax0]
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=mixCell
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[d1x1,h.q.hi,h.q.he.1,h.q.ha,lm,g0x0,ie,cm,high.eq,bone,av,wax1,h.q.hX,wax2,d0x2,h.pay.floor,wax0]
    ·rcases jlz with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exfalso;linarith only[d2x0,wax1]
     ·linarith only[d1x3,h.q.hi,d1x1,h.q.he.1,high.eq,h.q.hc,cm,d2x0,d1x0,ut,h.q.hv.1,h.q.hX,wax2,d0x2,high.w2,bzero,wax0]
     ·linarith only[d2x0,h.q.hi,d1x1,h.q.he.1,high.eq,h.q.hc,cm,h.q.hv.1,d1x0,ut,d1x3,h.q.hX,wax2,d0x2,high.w2,bzero,wax0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases jlz with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exfalso;linarith only[d3x0,wax1]
      ·linarith only[d1x3,cm,h.q.ha,lm,h.q.hc,h.q.hi,d3x0,d2x0,d1x0,ut,d1x1,h.q.hX,wax2,d0x2,high.eq,bzero,wax0]
      ·linarith only[d3x0,cm,h.q.ha,lm,h.q.hc,h.q.hi,d1x1,d2x0,d1x0,ut,d1x3,h.q.hX,wax2,d0x2,high.eq,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,d1x2,high.w2,h.q.he.2,d2x0,d2x1]
    ·linarith only[d1x3,h.q.hi,h.q.he.1,high.eq,lm,g0x0,d1x1,cm,d1x0,ut,wax1,h.q.hX,wax2,d0x2,ie,bzero,wax0]
    ·linarith only[d1x3,h.q.he.1,cm,d1x1,high.eq,g0x0,h.q.hi,lm,d1x0,ut,wax1,h.q.hX,wax2,d0x2,ie,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=mixCell
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[d1x1,h.q.hi,h.q.he.1,h.q.ha,ie,g0x0,lm,cm,high.eq,bone,av,h.q.hL,h.q.hX,y7,d0x1,h.pay.floor,wax0]
     ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
      ·linarith only[d1x3,lm,h.q.hv.2,d1x1,av,h.q.hc,hg,h.q.he.2,d1x0,un,h.q.hL,h.q.hX,y7,d0x1,d2x0,bzero,wax0]
      ·rcases step53 p (4239) with d3x0|d3x0
       ·linarith only[d1x3,d1x1,h.q.hi,cm,d3x0,g0x0,ie,high.eq,d1x0,ut,h.q.hL,h.q.hX,y7,d0x1,d2x0,bzero,wax0]
       ·linarith only[high.eq,h.q.he.1,h.q.hi,d2x0,h.q.hc,cm,ie,wax0,d1x0,ut,h.q.hL,h.q.hX,y7,d0x1,d1x1,bzero,d3x0]
     ·linarith only[d1x3,h.q.hi,cm,d1x1,high.w2,h.q.hc,ie,lm,d1x0,ut,h.q.hL,h.q.hX,y7,d0x1,high.eq,bzero,wax0]
     ·linarith only[d1x3,h.q.hi,h.q.he.1,high.eq,lm,g0x0,d1x1,cm,d1x0,ut,h.q.hL,h.q.hX,y7,d0x1,ie,bzero,wax0]
     ·linarith only[d1x3,h.q.hi,cm,d1x1,h.q.he.1,g0x0,high.eq,lm,d1x0,ut,h.q.hL,h.q.hX,y7,d0x1,ie,bzero,wax0]
    ·obtain ⟨d0x0,d0x1⟩:=mixCell
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·linarith only[d1x1,h.q.hi,h.q.he.1,h.q.ha,ie,g0x0,cm,high.eq,lm,bone,av,h.q.hL,h.q.hX,wax1,d0x1,h.pay.floor,ge8]
     ·linarith only[d1x3,high.eq,h.q.hv.1,d1x1,h.q.he.1,h.q.hc,cm,h.q.hi,high.w2,d1x0,ut,h.q.hL,h.q.hX,wax1,d0x1,bzero,ge8]
     ·linarith only[d1x3,ie,cm,d1x1,h.q.hi,h.q.hc,high.w2,lm,d1x0,ut,h.q.hL,h.q.hX,wax1,d0x1,high.eq,bzero,ge8]
     ·linarith only[d1x3,lm,h.q.he.1,high.eq,d1x1,g0x0,h.q.hi,cm,d1x0,ut,h.q.hL,h.q.hX,wax1,d0x1,ie,bzero,ge8]
     ·linarith only[d1x3,h.q.hi,cm,d1x1,h.q.he.1,g0x0,high.eq,lm,d1x0,ut,h.q.hL,h.q.hX,wax1,d0x1,ie,bzero,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hi,high.eq,h.q.he.1,g0x1,h.q.ha,lm,h.b0,ie,h.so,h.pay.pos,av,bone,h.q.hL,h.q.hX,y,y2,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hi,g0x1,h.q.he.1,h.q.ha,lm,high.eq,h.b0,ie,h.so,h.pay.pos,av,bone,h.q.hL,h.q.hX,y,y2,bzero,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[h.q.hi,high.eq,h.q.he.1,h.q.ha,g0x1,lm,h.b0,ie,h.so,h.pay.pos,av,bone,h.q.hL,h.q.hX,y,y2,bzero,g0x0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

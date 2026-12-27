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
theorem G128Boost73psiex301a0n0LowY0J1:JRulesB72 .e .psi 128 ⟨4745463180837683751070041816405760,4745463180837683751070041816405760,-9122924469753917789858383135416320,1089332683663153139037841445112736,3472129551213805755891350122595424,-4561462234876958894929191567708160,-784540449583377459161286176835680,0,3899710055687003787020698724944994,9122924469753917789858383135416320,107675235126176629608557944389632,-1343794550815214148365031972879872,-1949855027843501893510349362472497,0,188909740954206883744546630248871,0,30247748962775220388043024434183⟩ 105391865507518703626192470906371 72408782579146288320655199032785:=by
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
     ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d2x0,z0x1,z0x3,d0x3,d1x3,bzero]
     ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,z0x1,z0x3,d0x3,d1x3,d2x0]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d2x0,z0x1,z0x3,d0x3,d1x4,bzero]
     ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x3,d1x4]
   ·have jetCostZ:=pickZero73_0 (by decide) z0x0 jetCost
    try simp only[JSpec72,eSpec] at jetCostZ
    rcases jetCostZ with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d2x0,z0x1,z0x3,d0x4,d1x3,bzero]
     ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x4,d1x3]
    ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
     ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,d2x0,z0x1,z0x3,d0x4,d1x4,bzero]
     ·linarith only[z0x0,erz,ezr,h.q.hc,h.q.hi,h.pay.pos,bone,un,d2x0,z0x1,z0x3,d0x4,d1x4]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[hz.hw,h.q.he.1,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,h.so,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[d0x1,hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.he.1,av,h.q.hL,z0x1,d2x1,d3x1,z0x0]
      ·linarith only[hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.he.1,av,d0x1,h.q.hL,z0x1,d2x1,d3x2,z0x0]
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.he.1,av,d0x1,h.q.hL,z0x1,d2x2,d3x1,z0x0]
      ·linarith only[hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.he.1,av,d0x1,h.q.hL,z0x1,d2x2,d3x2,z0x0]
   ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exfalso;linarith only[d2x0,d3x0]
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d2x1,hz.hw,d2x0,az,av,h.q.hc,d3x1,erz,h.q.he.1,h.q.hr,h.q.hL,z0x1,d1x1,bone,d4x1,z0x0]
       ·linarith only[hz.hw,d2x0,az,av,h.q.hc,d3x1,erz,h.q.he.1,h.q.hr,d2x1,h.q.hL,z0x1,d1x1,bone,d4x2,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d0x0,h.limit,ez,re,h.q.he.2,h.q.hc,d2x1,d2x0,ut,h.q.hL,z0x1,d1x1,d3x0,d4x1,bzero,z0x0]
       ·linarith only[h.limit,ez,re,h.q.he.2,h.q.hc,d2x1,d2x0,ut,d0x0,h.q.hL,z0x1,d1x1,d3x0,d4x2,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d0x0,vr,ez,h.q.hv.2,h.q.hc,h.q.hi,d2x1,uv,d2x0,h.q.hL,z0x1,d1x1,d3x1,d4x1,bzero,z0x0]
       ·linarith only[vr,ez,h.q.hv.2,h.q.hc,h.q.hi,d2x1,uv,d2x0,d0x0,h.q.hL,z0x1,d1x1,d3x1,d4x2,bzero,z0x0]
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exfalso;linarith only[d4x0,d2x0]
       ·exfalso;linarith only[d4x0,d2x1]
       ·linarith only[d2x3,ezr,h.q.he.1,erz,h.q.hc,hz.hw,d2x2,d2x0,un,h.q.hL,z0x1,d1x1,d4x0,d3x1,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,hz.hw,h.q.hr,h.q.he.1,d2x0,ut,h.q.hL,z0x1,d1x1,h.limit,d3x1,bzero,z0x0]
       ·linarith only[d4x0,erz,h.q.hv.2,h.q.hc,d2x0,h.limit,d4x1,ezr,un,h.q.hL,z0x1,d1x1,h.q.he.1,d3x1,bzero,z0x0]
       ·linarith only[d4x0,ut,h.q.hv.1,ezr,d2x2,h.q.hc,erz,h.q.he.1,d2x0,h.q.hL,z0x1,d1x1,h.q.hv.2,d3x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,un,h.q.hc,h.q.he.1,h.q.hv.1,erz,ezr,d2x0,h.q.hL,z0x1,d1x1,h.limit,d3x1,bzero,z0x0]
       ·linarith only[d4x0,h.q.hv.2,h.limit,erz,h.q.hv.1,h.q.hc,h.q.he.1,un,d2x0,h.q.hL,z0x1,d1x1,ezr,d3x1,bzero,z0x0]
      ·linarith only[erz,h.q.he.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d2x0,ut,d2x3,h.q.hL,z0x1,d1x1,h.q.hr,d3x2,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·rcases h.zero66 with d5x0|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d2x1,d5x0]
        ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d6x0,alignedPay⟩|⟨⟨d6x0,d6x1⟩,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩|⟨d6x0,alignedPay⟩
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d2x3,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d6x0,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,d7x0,d4x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.hv.1,h.q.he.1,h.q.hr,erz,h.q.hc,h.limit,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.2,d4x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|⟨d7x0,d7x1⟩
          ·linarith only[d2x3,d6x1,h.q.he.1,h.q.hr,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d1x1,d7x0,d4x1,bzero,z0x0]
          ·linarith only[h.limit,d7x1,h.q.hr,h.q.hv.2,h.q.hc,ezr,erz,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.he.1,d4x1,bzero,z0x0]
         ·linarith only[d2x3,d6x0,h.q.he.1,h.q.hc,ezr,h.q.hr,erz,d2x0,un,h.q.hL,z0x1,d1x1,h.q.hv.2,d4x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d6x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,d2x0,un,h.q.hL,z0x1,d1x1,d7x0,d4x1,bzero,z0x0]
          ·linarith only[d7x0,erz,h.q.hv.2,h.q.hc,ezr,h.limit,h.q.he.1,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hr,d4x1,bzero,z0x0]
         ·rcases alignedPay with d7x0|d7x0
          ·linarith only[d6x0,h.q.hr,d2x3,h.q.he.1,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d1x1,d7x0,d4x1,bzero,z0x0]
          ·linarith only[d7x0,h.q.he.1,h.limit,erz,h.q.hc,ezr,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hr,d4x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,h.q.he.2,erz,h.q.hc,d3x0,h.q.hi,d2x0,ut,h.q.hL,z0x1,d1x1,re,d4x1,bzero,z0x0]
       ·linarith only[re,h.q.hi,erz,h.q.hc,d3x0,h.q.he.2,d2x0,ut,d2x3,h.q.hL,z0x1,d1x1,h.limit,d4x2,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d2x3,vr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,uv,d2x0,h.q.hL,z0x1,d1x1,d3x1,d4x1,bzero,z0x0]
       ·linarith only[vr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,uv,d2x0,d2x3,h.q.hL,z0x1,d1x1,d3x1,d4x2,bzero,z0x0]
     ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·linarith only[d2x3,h.q.hv.2,ezr,erz,h.q.hc,d2x2,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.1,d3x1,bzero,z0x0]
      ·linarith only[h.q.hv.2,ezr,erz,h.q.hc,d2x2,d2x0,ut,d2x3,h.q.hL,z0x1,d1x1,h.q.hv.1,d3x2,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d2x3,d2x0,ezr,h.q.he.1,h.q.hc,hz.hw,d5x0,h.q.hr,erz,h.q.hL,z0x1,d1x1,d6x0,d4x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,h.q.hr,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d1x1,erz,d4x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d5x1,erz,d5x0,h.q.he.1,h.q.hc,h.q.hr,ezr,d2x0,un,h.q.hL,z0x1,d1x1,d6x0,d4x1,bzero,z0x0]
         ·linarith only[d6x1,erz,h.q.hr,h.q.he.1,h.q.hc,h.limit,ezr,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,h.q.hv.2,d4x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,h.q.he.1,d3x0,h.q.hc,erz,h.q.hr,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.2,d4x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,d2x0,un,h.q.hL,z0x1,d1x1,d6x0,d4x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,d3x0,h.q.hv.2,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.he.1,d4x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,h.q.hr,h.q.he.1,erz,h.q.hc,ezr,d2x3,d2x0,un,h.q.hL,z0x1,d1x1,d6x0,d4x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,d3x0,erz,h.q.hc,h.limit,h.q.hv.2,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.he.1,d4x1,bzero,z0x0]
       ·linarith only[d0x0,ez,d3x0,h.q.hc,re,h.q.he.2,d2x0,ut,d2x3,h.q.hL,z0x1,d1x1,h.limit,d4x2,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exfalso;linarith only[d5x0,d2x0]
        ·exfalso;linarith only[d5x0,d2x1]
        ·linarith only[d2x3,h.q.hi,d3x0,ezr,h.q.hc,vr,d5x0,un,d2x0,h.q.hL,z0x1,d1x1,d3x1,d4x1,bzero,z0x0]
        ·linarith only[d2x3,d5x1,vr,ez,h.q.hc,h.q.hi,h.q.he.1,uv,d2x0,h.q.hL,z0x1,d1x1,d3x1,d4x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,ez,vr,h.q.hc,h.q.hi,h.q.hv.2,uv,d2x0,h.q.hL,z0x1,d1x1,d3x1,d4x1,bzero,z0x0]
        ·linarith only[d5x0,vr,ez,h.q.hv.2,h.q.hc,h.q.hi,d2x3,uv,d2x0,h.q.hL,z0x1,d1x1,d3x1,d4x1,bzero,z0x0]
        ·linarith only[d5x0,vr,ez,h.q.hv.2,h.q.hc,h.q.hi,d2x3,uv,d2x0,h.q.hL,z0x1,d1x1,d3x1,d4x1,bzero,z0x0]
       ·linarith only[d0x0,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d2x0,d2x3,h.q.hL,z0x1,d1x1,d3x1,d4x2,bzero,z0x0]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·rcases h.alignedZero73 d2x0 d2x1 with ⟨d5x0,alignedPay⟩|⟨⟨d5x0,d5x1⟩,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩|⟨d5x0,alignedPay⟩
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d2x3,d2x0,ezr,hz.hw,h.q.hc,d6x0,d5x0,h.q.hr,h.q.he.1,h.q.hL,z0x1,d1x1,erz,d4x1,bzero,z0x0]
         ·linarith only[h.limit,d6x0,ez,h.q.hv.1,h.q.he.1,h.q.hc,h.q.hr,d2x0,ut,h.q.hL,z0x1,d1x1,erz,d4x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[d2x3,d5x1,h.q.hr,h.q.he.1,h.q.hc,ezr,erz,d2x0,un,h.q.hL,z0x1,d1x1,d6x0,d4x1,bzero,z0x0]
         ·linarith only[d6x1,h.q.he.1,h.q.hr,h.limit,h.q.hc,ezr,erz,d2x0,h.q.hv.1,h.q.hL,z0x1,d1x1,h.q.hv.2,d4x1,bzero,z0x0]
        ·linarith only[d2x3,d5x0,h.q.he.1,d3x0,h.q.hc,erz,h.q.hr,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.2,d4x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d2x3,d2x0,un,h.q.hL,z0x1,d1x1,d6x0,d4x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.q.he.1,d3x0,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.hv.2,d4x1,bzero,z0x0]
        ·rcases alignedPay with d6x0|d6x0
         ·linarith only[d5x0,erz,h.q.he.1,h.q.hr,h.q.hc,ezr,d2x3,d2x0,un,h.q.hL,z0x1,d1x1,d6x0,d4x1,bzero,z0x0]
         ·linarith only[d6x0,h.q.hr,h.q.hv.2,d3x0,h.q.hc,erz,h.limit,d2x0,ut,h.q.hL,z0x1,d1x1,h.q.he.1,d4x1,bzero,z0x0]
       ·linarith only[d0x0,ez,d3x0,h.q.hc,re,h.q.he.2,d2x0,ut,d2x3,h.q.hL,z0x1,d1x1,h.limit,d4x2,bzero,z0x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d2x3,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d2x0,h.q.hL,z0x1,d1x1,d3x1,d4x1,bzero,z0x0]
       ·linarith only[d0x0,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d2x0,d2x3,h.q.hL,z0x1,d1x1,d3x1,d4x2,bzero,z0x0]
    ·have jetCostZ:=pickZero73_1 (by decide) z0x0 jetCost
     try simp only[JSpec72,eSpec] at jetCostZ
     rcases jetCostZ with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·linarith only[h.q.hr,h.q.hv.1,az,h.q.ha,h.q.hc,erz,h.q.hv.2,bone,d0x0,h.q.hL,z0x1,d1x2,ezr,d2x1,bzero,z0x0]
     ·linarith only[h.q.hr,h.q.hv.1,az,h.q.ha,h.q.hc,erz,h.q.hv.2,bone,d0x0,h.q.hL,z0x1,d1x2,ezr,d2x2,bzero,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d0x1,hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,erz,d1x1,h.q.he.1,av,h.q.hL,z0x1,d2x1,d3x1,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x1,hz.hw,bone,az,av,h.q.hc,d2x1,erz,d1x0,h.q.hr,h.q.hL,z0x1,d3x1,h.q.he.1,d4x1,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d0x0,h.limit,ez,re,h.q.he.2,h.q.hc,d1x1,d1x0,ut,h.q.hL,z0x1,d3x1,d2x0,d4x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d0x0,h.q.hi,ez,vr,h.q.hv.2,h.q.hc,d1x1,uv,d1x0,h.q.hL,z0x1,d3x1,d2x1,d4x1,bzero,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,erz,h.q.he.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d1x0,ut,h.q.hL,z0x1,d2x1,h.q.hr,d3x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,re,h.q.hi,erz,h.q.hc,d2x0,h.q.he.2,d1x0,ut,h.q.hL,z0x1,d3x1,h.limit,d4x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,vr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,uv,d1x0,h.q.hL,z0x1,d3x1,d2x1,d4x1,bzero,z0x0]
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,h.q.hv.2,ezr,erz,h.q.hc,d1x2,d1x0,ut,h.q.hL,z0x1,d2x1,h.q.hv.1,d3x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d0x0,ez,d2x0,h.q.hc,re,h.q.he.2,d1x0,ut,h.q.hL,z0x1,d3x1,h.limit,d4x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d1x0,h.q.hL,z0x1,d3x1,d2x1,d4x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d0x0,ez,d2x0,h.q.hc,re,h.q.he.2,d1x0,ut,h.q.hL,z0x1,d3x1,h.limit,d4x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_2 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d1x0,h.q.hL,z0x1,d3x1,d2x1,d4x1,bzero,z0x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[h.so,hz.hw,h.q.he.1,az,d0x0,h.b0,h.q.hv.1,h.q.hv.2,z0x0]
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d0x0,d1x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d0x1,hz.hw,h.q.hr,az,d0x0,h.q.hc,bone,d1x1,h.q.he.1,av,h.q.hL,z0x1,d2x1,d3x1,erz,z0x0]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exfalso;linarith only[d1x0,d2x0]
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x1,hz.hw,d1x0,az,h.q.he.1,h.q.hc,d2x1,erz,h.q.hr,av,h.q.hL,z0x1,d3x1,bone,d4x1,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d0x0,h.limit,ez,re,h.q.he.2,h.q.hc,d1x1,d1x0,ut,h.q.hL,z0x1,d3x1,d2x0,d4x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d0x0,h.q.hi,ez,vr,h.q.hv.2,h.q.hc,d1x1,uv,d1x0,h.q.hL,z0x1,d3x1,d2x1,d4x1,bzero,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,erz,h.q.he.1,h.q.hv.2,h.q.hc,hz.hw,h.limit,d1x0,ut,h.q.hL,z0x1,d2x1,h.q.hr,d3x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,re,h.q.hi,erz,h.q.hc,d2x0,h.q.he.2,d1x0,ut,h.q.hL,z0x1,d3x1,h.limit,d4x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,vr,ez,erz,h.q.hc,h.q.hi,h.q.hv.2,uv,d1x0,h.q.hL,z0x1,d3x1,d2x1,d4x1,bzero,z0x0]
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
      try simp only[JSpec72,eSpec] at jetCostZ
      rcases jetCostZ with ⟨d3x0,d3x1⟩
      ·linarith only[d1x3,h.q.hv.2,ezr,erz,h.q.hc,d1x2,d1x0,ut,h.q.hL,z0x1,d2x1,h.q.hv.1,d3x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d0x0,ez,d2x0,h.q.hc,re,h.q.he.2,d1x0,ut,h.q.hL,z0x1,d3x1,h.limit,d4x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d1x0,h.q.hL,z0x1,d3x1,d2x1,d4x1,bzero,z0x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d0x0,ez,d2x0,h.q.hc,re,h.q.he.2,d1x0,ut,h.q.hL,z0x1,d3x1,h.limit,d4x1,bzero,z0x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·have jetCostZ:=pickZero73_3 (by decide) z0x0 jetCost
       try simp only[JSpec72,eSpec] at jetCostZ
       rcases jetCostZ with ⟨d4x0,d4x1⟩
       ·linarith only[d1x3,d0x0,ez,h.q.hi,h.q.hc,vr,h.q.hv.2,uv,d1x0,h.q.hL,z0x1,d3x1,d2x1,d4x1,bzero,z0x0]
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
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.q.hi,d0x0,ie,h.q.he.2,h.q.hc,uk,h.pay.pos,bone,h.q.hL,z0x1,d1x1,uv,jetCost,bzero,hg]
    ·linarith only[h.so,d1x0,ie,h.q.hi,h.q.hc,h.b0,d0x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d1x2,h.q.he.1,jetCost,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[z0x0,d0x0,ie,h.so,h.q.hi,h.q.hc,h.b0,h.q.he.1,av,h.pay.pos,bone,un,h.q.hL,z0x1,d1x1,jetCost,bzero,hg]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,bone,un,h.q.hL,z0x1,d1x2,jetCost,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,h.q.hi,h.q.hc,h.b0,ie,d0x0,h.pay.pos,uv,bone,h.q.hL,z0x1,d1x2,h.q.he.1,jetCost,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[z0x0,d1x0]
    ·linarith only[h.so,z0x0,ie,h.q.he.1,h.q.hi,h.q.hc,h.b0,av,d0x0,h.pay.pos,bone,un,h.q.hL,z0x1,d1x2,jetCost,bzero,hg]
    ·exfalso;linarith only[z0x0,d1x0]
    ·exfalso;linarith only[z0x0,d1x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exfalso;linarith only[d0x0,z0x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,z0x0]
    ·exfalso;linarith only[d1x1,z0x0]
    ·linarith only[h.pay.pos,h.so,ie,her,h.q.hc,h.b0,h.q.he.1,cm,h.q.hi,bone,d0x1,z0x2,d1x2,um,jetCost,bzero,z0x0]
    ·exfalso;linarith only[d0x0,d1x0]
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exfalso;linarith only[d1x0,d0x0]
    ·exfalso;linarith only[d1x1,d0x0]
    ·exfalso;linarith only[d1x0,d0x0]
    ·linarith only[hw,h.pay.floor,ie,her,h.q.hc,uv,cm,h.q.hi,av,bone,h.q.hL,z0x2,d1x1,um,jetCost,bzero,d0x0]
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
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1⟩:=mixCell
     obtain ⟨d4x0,d4x1⟩:=jetCell
     linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,wax0,wax1,d3x1,lmu,d4x1,bzero,hg]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      obtain ⟨d5x0,d5x1⟩:=jetCell
      linarith only[h.so,hk,h.q.hi,d0x0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,wax0,wax1,d4x1,lmu,h.q.he.1,d5x1,bzero,hg]
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      obtain ⟨d5x0,d5x1⟩:=jetCell
      exfalso;linarith only[d5x0,d1x1,hg]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=jetCell
     linarith only[hk,h.q.he.1,h.so,h.q.ha,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,wax3,wax0,hg,d3x3,d2x0,d4x3,bzero,wax1]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      linarith only[h.so,hk,h.q.hi,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,wax3,wax0,hg,d4x3,d3x0,h.q.he.1,d5x3,bzero,wax1]
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      exfalso;linarith only[d1x1,d5x0,hg]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=jetCell
     linarith only[hk,h.q.he.1,h.so,h.q.ha,wax0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,hg,d0x0,d3x3,lmu,d4x3,bzero,wax3]
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      linarith only[h.so,hk,h.q.hi,wax0,h.q.hc,h.b0,ie,h.pay.pos,uv,bone,hg,d0x0,d4x3,lmu,h.q.he.1,d5x3,bzero,wax3]
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      obtain ⟨d5x0,d5x1,d5x2,d5x3⟩:=jetCell
      exfalso;linarith only[d1x1,hg,d5x0]
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     linarith only[hk,re,h.so,uk,d0x0,h.q.hc,h.b0,ie,h.q.hi,h.pay.pos,av,bone,d4x2,cm,d3x2,lmu,h.q.hr,bzero,wax2]
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     obtain ⟨d4x0,d4x1,d4x2⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
     ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
      ·linarith only[h.q.hK,hk,h.q.he.1,d6x0,h.q.hc,h.q.hi,h.pay.pos,d5x0,d4x2,cm,d3x2,wax0,ur,bzero,wax2]
      ·have vr:=hv d6x0
       linarith only[h.so,hk,uv,h.q.hc,h.b0,h.q.hi,ie,h.pay.pos,d6x0,d5x0,d4x2,cm,d3x2,wax0,rv,bzero,wax2]
     ·linarith only[h.q.hK,hk,h.q.he.1,d5x0,h.q.hi,h.q.hc,un,ie,h.pay.pos,bone,d4x2,cm,d3x2,wax0,rv,wax2]
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[hk,h.q.he.1,h.so,h.q.ha,d0x0,h.q.hi,h.b0,ie,cm,h.pay.pos,av,bone,y2,h.q.hr,y,lmu3,d2x0,y3,d1x0,bzero,g0x0]
     ·linarith only[cm,hk,d2x0,h.q.ha,d0x0,h.so,h.b0,h.q.he.1,ie,h.q.hi,bone,y,h.pay.pos,h.q.hr,lmu3,y2,av,y3,d1x0,bzero,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,d1x0,h.q.ha,d0x0,h.so,h.b0,h.q.he.1,ie,h.q.hi,bone,y2,h.pay.pos,lmu3,h.q.hr,y,av,y3,d2x0,bzero,g0x0]
     ·linarith only[cm,hk,d1x0,uk,d0x0,h.so,h.b0,re,ie,h.q.hi,bone,y2,h.pay.pos,h.q.hr,y,d2x0,av,y3,lmu3,bzero,g0x0]
   ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,hk,d0x0,h.q.ha,d2x0,h.so,h.b0,h.q.he.1,ie,h.q.hi,bone,d1x0,h.pay.pos,lmu2,y,y2,d3x0,av,y3,bzero,g0x0]
      ·linarith only[cm,hk,d0x0,h.q.ha,d2x0,h.so,h.b0,h.q.he.1,ie,h.q.hi,bone,y,h.pay.pos,d1x0,lmu2,y2,av,y3,d3x0,bzero,g0x0]
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,hk,d0x0,h.q.ha,d3x0,h.so,h.b0,h.q.he.1,ie,h.q.hi,bone,y2,h.pay.pos,lmu,d1x0,y,av,y3,d2x0,bzero,g0x0]
      ·linarith only[h.so,hk,h.q.hi,d0x0,ie,h.b0,cm,h.pay.pos,uv,bone,y2,d1x0,y,lmu3,d3x0,h.q.he.1,y3,d2x0,bzero,g0x0]
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·linarith only[h.q.hr,h.q.he.1,lmu2,h.q.ha,d2x0,h.q.hi,h.b0,ie,cm,h.pay.pos,av,bone,h.so,y,y2,d3x0,y3,hk,bzero,g0x0]
      ·linarith only[cm,h.q.hr,d3x0,h.q.ha,d2x0,h.so,h.b0,h.q.he.1,lmu2,h.q.hi,bone,ie,h.pay.pos,y,y2,av,y3,hk,bzero,g0x0]
     ·rcases nu with d3x0|d3x0
      ·linarith only[cm,h.q.hr,d2x0,h.q.ha,d3x0,h.so,h.b0,h.q.he.1,lmu,h.q.hi,bone,ie,h.pay.pos,y,y2,av,y3,hk,bzero,g0x0]
      ·linarith only[h.so,d1x0,h.q.hi,ie,h.b0,h.q.he.1,cm,h.pay.pos,ur,bone,hk,y2,rv,y,d3x0,y3,d2x0,bzero,g0x0]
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
    ·rcases splitGap53 h.q.hp (by decide) (57) with d3x0|d3x0
     ·linarith only[d3x0,high.eq,ie,h.b0,h.so,h.q.hc,h.q.ha,av,hg,h.pay.pos,h.q.hv.1,d2x0,h.q.hL,wax1,d0x1,d1x1,bzero,wax0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exfalso;linarith only[d5x0,d4x0,d2x0]
       ·linarith only[d3x0,high.eq,h.q.hi,d5x0,g0x0,wax0,h.pay.pos,ie,d2x0,h.q.he.1,h.q.hL,wax1,d0x1,d4x0,d1x1,bzero,cm]
       ·linarith only[wax0,d5x1,h.so,ie,h.q.hc,h.b0,high.eq,hg,h.pay.pos,d4x0,d2x0,h.q.hL,wax1,d0x1,h.q.he.1,d1x1,bzero,h.q.hi]
       ·exfalso;linarith only[h.q.hv.2,high.eq,h.so,h.q.he.2,hw,h.b0,d5x2,hg,h.q.hv.1,wax0]
      ·rcases splitGap53 h.q.hp (by decide) (58) with d5x0|d5x0
       ·linarith only[hg,high.eq,d5x0,d4x2,uv,h.q.hc,h.b0,wax0,h.so,ie,h.q.hv.1,d2x0,h.q.hL,wax1,d0x1,h.pay.pos,d1x1,bzero]
       ·linarith only[d5x0,cm,h.so,h.q.he.1,h.q.hc,h.b0,wax0,uv,h.q.hi,d4x1,d2x0,h.q.hL,wax1,d0x1,h.pay.pos,d1x1,bzero]
    ·rcases splitGap53 h.q.hp (by decide) (57) with d3x0|d3x0
     ·linarith only[d2x0,high.eq,bone,h.b0,h.so,h.q.hc,h.q.ha,un,hg,h.pay.pos,ie,d3x0,h.q.hL,wax1,d0x1,d1x1,av,wax0]
     ·rcases step53 k (70) with d4x0|d4x0
      ·linarith only[d3x0,bone,ie,h.so,d4x0,h.q.hc,d2x0,h.q.hv.1,un,h.pay.pos,h.q.hL,wax1,d0x1,h.b0,d1x1,cm,wax0]
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·linarith only[d2x0,d3x0,h.q.hi,wax0,h.q.hc,d5x0,h.pay.pos,bone,un,h.q.he.1,h.q.hL,wax1,d0x1,d4x0,d1x1,cm]
       ·exfalso;linarith only[d2x0,d5x4,un]
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2,d1x3⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases step53 r (102) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (50) with d4x0|d4x0
      ·exfalso;linarith only[h.b0,high.eq,h.q.hv.2,h.q.hv.1,h.q.ha,h.so,d4x0,hg,h.q.he.2,wax0]
      ·exfalso;linarith only[d3x0,d4x0,high.eq,h.b0,h.q.ha,h.q.hv.1,h.so,hg,ie,wax0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (51) with d6x0|d6x0
        ·linarith only[h.q.hi,h.pay.pos,h.so,d4x0,cm,h.q.hc,h.b0,d5x0,d6x0,d3x0,d2x0,wax1,wax3,d0x3,d1x3,bzero,wax0]
        ·rcases step53 k (77) with d7x0|d7x0
         ·linarith only[h.b0,h.pay.pos,d4x0,d7x0,h.q.hc,h.so,ie,cm,d6x0,d2x0,wax1,wax3,d0x3,h.q.hv.1,d1x3,bzero,wax0]
         ·linarith only[cm,d6x0,h.pay.pos,d4x0,h.q.hi,h.q.hc,d5x0,h.q.he.1,d2x0,wax1,wax3,d0x3,d7x0,d1x3,bzero,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (51) with d6x0|d6x0
        ·exfalso;linarith only[h.q.he.2,d5x1,d6x0,d5x3,hg,high.eq,wax0]
        ·linarith only[high.eq,h.pay.floor,d6x0,uv,h.q.hi,g0x0,d5x0,ie,cm,d2x0,wax1,wax3,d0x3,d5x1,d1x3,bzero,wax0]
      ·rcases step53 k (77) with d5x0|d5x0
       ·rcases step53 e (0) with d6x0|d6x0
        ·exfalso;linarith only[h.so,h.q.hv.1,hg,d5x0,d6x0,h.b0,d4x2,high.eq,ie,wax0]
        ·rcases splitGap53 h.q.hp (by decide) (51) with d7x0|d7x0
         ·exfalso;linarith only[h.so,d7x0,h.q.hv.1,h.q.he.2,hg,h.b0,d4x2,high.eq,h.q.hv.2,wax0]
         ·linarith only[h.so,cm,d6x0,h.q.hv.1,d5x0,h.pay.pos,h.q.hc,h.b0,d7x0,uv,d2x0,wax1,wax3,d0x3,d1x3,bzero,wax0]
       ·rcases h.fix with d6x0|⟨d6x0,d6x1,d6x2⟩
        ·exfalso;linarith only[d4x1,d6x0]
        ·rcases step53 r (104) with d7x0|d7x0
         ·exfalso;linarith only[d4x2,d7x0,high.eq,d5x0,hg,wax0]
         ·rcases splitGap53 h.q.hp (by decide) (52) with d8x0|d8x0
          ·linarith only[d6x2,d7x0,d5x0,high.eq,h.q.hi,cm,h.q.hc,d8x0,d6x1,uv,wax0,wax1,wax3,d0x3,bone,d1x3,d2x0]
          ·linarith only[d6x2,h.q.hi,high.eq,d8x0,ie,h.q.hc,h.q.he.1,cm,uv,bone,wax1,wax3,d0x3,d5x0,d1x3,d2x0,wax0]
    ·rcases step53 r (102) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (50) with d4x0|d4x0
      ·exfalso;linarith only[h.b0,high.eq,h.q.hv.2,h.q.ha,h.so,hg,h.q.he.2,d4x0,h.q.hv.1,wax0]
      ·exfalso;linarith only[d3x0,d4x0,high.eq,h.b0,h.q.ha,h.q.hv.1,hg,ie,h.so,wax0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (51) with d5x0|d5x0
       ·linarith only[h.q.hi,h.pay.pos,un,h.so,bone,h.q.hc,h.b0,d4x0,d5x0,d2x0,d3x0,wax1,wax3,d0x3,d1x3,cm,wax0]
       ·rcases step53 k (77) with d6x0|d6x0
        ·linarith only[h.b0,h.pay.pos,un,d6x0,h.q.hc,h.so,ie,bone,d2x0,d5x0,wax1,wax3,d0x3,h.q.hv.1,d1x3,cm,wax0]
        ·linarith only[cm,d5x0,h.pay.pos,un,h.q.hi,h.q.hc,d4x0,bone,d2x0,h.q.he.1,wax1,wax3,d0x3,d6x0,d1x3,wax0]
      ·exfalso;linarith only[un,d2x0,d4x4]
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    obtain ⟨d1x0,d1x1,d1x2⟩:=jetCell
    rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases step53 r (89) with d3x0|d3x0
     ·linarith only[h.q.hv.1,h.so,d3x0,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,ie,av,d2x0,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 k (83) with d6x0|d6x0
        ·linarith only[ie,h.pay.pos,h.q.hv.1,d6x0,h.q.hc,h.b0,cm,d3x0,h.so,d4x0,d2x0,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
        ·linarith only[h.q.he.1,h.q.hi,d3x0,d4x0,h.q.hc,d5x0,cm,h.pay.pos,d6x0,d2x0,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
       ·linarith only[ie,high.eq,h.q.hi,h.so,d5x1,h.pay.pos,h.q.hc,d5x0,h.b0,hg,d4x0,d2x0,h.q.hL,wax2,d0x2,d1x2,bzero,wax0]
      ·rcases step53 r (91) with d5x0|d5x0
       ·linarith only[high.eq,h.so,d4x2,h.q.hv.1,h.q.hc,d5x0,ie,hg,h.b0,um,d2x0,h.q.hL,wax2,d0x2,h.pay.pos,d1x2,bzero,wax0]
       ·linarith only[d5x0,d4x1,h.so,uv,h.q.hc,cm,h.q.hi,h.q.he.1,h.b0,d2x0,h.q.hL,wax2,d0x2,h.pay.pos,d1x2,bzero,wax0]
    ·rcases step53 r (89) with d3x0|d3x0
     ·linarith only[h.q.hv.1,h.so,bone,h.q.ha,high.eq,h.q.hc,h.b0,h.pay.pos,hg,d2x0,un,ie,h.q.hL,wax2,d0x2,d1x2,d3x0,wax0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases step53 k (83) with d5x0|d5x0
       ·linarith only[ie,d2x0,bone,d5x0,h.q.hc,h.b0,cm,d3x0,h.so,un,h.pay.pos,h.q.hL,wax2,d0x2,d1x2,h.q.hv.1,wax0]
       ·linarith only[bone,h.q.hi,d3x0,d5x0,h.q.hc,d4x0,cm,d2x0,un,h.pay.pos,h.q.hL,wax2,d0x2,d1x2,h.q.he.1,wax0]
      ·exfalso;linarith only[d2x0,un,d4x4]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exfalso;linarith only[d0x0,d1x0]
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      obtain ⟨d3x0,d3x1,d3x2,_⟩:=jetCell
      linarith only[d0x1,cm,high.eq,ie,bone,g0x0,lm,d1x1,high.w2,h.q.he.1,av,wax1,wax2,d2x2,d3x2,h.q.hi,wax0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=jetCell
     rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
     ·linarith only[d0x3,av,h.q.hv.2,d0x1,lm,h.q.hc,hg,h.q.he.2,d0x0,un,wax1,wax2,d1x2,d3x0,d2x2,bzero,wax0]
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases step53 p (399) with d5x0|d5x0
       ·linarith only[d0x3,high.eq,d4x0,d5x0,ie,g0x0,d0x1,cm,d0x0,ut,wax1,wax2,d1x2,d3x0,d2x2,bzero,wax0]
       ·linarith only[high.eq,h.q.he.1,d4x0,d3x0,h.q.hc,cm,d5x0,h.q.hi,d0x0,ut,wax1,wax2,d1x2,d0x1,d2x2,bzero,wax0]
      ·linarith only[d0x3,high.eq,high.w2,d4x0,h.q.hi,g0x0,ie,cm,uv,d0x0,wax1,wax2,d1x2,d4x1,d2x2,bzero,wax0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      obtain ⟨d3x0,d3x1,d3x2,_⟩:=jetCell
      linarith only[d0x3,cm,h.q.ha,lm,g0x0,h.q.hi,d0x1,d1x0,d0x0,ut,wax1,wax2,d2x2,high.eq,d3x2,bzero,wax0]
     ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=jetCell
     linarith only[d0x3,h.q.hi,cm,high.eq,lm,d0x1,g0x0,h.q.he.1,d0x0,ut,wax1,wax2,d1x2,ie,d2x2,bzero,wax0]
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     obtain ⟨d2x0,d2x1,d2x2,_⟩:=jetCell
     linarith only[d0x3,h.q.he.1,h.q.hi,d0x1,high.eq,g0x0,cm,lm,d0x0,ut,wax1,wax2,d1x2,ie,d2x2,bzero,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       linarith only[d0x1,cm,high.eq,ie,bone,g0x0,lm,d1x1,high.w2,h.q.he.1,av,h.q.hL,y7,d2x1,d3x1,h.q.hi,wax0]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,high.eq,h.q.hi,d0x1,h.q.he.1,g0x0,cm,ie,d0x0,ut,h.q.hL,y7,d1x1,high.w2,d2x1,bzero,wax0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       linarith only[d0x3,cm,h.q.ha,lm,g0x0,h.q.hi,d0x1,d1x0,d0x0,ut,h.q.hL,y7,d2x1,high.eq,d3x1,bzero,wax0]
      ·exfalso;linarith only[h.q.hi,d0x2,high.w2,h.q.he.2,d1x0,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,h.q.hi,h.q.he.1,high.eq,lm,g0x0,d0x1,cm,d0x0,ut,h.q.hL,y7,d1x1,ie,d2x1,bzero,wax0]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,h.q.hi,cm,d0x1,h.q.he.1,g0x0,high.eq,lm,d0x0,ut,h.q.hL,y7,d1x1,ie,d2x1,bzero,wax0]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exfalso;linarith only[d0x0,d1x0]
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       linarith only[d0x1,cm,h.q.he.1,ie,high.eq,g0x0,bone,d1x1,high.w2,lm,av,h.q.hL,wax1,d2x1,d3x1,h.q.hi,ge8]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,high.eq,ie,d0x1,h.q.he.1,g0x0,cm,h.q.hi,high.w2,d0x0,ut,h.q.hL,wax1,d1x1,d2x1,bzero,ge8]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       obtain ⟨d3x0,d3x1⟩:=jetCell
       linarith only[d0x3,h.q.hi,cm,h.q.ha,g0x0,lm,d0x1,d1x0,d0x0,ut,h.q.hL,wax1,d2x1,high.eq,d3x1,bzero,ge8]
      ·exfalso;linarith only[high.w2,d0x2,h.q.hi,h.q.he.2,d1x0,d1x1]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,lm,h.q.he.1,high.eq,d0x1,g0x0,h.q.hi,cm,d0x0,ut,h.q.hL,wax1,d1x1,ie,d2x1,bzero,ge8]
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      obtain ⟨d2x0,d2x1⟩:=jetCell
      linarith only[d0x3,h.q.hi,cm,d0x1,h.q.he.1,g0x0,high.eq,lm,d0x0,ut,h.q.hL,wax1,d1x1,ie,d2x1,bzero,ge8]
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
